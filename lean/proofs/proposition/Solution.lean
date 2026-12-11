-- trureturing-ref: 2882afff00aba75d4fbf75339d3ca237942c4588
import Mathlib
import Target
import D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz

/-!
trureturing proves `result : claim` in `D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz` at the
pinned commit: for `n ≥ 2` the odd sequence of `(M ^ 2 + M + 1) ^ n` has length `n + 1`. The upstream
`M`, `oddPart`, `oddSeq` and `collatzLength` have the same equations as the topic's definitions. The
two recursive odd sequences are identified by induction on the index through their equation
lemmas, which gives equal lengths; the remaining comparison is by unfolding.
-/

theorem Collatz311Bridge.M_eq :
    GallardoRahavandrainyCollatz311.M = D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.M := by
  first
  | rfl
  | (unfold GallardoRahavandrainyCollatz311.M D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.M
     ring)

theorem Collatz311Bridge.oddPart_eq (S : Polynomial (ZMod 2)) :
    GallardoRahavandrainyCollatz311.oddPart S =
      D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.oddPart S := rfl

theorem Collatz311Bridge.oddSeq_eq (A : Polynomial (ZMod 2)) (k : ℕ) :
    GallardoRahavandrainyCollatz311.oddSeq A k =
      D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.oddSeq A k := by
  induction k with
  | zero =>
    first
    | rfl
    | simp only [GallardoRahavandrainyCollatz311.oddSeq,
        D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.oddSeq, Collatz311Bridge.oddPart_eq]
  | succ k ih =>
    simp only [GallardoRahavandrainyCollatz311.oddSeq,
      D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.oddSeq, ih, Collatz311Bridge.M_eq,
      Collatz311Bridge.oddPart_eq]
    try rfl

theorem Collatz311Bridge.collatzLength_eq (A : Polynomial (ZMod 2)) :
    GallardoRahavandrainyCollatz311.collatzLength A =
      D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.collatzLength A := by
  simp only [GallardoRahavandrainyCollatz311.collatzLength,
    D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.collatzLength, Collatz311Bridge.oddSeq_eq]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have e := D5.S1.Recurrence.GallardoRahavandrainyBinaryCollatz.result n hn
  rw [Collatz311Bridge.collatzLength_eq, Collatz311Bridge.M_eq]
  exact e

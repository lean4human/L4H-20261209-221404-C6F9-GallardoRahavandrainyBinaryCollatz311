import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Probability.Process.HittingTime
import Mathlib.RingTheory.Algebraic.Basic

open Polynomial

/-- The polynomial used in the binary polynomial Collatz recurrence. -/
noncomputable def GallardoRahavandrainyCollatz311.M : (ZMod 2)[X] := X ^ 2 + X + 1

/-- Remove all factors of X and X + 1, using X - 1 = X + 1 over ZMod 2. -/
noncomputable def GallardoRahavandrainyCollatz311.oddPart (S : (ZMod 2)[X]) : (ZMod 2)[X] :=
  S /ₘ (X ^ S.rootMultiplicity 0 * (X - C 1) ^ S.rootMultiplicity 1)

/-- The source term A_(2k+1) at zero-based index k. -/
noncomputable def GallardoRahavandrainyCollatz311.oddSeq (A : (ZMod 2)[X]) : ℕ → (ZMod 2)[X]
  | 0 => GallardoRahavandrainyCollatz311.oddPart A
  | k + 1 => GallardoRahavandrainyCollatz311.oddPart
      (1 + GallardoRahavandrainyCollatz311.M * GallardoRahavandrainyCollatz311.oddSeq A k)

/-- Count the terms up to and including the first 1. -/
noncomputable def GallardoRahavandrainyCollatz311.collatzLength (A : (ZMod 2)[X]) : ℕ :=
  sInf {k : ℕ | GallardoRahavandrainyCollatz311.oddSeq A k = 1} + 1

/-- Gallardo and Rahavandrainy's Conjecture 3.11. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    GallardoRahavandrainyCollatz311.collatzLength
      ((GallardoRahavandrainyCollatz311.M ^ 2 + GallardoRahavandrainyCollatz311.M + 1) ^ n) = n + 1

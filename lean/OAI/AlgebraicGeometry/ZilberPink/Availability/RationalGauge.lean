module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.GaugeOperations
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Rational maps on gauges. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {K : Type} [Field K] [Readout V K]
variable {p q r : V → Prop}
variable {i j k l : Type}
variable [Fintype i] [DecidableEq i]
variable [Fintype j] [DecidableEq j]
variable [Fintype k] [DecidableEq k]
variable [Fintype l] [DecidableEq l]

open Function

lemma Holds.natCast [AddCut p] [OneCut p] (n : ℕ) : Holds p (n : K) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact .zero
  | succ _ ih => rw [Nat.cast_succ]; exact ih.add .one

variable [CharZero K]

/-- Cost bound applies on rationals. -/
class OnRat (p : V → Prop) (K : Type) [Field K] [CharZero K] [Readout V K] : Prop where
  rat (x : ℚ) : Holds p (x : K)

instance [AddCut p] [OneCut p] : OnRat p V where
  rat x := by
    obtain ⟨n,hn⟩ := exists_nat_ge |x|
    exact Holds.of_le (holds_self.mp (Holds.natCast (K := V) n)) (by
      rw [abv_self, abs_of_nonneg (show (0:V) ≤ n from Nat.cast_nonneg n)]
      exact_mod_cast hn)

omit [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j] in
lemma max_rat [OnRat p K] (f : Matrix j i ℚ) :
    MaxEntry p (f.map (Rat.castHom K)) := fun _ _ => OnRat.rat _

lemma both_rat [OnRat p K] (g : GL i ℚ) :
    Both p (GeneralLinearGroup.map (Rat.castHom K) g) := ⟨max_rat _,max_rat _⟩

variable [OnRat p K]
variable {D : GL i K} {E : GL j K} {f : Matrix j i ℚ}

lemma inherit_rat_unit (hi : Injective f.mulVec) :
    Inherit p 1 1 (f.map (Rat.castHom K)) := by
  obtain ⟨r,hr⟩ := minj_iff_leftInverse.mp hi
  refine ⟨ComparisonGauge.unit.mpr (max_rat _),_,?_,ComparisonGauge.unit.mpr (max_rat r)⟩
  rw [← Matrix.map_mul,hr]
  exact Matrix.map_one _ (map_zero _) (map_one _)

variable [MulTo p q q] [AddCut q]

lemma Inherit.bound_rat (a : Inherit p D E (f.map (Rat.castHom K))) (h : Both q E) :
    Both q D :=
  a.bound (inherit_rat_unit ((injective_mulVec_map_iff ..).mp a.inj)) h

lemma Descend.bound_rat (a : Descend p D E (f.map (Rat.castHom K))) (h : Both q D) :
    Both q E := (a.dual.bound_rat (f := fᵀ) h.dual).dual

end OAI.AlgebraicGeometry.ZilberPink.Availability

module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.AsymptoticCost
public import OAI.AlgebraicGeometry.ZilberPink.Availability.CostClasses
public import OAI.AlgebraicGeometry.ZilberPink.Availability.RationalGauge

/-!
# Rational and scalar costs
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

open Nonstandard
variable [M : World] [Arith M] {p : ★ℝ → Prop}

lemma holds_cx (x : ★ℝ) : Holds p (x : ★ℂ) ↔ Holds p x := by
  rw [Holds,abv_cnorm,ComplexAPI.cnorm_real]
  exact Iff.rfl

instance [AddCut p] [OneCut p] : OnRat p (★ℂ) where
  rat x := by
    rw [← map_ratCast (algebraMap (★ℝ) (★ℂ)), ← coeRC, holds_cx]
    exact OnRat.rat _

instance [TwoAdic M] [AddCut p] [OneCut p] : OnRat p (★ℚ_[2]) where
  rat x := by
    have e : Holds p (x.den : ★ℝ) := Holds.natCast _
    rw [Holds, abv_self, abs_of_nonneg (by positivity)] at e
    apply Holds.of_le e
    rw [Rat.cast_def, div_eq_mul_inv, _root_.map_mul]
    have n : abv (★ℝ) (x.num : ★ℚ_[2]) ≤ 1 := by
      rw [← map_intCast (algebraMap (★ℤ_[2]) (★ℚ_[2])), ← coeAP, abv_qtNorm, ← TwoAdic.coer]
      exact TwoAdic.bound _
    exact (mul_le_of_le_one_left ((abv _).nonneg _) n).trans (TwoAdic.inv_le _)

variable {i j : Type}

abbrev cxMap := algebraMap (★ℝ) (★ℂ)

lemma max_cx (A : Matrix i j (★ℝ)) :
    MaxEntry p (A.map cxMap) ↔ MaxEntry p A :=
  forall_congr' fun _ => forall_congr' fun _ => holds_cx _

lemma MaxEntry.cx {A : Matrix i j (★ℝ)} (h : MaxEntry p A) :
    MaxEntry p (A.map cxMap) := (max_cx _).mpr h

variable [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

abbrev cxGL : GL i (★ℝ) →* GL i (★ℂ) := GeneralLinearGroup.map cxMap

lemma both_cx (g : GL i (★ℝ)) : Both p (cxGL g) ↔ Both p g :=
  ⟨fun h => ⟨(max_cx _).mp h.val,(max_cx _).mp h.back⟩,
    fun h => ⟨h.val.cx,h.back.cx⟩⟩

lemma like_cx (g h : GL i (★ℝ)) : GaugeClose p (cxGL g) (cxGL h) ↔ GaugeClose p g h := by
  unfold GaugeClose
  rw [← map_inv, ← _root_.map_mul, both_cx]

lemma Both.cx {g : GL i (★ℝ)} (h : Both p g) : Both p (cxGL g) := (both_cx g).mpr h

lemma gaze_cx (g : GL i (★ℝ)) (k : GL j (★ℝ)) (f : Matrix j i (★ℝ)) :
    ComparisonGauge p (cxGL g) (cxGL k) (f.map cxMap) ↔ ComparisonGauge p g k f := by
  unfold ComparisonGauge
  rw [← max_cx (k⁻¹.val * f * g.val), Matrix.map_mul,Matrix.map_mul]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.Availability

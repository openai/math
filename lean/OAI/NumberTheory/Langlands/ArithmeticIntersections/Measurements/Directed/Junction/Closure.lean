module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.API
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Recipes.ArithBand
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Rig.Clock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.TwistSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HN
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# The arithmetic duel theorem
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac
open MeasureTheory Set Arith

variable {R : Arith} [Compatible R]

private theorem bounds (X : R.Bundle) (a b : ℝ) :
    X.SlopesIn a b ↔ SlopeGE a X.obj ∧ SlopeLE b X.obj := by
  rw [Bundle.slopesIn_iff_ae, X.slopeGE_iff_ae, X.slopeLE_iff_ae, ← Filter.eventually_and]
  rfl

private theorem mass (X : R.Bundle) :
    X.slope univ = ENNReal.ofReal X.rank := by
  rw [← ofReal_measureReal (μ := X.slope)]
  rw [Bundle.slope, Score.law_real_univ]
  exact congrArg _ ((len R.G).sb_top X.gen)

private theorem wing (X : R.Bundle) (a : ℝ) :
    R.rk (Band.head X.obj a) = X.slope.real (Ici a) := by
  rw [Bundle.slope, Score.law_real_Ici, ← X.fiber_trunc]
  exact (X.rank_fiber _).symm

private theorem point (v : R.Place) (a : ℝ) :
    ∃ X : R.Bundle, X.slope = Measure.dirac a := by
  let D := v.twist (a / v.weight)
  let X := R.unit.twist D
  have hd : D.deg = a :=
    (v.path_deg _).trans (mul_div_cancel₀ a v.weight_pos.ne')
  have h : X.SlopesIn a a := by
    have h := (bounds R.unit 0 0).mp NeutralTensor.unit.slopesIn
    rw [bounds, X.slopeGE_iff, X.slopeLE_iff]
    change (R.unit.twist D).hn.ge _ = ⊤ ∧ (R.unit.twist D).hn.gt _ = ⊥
    rw [Bundle.hn_twist, Score.ge_addConst, Score.gt_addConst, hd, sub_self]
    exact ⟨(R.unit.slopeGE_iff _).mp h.1, (R.unit.slopeLE_iff _).mp h.2⟩
  have ha : id =ᵐ[X.slope] (fun _ => a) := by
    simpa [Filter.EventuallyEq] using Bundle.slopesIn_iff_ae.mp h
  refine ⟨X, ?_⟩
  have hr : X.rank = 1 := rank_unit R
  rw [← Measure.map_id (μ := X.slope), Measure.map_congr ha,
    Measure.map_const, mass X, hr, ENNReal.ofReal_one, one_smul]

private theorem recipes (v : R.Place) : Recipes R where
  hn := Bundle.fiber_trunc
  rank_window X {a b} h := by
    have he : Ico a b = Ici a \ Ici b := by ext; simp
    rw [Band.rank_zone _ h, wing X, wing X, he,
      measureReal_sdiff (Ici_subset_Ici.mpr h) measurableSet_Ici]
  mass := mass
  bounds := bounds
  band _ _ _ := Bundle.slopesIn_iff_ae
  gap W {s} h o := by
    obtain ⟨lo,hi⟩ := (bounds ..).mp h
    intro a A B _ ha hb
    cases o
    · exact (ha.tensor lo).orth hb
    · have h' := hb.tensor hi
      rw [sub_add_cancel] at h'
      exact ha.orth h'
  point := point v
  pair X Y := ⟨_, X.slope_bip Y⟩
  rank_total X := ((len R.G).iso (R.gen.biproIso X)).trans ((len R.G).apply_bipro _)

private def rig (R : Arith) [Compatible R] : Rig where
  B := R.B
  caps := arithCaps R

private def harness {C : Tensor.OnStamp (Tensor.stamp R.B)} {k : Kit C.cat}
    (a : Anchor R C k) : Rig.Harness (rig R) C k where
  map := a.map
  map_id := a.map_id
  map_add := a.map_add
  map_seq := a.map_seq
  map_tensor := a.map_tensor
  map_assoc := a.map_assoc
  map_braid := a.map_braid
  rank_caps := a.rank_caps
  fits_caps := a.fits_caps
  free := a.free

/-- The arithmetic duel theorem. -/
public theorem duelTheorem : DuelTheorem := by
  rintro R _ v C k I t o ⟨a, hr⟩ ho
  have w := recipes v
  exact @Rig.duels_of_templates I (rig R) C k t o w.law w.templates
    ⟨harness a, fun j => ⟨fun h => (hr j).half h⟩⟩ ho

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

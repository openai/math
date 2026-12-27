module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPads.Pad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ControlMore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPads.PadAccessor

/-! Properties of the unit-cost padding primitives. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPads
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable (p : Seam) (L : ℝ)

lemma unitPad_nonneg : 0 ≤ unitPad p L := by
  rw [unitPad_eq]; exact p.padUpper_nonneg _ _

lemma unitPad_nulls : unitPad p L - p ∈ nulls Seam := by
  rw [unitPad_eq]; exact p.padUpper_nulls ..

lemma unitPad_mu : (unitPad p L).mu = 1 := by
  rw [unitPad_eq]; exact p.padUpper_mu _ _ zero_lt_one

lemma unitPad_far (z) : unitPad p L z ≠ 0 → L + 1 ≤ |z.t| := by
  rw [unitPad_eq]; exact Seam.padUpper_far

lemma unitPad_below (z) : unitPad p L z ≠ 0 → z.t ≤ unitStop p L := by
  rw [unitPad_eq, unitStop_eq]; exact Seam.padUpper_below

lemma unitPad_atLevel {F} (hp : p.AtLevel F) : (unitPad p L).AtLevel F := by
  rw [unitPad_eq]; exact Seam.padUpper_atLevel hp ..

lemma unitPair_fits : (unitPair p).Fits p := by
  rw [unitPair_eq]; exact p.allow_fits _

lemma unitPair_mu : (unitPair p).total.mu ≤ 1 := by
  rw [unitPair_eq]; exact p.allow_mu zero_lt_one

variable {I : Type} {u L : I → ℝ} {p : I → Seam}

lemma unitPad_ctrl (hp : Controlled u p) (hL : Lin u L) :
    Controlled u (fun i => unitPad (p i) (L i)) := by
  simp only [unitPad_eq]; exact hp.weakCtrl.padUpper (.const ..) (.const ..) hL

lemma unitStop_ctrl (hp : Controlled u p) (hL : Lin u L) :
    Lin u (fun i => unitStop (p i) (L i)) := by
  simp only [unitStop_eq]; exact (hp.weakCtrl.padBound (.const ..) hL).sub (.const ..)

lemma unitPair_ctrl (hp : Controlled u p) :
    SwitchPair.Controlled u (fun i => unitPair (p i)) := by
  simp only [unitPair_eq]; exact hp.weakCtrl.allow (.const ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPads

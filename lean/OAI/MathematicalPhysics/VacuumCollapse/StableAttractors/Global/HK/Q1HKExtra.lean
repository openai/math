module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HKDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Constraint formula: elementary linearity and locality lemmas

Also defines `dphi`, the formal linearization in field variables.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Filter Topology

variable (Λ : ℝ)

def valJet (v : CData (X 3)) (x : X 3) : Mat 3 × Polar :=
  (v.1 x, jet v x)

/-- Formal linearization in (H,K); both arguments fields. -/
def dphi (v dv : CData (X 3)) (x : X 3) : Y :=
  L dv x + fderiv ℝ (Function.uncurry (N Λ)) (valJet v x) (valJet dv x)

section
variable {x : X 3} {v w : CData (X 3)}

theorem jet_congr (h : v.1 =ᶠ[𝓝 x] w.1) (k : v.2 =ᶠ[𝓝 x] w.2) :
    jet v x = jet w x :=
  Prod.ext (funext fun i => pd_congr i h) k.eq_of_nhds

theorem valJet_congr (h : v.1 =ᶠ[𝓝 x] w.1) (k : v.2 =ᶠ[𝓝 x] w.2) :
    valJet v x = valJet w x :=
  Prod.ext h.eq_of_nhds (jet_congr h k)

theorem L_congr (h : v.1 =ᶠ[𝓝 x] w.1) (k : v.2 =ᶠ[𝓝 x] w.2) :
    L v x = L w x := by
  simp only [L, pd_congr _ (pd_congr_ev _ h), pd_congr _ k]

theorem phi_congr (h : v.1 =ᶠ[𝓝 x] w.1) (k : v.2 =ᶠ[𝓝 x] w.2) :
    phi Λ v x = phi Λ w x := by
  rw [phi, phi, L_congr h k, jet_congr h k, h.eq_of_nhds]

theorem dphi_congr {dv dw : CData (X 3)}
    (h : v.1 =ᶠ[𝓝 x] w.1) (k : v.2 =ᶠ[𝓝 x] w.2)
    (dh : dv.1 =ᶠ[𝓝 x] dw.1) (dk : dv.2 =ᶠ[𝓝 x] dw.2) :
    dphi Λ v dv x = dphi Λ w dw x := by
  rw [dphi, dphi, L_congr dh dk, valJet_congr h k, valJet_congr dh dk]

end

section
variable (c : ℝ) (u v : CData (X 3)) (x : X 3)

theorem jet_smul : jet (c • v) x = c • jet v x :=
  Prod.ext (funext fun i => congrFun (pd_const_real_smul i c v.1) x) rfl

theorem valJet_smul : valJet (c • v) x = c • valJet v x :=
  Prod.ext rfl (jet_smul ..)

theorem L_smul : L (c • v) x = c • L v x := by
  refine Prod.ext ?_ (funext fun i => ?_)
  all_goals simp only [L, Prod.smul_fst, Prod.smul_snd, pd_const_real_smul, Pi.smul_apply,
    Finset.smul_sum]

theorem dphi_smul : dphi Λ u (c • v) x = c • dphi Λ u v x := by
  rw [dphi, dphi, L_smul, valJet_smul, map_smul, smul_add]

theorem jet_zero : jet 0 x = 0 := by
  simpa only [zero_smul] using jet_smul 0 0 x

theorem jet_neg : jet (-v) x = -jet v x := by
  simpa only [neg_one_smul] using jet_smul (-1) v x

theorem valJet_zero : valJet 0 x = 0 := by
  simpa only [zero_smul] using valJet_smul 0 0 x

theorem valJet_neg : valJet (-v) x = -valJet v x := by
  simpa only [neg_one_smul] using valJet_smul (-1) v x

theorem L_zero : L 0 x = 0 := by
  simpa only [zero_smul] using L_smul 0 0 x

theorem L_neg : L (-v) x = -L v x := by
  simpa only [neg_one_smul] using L_smul (-1) v x

theorem dphi_zero : dphi Λ u 0 x = 0 := by
  simpa only [zero_smul] using dphi_smul Λ 0 u 0 x

theorem dphi_neg : dphi Λ u (-v) x = -dphi Λ u v x := by
  simpa only [neg_one_smul] using dphi_smul Λ (-1) u v x

end

variable {x : X 3} {v w : CData (X 3)}

theorem jet_add (h : CAt 1 v.1 x) (k : CAt 1 w.1 x) :
    jet (v + w) x = jet v x + jet w x :=
  Prod.ext (funext fun i => pd_add i h.diff1 k.diff1) rfl

theorem valJet_add (h : CAt 1 v.1 x) (k : CAt 1 w.1 x) :
    valJet (v + w) x = valJet v x + valJet w x :=
  Prod.ext rfl (jet_add h k)

theorem L_add (h : CAt 2 v.1 x) (h' : CAt 1 v.2 x) (k : CAt 2 w.1 x) (k' : CAt 1 w.2 x) :
    L (v + w) x = L v x + L w x := by
  have h₁ i j : pd i (pd j (v.1 + w.1)) x = pd i (pd j v.1) x + pd i (pd j w.1) x :=
    pds_add [i, j] h k
  have h₂ (j) : pd j (v.2 + w.2) x = _ := pd_add j h'.diff1 k'.diff1
  refine Prod.ext ?_ (funext fun i => ?_)
  all_goals simp only [L, Prod.fst_add, Prod.snd_add, h₁, h₂, Pi.add_apply,
    Finset.sum_add_distrib]

variable (u : CData (X 3))

theorem dphi_add (h : CAt 2 v.1 x) (h' : CAt 1 v.2 x) (k : CAt 2 w.1 x) (k' : CAt 1 w.2 x) :
    dphi Λ u (v + w) x = dphi Λ u v x + dphi Λ u w x := by
  rw [dphi, dphi, dphi, L_add h h' k k',
    valJet_add (h.lower (by decide)) (k.lower (by decide)), map_add, add_add_add_comm]

theorem jet_sub (h : CAt 1 v.1 x) (k : CAt 1 w.1 x) :
    jet (v - w) x = jet v x - jet w x := by
  rw [sub_eq_add_neg, sub_eq_add_neg, jet_add h k.neg, jet_neg]

theorem valJet_sub (h : CAt 1 v.1 x) (k : CAt 1 w.1 x) :
    valJet (v - w) x = valJet v x - valJet w x :=
  Prod.ext rfl (jet_sub h k)

theorem L_sub (h : CAt 2 v.1 x) (h' : CAt 1 v.2 x) (k : CAt 2 w.1 x) (k' : CAt 1 w.2 x) :
    L (v - w) x = L v x - L w x := by
  rw [sub_eq_add_neg, sub_eq_add_neg, L_add h h' k.neg k'.neg, L_neg]

theorem dphi_sub (h : CAt 2 v.1 x) (h' : CAt 1 v.2 x) (k : CAt 2 w.1 x) (k' : CAt 1 w.2 x) :
    dphi Λ u (v - w) x = dphi Λ u v x - dphi Λ u w x := by
  rw [sub_eq_add_neg, sub_eq_add_neg, dphi_add Λ u h h' k.neg k'.neg, dphi_neg]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinDiffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone

-- internal

/-!
# Einstein reduction identities including feedback (V E1)

Pointwise and germ results. We ultimately want intertwining with the
auxiliary waves (X/C). Our X identity is for fixed scale (no scale
feedback). The nonlinear constraint propagation even allows scale
feedback.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Law

set_option autoImplicit false

open Filter Topology
open scoped Accelerate FastAdditive

variable {s : Law} {g h : TenF} {x : X 4} {c v : VecF}
    {ell : ScalF} {Λ : ℝ}

local notation "U" => (invTen (g x))
local notation "r" => (normalizer (g x))

lemma stress_add :
    s.stress g + (s.pre g).f =
      ((s.freeze g).stress g + (s.freeze g).f) + s.ic (s.C g) := /-impl-/ by
  rw [add_assoc, show (s.freeze g).f = (s.pre g).f - s.ic (s.C g) from rfl, sub_add_cancel]
  rfl

/-- Incorporating constraint feedback doesn't change the constraint
variation: varC doesn't look at the f slots. -/
lemma varC_freeze :
    (s.freeze g).varC g (s.varFreeze g h) h = s.linC g h := /-impl-/ by
  have e (t dt : Frozen) (f df : TenF) :
      {t with f}.varC g {dt with f := df} h = t.varC g dt h := rfl
  exact e (s.pre g) (s.varPre g h) _ _

/-- Constraint variation equals the frozen version plus a pure reading term. -/
lemma linC_eq :
    s.linC g h x = (s.freeze g).linC g h x + Raw.C (g x) U 0 (s.ia h x) := /-impl-/ by
  rw [← varC_freeze]
  let j := (s.freeze g).input g x
  let d := (s.varFreeze g h).data x
  change j.linC U ((s.varFreeze g h).input h x) =
    j.linC U ((0 : Frozen).input h x) + Raw.C j.g U 0 d.a
  have e : (s.varFreeze g h).input h x =
      (0 : Frozen).input h x + Inp.mk 0 0 0 d := by
    rw [Frozen.input, Frozen.input, Frozen.data_zero]
    funext i
    cases i
    case data => exact (zero_add _).symm
    all_goals exact (add_zero _).symm
  rw [e, (Inp.linC_linear ..).map_add, ← Inp.linC_a]
  rfl

-- begin internal

private lemma B_eq :
    s.B g c = (s.freeze g).B g c + s.ic c := rfl

/-- Move the constraint feedback to the RHS as in `freeze`. -/
private lemma freeze_ic (p f : Ten ℝ) :
    p + s.B g c x - f = p + (s.freeze g).B g c x - (f - s.ic c x) := by
  rw [B_eq, Pi.add_apply, sub_sub_eq_add_sub, add_assoc]

-- end internal

section
open scoped Tensor
variable (hg : CAt 2 g x) (hd : (tensor g x).det ≠ 0) (ha : CAt 1 (s.freeze g).a x)
include hg hd ha

lemma stress_eq :
    s.stress g x =
      (s.freeze g).ein g x + (s.pre g).lam x • g x +
      s.B g (s.C g) x - (s.pre g).f x := /-impl-/ by
  rw [stress, Frozen.stress_eq hg hd ha, freeze_ic]
  rfl

lemma cF_eq (hc : CAt 2 c x) (hic : CAt 1 (s.ic c) x) :
    s.cF g c x = (-2 * r) • (s.freeze g).div g (s.B g c) x := /-impl-/ by
  rw [cF, Frozen.cF_eq hg hd ha hc, B_eq,
    Frozen.div_add _ _ (Frozen.B_cAt_det (hg.lower (by decide)) hd ha hc) hic, smul_add]
  rw [neg_mul, neg_smul, neg_smul, sub_eq_add_neg]

lemma linStress_eq (hh : CAt 2 h x) (hda : CAt 1 (s.ia h) x) :
    s.linStress g h x =
      (s.freeze g).varEin g (s.varFreeze g h) h x +
      (s.pre g).lam x • h x + (s.varPre g h).lam x • g x +
      Raw.deltaB (g x) U ((s.freeze g).a x) (h x) (s.ia h x) (s.C g x) (grad4 (s.C g) x) +
      s.B g (s.linC g h) x - s.cap h x := /-impl-/ by
  have va : CAt 1 (s.varFreeze g h).a x := hda
  rw [linStress, Frozen.varStress_eq hg hd ha hh va, varC_freeze, freeze_ic]
  rfl

variable (he : CAt 2 ell x) (hz : Raw.z ∘ (s.freeze g).a =ᶠ[𝓝 x] grad4 ell)
include he hz

/-- Auxiliary X equation as constraint of gauge.
Assumes the `a` response is purely in its b slot. -/
lemma xF_eq (hv : CAt 2 v x)
    (hz' : Raw.z (s.ia (s.J g v) x) = 0)
    (hc : Raw.conn (s.ia (s.J g v) x) = 0)
    (ht : Raw.T (s.ia (s.J g v) x) = 0) :
    s.xF g v x = r • Raw.mv U (s.linC g (s.J g v) x) := /-impl-/ by
  rw [xF, Frozen.xF_eq hg hd ha he hz hv, linC_eq]
  have e : Raw.C (g x) U 0 (s.ia (s.J g v) x) = Raw.b (s.ia (s.J g v) x) := by
    apply add_left_cancel (a := Raw.C (g x) U 0 0)
    rw [← Raw.C_add_inputs, add_zero, Raw.C_add_channel (invTen_isInv hd) 0 0 hc ht,
      hz', smul_zero, sub_zero]
  rw [e, show (s.freeze g).J g v = s.J g v from rfl]
  ein_tensor [Raw.mv]

/-- Linearized stress at fixed scale, when background constraint
vanishes to first order. -/
lemma linStress_vacuum (hh : CAt 2 h x) (hda : CAt 1 (s.ia h) x)
    (hz' : Raw.z ∘ s.ia h =ᶠ[𝓝 x] 0)
    (hl : (s.varPre g h).lam x = 0)
    (hC : s.C g x = 0) (hC' : grad4 (s.C g) x = 0) :
    s.linStress g h x =
      linEinPhys ell g h x + (s.pre g).lam x • h x +
      s.B g (s.linC g h) x - s.cap h x := /-impl-/ by
  have va : CAt 1 (s.varFreeze g h).a x := hda
  have za : Raw.z ∘ (s.varFreeze g h).a =ᶠ[𝓝 x] grad4 0 := by rw [grad4_zero]; exact hz'
  rw [linStress_eq hg hd ha hh hda, hl, hC, hC', Raw.deltaB_zero, zero_smul, add_zero, add_zero,
    Frozen.varEin_eq (l := 0) hg hd ha he hz hh va contDiffAt_const za]
  simp only [Pi.zero_apply, mul_zero, zero_smul, add_zero]

end

variable (hg : CAt 3 g x) (ha : CAt 2 (s.freeze g).a x)
    (he : CAt 3 ell x) (hz : Raw.z ∘ (s.freeze g).a =ᶠ[𝓝 x] grad4 ell)
    (hl : ∀ᶠ y in 𝓝 x, (s.pre g).lam y = Λ * Real.exp (2 * ell y))
include hg ha he hz hl

lemma bianchi (hd : (tensor g x).det ≠ 0) (hic : CAt 1 (s.ic (s.C g)) x) :
    s.cF g (s.C g) x =
      (-2 * r) • divPhys ell g (s.stress g + (s.pre g).f) x := /-impl-/ by
  have reg := (Frozen.bianchi_aux hg ha hd he hz hl).1
  rw [cF, show s.C g = (s.freeze g).C g from rfl, Frozen.bianchi hg ha hd he hz hl,
    ← Frozen.div_eq hz.eq_of_nhds, stress_add, Frozen.div_add _ _ reg hic,
    smul_add, neg_mul, neg_smul, neg_smul, sub_eq_add_neg]
  rfl

/-- For vacuum targeting, solutions of the feedback wave system
propagate their constraint by the feedback C auxiliary equation.
Here even the regularity needed on the `ic` contribution can be
deduced from the other regularity assumptions. -/
lemma propagate (ht : Temporal (tensor g x))
    (hf : (s.pre g).f =ᶠ[𝓝 x] 0) (hF : s.F g =ᶠ[𝓝 x] 0) :
    s.cF g (s.C g) x = 0 := /-impl-/ by
  have hd := ht.lorentz.det
  have z : s.stress g + (s.pre g).f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hf, hF, hg.continuousAt.eventually (temporal_eventually ht)]
      with y e f t
    rw [Pi.add_apply, e, (F_zero_iff s t).mp f, zero_add]
  have hic : CAt 1 (s.ic (s.C g)) x := by
    have reg := (Frozen.bianchi_aux hg ha hd he hz hl).1
    refine reg.neg.congr_of_eventuallyEq ?_
    rw [stress_add] at z
    filter_upwards [z] with y e
    exact (neg_eq_of_add_eq_zero_right e).symm
  rw [bianchi hg ha he hz hl hd hic, ← Frozen.div_eq hz.eq_of_nhds,
    Frozen.div_congr _ _ z, Frozen.div_zero, smul_zero]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Law

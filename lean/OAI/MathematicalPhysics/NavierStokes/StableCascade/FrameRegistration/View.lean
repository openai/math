module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Base
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalRecovery
public import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.Analysis.AsymptoticField.MatrixCD
public import OAI.Analysis.AsymptoticField.Flow.Definition
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Wide fields, narrowing, and through-registration

Spatial helpers for the registrations of Paper IV (GJ).

* `resizeH` applies `resize` pointwise through a field history; we narrow the
  spatial aperture without changing point values.
* We price the field and its gradient at the wide aspect `HarmonicTransfer.Rc`. The
  `ticket` is the part of the registered field made from the time adjustment
  and the spatial similarity generator (before subtracting the constant boost).
* Internal criterion `Score.Safe`: cheap linearized propagation along the
  anchor for the registration ODE.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration
open Analysis.AsymptoticField HarmonicTransfer Set VJet
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [pr : Params]

/-! ## Narrowing -/

/-- Pointwise application of the resize map. -/
def resizeH : Fields →L[𝓡] Fields :=
  MCad.postCLM resize (ILinear.clm resize).ni

lemma resizeH_apply (x : Fields) (t : Hyper ℝ) :
    resizeH x t = resize (x t) :=
  MCad.postCLM_apply ..

section
variable [FarApart] [HarmColShift]

lemma norm_resize_le_one : ‖resize‖ ≤ 1 :=
  VJet.norm_cscale_le_one (by tfast) _

lemma norm_resize_apply_le (x) : ‖resize x‖ ≤ ‖x‖ :=
  (resize.le_of_opNorm_le norm_resize_le_one x).trans_eq (one_mul _)

lemma eval_resize (u) (x : AsymptoticVector3) :
    VJet.ceval (resize u) (rm⁻¹ • x) = evalWide u x :=
  VJet.ceval_rescale _ HarmonicTransfer.Rc (r := rm) (by tfast) _

end

lemma resize_const [HarmCol] [HarmColShift] [HarmColRecovery] (v) :
    resize (cconstant _ v) = cconstant _ v := by
  apply ceval_injective
  funext x
  rw [resize, ceval_cscale, ceval_cconstant, ceval_cconstant]

/-! ## Wide jet evaluation -/

namespace View

abbrev jac (j : FieldsAt) := jacobianWithin univ (evalWide j)

omit pr in
lemma clin_apply (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (p t v) :
    clin f p t v = jacobianWithin univ (f t) (p t) *ᵥ v := by
  rw [jacobianWithin_mulVec, dirDerivWithin, fderivWithin_univ]; rfl

section
variable [HarmCol]

/-- The jet's value in physical coordinates. -/
def take (x : AsymptoticVector3) : FieldsAt →ₗ[𝓡] AsymptoticVector3 :=
  (cevalL (Rc⁻¹ • x)).toLinearMap

omit [HarmCol] in
lemma jac_eq (j x) :
    jac j x = Rc⁻¹ • jacobianWithin univ (ceval j) (Rc⁻¹ • x) :=
  jacobianWithin_comp_smul (ceval j) _

lemma eval_diff (j x) : DifferentiableAt 𝓡 (evalWide j) x :=
  (cjet_ceval j _).reg.diff.comp x (differentiableAt_id.const_smul Rc⁻¹)

lemma take_bound {x} (hx : ‖x‖ ≤ ‖Rc‖) (j) : ‖take x j‖ ≤ ‖j‖ :=
  (cjet_ceval_unit j (by trop [hx])).norm

lemma jac_bound [FarApart] {x} (hx : ‖x‖ ≤ ‖Rc‖) (j) : ‖jac j x‖ ≤ ‖j‖ := by
  rw [jac_eq]
  trop [norm_jacobianWithin_ceval_unit j (x := Rc⁻¹ • x) (by trop [hx])]

section
variable {Y : Type} {E : ℕ → Type} [Model Y E] {s : Set Y}
  {x : Y → AsymptoticVector3} {j : Y → FieldsAt}

lemma take_ni (hx : NearlyInternalOn x s) (hj : NearlyInternalOn j s) :
    NearlyInternalOn (fun t => take (x t) (j t)) s :=
  NearlyInternal.NearlyInternalOn.ceval hj ((NearlyInternalOn.const Rc⁻¹).smul hx)

lemma jac_ni (hj : NearlyInternalOn j s) (hx : NearlyInternalOn x s) :
    NearlyInternalOn (fun t => jac (j t) (x t)) s := by
  simp_rw [jac_eq]
  have h := (regular_jacobianWithin_ceval (pr.K 1070)).ni.comp
    (hj.prod ((NearlyInternalOn.const Rc⁻¹).smul hx)) (mapsTo_univ ..)
  exact (NearlyInternalOn.const _).smul h

end

@[simp] lemma take_constant (x y) : take x (cconstant _ y) = y :=
  ceval_cconstant ..

lemma take_translate [HarmGauge] (x y j) :
    take x (cgen (0, 0, Rc⁻¹ • y) j) = -(jac j x *ᵥ y) := by
  change ceval _ _ = _
  simp [jac_eq, ceval_cgen, Matrix.mulVec_smul, Matrix.smul_mulVec]

end

/-! ## Registration ticket -/

def ticket (t : 𝓡) (j v : FieldsAt) (θ : Θ) (y : AsymptoticVector3) :=
  θ.q t • v + (2 * θ.lam) • j -
    cgen (θ.ell, θ.spin, Rc⁻¹ • y) j

lemma ticket_add (t j v θ φ y z) :
    ticket t j v (θ + φ) (y + z) = ticket t j v θ y + ticket t j v φ z := by
  have w : ((θ + φ).ell, (θ + φ).spin, Rc⁻¹ • (y + z)) =
      (θ.ell, θ.spin, Rc⁻¹ • y) + (φ.ell, φ.spin, Rc⁻¹ • z) :=
    Prod.ext (add_add_add_comm θ.lam φ.lam _ _) (Prod.ext rfl (smul_add ..))
  simp only [ticket, w, map_add, add_apply, Θ.q, Θ.lam, Θ.beta,
    Prod.fst_add, Prod.snd_add, mul_add, add_mul, add_smul]
  abel

lemma ticket_smul (t j v) (c : 𝓡) (θ y) :
    ticket t j v (c • θ) (c • y) = c • ticket t j v θ y := by
  have w : ((c • θ).ell, (c • θ).spin, Rc⁻¹ • (c • y)) =
      c • (θ.ell, θ.spin, Rc⁻¹ • y) := by
    rw [smul_comm, show (c • θ).ell = c • θ.ell from (smul_add ..).symm]; rfl
  have l : 2 * (c • θ).lam = c * (2 * θ.lam) := mul_left_comm 2 c _
  have q : (c • θ).q t = c * θ.q t := by rw [Θ.q, l, mul_assoc, Θ.q, mul_add]; rfl
  simp only [ticket, w, l, q, map_smul, smul_apply, smul_sub, smul_add, smul_smul c]

lemma ticket_zero (t j v y) :
    ticket t j v 0 y = -cgen (0, 0, Rc⁻¹ • y) j := by
  simp [ticket, Θ.q, Θ.lam, Θ.beta, Θ.spin, Θ.ell, Θ.sigma]

@[simp] lemma ticket_zero_zero (t j v) :
    ticket t j v 0 0 = 0 := by
  simpa using ticket_smul t j v 0 0 0

/-- Pure sigma reading (as from the chime). -/
abbrev imagine : Θ := ((0, 0), (1, 0), 0)

lemma ticket_imagine (t j v y) :
    ticket t j v imagine y = -cgen (1, 0, Rc⁻¹ • y) j := by
  simp [ticket, Θ.q, Θ.lam, Θ.beta, Θ.spin, Θ.ell, Θ.sigma]

lemma take_ticket [HarmGauge] [HarmCol] (t j v θ x y) :
    take x (ticket t j v θ y) = take x (ticket t j v θ 0) + jac j x *ᵥ y := by
  have h := ticket_add t j v θ 0 0 y
  rw [add_zero, zero_add, ticket_zero] at h
  rw [h, map_add, map_neg, take_translate, neg_neg]

lemma ticket_bound [FarApart] {t} (ht : ‖t‖ ≤ 1) (j v θ y) :
    ‖ticket t j v θ y‖ ≤ max ‖j‖ ‖v‖ * max ‖θ‖ ‖y‖ := by
  unfold ticket Θ.q Θ.ell Θ.lam Θ.beta Θ.spin Θ.sigma
  trop [ht, norm_cgen (pr.K 1070)]

lemma ticket_ni {Y : Type} {E : ℕ → Type} [Model Y E] {s : Set Y}
    {t : Y → 𝓡} {j v : Y → FieldsAt} {θ : Y → Θ} {y : Y → AsymptoticVector3}
    (ht : NearlyInternalOn t s) (hj : NearlyInternalOn j s) (hv : NearlyInternalOn v s)
      (hθ : NearlyInternalOn θ s) (hy : NearlyInternalOn y s) :
    NearlyInternalOn (fun r => ticket (t r) (j r) (v r) (θ r) (y r)) s := by
  unfold ticket Θ.q Θ.ell Θ.lam Θ.beta Θ.spin Θ.sigma
  apply NearlyInternalOn.sub
  · fun_prop
  · exact (ni_cgen (pr.K 1070)).comp (NearlyInternalOn.prod (by fun_prop) hj) (mapsTo_univ ..)

end View

/-! ## Registration criterion -/

namespace Score

variable [Score] [Anchor]

structure Secured (u v : 𝓡 → FieldsAt) : Prop where
  left : MCad.Traces H u stamp
  right : MCad.Traces H' v stamp
  ni : NearlyInternalOn u strip
  ni' : NearlyInternalOn v strip
  stable : ∀ s ∈ strip, ∀ t ∈ strip,
    LinStable (clin (fun r => evalWide (u r)) Anchor.p) s t (stepFee 540)

class Safe : Prop where
  secured : ∃ u v, Secured u v

end Score

end StableCascade.FrameRegistration

end

end OAI.MathematicalPhysics.NavierStokes

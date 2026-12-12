module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Retract
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative

/-!
# Ambient analytic period jets

Local extensions giving dP=Pω at a point even for non-tangent directions.
Uses *Arithmetic estimates* Glass and Overlay.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open _root_.Topology Filter
open scoped Matrix.Norms.Operator

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℂ E] [NormedSpace ℂ F]

private lemma correct {f q : E → F} {r : E → E} {x} {S}
    (hq : AnalyticAt ℂ q x) (eqn : q =ᶠ[𝓝[S] x] f)
    (hr : AnalyticAt ℂ r x) (ern : r =ᶠ[𝓝[S] x] id)
    (L : E →L[ℂ] F) (h : ∀ v, fderiv ℂ q x v = L (fderiv ℂ r x v)) :
    ∃ g, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[S] x] f ∧ ∀ v, fderiv ℂ g x v = L v := by
  refine ⟨_, hq.add ((L.analyticAt _).comp (analyticAt_id.sub hr)), ?_, ?_⟩
  · filter_upwards [eqn, ern] with y a b
    change q y + L (y - r y) = f y
    simp [a,b]
  · intro v
    rw [(hq.differentiableAt.hasFDerivAt.add (L.hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub hr.differentiableAt.hasFDerivAt))).fderiv]
    simp [h]

end

namespace AffineSystem.Good

variable {i : FI} {X : AffineSystem i}

lemma conn_tang (h : X.Good) {s : X.H.Mark} (u : Tang s) :
    X.V.conn.map u = X.ω.atVec (X.place s) (dview X.coord s u) := by
  obtain ⟨g,he,hu⟩ := u.exists_plot
  subst s
  rw [← show g.hit = u from DFunLike.ext _ _ hu]
  exact h.gives g

lemma glass_deriv (h : X.Good)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g : E → X.H.Mark} {x} (hg : Glass g x) (v : E) :
    fderiv ℂ (fun y => (X.V.P (g y)).val) x v =
      (X.V.P (g x)).val * X.ω.atVec (X.place (g x)) (fderiv ℂ (X.place ∘ g) x v) := by
  rw [h.sound.conn.fderiv hg, h.conn_tang, ← hg.fderiv_views]
  rfl

lemma P_jet (h : X.Good) {j x} (hx : x ∈ X.U j) :
    ∃ Q, AnalyticAt ℂ Q x ∧ Q =ᶠ[𝓝[X.U j] x] (fun y => (X.P j y).val) ∧
      ∀ v, fderiv ℂ Q x v = (X.P j x).val * X.ω.atVec x v := by
  obtain ⟨g,hg,he⟩ := h.sector_glass hx
  let L : (i → ℂ) →ₗ[ℂ] Matrix X.n X.n ℂ :=
    { toFun := fun v => (X.P j x).val * X.ω.atVec x v
      map_add' := by
        intro v w
        simp [Form.atVec, add_smul, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro a v
        simp [Form.atVec, mul_smul, ← Finset.smul_sum] }
  have hr : AnalyticAt ℂ (X.place ∘ g) x := hg.views X.coord
  refine correct (h.sound.analyticAt hg) (he.fun_comp (fun s => (X.V.P s).val))
    hr ?_ L.toContinuousLinearMap ?_
  · filter_upwards [he,self_mem_nhdsWithin] with y h1 h2
    rw [Function.comp_apply, h1, h.section_lift _ _ h2]
    rfl
  · intro v
    erw [h.glass_deriv hg, he.eq_of_nhdsWithin hx, h.section_lift j x hx]
    rfl

lemma P_inv_jet (h : X.Good) {j x} (hx : x ∈ X.U j) :
    ∃ Q, AnalyticAt ℂ Q x ∧ Q =ᶠ[𝓝[X.U j] x] (fun y => (X.P j y)⁻¹.val) ∧
      ∀ v, fderiv ℂ Q x v = -(X.ω.atVec x v * (X.P j x)⁻¹.val) := by
  obtain ⟨f,hf,he,hd⟩ := h.P_jet hx
  have fx : f x = (X.P j x).val := he.eq_of_nhdsWithin hx
  have hi : AnalyticAt ℂ Ring.inverse (f x) := by rw [fx]; exact analyticAt_inverse _
  refine ⟨_, hi.comp hf, ?_, ?_⟩
  · filter_upwards [he] with y h
    simp [h]
  · intro v
    erw [fderiv_comp _ hi.differentiableAt hf.differentiableAt,
      ContinuousLinearMap.comp_apply, hd, fx, fderiv_inverse]
    change -((X.P j x)⁻¹.val * _ * _) = _
    rw [Units.inv_mul_cancel_left]

end AffineSystem.Good
end OAI.AlgebraicGeometry.ZilberPink.Period

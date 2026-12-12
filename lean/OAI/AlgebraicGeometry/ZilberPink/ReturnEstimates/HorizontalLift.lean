module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Sample
import OAI.AlgebraicGeometry.ZilberPink.Period.Analytic

/-!
# Horizontal glide

Analyticity and derivative of the graph following an analytic germ
in the area.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Period OAI.NumberTheory.Transcendence.Groups Matrix _root_.Topology Filter

variable {ι : Type} [Fintype ι] {i : FI} {X : AffineSystem i}
variable {π : i → ι} {j : X.patch}

/-- Lift a base vector d along the horizontal graph at z. -/
def glide (X : AffineSystem i) (π : i → ι) (z : ι ⊕ X.n → ℂ)
    (d : ι → ℂ) : ι ⊕ X.n → ℂ :=
  Sum.elim d (-(X.ω.atVec (z ∘ Sum.inl ∘ π) (d ∘ π) *ᵥ (z ∘ Sum.inr)))

open scoped Matrix.Norms.Operator in
theorem horizontal_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (good : X.Good) (v : X.n → ℂ)
    {y : E → ι → ℂ} {t : E} (an : AnalyticAt ℂ y t)
    (mem : ∀ᶠ s in 𝓝 t, y s ∘ π ∈ X.U j) :
    AnalyticAt ℂ (horizontal X π j v ∘ y) t ∧
      ∀ d, fderiv ℂ (horizontal X π j v ∘ y) t d =
        glide X π (horizontal X π j v (y t)) (fderiv ℂ y t d) := by
  let p : (ι → ℂ) →L[ℂ] (i → ℂ) := LinearMap.toContinuousLinearMap
    ⟨⟨(· ∘ π), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let L : ((ι → ℂ) × Matrix X.n X.n ℂ) →L[ℂ] (ι ⊕ X.n → ℂ) :=
    LinearMap.toContinuousLinearMap {
      toFun := fun w => Sum.elim w.1 (w.2 *ᵥ v)
      map_add' := by
        intro a b; ext (_|_) <;> simp [add_mulVec]
      map_smul' := by
        intro a b; ext (_|_) <;> simp [smul_mulVec] }
  have an' := (p.analyticAt _).comp an
  obtain ⟨Q,hQ,e,f⟩ := good.P_inv_jet (show (p ∘ y) t ∈ _ from mem.self_of_nhds)
  have eq : (L ∘ fun s => (y s, (Q ∘ p ∘ y) s)) =ᶠ[𝓝 t] horizontal X π j v ∘ y := by
    filter_upwards [e.comp_tendsto
      (tendsto_nhdsWithin_iff.mpr ⟨an'.continuousAt, mem⟩)] with s hs
    rw [Function.comp_apply, hs]
    rfl
  refine ⟨((L.analyticAt _).comp (an.prod (hQ.comp an'))).congr eq, fun d => ?_⟩
  rw [← eq.fderiv_eq,
    (L.hasFDerivAt.comp t (an.differentiableAt.hasFDerivAt.prodMk
      (hQ.differentiableAt.hasFDerivAt.comp t (p.hasFDerivAt.comp t
        an.differentiableAt.hasFDerivAt)))).fderiv]
  change Sum.elim _ (fderiv ℂ Q _ (p _) *ᵥ v) = _
  rw [f, neg_mulVec, ← mulVec_mulVec]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

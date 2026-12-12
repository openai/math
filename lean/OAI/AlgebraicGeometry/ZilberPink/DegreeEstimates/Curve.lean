module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Analytic

/-!
# Pitch

The comparison vector along a motion.
De Rham and Betti expressions for its derivative.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Filter _root_.Topology
open scoped Matrix.Norms.Operator

abbrev play {n : Type} [DecidableEq n] [Fintype n] (g : GL n ℂ) : (n → ℂ) →L[ℂ] (n → ℂ) :=
  g.val.mulVecLin.toContinuousLinearMap

abbrev select {ι κ : Type} [Fintype ι] [Fintype κ] (π : κ → ι) :
    (ι → ℂ) →L[ℂ] (κ → ℂ) :=
  (LinearMap.funLeft ℂ ℂ π).toContinuousLinearMap

variable {i : FI} (X : AffineSystem i) {ι : Type}
    (π : i → ι) (s : X.n → ι) (j : X.patch)

@[expose] def periodCoordinates (x : ι → ℂ) : X.n → ℂ :=
  (X.P j (x ∘ π)).val *ᵥ (x ∘ s)

variable [Fintype ι]

@[expose] def curve (x : ι → ℂ) : (ι → ℂ) →L[ℂ] (X.n → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => v ∘ s + X.ω.atVec (x ∘ π) (v ∘ π) *ᵥ (x ∘ s)
    map_add' := by
      intro v w
      simp only [Form.atVec, Function.comp_apply, Pi.add_apply, add_smul,
        Finset.sum_add_distrib, add_mulVec]
      exact add_add_add_comm _ _ _ _
    map_smul' := by
      intro z v
      simp only [Form.atVec, Function.comp_apply, Pi.smul_apply, smul_assoc,
        ← Finset.smul_sum, smul_mulVec, smul_add]
      rfl }

abbrev cmpVelocity (x : ι → ℂ) : (ι → ℂ) →L[ℂ] (X.n → ℂ) :=
  (play (X.P j (x ∘ π))).comp (curve X π s x)

variable {X π j}

lemma periodCoordinates_jet (g : X.Good) {x : ι → ℂ} (hx : x ∘ π ∈ X.U j) :
    ∃ f, AnalyticAt ℂ f x ∧
      f =ᶠ[𝓝[{w | w ∘ π ∈ X.U j}] x] periodCoordinates X π s j ∧
      HasFDerivAt f (cmpVelocity X π s j x) x := by
  let L : Matrix X.n X.n ℂ →L[ℂ] (X.n → ℂ) →L[ℂ] (X.n → ℂ) :=
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  obtain ⟨p,a,e,d⟩ := g.P_jet hx
  let l := select π
  change AnalyticAt ℂ p (l x) at a
  let r := select s
  refine ⟨_,(L.analyticAt_bilinear _).comp ((a.comp (l.analyticAt x)).prod (r.analyticAt x)),
    ?_,?_⟩
  · exact (e.comp_tendsto (l.continuous.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => h))).mono fun y hy => congrArg (fun z => L z (r y)) hy
  · convert! (L.hasFDerivAt.comp x
      (a.differentiableAt.hasFDerivAt.comp x l.hasFDerivAt)).clm_apply r.hasFDerivAt using 1
    refine ContinuousLinearMap.ext fun v => ?_
    change (X.P j _).val *ᵥ (r v + X.ω.atVec (x ∘ π) (l v) *ᵥ r x) =
      p (x ∘ π) *ᵥ r v + fderiv ℂ p (x ∘ π) (l v) *ᵥ r x
    rw [mulVec_add, mulVec_mulVec, d, e.eq_of_nhdsWithin hx]

lemma follows_periodCoordinates (g : X.Good)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q : E → (ι → ℂ)}
    {z : E} (a : AnalyticAt ℂ q z) (h : ∀ᶠ w in 𝓝 z, q w ∘ π ∈ X.U j) :
    AnalyticAt ℂ (periodCoordinates X π s j ∘ q) z ∧
      HasFDerivAt (periodCoordinates X π s j ∘ q) ((cmpVelocity X π s j (q z)).comp (fderiv ℂ q z)) z := by
  obtain ⟨_,an,e,hf⟩ := periodCoordinates_jet s g h.self_of_nhds
  have eq := e.comp_tendsto (tendsto_nhdsWithin_iff.mpr ⟨a.continuousAt,h⟩)
  exact ⟨(an.comp a).congr eq,
    (hf.comp z a.differentiableAt.hasFDerivAt).congr_of_eventuallyEq eq.symm⟩

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

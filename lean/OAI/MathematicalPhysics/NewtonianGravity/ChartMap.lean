module

public import OAI.MathematicalPhysics.NewtonianGravity.VolumeDefs
import OAI.MathematicalPhysics.NewtonianGravity.FiberMap

/-!
# From parameters to conditional volume

An immediate consequence of the change-of-variables theorem for conditional volumes:
starting with free parameters along the fiber, one needn't also use a source fiber measure.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity
open Set MeasureTheory Module
open scoped ENNReal Topology

public section

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Inverse analytic maps locally at a given point. -/
structure BiAnalyticAt (f : E → F) (g : F → E) (x : E) : Prop where
  analytic : AnalyticAt ℝ f x
  analytic_inv : AnalyticAt ℝ g (f x)
  left : g ∘ f =ᶠ[𝓝 x] id
  right : f ∘ g =ᶠ[𝓝 (f x)] id

namespace BiAnalyticAt

variable {f : E → F} {g : F → E} {x : E} (h : BiAnalyticAt f g x)
include h

lemma val : g (f x) = x := h.left.self_of_nhds

lemma symm : BiAnalyticAt g f (f x) where
  analytic := h.analytic_inv
  analytic_inv := h.val.symm ▸ h.analytic
  left := h.right
  right := h.val.symm ▸ h.left

lemma fderiv_left : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E := by
  rw [← fderiv_comp x h.analytic_inv.differentiableAt h.analytic.differentiableAt,
    h.left.fderiv_eq, fderiv_id]

lemma bijective_fderiv : Function.Bijective (fderiv ℝ f x) := by
  have h₁ := h.fderiv_left
  have h₂ := h.symm.fderiv_left
  rw [h.val] at h₂
  exact Function.bijective_iff_has_inverse.mpr ⟨fderiv ℝ g (f x),
    fun y => DFunLike.congr_fun h₁ y, fun y => DFunLike.congr_fun h₂ y⟩

end BiAnalyticAt
end

end

variable {C Y E B : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [MeasureSpace C]
  [FiniteDimensional ℝ C] [BorelSpace C] [Measure.IsAddHaarMeasure (volume : Measure C)]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasureSpace Y]
  [FiniteDimensional ℝ Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasureSpace B]
  [FiniteDimensional ℝ B] [BorelSpace B] [Measure.IsAddHaarMeasure (volume : Measure B)]

private theorem slice (c : C) :
    Carries volume (fiberVol Prod.fst c) (Prod.mk c : Y → _) univ := by
  have h : IsFiberChart Prod.fst (OpenPartialHomeomorph.refl (C × Y)) :=
    ⟨contDiffOn_id, contDiffOn_id, fun _ _ => rfl⟩
  have h' := h.carries c
  change Carries (volume.withDensity (fun y : Y => ENNReal.ofReal (jac (fderiv ℝ id (c, y)))))
    _ (Prod.mk c) univ at h'
  simpa only [fderiv_id, jac_id, ENNReal.ofReal_one, withDensity_const, one_smul] using h'

/-- A change of variables from free coordinates `(c,y)` into a space with constraints.
`A` is the derivative `c` → constraint values and can depend on the point. -/
public theorem piecewiseCarries_chart {g : C × Y → E} {s : Set Y} {c : C}
    {f : E → B} {b : B} {w : Y → ℝ≥0∞}
    (hd : finrank ℝ (C × Y) ≤ finrank ℝ E) (hs : MeasurableSet s)
    (hg : ∀ y ∈ s, ContDiffAt ℝ 1 g (c,y))
    (hm : ∀ y ∈ s, g (c,y) ∈ regFiber f b)
    (h : ∀ y ∈ s, ∃ A : C →L[ℝ] B, 0 < jac A ∧
      (fderiv ℝ f (g (c,y))).comp (fderiv ℝ g (c,y)) = A.comp (ContinuousLinearMap.fst ℝ C Y) ∧
      w y = ENNReal.ofReal (jac (fderiv ℝ g (c,y)) / jac A)) :
    PiecewiseCarries (volume.withDensity w) (fiberVol f b) (fun y => g (c,y)) s := by
  have hs' := (slice c).mono hs (subset_univ _)
  have hs'' := hs'.withDensity (p := w) (q := fun z => w z.2) (fun _ _ => rfl)
  have hg' : PiecewiseCarries ((fiberVol Prod.fst c).withDensity (fun z => w z.2))
      (fiberVol f b) g (Prod.mk c '' s) := by
    refine piecewiseCarries_fiberVol hd hs'.measurableSet_image ?_ ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact hg y hy
    · rintro _ ⟨y, hy, rfl⟩
      refine iff_of_true (hm y hy) ⟨⟨contDiff_fst.contDiffAt, ?_⟩, rfl⟩
      rw [fderiv_fst]
      exact fun v => ⟨(v,y), rfl⟩
    · rintro _ ⟨⟨y, hy, rfl⟩, -⟩
      rw [fderiv_fst]
      exact h y hy
  exact hg'.comp hs''.piecewiseCarries (mapsTo_image ..)

public lemma carries_biAnalytic {g : C × Y → E} {i : E → C × Y} {s : Set Y} {c : C}
    {f : E → B} {A : C →L[ℝ] B}
    (hs : MeasurableSet s) (hg : ∀ y ∈ s, BiAnalyticAt g i (c,y)) (hA : 0 < jac A)
    (hf : ∀ x, f x = A (i x).1) :
    Carries (volume.withDensity (fun y => ENNReal.ofReal (jac (fderiv ℝ g (c,y)) / jac A)))
      (fiberVol f (A c)) (fun y => g (c,y)) s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact Carries.empty
  have hd := jac_finrank (jac_pos.mpr (hg y₀ hy₀).bijective_fderiv)
  have form y (hy : y ∈ s) :
      g (c,y) ∈ regFiber f (A c) ∧
      (fderiv ℝ f (g (c,y))).comp (fderiv ℝ g (c,y)) = A.comp (ContinuousLinearMap.fst ℝ C Y) := by
    have reg := hg y hy
    let L := A.comp (ContinuousLinearMap.fst ℝ C Y)
    have eq : f = L ∘ i := funext hf
    have diff : ContDiffAt ℝ 1 f (g (c,y)) := by
      rw [eq]
      exact L.contDiff.comp_contDiffAt _ reg.analytic_inv.contDiffAt
    have close : f ∘ g =ᶠ[𝓝 (c,y)] L := by
      rw [eq]
      exact reg.left.fun_comp L
    have d : (fderiv ℝ f (g (c,y))).comp (fderiv ℝ g (c,y)) = L := by
      rw [← fderiv_comp _ (diff.differentiableAt one_ne_zero) reg.analytic.differentiableAt,
        close.fderiv_eq, L.fderiv]
    refine ⟨⟨⟨diff, ?_⟩, close.self_of_nhds⟩, d⟩
    intro z
    obtain ⟨v, rfl⟩ := (jac_pos.mp hA).surjective z
    exact ⟨_, DFunLike.congr_fun d (v,0)⟩
  exact (piecewiseCarries_chart hd.le hs (fun y hy => (hg y hy).analytic.contDiffAt)
    (fun y hy => (form y hy).1) (fun y hy => ⟨A, hA, (form y hy).2, rfl⟩)).carries
    (LeftInvOn.injOn (f₁' := fun z => (i z).2) fun y hy => congrArg Prod.snd (hg y hy).val)

/-- Combining density change with constants and adding independent variables. -/
public lemma Carries.prod_scaled {α β γ : Type}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {ρ : Measure γ} [SFinite μ] [SFinite ν] [SFinite ρ]
    {p r : α → ℝ≥0∞} {q : β → ℝ≥0∞} {c d : ℝ≥0∞} {f : α → β} {s : Set α}
    (h : Carries (μ.withDensity p) ν f s)
    (hp : Measurable (s.domRestrict p)) (hp' : ∀ x ∈ s, p x < ⊤)
    (hr : Measurable (s.domRestrict r))
    (hc : c ≠ ⊤) (hd : d ≠ ⊤)
    (he : ∀ x ∈ s, p x * (c * d * q (f x)) = r x) :
    Carries ((μ.prod ρ).withDensity (fun z => r z.1)) (c • (((d • ν).withDensity q).prod ρ))
      (Prod.map f id) (s ×ˢ univ) := by
  have h' := (h.withDensity_mul (q := (c * d) • q) hp hp' he).prod
    (.id ρ MeasurableSet.univ)
  rw [withDensity_smul_measure, ← Measure.prod_smul_left, smul_smul,
    ← withDensity_smul' _ _ (ENNReal.mul_ne_top hc hd)]
  refine h'.congr_measure ?_ rfl
  rw [← Measure.prod_restrict, restrict_withDensity h.measurableSet, prod_withDensity_left₀
      (aemeasurable_restrict_of_measurable_subtype h.measurableSet hr),
    Measure.prod_restrict, restrict_withDensity (h.measurableSet.prod MeasurableSet.univ)]

end OAI.MathematicalPhysics.NewtonianGravity

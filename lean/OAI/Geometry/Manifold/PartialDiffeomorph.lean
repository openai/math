import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic

/-!
Partial diffeomorphisms induce tangent space isomorphisms. A local diffeomorphism that is injective
on a compact set restricts to a partial diffeomorphism on a neighborhood of that set.
-/

/-! ## Open charts used for insertions and surface frames -/

namespace OAI.Geometry.Manifold

open scoped ContDiff _root_.Manifold _root_.Topology
open Function Set Filter
noncomputable section
section
universe uE uF uG uM uN uP
variable (E : Type uE) (F : Type uF) (G : Type uG) (M : Type uM) (N : Type uN) (P : Type uP)
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace P] [ChartedSpace G P]

abbrev SmoothPartialEquiv := _root_.PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞

end

namespace PartialDiffeomorph
universe uE uF uG uM uN uP
variable (E : Type uE) (F : Type uF) (G : Type uG) (M : Type uM) (N : Type uN) (P : Type uP)
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace P] [ChartedSpace G P]

variable {M N P E F G}
variable (φ : SmoothPartialEquiv E F M N) (ψ : SmoothPartialEquiv F G N P)

@[simp] lemma symm_source : φ.symm.source = φ.target := rfl

@[simp] lemma symm_target : φ.symm.target = φ.source := rfl

@[simp] lemma trans_source : (φ.trans ψ).source = φ.source ∩ φ ⁻¹' ψ.source := rfl

@[simp] lemma trans_target : (φ.trans ψ).target = ψ.target ∩ ψ.symm ⁻¹' φ.target := rfl

@[simp] lemma trans_apply (x : M) : φ.trans ψ x = ψ (φ x) := rfl

@[simp] lemma trans_symm_apply (y : P) : (φ.trans ψ).symm y = φ.symm (ψ.symm y) := rfl

@[simp] lemma symm_symm : φ.symm.symm = φ := rfl

lemma continuousOn : ContinuousOn φ φ.source := φ.contMDiffOn.continuousOn

lemma mem_target {x : M} (hx : x ∈ φ.source) : φ x ∈ φ.target := φ.map_source hx

lemma mem_source {y : N} (hy : y ∈ φ.target) : φ.symm y ∈ φ.source := φ.map_target hy

lemma continuousAt {x : M} (hx : x ∈ φ.source) : ContinuousAt φ x :=
  (continuousOn φ).continuousAt (φ.open_source.mem_nhds hx)

lemma contMDiffAt {x : M} (hx : x ∈ φ.source) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ x :=
  φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hx)

lemma mdifferentiableAt {x : M} (hx : x ∈ φ.source) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) φ x :=
  (contMDiffAt φ hx).mdifferentiableAt (by simp)

@[simp] lemma symm_apply_apply {x : M} (hx : x ∈ φ.source) : φ.symm (φ x) = x := φ.left_inv hx

@[simp] lemma apply_symm_apply {y : N} (hy : y ∈ φ.target) : φ (φ.symm y) = y := φ.right_inv hy

lemma injOn_source : InjOn φ φ.source := φ.toPartialEquiv.injOn

lemma symm_comp_eventuallyEq_id {x : M} (hx : x ∈ φ.source) : φ.symm ∘ φ =ᶠ[𝓝 x] id :=
  Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hx) fun _ hy => φ.left_inv hy

lemma comp_symm_eventuallyEq_id {y : N} (hy : y ∈ φ.target) : φ ∘ φ.symm =ᶠ[𝓝 y] id :=
  symm_comp_eventuallyEq_id φ.symm hy

lemma eventually_iff_comp {x : M} (hx : x ∈ φ.source) {R : N → Prop} :
    (∀ᶠ y in 𝓝 (φ x), R y) ↔ ∀ᶠ z in 𝓝 x, R (φ z) := by
  refine ⟨(continuousAt φ hx).eventually, fun h => ?_⟩
  have : ∀ᶠ y in 𝓝 (φ x), R (φ (φ.symm y)) :=
    (continuousAt φ.symm (mem_target φ hx)).eventually (by rwa [symm_apply_apply φ hx])
  filter_upwards [this, comp_symm_eventuallyEq_id φ (mem_target φ hx)] with z hz heq
  simpa only [show φ (φ.symm z) = z from heq] using hz

variable (E M)
/-- The preferred smooth chart in a boundaryless smooth manifold over E. -/
def ofChartAt [IsManifold 𝓘(ℝ, E) ∞ M] (x : M) : SmoothPartialEquiv E E M E where
  __ := (chartAt E x).toPartialEquiv
  open_source := (chartAt E x).open_source
  open_target := (chartAt E x).open_target
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

@[simp] lemma mem_ofChartAt_source [IsManifold 𝓘(ℝ, E) ∞ M] (x : M) :
    x ∈ (ofChartAt E M x).source :=
  mem_chart_source E x

@[simp] lemma ofChartAt_apply [IsManifold 𝓘(ℝ, E) ∞ M] (x y : M) :
    ofChartAt E M x y = chartAt E x y := rfl

/-- Identity chart (source and target entire). -/
def refl : SmoothPartialEquiv E E M M :=
  (Diffeomorph.refl 𝓘(ℝ, E) M ∞).toPartialDiffeomorph

@[simp] lemma refl_apply (x : M) : refl E M x = x := rfl

@[simp] lemma refl_symm_apply (x : M) : (refl E M).symm x = x := rfl

@[simp] lemma refl_source : (refl E M).source = Set.univ := rfl

@[simp] lemma refl_target : (refl E M).target = Set.univ := rfl

variable {E M} (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)

@[simp] lemma ofDiffeomorph_source : f.toPartialDiffeomorph.source = Set.univ := rfl

@[simp] lemma ofDiffeomorph_target : f.toPartialDiffeomorph.target = Set.univ := rfl

@[simp] lemma ofDiffeomorph_symm_apply (x : N) : f.toPartialDiffeomorph.symm x = f.symm x := rfl

@[simp] lemma ofDiffeomorph_apply (x : M) : f.toPartialDiffeomorph x = f x := rfl

/-- The map on tangent space. -/
abbrev tangent (x : M) : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x

lemma tangent_trans {x : M} (hx : x ∈ (φ.trans ψ).source) :
    tangent (φ.trans ψ) x = (tangent ψ (φ x)).comp (tangent φ x) := by
  obtain ⟨hx, hy⟩ := hx
  exact mfderiv_comp x (mdifferentiableAt ψ hy) (mdifferentiableAt φ hx)

lemma tangent_congr (φ' : SmoothPartialEquiv E F M N) {x : M} (h : (φ : M → N) =ᶠ[𝓝 x] φ') :
    tangent φ x = tangent φ' x := by
  exact h.mfderiv_eq

lemma tangent_symm_comp {x : M} (hx : x ∈ φ.source) :
    (tangent φ.symm (φ x)).comp (tangent φ x) = ContinuousLinearMap.id ℝ E := by
  rw [← tangent_trans φ φ.symm ⟨hx, mem_target φ hx⟩, tangent_congr _ (refl E M)
      (symm_comp_eventuallyEq_id φ hx)]
  exact mfderiv_id

lemma tangent_comp_symm {x : M} (hx : x ∈ φ.source) :
    (tangent φ x).comp (tangent φ.symm (φ x)) = ContinuousLinearMap.id ℝ F := by
  simpa only [symm_symm, symm_apply_apply φ hx] using tangent_symm_comp φ.symm (mem_target φ hx)

section Tangent
variable {x : M}

def tangentIso (hx : x ∈ φ.source) : E ≃L[ℝ] F where
  __ := tangent φ x
  invFun := tangent φ.symm (φ x)
  left_inv v := DFunLike.congr_fun (tangent_symm_comp φ hx) v
  right_inv v := DFunLike.congr_fun (tangent_comp_symm φ hx) v
  continuous_toFun := (tangent φ x).continuous
  continuous_invFun := (tangent φ.symm (φ x)).continuous

@[simp] lemma tangentIso_toContinuousLinearMap (hx : x ∈ φ.source) :
    (tangentIso φ hx).toContinuousLinearMap = tangent φ x := rfl

@[simp] lemma tangentIso_apply (hx : x ∈ φ.source) (v : E) :
    tangentIso φ hx v = tangent φ x v := rfl

end Tangent

lemma tangent_refl (x : M) : tangent (refl E M) x = ContinuousLinearMap.id ℝ E :=
  mfderiv_id

lemma isOpen_image {U : Set M} (hU : IsOpen U) (hs : U ⊆ φ.source) : IsOpen (φ '' U) := by
  exact φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU hs

lemma isOpen_preimage_inter {V : Set N} (hV : IsOpen V) : IsOpen (φ.source ∩ (φ ⁻¹' V)) :=
  (continuousOn φ).isOpen_inter_preimage φ.open_source hV

-- Global smooth diffeos of model spaces used for changing coordinates.
variable (d : E ≃L[ℝ] F)

def ofLinearEquiv : SmoothPartialEquiv E F E F :=
  d.toDiffeomorph.toPartialDiffeomorph

@[simp] lemma ofLinearEquiv_apply (x : E) : ofLinearEquiv d x = d x := rfl

@[simp] lemma ofLinearEquiv_symm_apply (x : F) : (ofLinearEquiv d).symm x = d.symm x := rfl

@[simp] lemma ofLinearEquiv_source : (ofLinearEquiv d).source = Set.univ := rfl

@[simp] lemma ofLinearEquiv_target : (ofLinearEquiv d).target = Set.univ := rfl

@[simp] lemma tangent_ofLinearEquiv (x : E) :
    tangent (ofLinearEquiv d) x = d.toContinuousLinearMap := by
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) d x = _
  rw [mfderiv_eq_fderiv]
  exact d.hasFDerivAt.fderiv

def restrSource (U : Set M) (ho : IsOpen U) : SmoothPartialEquiv E F M N where
  __ := φ.toPartialEquiv.restr U
  open_source := φ.open_source.inter ho
  open_target := isOpen_preimage_inter φ.symm ho
  contMDiffOn_toFun := φ.contMDiffOn.mono inter_subset_left
  contMDiffOn_invFun := φ.symm.contMDiffOn.mono inter_subset_left

variable (U : Set M) (ho : IsOpen U)

@[simp] lemma restrSource_source : (restrSource φ U ho).source = φ.source ∩ U := rfl

@[simp] lemma restrSource_target : (restrSource φ U ho).target = φ.target ∩ φ.symm ⁻¹' U := rfl

@[simp] lemma restrSource_apply (x : M) : restrSource φ U ho x = φ x := rfl

@[simp] lemma restrSource_symm_apply (x : N) : (restrSource φ U ho).symm x = φ.symm x := rfl

@[simp] lemma tangent_restrSource (x : M) : tangent (restrSource φ U ho) x = tangent φ x := rfl

end PartialDiffeomorph

end
end OAI.Geometry.Manifold

namespace PartialDiffeomorph

export OAI.Geometry.Manifold.PartialDiffeomorph
  (symm_source symm_target trans_source trans_target trans_apply trans_symm_apply symm_symm
   continuousOn mem_target mem_source continuousAt contMDiffAt mdifferentiableAt symm_apply_apply apply_symm_apply injOn_source
   symm_comp_eventuallyEq_id comp_symm_eventuallyEq_id eventually_iff_comp ofChartAt mem_ofChartAt_source ofChartAt_apply refl refl_apply
   refl_symm_apply refl_source refl_target ofDiffeomorph_source ofDiffeomorph_target ofDiffeomorph_symm_apply ofDiffeomorph_apply tangent
   tangent_trans tangent_congr tangent_symm_comp tangent_comp_symm tangentIso
   tangentIso_toContinuousLinearMap tangentIso_apply tangent_refl isOpen_image
   isOpen_preimage_inter ofLinearEquiv ofLinearEquiv_apply ofLinearEquiv_symm_apply ofLinearEquiv_source
   ofLinearEquiv_target tangent_ofLinearEquiv restrSource restrSource_source restrSource_target restrSource_apply
   restrSource_symm_apply tangent_restrSource)

end PartialDiffeomorph

namespace OAI.Geometry.Manifold

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

variable {E : Type*} {F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {K : Type*} [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]

namespace PartialDiffeomorph

def restrOpen (Φ : _root_.PartialDiffeomorph I J M N ∞)
    (s : Set M) (hs : IsOpen s) : _root_.PartialDiffeomorph I J M N ∞ where
  __ := Φ.toOpenPartialHomeomorph.restrOpen s hs
  contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
  contMDiffOn_invFun := Φ.symm.contMDiffOn.mono inter_subset_left

end PartialDiffeomorph

namespace IsLocalDiffeomorphAt

theorem exists_source_subset {f : M → N} {x} (h : _root_.IsLocalDiffeomorphAt I J ∞ f x)
    {s : Set M} (u : s ∈ 𝓝 x) :
    ∃ Φ : _root_.PartialDiffeomorph I J M N ∞,
      x ∈ Φ.source ∧ EqOn f Φ Φ.source ∧ Φ.source ⊆ s :=
  let ⟨a, b, e⟩ := h
  ⟨restrOpen a (interior s) isOpen_interior, ⟨b, mem_interior_iff_mem_nhds.mpr u⟩,
    fun _ y => e y.1, fun _ y => interior_subset y.2⟩

lemma congr {f g : M → N} {x} (h : _root_.IsLocalDiffeomorphAt I J ∞ f x)
    (e : g =ᶠ[𝓝 x] f) :
    IsLocalDiffeomorphAt I J ∞ g x :=
  let ⟨Φ,i,a,b⟩ := exists_source_subset h (show {y | g y = f y} ∈ 𝓝 x from e)
  ⟨Φ, i, fun _ t => (show _ = _ from b t).trans (a t)⟩

lemma eventually {f : M → N} {x} (h : _root_.IsLocalDiffeomorphAt I J ∞ f x) :
    ∀ᶠ y in 𝓝 x, IsLocalDiffeomorphAt I J ∞ f y :=
  let ⟨Φ, i, t⟩ := h
  Eventually.mono (eventually_mem_set.mpr (Φ.open_source.mem_nhds i)) fun _ u => ⟨_, u, t⟩

end IsLocalDiffeomorphAt

end

end OAI.Geometry.Manifold

namespace OAI.Geometry.Manifold

open scoped ContDiff _root_.Manifold _root_.Topology
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

/-- Smooth-near and invertible derivative, in model spaces. -/
theorem isLocalDiffeomorphAt_of_invertible_fderiv [CompleteSpace E] {f : E → F} {x : E}
    (hs : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z) (p : (fderiv ℝ f x).IsInvertible) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  obtain ⟨d, hd⟩ := p
  have ht : ContDiffAt ℝ ∞ f x := mem_of_mem_nhds hs
  have hp : HasFDerivAt f (d : E →L[ℝ] F) x := hd.symm ▸ (ht.differentiableAt (by simp)).hasFDerivAt
  let e := ht.toOpenPartialHomeomorph f hp (by simp)
  have he : x ∈ e.source := ht.mem_toOpenPartialHomeomorph_source hp _
  have hf : (e : E → F) = f := rfl
  have h : ∀ᶠ z in 𝓝 x, (fderiv ℝ f z).IsInvertible := by
    apply (ht.continuousAt_fderiv _).eventually
    · rw [← hd]
      exact d.nhds
    · simp
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (inter_mem hs h)
  let Φ : SmoothPartialEquiv E F E F := {
    __ := e.toPartialEquiv.restr U
    open_source := e.open_source.inter ho
    open_target := e.isOpen_inter_preimage_symm ho
    contMDiffOn_toFun := fun y hy => by
      have h : ContDiffAt ℝ ∞ f y := (hU hy.2).1
      change ContMDiffWithinAt _ _ _ (e : E → F) _ _
      rw [hf]; exact h.contMDiffAt.contMDiffWithinAt
    contMDiffOn_invFun := fun y hy => by
      obtain ⟨hs, L, hL⟩ := hU hy.2
      change ContDiffAt ℝ ∞ f (e.symm y) at hs
      have hq := hs.differentiableAt (by simp)
      have hl : HasFDerivAt e (L : E →L[ℝ] F) (e.symm y) := by
        rw [hf, hL]; exact hq.hasFDerivAt
      rw [← hf] at hs
      exact (e.contDiffAt_symm hy.1 hl hs).contMDiffAt.contMDiffWithinAt }
  exact ⟨Φ, ⟨he, hx⟩, fun _ _ => rfl⟩

/-- Local diffeo property is a germ condition. -/
theorem isLocalDiffeomorphAt_of_eventuallyEq {f g : M → N} {x : M}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x)
    (e : f =ᶠ[𝓝 x] g) : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  obtain ⟨φ, hx, hg⟩ := h
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp e
  exact ⟨φ.restrSource U ho, ⟨hx, hu⟩, fun y hy => (hU hy.2 : f y = _).trans (hg hy.1)⟩

theorem isLocalDiffeomorphAt_of_invertible_mfderiv [CompleteSpace E]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] {f : M → N} {x : M}
    (hs : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f z)
    (p : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x).IsInvertible) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  let a := ofChartAt E M x
  let b := ofChartAt F N (f x)
  let g : E → F := b ∘ f ∘ a.symm
  have ha : x ∈ a.source := mem_ofChartAt_source ..
  have hb : f x ∈ b.source := mem_ofChartAt_source ..
  have hh : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := mem_of_mem_nhds hs
  have hm := a.mem_target ha
  have hy := a.symm_apply_apply ha
  have hk : ∀ᶠ y in 𝓝 x, f y ∈ b.source := hh.continuousAt (b.open_source.mem_nhds hb)
  have hl : ∀ᶠ z in 𝓝 (a x), ContDiffAt ℝ ∞ g z := by
    rw [a.eventually_iff_comp ha]
    filter_upwards [hs, a.open_source.mem_nhds ha, hk] with y h1 h2 h3
    have h4 : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f (a.symm (a y)) := by rwa [a.symm_apply_apply h2]
    have h5 : f (a.symm (a y)) ∈ b.source := by rwa [a.symm_apply_apply h2]
    exact contMDiffAt_iff_contDiffAt.mp
      (((b.contMDiffAt h5).comp (a.symm (a y)) h4).comp (a y) (a.symm.contMDiffAt (a.mem_target h2)))
  have hf : fderiv ℝ g (a x) = (b.tangent (f x)).comp
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x : E →L[ℝ] F).comp (a.symm.tangent (a x))) := by
    rw [← mfderiv_eq_fderiv]
    have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (a.symm (a x)) := by
      rw [hy]; exact hh.mdifferentiableAt (by simp)
    have h2 : (f ∘ a.symm) (a x) ∈ b.source := by rw [Function.comp_apply,hy]; exact hb
    rw [show g = b ∘ (f ∘ a.symm) from rfl, mfderiv_comp _ (b.mdifferentiableAt (by simp) h2)
        (h1.comp _ (a.symm.mdifferentiableAt (by simp) hm)),
      mfderiv_comp _ h1 (a.symm.mdifferentiableAt (by simp) hm), Function.comp_apply, hy]; rfl
  have hg : g (a x) = b (f x) := congrArg (b ∘ f) hy
  obtain ⟨L, hL⟩ := (show (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x : E →L[ℝ] F).IsInvertible from p)
  have hd := isLocalDiffeomorphAt_of_invertible_fderiv hl (by
    rw [hf, ← hL]
    exact ⟨((a.symm.tangentIso hm).trans L).trans (b.tangentIso hb), rfl⟩)
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ a x := ⟨a, ha, Set.eqOn_refl _ _⟩
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ b.symm (g (a x)) :=
    ⟨b.symm, show g (a x) ∈ b.target from hg.symm ▸ b.mem_target hb, Set.eqOn_refl _ _⟩
  apply isLocalDiffeomorphAt_of_eventuallyEq ((h1.comp _ F hd).comp _ N h2)
  filter_upwards [a.open_source.mem_nhds ha, hk] with y hy hk
  symm
  change b.symm (b (f (a.symm (a y)))) = f y
  rw [a.symm_apply_apply hy, b.symm_apply_apply hk]

end

end OAI.Geometry.Manifold

/-! ## Compact tube realization -/

namespace OAI.Geometry.Manifold.LocalDiffeomorphism

open Filter Set _root_.Topology Function
open scoped Function ContDiff _root_.Topology _root_.Manifold
noncomputable section

variable {E : Type*} {F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {K : Type*} [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]

private theorem isOpenMap_domRestrict {U : Set M} (open_U : IsOpen U) (f : M → N)
   (ld : IsLocalDiffeomorphOn I J ∞ f U) : IsOpenMap (U.domRestrict f) := by
 intro D h
 refine isOpen_iff_mem_nhds.mpr ?_
 rintro y ⟨⟨x, Hx⟩, Dx, rfl⟩
 obtain ⟨Φ, H, L, K⟩ :=
   IsLocalDiffeomorphAt.exists_source_subset (ld ⟨x, Hx⟩) (u :=
       (open_U.isOpenMap_subtype_val D h).mem_nhds (Set.mem_image_of_mem _ Dx))
 let I := Φ.toOpenPartialHomeomorph
 have im : I '' Φ.source ∈ 𝓝 (f x) := by
   rw [L H]; change I '' I.source ∈ 𝓝 (I x)
   rw [I.image_source_eq_target]; exact I.open_target.mem_nhds (I.map_source H)
 change U.domRestrict f '' D ∈ 𝓝 (f x)
 refine mem_of_superset im ?_
 rintro _ ⟨z, hz, rfl⟩
 obtain ⟨w, dw, rfl'⟩ := K hz
 exact ⟨w, dw, (congrArg f rfl').trans (L hz)⟩

lemma exists_partialDiffeomorph_of_isOpen [Nonempty M] {U : Set M} (open_U : IsOpen U) (f : M → N)
   (ld : IsLocalDiffeomorphOn I J ∞ f U) (inj : InjOn f U) :
   ∃ Φ : PartialDiffeomorph I J M N ∞, Φ.source = U ∧ (Φ : M → N) = f := by
 let φ :=
   OpenPartialHomeomorph.ofContinuousOpenRestrict inj.toPartialEquiv ld.contMDiffOn.continuousOn
     (isOpenMap_domRestrict open_U f ld) open_U
 have B : (φ : M → N) = f := rfl
 have inv : ContMDiffOn J I ∞ φ.symm φ.target := by
   intro y hy
   let x := φ.symm y
   have H : x ∈ U := φ.map_target hy
   have eq : f x = y := φ.right_inv hy
   obtain ⟨ψ, b, c, d⟩ := IsLocalDiffeomorphAt.exists_source_subset (ld ⟨x, H⟩) (open_U.mem_nhds H)
   let E := ψ.toOpenPartialHomeomorph
   have ey : E x = y := (c b).symm.trans eq
   have eyT : y ∈ E.target := ey ▸ E.map_source b
   have G : (φ.symm : N→M) =ᶠ[𝓝 y] E.symm := by
     filter_upwards [E.open_target.mem_nhds eyT, φ.open_target.mem_nhds hy] with z hz iz
     apply inj (φ.map_target iz) (d (E.map_target hz))
     exact (φ.right_inv iz).trans ((c (E.map_target hz)).trans (E.right_inv hz)).symm
   exact ((ψ.symm.contMDiffOn.contMDiffAt (ψ.open_target.mem_nhds eyT)).congr_of_eventuallyEq
       G).contMDiffWithinAt
 refine ⟨{φ with
         contMDiffOn_toFun := ld.contMDiffOn
         contMDiffOn_invFun := inv}, rfl, rfl⟩

lemma exists_partialDiffeomorph_of_isCompact [Nonempty M] [T2Space N] {U : Set M} (K : IsCompact U)
    (f : M → N)
   (ld : IsLocalDiffeomorphOn I J ∞ f U) (inj : InjOn f U) :
   ∃ Φ : PartialDiffeomorph I J M N ∞, U ⊆ Φ.source ∧ (Φ : M → N) = f := by
 have loc (x : M) (hx : x ∈ U) : ∃ u ∈ 𝓝 x, InjOn f u := by
   obtain ⟨e, H, K⟩ := ld ⟨x, by assumption⟩
   exact ⟨_, e.open_source.mem_nhds H, e.toPartialEquiv.injOn.congr K.symm⟩
 obtain ⟨t, ot, s, p⟩ := inj.exists_isOpen_superset K
     (fun x hx => (ld ⟨x, hx⟩).contMDiffAt.continuousAt) loc
 let d : Set M := {x | _root_.IsLocalDiffeomorphAt I J ∞ f x }
 have od : IsOpen d := isOpen_iff_mem_nhds.mpr fun x hx => IsLocalDiffeomorphAt.eventually hx
 obtain ⟨Φ, e, h⟩ :=
   exists_partialDiffeomorph_of_isOpen (I := I) (J := J) (ot.inter od) f (fun z => z.prop.2)
     (p.mono inter_subset_left)
 refine ⟨Φ, e ▸ subset_inter s (fun x hx => ld ⟨x, hx⟩), h⟩

end

end OAI.Geometry.Manifold.LocalDiffeomorphism

/-! ## Smooth neighborhood parametrizations over compacta -/

namespace OAI.Geometry.Manifold.EmbeddingChart

open scoped ContDiff _root_.Manifold _root_.Topology
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

variable {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
variable {f : M → N} {U K : Set M} {x : M}
local notation "Λ" => IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f

theorem chart_on (g : N → M) (hU : IsOpen U) (i : InjOn f U)
    (p : ∀ x ∈ U, Λ x) : ∃ c : SmoothPartialEquiv E F M N, c.source = U ∧
    (c : M → N) = f ∧ c.target = f '' U := by
  classical
  rcases isEmpty_or_nonempty M with hm|hm
  · have hs : IsEmpty N := ⟨fun y => isEmptyElim (g y)⟩
    exact ⟨{
      toFun := f
      invFun := g
      source := U
      target := f '' U
      map_source' x := isEmptyElim x
      map_target' x := isEmptyElim x
      left_inv' x := isEmptyElim x
      right_inv' x := isEmptyElim x
      open_source := hU
      open_target := isOpen_discrete _
      contMDiffOn_toFun x := isEmptyElim x
      contMDiffOn_invFun x := isEmptyElim x }, rfl, rfl, rfl⟩
  let c := i.toPartialEquiv
  have lcl (x : M) (hx : x ∈ U) : ∃ (d : SmoothPartialEquiv E F M N), x ∈ d.source ∧
      d.source ⊆ U ∧ EqOn f d d.source := by
    obtain ⟨d, hd, e⟩ := p x hx
    exact ⟨d.restrSource U hU, ⟨hd, hx⟩, inter_subset_right, fun _ h => e h.1⟩
  refine ⟨{
    toPartialEquiv := c
    open_source := hU
    open_target := ?_
    contMDiffOn_toFun x hx := (p x hx).contMDiffAt.contMDiffWithinAt
    contMDiffOn_invFun y hy := ?_ }, rfl, rfl, rfl⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨d, hd, w, e⟩ := lcl x hx
    refine mem_of_superset (d.open_target.mem_nhds ?_) ?_
    · rw [e hd]; exact d.mem_target hd
    · exact fun y hy => ⟨d.symm y, w (d.mem_source hy), (e (d.mem_source hy)).trans
          (d.apply_symm_apply hy)⟩
  · rcases hy with ⟨x, hx, rfl⟩; obtain ⟨d, hd, w, e⟩ := lcl x hx
    have hh : f x ∈ d.target := by rw [e hd]; exact d.mem_target hd
    apply ContMDiffAt.contMDiffWithinAt
    refine (d.symm.contMDiffAt hh).congr_of_eventuallyEq ?_
    filter_upwards [d.open_target.mem_nhds hh] with z hz
    have hv := d.mem_source hz
    have hw : f (d.symm z) = z := (e hv).trans (d.apply_symm_apply hz)
    calc
      c.invFun z = c.invFun (f (d.symm z)) := by rw [hw]
      _ = d.symm z := c.left_inv (w hv)

variable [T2Space N]

theorem chart_near (g : N → M) (hK : IsCompact K) (i : InjOn f K) (p : ∀ x ∈ K, Λ x)
    (j : K ⊆ U) (u : IsOpen U) :
    ∃ c : SmoothPartialEquiv E F M N, K ⊆ c.source ∧ c.source ⊆ U ∧ (c : M → N) = f := by
  let P := interior {w : M×M | (Λ w.1 ∧ Λ w.2) ∧ (f w.1=f w.2 → w.1=w.2)}
  have d : K ×ˢ K ⊆ P := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩; change (x, y) ∈ interior _
    apply mem_interior_iff_mem_nhds.mpr
    obtain h|h := eq_or_ne x y
    · subst y; obtain ⟨c, hc, e⟩ := p x hx
      filter_upwards [(c.open_source.prod c.open_source).mem_nhds (Set.mk_mem_prod hc hc)]
        with ⟨a, b⟩ ⟨ha, hb⟩
      exact ⟨⟨⟨c, ha, e⟩, ⟨c, hb, e⟩⟩, fun he => c.injOn_source ha hb
          ((e ha).symm.trans (he.trans (e hb)))⟩
    obtain ⟨a, b, ha, hb, ha', hb', w⟩ := t2_separation (mt (i hx hy) h)
    have hm := (p x hx).contMDiffAt.continuousAt (ha.mem_nhds ha')
    have hn := (p y hy).contMDiffAt.continuousAt (hb.mem_nhds hb')
    obtain ⟨c, hc, t⟩ := p x hx; obtain ⟨d, hd, s⟩ := p y hy
    filter_upwards [prod_mem_nhds (inter_mem (c.open_source.mem_nhds hc) hm)
      (inter_mem (d.open_source.mem_nhds hd) hn)] with ⟨z, y⟩ ⟨⟨hz, hm⟩, hy, hn⟩
    exact ⟨⟨⟨c, hz, t⟩, ⟨d, hy, s⟩⟩, fun he => (disjoint_left.mp w hm (he.symm ▸ hn)).elim⟩
  obtain ⟨A, B, hA, hB, a, b, pAB⟩ := generalized_tube_lemma hK hK isOpen_interior d
  obtain ⟨c, e, f', -⟩ := chart_on g ((hA.inter hB).inter u)
    (by intro x hx y hy h; exact (interior_subset (pAB (Set.mk_mem_prod hx.1.1 hy.1.2))).2 h)
    (fun x h => (interior_subset (pAB (Set.mk_mem_prod h.1.1 h.1.2))).1.1)
  exact ⟨c, e.symm ▸ subset_inter (subset_inter a b) j,
    e.symm ▸ inter_subset_right, f'⟩

end

end OAI.Geometry.Manifold.EmbeddingChart

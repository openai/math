import Mathlib.Topology.Compactification.OnePoint.Basic
import OAI.Geometry.Manifold.Surface.CollarMatching

/-!
Affine and reciprocal charts give the Riemann sphere its smooth structure. Normalizing three marked
points yields collar-preserving equivalences of pairs of pants.
-/

/-! ## One-complex-dimensional local coordinates -/

namespace OAI.Geometry.Manifold.Surface.Holomorphic

open Set Function Filter _root_.Topology TopologicalSpace _root_.Manifold Metric
open scoped ContDiff
open Gluing
noncomputable section

abbrev complexModel := modelWithCornersSelf ℂ ℂ

abbrev realModel := modelWithCornersSelf ℝ ℂ

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [ChartedSpace ℂ Z]

abbrev IsLocalBiholomorph (f : X → Y) := IsLocalDiffeomorph complexModel complexModel ∞ f

abbrev IsLocalBiholomorphAt (f : X → Y) (p : X) :=
  IsLocalDiffeomorphAt complexModel complexModel ∞ f p

variable {f : X → Y} {g : Y → Z} {t : X}
open OpenPartialHomeomorph

lemma contMDiffAt_real (d : ContMDiffAt complexModel complexModel ∞ f t) :
    ContMDiffAt realModel realModel ∞ f t := by
  rw [contMDiffAt_iff] at d ⊢; exact ⟨d.1, d.2.restrict_scalars ℝ⟩

lemma isLocalDiffeomorphAt_real (h : IsLocalBiholomorphAt f t) :
    IsLocalDiffeomorphAt realModel realModel ∞ f t := by
  obtain ⟨a, y, e⟩ := h
  exact ⟨{ __ := a.toOpenPartialHomeomorph
           contMDiffOn_toFun := fun x hx => (contMDiffAt_real <| a.contMDiffOn.contMDiffAt (a.open_source.mem_nhds hx)).contMDiffWithinAt
           contMDiffOn_invFun := fun x hx => (contMDiffAt_real <| a.symm.contMDiffOn.contMDiffAt (a.open_target.mem_nhds hx)).contMDiffWithinAt }, y, e⟩

def realDiffeomorph (e : Diffeomorph complexModel complexModel X Y ∞) :
    Diffeomorph realModel realModel X Y ∞ where
  toEquiv := e
  contMDiff_toFun x := contMDiffAt_real (e.contMDiff x)
  contMDiff_invFun x := contMDiffAt_real (e.symm.contMDiff x)

lemma isManifold_real (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold complexModel ∞ X] :
    IsManifold realModel ∞ X := by
  refine isManifold_of_contDiffOn realModel ∞ X ?_
  intro p q hp hq
  -- Chain rule on partial-diffeo from charts.
  let i : PartialDiffeomorph complexModel complexModel X ℂ ∞ := {
    __ := p
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hp)
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hp) }
  let j : PartialDiffeomorph complexModel complexModel X ℂ ∞ := {
    __ := q
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hq)
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hq) }
  exact (((i.symm.trans j).contMDiffOn).contDiffOn.restrict_scalars ℝ).mono inter_subset_left

def realStructure (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold complexModel ∞ X] :
    SmoothStructure X 2 where
  E := ℂ
  dim := Complex.finrank_real_complex
  H := ℂ
  I := realModel
  smooth := isManifold_real X

lemma localBiholomorphAt_comp (w : IsLocalBiholomorphAt f t) (h : IsLocalBiholomorphAt g (f t)) :
    IsLocalBiholomorphAt (g ∘ f) t :=
  IsLocalDiffeomorphAt.comp _ _ w h

lemma localBiholomorph_comp (w : IsLocalBiholomorph f) (h : IsLocalBiholomorph g) :
    IsLocalBiholomorph (g ∘ f) :=
  fun t => localBiholomorphAt_comp (w t) (h _)

lemma localBiholomorphAt_congr (p : IsLocalBiholomorphAt f t) {f' : X → Y} (h : f =ᶠ[𝓝 t] f') :
    IsLocalBiholomorphAt f' t := by
  obtain ⟨A, k, W⟩ := p
  obtain ⟨v, vw, I, H⟩ := mem_nhds_iff.mp h
  let a : PartialDiffeomorph complexModel complexModel X Y ∞ := {
    __ := A.toOpenPartialHomeomorph.restrOpen v I
    contMDiffOn_toFun := A.contMDiffOn.mono inter_subset_left
    contMDiffOn_invFun := A.symm.contMDiffOn.mono inter_subset_left }
  exact ⟨a, ⟨k, H⟩, fun x hx => (show f x = f' x from vw hx.2).symm.trans (W hx.1)⟩

lemma localBiholomorphAt_of_comp (p : IsLocalBiholomorphAt f t)
    (h : IsLocalBiholomorphAt (g ∘ f) t) :
    IsLocalBiholomorphAt g (f t) := by
  let a := IsLocalDiffeomorphAt.localInverse p; have k : a (f t) = t := IsLocalDiffeomorphAt.localInverse_left_inv p
    (IsLocalDiffeomorphAt.localInverse_mem_target p)
  refine localBiholomorphAt_congr (localBiholomorphAt_comp
      (IsLocalDiffeomorphAt.localInverse_isLocalDiffeomorphAt p) (show IsLocalBiholomorphAt (g ∘ f)
        (a (f t)) from k.symm ▸ h)) ?_
  filter_upwards [IsLocalDiffeomorphAt.localInverse_eventuallyEq_right p] with x hx; exact congrArg g hx

lemma contMDiffAt_of_comp (p : IsLocalBiholomorphAt f t)
    (h : ContMDiffAt complexModel complexModel ∞ (g ∘ f) t) :
    ContMDiffAt complexModel complexModel ∞ g (f t) := by
  let a := IsLocalDiffeomorphAt.localInverse p; have k : a (f t) = t := IsLocalDiffeomorphAt.localInverse_left_inv p
    (IsLocalDiffeomorphAt.localInverse_mem_target p)
  apply (((show ContMDiffAt complexModel complexModel ∞ (g ∘ f) (a (f t)) from k.symm ▸ h)).comp
      (f t) (IsLocalDiffeomorphAt.localInverse_contMDiffAt p)).congr_of_eventuallyEq
  filter_upwards [IsLocalDiffeomorphAt.localInverse_eventuallyEq_right p] with x hx; exact congrArg g (show f (a x) = x from hx).symm

theorem localBiholomorph_open_inclusion (U : Opens X) :
    IsLocalBiholomorph (Subtype.val : U → X) := by
  intro v
  let e := U.openPartialHomeomorphSubtypeCoe ⟨v⟩
  have I : ContMDiffOn complexModel complexModel ∞ e.symm e.target :=
    fun x hx => (ContMDiffWithinAt.subtypeVal_comp_iff U ..).1
      ((show ContMDiffWithinAt complexModel complexModel ∞ id e.target x from contMDiffWithinAt_id).congr
        (show EqOn _ _ _ from fun _ h => e.right_inv h) (e.right_inv hx))
  exact ⟨{ __ := e, contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn, contMDiffOn_invFun := I }, mem_univ _, fun _ _ => rfl⟩

lemma deriv_ne_zero {x : ℂ} {f : ℂ → ℂ} (L : IsLocalBiholomorphAt f x) : deriv f x ≠ 0 := by
  let F := IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv L (by simp)
  have E : Injective (fderiv ℂ f x) := by
    rw [← mfderiv_eq_fderiv]; exact F.injective
  exact ((show fderiv ℂ f x 1 ≠ _ from E.ne one_ne_zero).trans_eq (map_zero (fderiv ℂ f x)))

abbrev planeIdent : ChartExtension.PlaneIsometry := LinearIsometryEquiv.refl ℝ ℂ

-- Coordinates on complex charts at the two centers.
open ChartExtension ChartExtension.CollarMatching
variable [IsManifold complexModel ∞ X] [IsManifold complexModel ∞ Y]

theorem exists_transitionGerm (C : DiskChart (realStructure X)) (D : DiskChart (realStructure Y))
    (e : Diffeomorph complexModel complexModel X Y ∞)
    (W : IsLocalBiholomorph C.map) (K : IsLocalBiholomorph D.map) (p : e C.center = D.center) :
    Nonempty (TransitionGerm C D planeIdent (show _ from realDiffeomorph e)) := by
  let x : openDisk C.radius :=
    ⟨0, mem_openDisk.2 (by simpa using zero_lt_one.trans C.one_lt_radius)⟩
  let y : openDisk D.radius :=
    ⟨0, mem_openDisk.2 (by simpa using zero_lt_one.trans D.one_lt_radius)⟩
  let h := localBiholomorph_open_inclusion (openDisk C.radius) x

  let X := IsLocalDiffeomorphAt.localInverse h
  have X' : IsLocalBiholomorphAt X (0 : ℂ) :=
    IsLocalDiffeomorphAt.localInverse_isLocalDiffeomorphAt h
  have LX : X 0 = x :=
    IsLocalDiffeomorphAt.localInverse_left_inv h (IsLocalDiffeomorphAt.localInverse_mem_target h)
  let b := K y; let Y := IsLocalDiffeomorphAt.localInverse b
  have Z : IsLocalBiholomorphAt Y D.center :=
    IsLocalDiffeomorphAt.localInverse_isLocalDiffeomorphAt b
  have L : Y (D.map y) = y :=
    IsLocalDiffeomorphAt.localInverse_left_inv b (IsLocalDiffeomorphAt.localInverse_mem_target b)
  change e (C.map x) = D.map y at p
  let J := (e ∘ C.map) ∘ X
  let ξ := Subtype.val ∘ Y ∘ J
  have P : J 0 = D.center := by change e (C.map (X 0)) = D.map y; rw [LX,p]
  have A : IsLocalBiholomorphAt J 0 :=
    localBiholomorphAt_comp X' (localBiholomorph_comp W e.isLocalDiffeomorph (X 0))
  have A' : IsLocalBiholomorphAt ξ 0 :=
    localBiholomorphAt_comp (localBiholomorphAt_comp A (show IsLocalBiholomorphAt Y
          (J 0) from P.symm ▸ Z)) (localBiholomorph_open_inclusion _ _)
  have H : ContDiffAt ℂ ∞ ξ 0 := (IsLocalDiffeomorphAt.contMDiffAt A').contDiffAt
  obtain ⟨φ, a, D'⟩ := isLocalDiffeomorphAt_real A'
  refine ⟨{ map := ξ, domain := φ.source
            domain_mem_nhds := φ.open_source.mem_nhds a
            map_zero := ?_, smooth := ?_, slope := deriv ξ 0, slope_ne_zero := deriv_ne_zero A', hasDerivAt := (H.differentiableAt (by simp)).hasDerivAt, eventually_mapsCoord := ?_ }⟩
  · change (Y (J 0)).1 = _
    rw [P, show D.center = D.map y from rfl, L]
  · intro x hx; exact (((φ.contMDiffOn.congr D').contMDiffAt (φ.open_source.mem_nhds hx))).contDiffAt
  · have k := IsLocalDiffeomorphAt.localInverse_eventuallyEq_right b
    have I : J 0 = D.map y := P
    have V : Tendsto J (𝓝 0) (𝓝 (D.map y)) := I ▸ (IsLocalDiffeomorphAt.contMDiffAt A).continuousAt
    filter_upwards [V k, (show ∀ᶠ z in 𝓝 (0 : ℂ), Subtype.val (X z) = z from
      IsLocalDiffeomorphAt.localInverse_eventuallyEq_right h)] with z hz hx
    exact ⟨X z, Y (J z), hx, rfl, hz.symm⟩

end

end OAI.Geometry.Manifold.Surface.Holomorphic

/-! ## The plane sphere -/

namespace OAI.Geometry.Manifold.Surface

open Filter Set Metric Function _root_.Manifold _root_.Topology TopologicalSpace
open Gluing Holomorphic
open scoped ContDiff
noncomputable section

abbrev RiemannSphere := OnePoint ℂ

namespace RiemannSphere

abbrev infty : RiemannSphere := OnePoint.infty

def ofComplex (z : ℂ) : RiemannSphere := z

lemma isOpenEmbedding_ofComplex : IsOpenEmbedding ofComplex := OnePoint.isOpenEmbedding_coe

lemma ofComplex_ne_infty (x) : ofComplex x ≠ infty := OnePoint.coe_ne_infty _

theorem eq_infty_or_mem_range (x : RiemannSphere) : x = infty ∨ x ∈ range ofComplex := by
  by_cases k : x = infty; exact Or.inl k; exact Or.inr (OnePoint.ne_infty_iff_exists.mp k)

def recip (x : RiemannSphere) : RiemannSphere :=
  OnePoint.rec (ofComplex 0) (fun (x : ℂ) => if x = 0 then infty else ofComplex x⁻¹) x

lemma recip_infty : recip infty = ofComplex 0 := rfl

@[simp] lemma recip_zero : recip (ofComplex 0) = infty := by
  change ite (0 = (0 : ℂ)) _ _ = _; rw [ite_eq_left rfl]

lemma recip_ofComplex_ne_zero (x : ℂ) (h : x ≠ 0) : recip (ofComplex x) = ofComplex x⁻¹ := by
  change (if x = 0 then infty else ofComplex x⁻¹) = _; rw [ite_eq_right h]

lemma recip_recip (x : RiemannSphere) : recip (recip x) = x := by
  rcases eq_infty_or_mem_range x with h|⟨x,rfl⟩; rw [h,recip_infty,recip_zero]
  by_cases k : x = 0; rw [k, recip_zero, recip_infty]; rw [recip_ofComplex_ne_zero x k, recip_ofComplex_ne_zero _ (inv_ne_zero k), inv_inv]

lemma coclosedCompact_eq_cobounded : coclosedCompact ℂ = Bornology.cobounded ℂ := by
  rw [Filter.coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]

lemma continuous_recip : Continuous recip := by
  apply (OnePoint.continuous_iff recip).mpr
  constructor
  · change Tendsto (recip ∘ ofComplex) (coclosedCompact ℂ) (𝓝 (ofComplex 0))
    refine Tendsto.congr' ?_ ((isOpenEmbedding_ofComplex.continuous.tendsto _).comp
        (f := fun x : ℂ => x⁻¹) ?_)
    · rw [Filter.coclosedCompact_eq_cocompact]
      filter_upwards [show {z : ℂ | z ≠ 0} ∈ cocompact ℂ from mem_cocompact.mpr ⟨{0}, isCompact_singleton, subset_rfl⟩] with y hy
      exact (recip_ofComplex_ne_zero y hy).symm
    rw [coclosedCompact_eq_cobounded]; exact tendsto_inv₀_cobounded
  · change Continuous (recip ∘ ofComplex)
    apply continuous_iff_continuousAt.mpr; intro x
    by_cases k : x = 0
    · subst x
      have t : Tendsto (recip ∘ ofComplex) (𝓝[≠] 0) (𝓝 (infty : RiemannSphere)) := by
        refine Tendsto.congr' ?_ ((OnePoint.tendsto_coe_infty (X := ℂ)).comp
            (f := fun x : ℂ => x⁻¹) ?_)
        · filter_upwards [self_mem_nhdsWithin] with x hx; exact (recip_ofComplex_ne_zero x hx).symm
        rw [coclosedCompact_eq_cobounded]; exact tendsto_inv₀_nhdsNE_zero
      rw [ContinuousAt, ← nhdsNE_sup_pure, tendsto_sup]; exact ⟨by simp only [comp_apply, recip_zero]; exact t, tendsto_pure_nhds _ _⟩
    refine ContinuousAt.congr_of_eventuallyEq (isOpenEmbedding_ofComplex.continuous.continuousAt
        (x := x⁻¹) |>.comp (f := fun x : ℂ => x⁻¹) (continuousAt_inv₀ k)) ?_
    filter_upwards [(isClosed_singleton (x := (0 : ℂ))).isOpen_compl.mem_nhds k] with x hx
    exact recip_ofComplex_ne_zero x hx

def recipHomeomorph : RiemannSphere ≃ₜ RiemannSphere where
  toFun := recip
  invFun := recip
  left_inv := recip_recip
  right_inv := recip_recip
  continuous_toFun := continuous_recip
  continuous_invFun := continuous_recip

def ofReciprocal := recip ∘ ofComplex

lemma ofReciprocal_zero : ofReciprocal 0 = infty := recip_zero

lemma isOpenEmbedding_ofReciprocal : IsOpenEmbedding ofReciprocal :=
  recipHomeomorph.isOpenEmbedding.comp isOpenEmbedding_ofComplex

-- Use two charts.

def affineParam := isOpenEmbedding_ofComplex.toOpenPartialHomeomorph ofComplex

def reciprocalParam := isOpenEmbedding_ofReciprocal.toOpenPartialHomeomorph ofReciprocal

open OpenPartialHomeomorph

lemma charts_cover (x : RiemannSphere) :
    ∃ e ∈ ({affineParam.symm, reciprocalParam.symm} : Set (OpenPartialHomeomorph RiemannSphere ℂ)),
      x ∈ e.source := by
  rcases eq_infty_or_mem_range x with h|⟨x,rfl⟩
  · exact ⟨reciprocalParam.symm, by simp, h.symm ▸ (ofReciprocal_zero ▸ (reciprocalParam.map_source (show 0 ∈ reciprocalParam.source from mem_univ _)))⟩
  exact ⟨affineParam.symm, by simp, affineParam.map_source (show x ∈ affineParam.source from mem_univ _)⟩

instance charted : ChartedSpace ℂ RiemannSphere where
  atlas := {affineParam.symm, reciprocalParam.symm}
  chartAt x := (charts_cover x).choose
  mem_chart_source x := (charts_cover x).choose_spec.2
  chart_mem_atlas x := (charts_cover x).choose_spec.1

lemma smooth_self_transition (p : OpenPartialHomeomorph ℂ RiemannSphere) :
    ContDiffOn ℂ ∞ (p.trans p.symm) (p.trans p.symm).source :=
  (show ContDiffOn ℂ ∞ id _ from contDiffOn_id).congr (fun _ k => p.left_inv k.1)

lemma smooth_reciprocal_transition (p q : OpenPartialHomeomorph ℂ RiemannSphere)
    (_a : p.source = univ) (b : q.source = univ) (h : p 0 ∉ range q)
    (k : ∀ (x : ℂ), x ≠ 0 → p x = q x⁻¹) : ContDiffOn ℂ ∞ (p.trans q.symm)
      (p.trans q.symm).source := by
  have l {x} (H : x ∈ (p.trans q.symm).source) : x ≠ 0 := by
    intro e; rw [e] at H
    exact h ⟨_, q.right_inv H.2⟩
  have u : EqOn (p.trans q.symm) (fun x : ℂ => x⁻¹) (p.trans q.symm).source := by
    intro x H; change q.symm (p x) = _; rw [k x (l H), q.left_inv (b.symm ▸ mem_univ _)]
  apply ContDiffOn.congr ?_ u
  exact fun x hx => (contDiffAt_id.inv (l hx)).contDiffWithinAt

lemma ofReciprocal_eq_ofComplex_inv (x : ℂ) (k : x ≠ 0) : ofReciprocal x = ofComplex x⁻¹ :=
  recip_ofComplex_ne_zero x k

lemma ofComplex_eq_ofReciprocal_inv (x : ℂ) (k : x ≠ 0) : ofComplex x = ofReciprocal x⁻¹ := by
  rw [ofReciprocal_eq_ofComplex_inv _ (inv_ne_zero k), inv_inv]

lemma zero_not_mem_reciprocal_range : ofComplex 0 ∉ range ofReciprocal := by
  rintro ⟨x, h⟩; exact ofComplex_ne_infty x (recipHomeomorph.injective (show recipHomeomorph (ofComplex x) = recipHomeomorph infty from h))

instance complexManifold : IsManifold complexModel ∞ RiemannSphere := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  intro e e' p q
  change e ∈ ({_, _} : Set _) at p; change e' ∈ ({_, _} : Set _) at q
  simp only [mem_insert_iff, mem_singleton_iff] at p q
  rcases p with h|h <;> rcases q with E|E <;> rw [h,E]
  · exact (smooth_self_transition affineParam).mono inter_subset_left
  · exact (smooth_reciprocal_transition affineParam reciprocalParam rfl rfl
        zero_not_mem_reciprocal_range ofComplex_eq_ofReciprocal_inv).mono inter_subset_left
  · exact (smooth_reciprocal_transition reciprocalParam affineParam rfl rfl (show ofReciprocal 0 ∉
          range ofComplex from ofReciprocal_zero.symm ▸ OnePoint.infty_notMem_range_coe)
        ofReciprocal_eq_ofComplex_inv).mono inter_subset_left
  exact (smooth_self_transition reciprocalParam).mono inter_subset_left

private lemma localBiholomorph_of_chart (p : OpenPartialHomeomorph ℂ RiemannSphere)
    (hp : p.symm ∈ atlas ℂ RiemannSphere)
    (hS : p.source = univ) : IsLocalBiholomorph p := by
  let q : PartialDiffeomorph complexModel complexModel RiemannSphere ℂ ∞ := {
    __ := p.symm
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hp)
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hp) }
  exact fun x => ⟨q.symm, hS.symm ▸ mem_univ x, fun _ _ => rfl⟩

lemma localBiholomorph_ofComplex : IsLocalBiholomorph ofComplex := by
  refine localBiholomorph_of_chart affineParam ?_ rfl
  change _ ∈ ({_, _} : Set _); simp

lemma localBiholomorph_ofReciprocal : IsLocalBiholomorph ofReciprocal := by
  refine localBiholomorph_of_chart reciprocalParam ?_ rfl
  change _ ∈ ({_, _} : Set _); simp

abbrev smoothStructure := realStructure RiemannSphere

abbrev smoothSphere : OpenManifold 2 := ⟨RiemannSphere, smoothStructure⟩

lemma localDiffeomorph_ofComplex : planeStructure.LocalDiffeo smoothStructure ofComplex :=
  fun x => isLocalDiffeomorphAt_real (localBiholomorph_ofComplex x)

lemma localDiffeomorph_ofReciprocal : planeStructure.LocalDiffeo smoothStructure ofReciprocal :=
  fun x => isLocalDiffeomorphAt_real (localBiholomorph_ofReciprocal x)

end RiemannSphere
end

end OAI.Geometry.Manifold.Surface

namespace OAI.Geometry.Manifold.Surface.RiemannSphere

open Function Set _root_.Topology Filter _root_.Manifold Gluing Holomorphic
open scoped ContDiff
noncomputable section

abbrev HolomorphicAut := Diffeomorph complexModel complexModel RiemannSphere RiemannSphere ∞

def affine (a b : ℂ) (x : RiemannSphere) : RiemannSphere := OnePoint.map (fun z : ℂ => a+b*z) x

lemma affine_infty (a b) : RiemannSphere.affine a b infty = infty := rfl

lemma affine_ofComplex (a b x) : RiemannSphere.affine a b (ofComplex x) = ofComplex (a+b*x) := rfl

private theorem contMDiff_affine (a b : ℂ) (h : b ≠ 0) :
    ContMDiff complexModel complexModel ∞ (RiemannSphere.affine a b) := by
  intro x; rcases eq_infty_or_mem_range x with rfl|⟨x,rfl⟩
  · rw [← ofReciprocal_zero]
    apply contMDiffAt_of_comp (localBiholomorph_ofReciprocal 0)
    let F (x : ℂ) := x / (b+a*x)
    have D : ContDiffAt ℂ ∞ F 0 := by dsimp only [F]; fun_prop (disch := simp [h])
    apply ((IsLocalDiffeomorph.contMDiff localBiholomorph_ofReciprocal (F 0)).comp 0
        D.contMDiffAt).congr_of_eventuallyEq
    have k : ∀ᶠ x in 𝓝 (0 : ℂ), b+a*x ≠ 0 :=
      ((continuous_const (y := b)).add (continuous_const.mul continuous_id)).continuousAt (x := 0)
        (IsOpen.mem_nhds (isClosed_singleton (x := (0 : ℂ))).isOpen_compl (by simpa using h))
    filter_upwards [k] with x hx
    change RiemannSphere.affine a b (ofReciprocal x) = ofReciprocal (F x); by_cases K : x = 0
    · subst x; simp [ofReciprocal_zero, F, affine_infty]
    · rw [ofReciprocal_eq_ofComplex_inv x K, ofReciprocal_eq_ofComplex_inv _
          (show F x ≠ 0 from div_ne_zero K hx), affine_ofComplex]
      apply congrArg ofComplex; dsimp only [F]; field_simp; ring
  apply contMDiffAt_of_comp (localBiholomorph_ofComplex x)
  exact (IsLocalDiffeomorph.contMDiff localBiholomorph_ofComplex |>.comp
      (show ContDiff ℂ ∞ (fun z : ℂ => a+b*z) from by fun_prop).contMDiff) x

theorem leftInverse_affine (a b : ℂ) (h : b ≠ 0) :
    LeftInverse (RiemannSphere.affine (-(a/b)) (1/b)) (RiemannSphere.affine a b) := by
  intro x
  rcases eq_infty_or_mem_range x with rfl|⟨x,rfl⟩; exact rfl
  rw [affine_ofComplex, affine_ofComplex]; apply congrArg ofComplex; field_simp; ring

def affineAut (a b : ℂ) (h : b ≠ 0) : HolomorphicAut where
  toFun := RiemannSphere.affine a b
  invFun := RiemannSphere.affine (-(a/b)) (1/b)
  left_inv := leftInverse_affine a b h
  right_inv x := by
    rcases eq_infty_or_mem_range x with rfl|⟨x,rfl⟩; exact rfl
    rw [affine_ofComplex, affine_ofComplex]; apply congrArg ofComplex; field_simp; ring
  contMDiff_toFun := contMDiff_affine a b h
  contMDiff_invFun := contMDiff_affine _ _ (one_div_ne_zero h)

theorem localBiholomorph_recip : IsLocalBiholomorph recip := by
  intro x; rcases eq_infty_or_mem_range x with rfl|⟨x,rfl⟩
  · rw [← ofReciprocal_zero]; apply localBiholomorphAt_of_comp (localBiholomorph_ofReciprocal 0)
    rw [show recip ∘ ofReciprocal = ofComplex from funext fun x => recip_recip (ofComplex x)]; exact localBiholomorph_ofComplex 0
  exact localBiholomorphAt_of_comp (localBiholomorph_ofComplex x) (localBiholomorph_ofReciprocal x)

def reciprocalAut : HolomorphicAut where
  toFun := recip
  invFun := recip
  left_inv := recip_recip
  right_inv := recip_recip
  contMDiff_toFun := IsLocalDiffeomorph.contMDiff localBiholomorph_recip
  contMDiff_invFun := IsLocalDiffeomorph.contMDiff localBiholomorph_recip

lemma exists_aut_to_infty (a : RiemannSphere) : ∃ f : HolomorphicAut, f a = infty := by
  rcases eq_infty_or_mem_range a with rfl|⟨a,rfl⟩; exact ⟨Diffeomorph.refl ..,rfl⟩
  refine ⟨(affineAut (-a) 1 one_ne_zero).trans reciprocalAut, ?_⟩
  change recip (ofComplex ((-a : ℂ) + 1*a)) = infty; rw [one_mul, neg_add_cancel, recip_zero]

theorem exists_aut_to_infty_zero_one (p q r : RiemannSphere) (h : p ≠ q) (k : p ≠ r) (l : q ≠ r) :
    ∃ χ : HolomorphicAut,
    χ p = infty ∧ χ q = ofComplex 0 ∧ χ r = ofComplex 1 := by
  obtain ⟨f, A⟩ := exists_aut_to_infty p
  obtain ⟨x, E⟩ :=
    (eq_infty_or_mem_range (f q)).resolve_left (fun e => h (f.injective (A.trans e.symm)))
  obtain ⟨y, F⟩ :=
    (eq_infty_or_mem_range (f r)).resolve_left (fun e => k (f.injective (A.trans e.symm)))
  have I : x ≠ y := fun H => l (f.injective (E.symm.trans ((congrArg ofComplex H).trans F)))
  let t := y-x; have T : t ≠ 0 := sub_ne_zero.mpr I.symm
  refine ⟨f.trans (affineAut (-(x/t)) (1/t) (one_div_ne_zero T)), ?_, ?_, ?_⟩ <;> change RiemannSphere.affine _ _ (f _) = _
  · rw [A, affine_infty]
  · rw [← E, affine_ofComplex]; apply congrArg ofComplex; ring
  · rw [← F, affine_ofComplex]; apply congrArg ofComplex; field_simp; dsimp only [t]; ring

end

end OAI.Geometry.Manifold.Surface.RiemannSphere

/-! ## Round legs in a sphere or plane -/

namespace OAI.Geometry.Manifold.Surface.Pants

open Set _root_.Topology TopologicalSpace Filter Function _root_.Manifold Metric Real
open scoped ContDiff
open RiemannSphere Holomorphic Gluing
noncomputable section

structure ChartRadii where
  collarWidth : CollarWidth
  radius : ℝ
  outerRadius_lt : collarWidth.outerRadius < radius

structure RoundDisk extends ChartRadii where
  scale : ℝ
  scale_pos : 0 < scale

variable (R : RoundDisk)
namespace RoundDisk

def affineEquiv (c : ℂ) : Diffeomorph complexModel complexModel ℂ ℂ ∞ where
  toFun x := c+R.scale • x
  invFun x := R.scale⁻¹ • (x-c)
  left_inv x := by change R.scale⁻¹ • (c+R.scale • x-c) = x; rw [add_sub_cancel_left,inv_smul_smul₀ R.scale_pos.ne']
  right_inv x := by change c + R.scale • (R.scale⁻¹ • (x-c))= _; rw [smul_inv_smul₀ R.scale_pos.ne',add_sub_cancel]
  contMDiff_toFun := by
    change ContMDiff complexModel complexModel ∞ (fun x : ℂ => c+R.scale • x)
    apply ContDiff.contMDiff; simp_rw [real_smul_eq_mul]; fun_prop
  contMDiff_invFun := by
    change ContMDiff complexModel complexModel ∞ (fun x : ℂ => R.scale⁻¹ • (x-c)); apply ContDiff.contMDiff; simp_rw [real_smul_eq_mul]; fun_prop

def planeChart (p : ℂ) : DiskChart planeStructure where
  collarWidth := R.collarWidth
  radius := R.radius
  outerRadius_lt := R.outerRadius_lt
  map := R.affineEquiv p ∘ (Subtype.val : openDisk _ → ℂ)
  localDiffeomorph := fun x => isLocalDiffeomorphAt_real (localBiholomorph_comp (localBiholomorph_open_inclusion (openDisk R.radius)) (R.affineEquiv p).isLocalDiffeomorph x)
  injective := (R.affineEquiv p).injective.comp Subtype.val_injective

def sphereChart (φ : ℂ → RiemannSphere) (H : IsLocalBiholomorph φ) (e : Injective φ) (p : ℂ) :
    DiskChart smoothStructure where
  collarWidth := R.collarWidth
  radius := R.radius
  outerRadius_lt := R.outerRadius_lt
  map := φ ∘ (R.planeChart p).map
  injective := e.comp (R.planeChart p).injective
  localDiffeomorph := SmoothStructure.LocalDiffeo.comp (R.planeChart p).localDiffeomorph (fun x => isLocalDiffeomorphAt_real (H x))

lemma holomorphic_sphereChart (φ : ℂ → RiemannSphere) (H : IsLocalBiholomorph φ) (e : Injective φ)
    (p) :
    IsLocalBiholomorph (R.sphereChart φ H e p).map :=
  localBiholomorph_comp (f:=⇑(R.affineEquiv p) ∘ Subtype.val) (g := φ)
    (localBiholomorph_comp (localBiholomorph_open_inclusion (openDisk R.radius))
      (R.affineEquiv p).isLocalDiffeomorph) H

def affineChart (p : ℂ) : DiskChart smoothStructure :=
  R.sphereChart ofComplex localBiholomorph_ofComplex isOpenEmbedding_ofComplex.injective p

def infinityChart : DiskChart smoothStructure :=
  R.sphereChart ofReciprocal localBiholomorph_ofReciprocal isOpenEmbedding_ofReciprocal.injective 0

lemma holomorphic_affineChart (p) : IsLocalBiholomorph (R.affineChart p).map :=
  R.holomorphic_sphereChart ofComplex localBiholomorph_ofComplex isOpenEmbedding_ofComplex.injective
    p

lemma holomorphic_infinityChart : IsLocalBiholomorph R.infinityChart.map :=
  R.holomorphic_sphereChart ofReciprocal localBiholomorph_ofReciprocal
    isOpenEmbedding_ofReciprocal.injective 0

lemma norm_affineEquiv_sub (c z : ℂ) : ‖R.affineEquiv c z - c‖ = R.scale * ‖z‖ := by
  change ‖c + R.scale • z - c‖ = _; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos R.scale_pos]

lemma mem_range_planeChart (c t : ℂ) :
    t ∈ range (R.planeChart c).map ↔ ‖t-c‖ < R.scale*R.radius := by
  obtain ⟨t, rfl⟩ := (show Surjective (R.affineEquiv c) from (R.affineEquiv c).surjective) t
  rw [R.norm_affineEquiv_sub, mul_lt_mul_iff_right₀ R.scale_pos]; constructor
  · rintro ⟨u, E⟩; rw [← (show u.val = t from (R.affineEquiv c).injective E)]; exact mem_openDisk.mp u.2
  exact fun H => ⟨Subtype.mk t (mem_openDisk.mpr H), rfl⟩

lemma mem_plane_openImage (c t : ℂ) : t ∈ (R.planeChart c).openImage ↔ ‖t-c‖ < R.scale := by
  obtain ⟨t, rfl⟩ := (show Surjective (R.affineEquiv c) from (R.affineEquiv c).surjective) t
  rw [R.norm_affineEquiv_sub]
  have e : R.scale * ‖t‖ < R.scale ↔ ‖t‖ < 1 := by simpa using (mul_lt_mul_iff_right₀ (b:=‖t‖) (c:=1) R.scale_pos)
  rw [e]; constructor
  · rintro ⟨u, i, E⟩; rw [← (show u.val = t from (R.affineEquiv c).injective E)]; exact mem_openDisk.mp i
  exact fun h => ⟨Subtype.mk t (mem_openDisk.mpr (lt_trans h (R.planeChart c).one_lt_radius)),
      mem_openDisk.mpr h, rfl⟩

lemma affine_openImage (c : ℂ) :
    (R.affineChart c).openImage = ofComplex '' (R.planeChart c).openImage := by
  change (ofComplex ∘ (R.planeChart c).map) '' _ = _; erw [image_comp]; rfl

lemma infinity_openImage :
    R.infinityChart.openImage = ofReciprocal '' (R.planeChart 0).openImage := by
  change (ofReciprocal ∘ (R.planeChart 0).map) '' _ = _; erw [image_comp]; rfl

lemma center_affineChart (c : ℂ) : (R.affineChart c).center = ofComplex c := by
  change ofComplex (c + R.scale • (0 : ℂ)) = _; simp

lemma mem_affine_openImage (c u) : ofComplex u ∈ (R.affineChart c).openImage ↔ ‖u-c‖ < R.scale := by
  rw [R.affine_openImage, isOpenEmbedding_ofComplex.injective.mem_set_image, R.mem_plane_openImage]

lemma reciprocal_mem_infinity_openImage (u) :
    ofReciprocal u ∈ R.infinityChart.openImage ↔ ‖u‖ < R.scale := by
  rw [R.infinity_openImage, isOpenEmbedding_ofReciprocal.injective.mem_set_image,
      R.mem_plane_openImage, sub_zero]

lemma center_infinityChart : R.infinityChart.center = infty := by
  change ofReciprocal ((R.affineEquiv 0) 0) = _; rw [show R.affineEquiv 0 0 = 0 from by change 0+ R.scale • (0 : ℂ) = _; simp, ofReciprocal_zero]

lemma disjoint_affine (S : RoundDisk) (b c : ℂ) (h : R.scale*R.radius+S.scale*S.radius ≤ ‖b-c‖) :
    Disjoint (range (R.affineChart b).map) (range (S.affineChart c).map) := by
  apply disjoint_left.mpr; rintro x ⟨t, e⟩ ⟨u, rfl⟩
  have A := isOpenEmbedding_ofComplex.injective e
  let v := (R.planeChart b).map t
  have k : ‖v-b‖ < R.scale*R.radius := (R.mem_range_planeChart ..).1 (mem_range_self t)
  have i : ‖v-c‖ < S.scale*S.radius := (S.mem_range_planeChart ..).1 ⟨_, A.symm⟩
  rw [norm_sub_rev] at k
  exact (not_lt.2 h) ((show ‖b-c‖ ≤ ‖b-v‖ +
        ‖v-c‖ by simpa only [dist_eq_norm] using dist_triangle b v c).trans_lt (add_lt_add k i))

lemma disjoint_affine_infinity (S : RoundDisk) (c : ℂ) (h : ‖c‖ + R.scale*R.radius ≤
      (S.scale*S.radius)⁻¹) :
    Disjoint (range (R.affineChart c).map) (range S.infinityChart.map) := by
  apply disjoint_left.mpr; rintro x ⟨t, e⟩ ⟨u, rfl⟩
  let y := (S.planeChart 0).map u; let z := (R.planeChart c).map t
  change ofComplex z = ofReciprocal y at e
  by_cases k : y = 0
  · rw [k, ofReciprocal_zero] at e; exact ofComplex_ne_infty z e
  have H : ‖z-c‖ < R.scale * R.radius := (R.mem_range_planeChart ..).1 ⟨_, rfl⟩
  have P : ‖z‖ < ‖c‖ + R.scale*R.radius := calc
    _ = ‖c+(z-c)‖ := by rw [add_sub_cancel]
    _ < _ := (norm_add_le ..).trans_lt (add_lt_add_right H _)
  have E : ‖y‖ < S.scale*S.radius := by simpa only [sub_zero] using (S.mem_range_planeChart 0 y).1 (mem_range_self (f:=(S.planeChart 0).map) u)
  rw [isOpenEmbedding_ofComplex.injective (e.trans (ofReciprocal_eq_ofComplex_inv y k)),
      norm_inv] at P
  exact (inv_lt_inv₀ (norm_pos_iff.mpr k) ((norm_pos_iff.mpr k).trans E) |>.mp
      (P.trans_le h)).not_gt E

end RoundDisk
end

end OAI.Geometry.Manifold.Surface.Pants

/-! ## Coordinate read for the many regions disjoint from the pole -/

namespace OAI.Geometry.Manifold.Surface

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Gluing Holomorphic
open scoped ContDiff
noncomputable section

namespace RiemannSphere

def affineCoord (x : RiemannSphere) : ℂ := affineParam.symm x

lemma affineCoord_ofComplex (x : ℂ) : affineCoord (ofComplex x) = x :=
  affineParam.left_inv (mem_univ x)

lemma ofComplex_affineCoord {x} (e : x ≠ infty) : ofComplex (affineCoord x) = x := by
  obtain ⟨u, rfl⟩ := (eq_infty_or_mem_range x).resolve_left e; rw [affineCoord_ofComplex]

lemma localDiffeomorphAt_affineCoord_ofComplex (x) :
    smoothStructure.LocalDiffeoAt planeStructure affineCoord (ofComplex x) := by
  apply SmoothStructure.LocalDiffeoAt.cancel_right (localDiffeomorph_ofComplex x); rw [show affineCoord ∘ ofComplex = id from funext affineCoord_ofComplex]; exact planeStructure.id_local x

lemma localDiffeomorphAt_affineCoord (x : RiemannSphere) (h : x ≠ infty) :
    smoothStructure.LocalDiffeoAt planeStructure affineCoord x :=
  ofComplex_affineCoord h ▸ localDiffeomorphAt_affineCoord_ofComplex (affineCoord x)

end RiemannSphere
open RiemannSphere
namespace Pants.RoundDisk
variable (R : RoundDisk)

lemma mem_range_affineChart (x c : ℂ) :
    ofComplex x ∈ range (R.affineChart c).map ↔ ‖x-c‖ < R.scale*R.radius := by
  change ofComplex x ∈ range (ofComplex ∘ (R.planeChart c).map) ↔ _; rw [range_comp, isOpenEmbedding_ofComplex.injective.mem_set_image, R.mem_range_planeChart]

lemma mem_range_infinityChart (x : ℂ) :
    ofComplex x ∈ range R.infinityChart.map ↔ (R.scale*R.radius)⁻¹ < ‖x‖ := by
  have k : 0 < R.scale * R.radius :=
    mul_pos R.scale_pos (zero_lt_one.trans R.collarWidth.one_lt_outerRadius |>.trans
        R.outerRadius_lt)
  change ofComplex x ∈ range (ofReciprocal ∘ (R.planeChart 0).map) ↔ _; rw [range_comp]
  by_cases e : x = 0
  · subst x; rw [norm_zero]; exact iff_of_false (fun ⟨z, _, E⟩ => zero_not_mem_reciprocal_range ⟨_, E⟩) (not_lt.2 (inv_pos.mpr k).le)
  rw [ofComplex_eq_ofReciprocal_inv x e, isOpenEmbedding_ofReciprocal.injective.mem_set_image,
      R.mem_range_planeChart, sub_zero, norm_inv]

  rw [inv_lt_comm₀ (norm_pos_iff.mpr e) k]

lemma mem_infinity_openImage (x : ℂ) :
    ofComplex x ∈ R.infinityChart.openImage ↔ R.scale⁻¹ < ‖x‖ := by
  by_cases e : x = 0
  · subst x; rw [norm_zero]; exact iff_of_false (fun ⟨z, _, E⟩ => zero_not_mem_reciprocal_range ⟨_, E⟩) (not_lt.2 (inv_pos.mpr R.scale_pos).le)
  rw [ofComplex_eq_ofReciprocal_inv x e, R.reciprocal_mem_infinity_openImage, norm_inv,
      inv_lt_comm₀ (norm_pos_iff.mpr e) R.scale_pos]

lemma infty_mem_openImage : infty ∈ R.infinityChart.openImage :=
  ofReciprocal_zero ▸ (R.reciprocal_mem_infinity_openImage 0).2
    (by simpa only [norm_zero] using R.scale_pos)

end Pants.RoundDisk

namespace DiskFamily
variable {ι : Type} [Finite ι] (P : DiskFamily smoothStructure ι) [TopologicalSpace ι]
  [DiscreteTopology ι]

lemma localDiffeomorph_interior :
    P.collaredSurface.inner.domain.atlas.LocalDiffeo smoothStructure (Subtype.val ∘
        P.collaredSurface.inner.f) :=
  SmoothStructure.localDiffeoAt_inclusion P.oneSidedRegion.inside

def planeCoord (x : P.complement) := affineCoord x.val

omit [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι] in
theorem ofComplex_planeCoord (h : infty ∉ P.complement) (x : P.complement) :
    RiemannSphere.ofComplex (P.planeCoord x) = x.val :=
  ofComplex_affineCoord (fun e => h (e ▸ x.2))

omit [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι] in
theorem continuous_planeCoord (h : infty ∉ P.complement) : Continuous P.planeCoord :=
  continuous_iff_continuousAt.mpr fun x =>
  (IsLocalDiffeomorphAt.contMDiffAt (localDiffeomorphAt_affineCoord x.val
        (fun e => h (e ▸ x.2)))).continuousAt.comp continuous_subtype_val.continuousAt

omit [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι] in
theorem isClosedEmbedding_planeCoord (h : infty ∉ P.complement) : IsClosedEmbedding P.planeCoord :=
  (P.continuous_planeCoord h).isClosedEmbedding (fun x y e => Subtype.ext
      ((P.ofComplex_planeCoord h x).symm.trans ((congrArg RiemannSphere.ofComplex e).trans
          (P.ofComplex_planeCoord h y))))

lemma localDiffeomorph_planeCoord (h : infty ∉ P.complement) :
    P.collaredSurface.inner.domain.atlas.LocalDiffeo planeStructure (P.planeCoord ∘
        P.collaredSurface.inner.f) :=
  fun x => SmoothStructure.LocalDiffeoAt.comp (P.localDiffeomorph_interior x)
    (show smoothStructure.LocalDiffeoAt planeStructure affineCoord
      (P.collaredSurface.inner.f x).val from localDiffeomorphAt_affineCoord _
      (fun e => h (e ▸ (P.collaredSurface.inner.f x).2)))

end DiskFamily
end

end OAI.Geometry.Manifold.Surface

namespace OAI.Geometry.Manifold.Surface.Pants

open RiemannSphere Holomorphic Filter Function Set _root_.Topology TopologicalSpace _root_.Manifold
open Gluing ComplexConjugate ChartExtension ChartExtension.CollarMatching
open scoped ContDiff
noncomputable section

abbrev standardDisk : RoundDisk := {
  collarWidth := ⟨Real.log 2, Real.log_pos one_lt_two⟩
  radius := 3
  outerRadius_lt := by change Real.exp (Real.log 2) < _; rw [Real.exp_log] <;> norm_num
  scale := 1/10
  scale_pos := by norm_num }

def standardChart : Fin 3 → DiskChart smoothStructure :=
  ![standardDisk.infinityChart, standardDisk.affineChart 0, standardDisk.affineChart 1]

def standardDisks : DiskFamily smoothStructure (Fin 3) where
  chart := standardChart
  pairwise_disjoint := by
    have A := RoundDisk.disjoint_affine standardDisk standardDisk 0 1 (by dsimp only [standardDisk]; norm_num)
    have B := RoundDisk.disjoint_affine_infinity standardDisk standardDisk 0 (by dsimp only [standardDisk]; norm_num)
    have C := RoundDisk.disjoint_affine_infinity standardDisk standardDisk 1 (by dsimp only [standardDisk]; norm_num)
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact A | exact B | exact C | exact A.symm | exact B.symm | exact C.symm | exact (h rfl).elim

open OnePoint (map)

abbrev conjugation : PlaneIsometry := Complex.conjLIE

lemma conjugation_on_circle (x : Circle) : conjugation.onCircle x = x⁻¹ :=
  Circle.coe_injective (Circle.coe_inv_eq_conj _).symm

def reflect (x : RiemannSphere) := OnePoint.map conjugation x

lemma reflect_infty : reflect infty = infty := rfl

lemma reflect_ofComplex (x) : reflect (ofComplex x) = ofComplex (conjugation x) := rfl

lemma reflect_ofReciprocal (x : ℂ) : reflect (ofReciprocal x) = ofReciprocal (conjugation x) := by
  by_cases h : x = 0
  · rw [h, ofReciprocal_zero, map_zero, ofReciprocal_zero, reflect_infty]
  rw [ofReciprocal_eq_ofComplex_inv _ h, ofReciprocal_eq_ofComplex_inv _ (show conjugation x ≠
        0 by simpa using h), reflect_ofComplex]
  simp

lemma reflect_reflect (x) : reflect (reflect x) = x := by
  rcases eq_infty_or_mem_range x with rfl|⟨x,rfl⟩; rfl
  rw [reflect_ofComplex, reflect_ofComplex]; simp

lemma localDiffeomorph_reflect : smoothStructure.LocalDiffeo smoothStructure reflect := fun x => by
  have K : planeStructure.LocalDiffeo planeStructure conjugation :=
    conjugation.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  rcases eq_infty_or_mem_range x with rfl|⟨x,rfl⟩
  · rw [← ofReciprocal_zero]; apply SmoothStructure.LocalDiffeoAt.cancel_right (localDiffeomorph_ofReciprocal 0)
    rw [show reflect ∘ ofReciprocal = ofReciprocal ∘ conjugation from funext reflect_ofReciprocal]; exact SmoothStructure.LocalDiffeo.comp K localDiffeomorph_ofReciprocal _
  apply SmoothStructure.LocalDiffeoAt.cancel_right (localDiffeomorph_ofComplex x); exact SmoothStructure.LocalDiffeo.comp K localDiffeomorph_ofComplex _

def reflectionEquiv : smoothStructure.Diffeo smoothStructure where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_reflect
  right_inv := reflect_reflect
  contMDiff_toFun := IsLocalDiffeomorph.contMDiff localDiffeomorph_reflect
  contMDiff_invFun := IsLocalDiffeomorph.contMDiff localDiffeomorph_reflect

private lemma conjugation_affine (R : RoundDisk) (c : ℂ) (h : conjugation c = c) (x) :
    conjugation (R.affineEquiv c x) = R.affineEquiv c (conjugation x) := by
  change conjugation (c + R.scale • x) = c + _; rw [map_add, map_smul, h]

private def reflectDisk (r : ℝ) (a : openDisk r) : openDisk r := ⟨conjugation a.val, by
  apply mem_openDisk.mpr; rw [conjugation.norm_map]; exact mem_openDisk.mp a.2⟩

theorem reflect_standardChart (i : Fin 3) (t : openDisk (standardDisks.chart i).radius) :
    reflect ((standardDisks.chart i).map t) = (standardDisks.chart i).map (reflectDisk _ t) := by
  fin_cases i
  · exact (reflect_ofReciprocal _).trans (congrArg ofReciprocal (conjugation_affine standardDisk 0
          (map_zero _) t.val))
  · exact (reflect_ofComplex _).trans (congrArg ofComplex (conjugation_affine standardDisk 0
          (map_zero _) t.val))
  · exact (reflect_ofComplex _).trans (congrArg ofComplex (conjugation_affine standardDisk 1
          (by simp) t.val))

lemma reflection_matchesCollar (i : Fin 3) :
    MatchesCollar (standardDisks.chart i) (D := standardDisks.chart i) conjugation
      reflectionEquiv := by
  let C := standardDisks.chart i
  constructor
  · intro x
    have l (x) (h : x ∈ C.openImage) : reflect x ∈ C.openImage := by
      obtain ⟨v, E, rfl⟩ := h
      refine ⟨reflectDisk _ v, ?_, (reflect_standardChart i v).symm⟩
      exact mem_openDisk.mpr (show ‖conjugation v.val‖ < 1 from (conjugation.norm_map _).trans_lt
          (mem_openDisk.mp E))
    exact ⟨l x, fun h => reflect_reflect x ▸ (l (reflect x) h)⟩
  intro x; exact (reflect_standardChart i (C.annulusMap x)).trans (congrArg (standardDisks.chart i).map (Subtype.ext (conjugation.map_logPolar x.1 (C.collarWidth.width*x.2.val))))

def HolomorphicCharts {ι : Type} (P : DiskFamily smoothStructure ι) :=
  ∀ i, IsLocalBiholomorph (P.chart i).map

lemma holomorphicCharts_standard : HolomorphicCharts standardDisks := by
  intro i; fin_cases i
  · exact RoundDisk.holomorphic_infinityChart standardDisk
  · exact standardDisk.holomorphic_affineChart 0
  exact standardDisk.holomorphic_affineChart 1

variable {ι θ : Type} [Finite ι] [Finite θ] {P : DiskFamily smoothStructure ι}
  {Q : DiskFamily smoothStructure θ}

omit [Finite ι] in
lemma injective_center : Injective (fun i => (P.chart i).center) := by
  intro x y e
  exact P.index_eq_of_map_eq x y e

omit [Finite ι] in
lemma exists_standard_matching (A : HolomorphicCharts P) (x : Fin 3 ≃ ι) :
    ∃ e : smoothStructure.Diffeo smoothStructure, ∀ i, MatchesCollar (standardDisks.chart i)
      (D := P.chart (x i)) planeIdent e := by
  let f := fun i => (P.chart (x i)).center
  have h := (show Injective f from injective_center.comp x.injective)
  obtain ⟨χ, u, v, w⟩ :=
    exists_aut_to_infty_zero_one (f 0) (f 1) (f 2) (h.ne (by decide)) (h.ne (by decide))
      (h.ne (by decide))
  have X (i) : χ.symm ((standardDisks.chart i).center) = (P.chart (x i)).center := by
    apply (Equiv.symm_apply_eq (e := χ.toEquiv)).2; fin_cases i
    · exact standardDisk.center_infinityChart.trans u.symm
    · exact (standardDisk.center_affineChart 0).trans v.symm
    exact (standardDisk.center_affineChart 1).trans w.symm
  exact exists_matching_of_germs _ _ x _ (f := realDiffeomorph χ.symm)
    (fun i => (exists_transitionGerm _ _ χ.symm (holomorphicCharts_standard i) (A _) (X i)).some)

omit [Finite ι] in
lemma exists_reflected_matching (A : HolomorphicCharts P) (x : Fin 3 ≃ ι) :
    ∃ e : smoothStructure.Diffeo smoothStructure, ∀ i, MatchesCollar (standardDisks.chart i)
      (D := P.chart (x i)) conjugation e := by
  obtain ⟨e, I⟩ := exists_standard_matching A x
  exact ⟨reflectionEquiv.trans e, fun i => ⟨fun y => ((reflection_matchesCollar i).openImage_iff
          y).trans ((I i).openImage_iff _),
    fun y => (congrArg e ((reflection_matchesCollar i).on_collar y)).trans ((I i).on_collar _) ⟩⟩

def orientationMap : Bool → PlaneIsometry | true => planeIdent | false => conjugation

omit [Finite ι] [Finite θ] in
lemma exists_oriented_matching (A : HolomorphicCharts P) (B : HolomorphicCharts Q) (x : Fin 3 ≃ ι)
    (r : ι ≃ θ) (b : Bool) :
    ∃ e : smoothStructure.Diffeo smoothStructure, ∀ i, MatchesCollar (P.chart i)
      (D := Q.chart (r i)) (orientationMap b) e := by
  obtain ⟨e, E⟩ := exists_standard_matching A x
  have :
      ∃ e : smoothStructure.Diffeo smoothStructure, ∀ i, MatchesCollar (standardDisks.chart i)
        (D := Q.chart (r (x i))) (orientationMap b) e := by
    cases b; exact exists_reflected_matching B (x.trans r); exact exists_standard_matching B (x.trans r)
  obtain ⟨p, P'⟩ := this
  refine ⟨e.symm.trans p, fun i => ?_⟩
  obtain ⟨i, rfl⟩ := x.surjective i; constructor
  · intro y
    calc
      _ ↔ e.symm y ∈ (standardDisks.chart i).openImage := by
        simpa only [Diffeomorph.apply_symm_apply] using ((E i).openImage_iff (e.symm y)).symm
      _ ↔ _ := ((P' i).openImage_iff (e.symm y))
  intro y
  exact (congrArg p ((Equiv.symm_apply_eq (e := e.toEquiv)).2 ((E i).on_collar y).symm)).trans
    ((P' i).on_collar y)

variable [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace θ] [DiscreteTopology θ]

lemma exists_collared_equiv (A : HolomorphicCharts P) (B : HolomorphicCharts Q) (x : Fin 3 ≃ ι)
    (r : ι ≃ θ) (b : Bool) :
    ∃ e : P.complement ≃ₜ Q.complement, P.collaredSurface.PreservesCollar Q.collaredSurface
      (boundaryEquiv r fun _ => orientationMap b) e := by
  obtain ⟨e, H⟩ := exists_oriented_matching A B x r b; exact ⟨complementEquiv H, complementEquiv_preservesCollar H⟩

end

end OAI.Geometry.Manifold.Surface.Pants

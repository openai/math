import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.Geometry.Skein.Diagram

/-!
An isotopy supported in a chart extends by the identity and preserves orientation. Increasing
diffeomorphisms of the line yield such isotopies by interpolation.
-/

/-!
## Smooth open regions for a cut

We model compactly carried fillings away from the boundary by fillings in the interior.
-/

namespace OAI.Geometry.Manifold.SupportedIsotopy

open scoped _root_.Topology ContDiff _root_.Manifold Function
open TopologicalSpace Set Function Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

variable {E F E' F' M M' N N' : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace M'] [TopologicalSpace N']
  [ChartedSpace E M] [ChartedSpace E' M'] [ChartedSpace F N] [ChartedSpace F' N']

variable (e : SmoothPartialEquiv E F M N) (f : SmoothPartialEquiv E' F' M' N')

section

local instance (priority := low) boxCharts : ChartedSpace (E × E') (M × M') :=
  prodChartedSpace E M E' M'

/-- Product of partial diffeomorphisms, models product charts. -/
def chartProd :
    @SmoothPartialEquiv (E × E') (F × F') (M × M') (N × N') _ _ _ _ _
      (prodChartedSpace E M E' M') _ (prodChartedSpace F N F' N') := by
  refine {
    __ := e.toPartialEquiv.prod f.toPartialEquiv
    open_source := e.open_source.prod f.open_source
    open_target := e.open_target.prod f.open_target
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ }
  · change ContMDiffOn _ _ ∞ (Prod.map e f) (e.source ×ˢ f.source)
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]
    exact ((e.contMDiffOn.comp contMDiffOn_fst (fun _ h => h.1)).prodMk
      (f.contMDiffOn.comp contMDiffOn_snd (fun _ h => h.2)))
  change ContMDiffOn _ _ ∞ (Prod.map e.symm f.symm) (e.target ×ˢ f.target)
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]
  exact ((e.symm.contMDiffOn.comp contMDiffOn_fst (fun _ h => h.1)).prodMk
    (f.symm.contMDiffOn.comp contMDiffOn_snd (fun _ h => h.2)))

variable (a : SmoothChart E M) (b : SmoothChart E' M')

/-- Product of two coordinate charts. -/
def fullProduct :
    @SmoothPartialEquiv (E × E') (E × E') (M × M') (E × E') _ _ _ _ _
      (prodChartedSpace E M E' M') _ (chartedSpaceSelf _) := by
  refine {
    __ := a.toPartialEquiv.prod b.toPartialEquiv
    open_source := a.open_source.prod b.open_source
    open_target := a.open_target.prod b.open_target
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ }
  · -- Model-space chart compatibility.

    rw [← chartedSpaceSelf_prod]
    let : ChartedSpace (E × E') (E × E') := prodChartedSpace E E E' E'
    exact (chartProd a b).contMDiffOn
  · rw [← chartedSpaceSelf_prod]
    let : ChartedSpace (E × E') (E × E') := prodChartedSpace E E E' E'
    exact (chartProd a b).symm.contMDiffOn

end

variable (E)

def incl (U : Opens M) (hne : Nonempty U) : SmoothPartialEquiv E E (↑U) M := by
  let p := U.openPartialHomeomorphSubtypeCoe hne
  refine {
    __ := p.toPartialEquiv
    open_source := p.open_source
    open_target := p.open_target
    contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := ?_ }
  intro x hx
  change x ∈ p.target at hx
  apply ContMDiffAt.contMDiffWithinAt
  change ContMDiffAt _ _ ∞ (p.symm : M → U) x
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [p.open_target.mem_nhds hx] with y hy using p.right_inv hy

@[simp] lemma incl_target (U : Opens M) (hne : Nonempty U) : (incl E U hne).target = U := by
  ext x
  constructor
  · intro h
    rw [← (incl E U hne).apply_symm_apply h]
    exact ((incl E U hne).symm x).2
  intro h
  exact (incl E U hne).mem_target (x := (⟨x, h⟩ : U)) (Set.mem_univ _)

variable (U : Opens M) (hU : Nonempty U)

@[simp] lemma coe_incl_symm {x : M} (hx : x ∈ U) : ((incl E U hU).symm x).val = x := by
  change incl E U hU ((incl E U hU).symm _) = _
  exact (incl E U hU).apply_symm_apply (by simpa using hx)

end

end OAI.Geometry.Manifold.SupportedIsotopy

/-! ## Compactly supported ambient isotopies -/

namespace OAI.Geometry.Manifold.SupportedIsotopy

open scoped _root_.Manifold _root_.Topology ContDiff
open Function Filter Set OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E X] [ChartedSpace F Y]

variable (E) in
/-- A compactly supported isotopy (`K` supplied separately with its compactness proof). -/
structure Family (K : Set X) where
  step : ℝ → (X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X)
  starts : step 0 = Diffeomorph.refl _ _ _
  off (t : ℝ) ⦃x⦄ : x ∉ K → step t x = x
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : ℝ × X => step z.1 z.2)
  smooth_inv : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : ℝ × X => (step z.1).symm z.2)

section Extend
variable (c : SmoothPartialEquiv E F X Y)
variable {K : Set X} (s : IsCompact K) (h : K ⊆ c.source) (b : X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X)
    (hb : ∀ x ∉ K, b x = x)

lemma symm_away : (∀ x ∉ K, b x = x) → ∀ x ∉ K, b.symm x = x := fun g x hx => by
  apply b.injective; exact (b.apply_symm_apply x).trans (g x hx).symm

open Classical in
/-- Extend by the identity. -/
def extendById (x : Y) : Y := if x ∈ c.target then c (b (c.symm x)) else x

@[simp] lemma extendById_outside {x : Y} (hx : x ∉ c.target) : extendById c b x = x :=
  ite_eq_right hx

include hb h
lemma mapsTo_source {x : X} (hx : x ∈ c.source) : b x ∈ c.source := by
  by_contra hn; apply hn
  rwa [← symm_away b hb (b x) (fun H => hn (h H)), b.symm_apply_apply]

omit h in
lemma extendById_off_image {x : Y} (hx : x ∉ c '' K) : extendById c b x = x := by
  by_cases he : x ∈ c.target
  · unfold extendById; rw [ite_eq_left he, hb _ (fun hn => hx ⟨_, hn, c.apply_symm_apply he⟩), c.apply_symm_apply he]
  exact ite_eq_right he

omit hb h in
lemma extendById_apply_chart {x : X} (hx : x ∈ c.source) : extendById c b (c x) = c (b x) := by
  unfold extendById; rw [ite_eq_left (c.mem_target hx), c.symm_apply_apply hx]

lemma extendById_inv (x : Y) : extendById c b.symm (extendById c b x) = x := by
  by_cases he : x ∈ c.target
  · obtain ⟨y, hy, rfl⟩ : x ∈ c '' c.source := ⟨_, c.mem_source he, c.apply_symm_apply he⟩
    rw [extendById_apply_chart c _ hy, extendById_apply_chart c _ (mapsTo_source _ h b hb hy),
        b.symm_apply_apply]
  rw [extendById_outside c _ he, extendById_outside c _ he]

variable [T2Space Y]
include s
private lemma extendById_smooth : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (extendById c b) := by
  intro y
  have hi := s.image_of_continuousOn ((continuousOn c).mono h) |>.isClosed
  by_cases hy : y ∈ c.target
  · refine ((c.contMDiffAt (mapsTo_source _ h b hb (c.mem_source hy))).comp y
      ((b.contMDiff _).comp y (c.symm.contMDiffAt hy))).congr_of_eventuallyEq ?_
    filter_upwards [c.open_target.mem_nhds hy] with w hw using ite_eq_left hw
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  have hw : y ∉ c '' K := by rintro ⟨x,hK,rfl⟩; exact hy (c.mem_target (h hK))
  filter_upwards [hi.isOpen_compl.mem_nhds hw] with w hg using extendById_off_image c b hb hg

def extendDiffeomorph : Y ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ Y where
  toFun := extendById c b
  invFun := extendById c b.symm
  left_inv := extendById_inv _ h _ hb
  right_inv := extendById_inv _ h _ (symm_away _ hb)
  contMDiff_toFun := extendById_smooth _ s h b hb
  contMDiff_invFun := extendById_smooth _ s h _ (symm_away _ hb)

omit b hb
lemma smooth_extendById_family (f : ℝ → (X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X))
    (hs : ∀ t x, x ∉ K → f t x = x)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : ℝ × X => f z.1 z.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ (fun z : ℝ × Y => extendById c (f z.1) z.2) := by
  rintro ⟨t, y⟩
  have hi := s.image_of_continuousOn ((continuousOn c).mono h) |>.isClosed
  by_cases hy : y ∈ c.target
  · refine ((c.contMDiffAt (mapsTo_source _ h _ (hs t) (c.mem_source hy))).comp (t, y)
      ((hf (t, c.symm y)).comp (t, y) (contMDiffAt_fst.prodMk
        ((c.symm.contMDiffAt hy).comp (t, y) contMDiffAt_snd)))).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (t, y))).eventually (c.open_target.mem_nhds hy)]
      with p hp using ite_eq_left hp
  refine contMDiffAt_snd.congr_of_eventuallyEq ?_
  have hw : y ∉ c '' K := by rintro ⟨x,hK,rfl⟩; exact hy (c.mem_target (h hK))
  filter_upwards [(continuousAt_snd (p := (t, y))).eventually (hi.isOpen_compl.mem_nhds hw)]
    with p hp using extendById_off_image c (f p.1) (hs _) hp

end Extend

namespace Family
variable {K : Set X} (k : Family E K) (s : IsCompact K)

variable (c : SmoothPartialEquiv E F X Y) (h : K ⊆ c.source)
variable [T2Space Y]

def extend : Family F (c '' K) where
  step t := extendDiffeomorph c s h (k.step t) (fun _ hx => k.off _ hx)
  off t _ hx := extendById_off_image c _ (fun _ hx => k.off t hx) hx
  starts := by
    ext x : 1
    change extendById c (k.step 0) x = x
    rw [k.starts]; unfold extendById; split
    · rename_i hx; exact c.apply_symm_apply hx
    rfl
  smooth := smooth_extendById_family c s h k.step (fun t _ hx => k.off t hx) k.smooth
  smooth_inv := smooth_extendById_family c s h (fun t => (k.step t).symm)
    (fun t => symm_away (k.step t) fun _ hx => k.off t hx) k.smooth_inv

lemma extend_on (t : ℝ) {x : X} (hx : x ∈ c.source) :
    (k.extend s c h).step t (c x) = c (k.step t x) :=
  extendById_apply_chart c _ hx

section Products
local instance (priority := low) : ChartedSpace (E × F) (X × Y) := prodChartedSpace E X F Y

omit [T2Space Y]
-- Keep respective product model here.
private def productDiffeomorph (i : X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X) (j : Y ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ Y) :
    (X × Y) ≃ₘ⟮𝓘(ℝ, E×F), 𝓘(ℝ, E×F)⟯ (X × Y) where
  __ := i.toEquiv.prodCongr j.toEquiv
  contMDiff_toFun := by
    rw [modelWithCornersSelf_prod]; exact (i.prodCongr j).contMDiff
  contMDiff_invFun := by
    rw [modelWithCornersSelf_prod]; exact (i.symm.prodCongr j.symm).contMDiff

private lemma smooth_prod_id (g : ℝ → X → X)
    (h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (Function.uncurry g)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E×F)) 𝓘(ℝ, E×F) ∞
      (fun z : ℝ × X × Y => (g z.1 z.2.1, z.2.2)) := by
  rw [modelWithCornersSelf_prod]
  exact (h.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
    (contMDiff_snd.comp contMDiff_snd)

-- No compactness claim here.
def prodId : Family (E × F) (K ×ˢ (univ : Set Y)) where
  step t := productDiffeomorph (k.step t) (Diffeomorph.refl _ _ _)
  starts := by rw [k.starts]; ext ⟨x,y⟩ : 1; rfl
  off t x hx := Prod.ext (k.off t (show x.1 ∉ K from fun h => hx ⟨h, mem_univ _⟩)) rfl
  smooth := smooth_prod_id (fun t x => k.step t x) k.smooth
  smooth_inv := smooth_prod_id (fun t x => (k.step t).symm x) k.smooth_inv

end Products

section Positive
-- Vary the sign test in one variable in source and target charts.
variable (o : ChartOrientation E X) (x : X) (a b : SmoothChart E X) (hx : x ∈ a.source) (t : ℝ)
local instance (priority := low) : ChartedSpace (ℝ × E) (ℝ × X) := prodChartedSpace ℝ ℝ E X

private def withTime : SmoothPartialEquiv (ℝ × E) (ℝ × E) (ℝ × X) (ℝ × X) :=
  let f : (ℝ × X) ≃ₘ⟮𝓘(ℝ, (ℝ × E)), 𝓘(ℝ, (ℝ × E))⟯ (ℝ × X) := {
    toFun := fun z => (z.1, k.step z.1 z.2)
    invFun := fun z => (z.1, (k.step z.1).symm z.2)
    left_inv := by intro z; simp
    right_inv := by intro z; simp
    contMDiff_toFun := by
      have h := contMDiff_fst.prodMk k.smooth
      rw [← modelWithCornersSelf_prod] at h
      exact h
    contMDiff_invFun := by
      have h := contMDiff_fst.prodMk k.smooth_inv
      rw [← modelWithCornersSelf_prod] at h
      exact h }
  f.toPartialDiffeomorph

private def productTransition : SmoothChart (ℝ × E) (ℝ × E) :=
  ((fullProduct (refl ℝ ℝ) a).symm.trans k.withTime).trans
    (fullProduct (refl ℝ ℝ) b)

def sliceTransition : SmoothChart E E := a.symm.trans ((k.step t).toPartialDiffeomorph.trans b)

include hx
private lemma mem_productTransition_source (ht : k.step t x ∈ b.source) :
    (t, a x) ∈ (k.productTransition a b).source := by
  refine ⟨⟨⟨by trivial, a.mem_target hx⟩, by trivial⟩, ?_⟩
  change (t, k.step t (a.symm (a x))) ∈ _ ×ˢ b.source
  rw [a.symm_apply_apply hx]; exact ⟨by trivial, ht⟩

private lemma tangent_sliceTransition (ht : k.step t x ∈ b.source) :
    (sliceTransition k a b t).tangent (a x) = ((ContinuousLinearMap.snd ℝ ℝ E).comp
      ((k.productTransition a b).tangent (t,a x))).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  let J := fun y : E => (t, y)
  have hd : HasFDerivAt J (ContinuousLinearMap.inr ℝ ℝ E) (a x) :=
    (hasFDerivAt_const t _).prodMk (hasFDerivAt_id _)
  let F := k.productTransition a b
  have ht' : HasFDerivAt (F : ℝ × E → ℝ × E) (F.tangent (J (a x))) (J (a x)) := by
    rw [tangent, mfderiv_eq_fderiv]; exact ((F.contMDiffAt (mem_productTransition_source _ _ _ _ hx _ ht)).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt
  rw [tangent, mfderiv_eq_fderiv]; exact ((hasFDerivAt_snd.comp _ ht').comp _ hd).fderiv

lemma continuousAt_tangent (ht : k.step t x ∈ b.source) :
    ContinuousAt (fun r : ℝ => ((sliceTransition k a b r).tangent (a x)).det) t := by
  let f := k.productTransition a b
  have hA := (mem_productTransition_source k x a b hx t ht)
  have hc : ∀ᶠ r in 𝓝 t, k.step r x ∈ b.source :=
    ((k.smooth.continuous.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousAt).eventually
      (b.open_source.mem_nhds ht)
  have hg :=
    ContinuousAt.comp (x := t) (f.contMDiffAt hA |>.contDiffAt |>.continuousAt_fderiv (by simp))
    (continuousAt_id.prodMk (continuousAt_const (y := a x)))
  have hl : ContinuousAt (fun r => ((ContinuousLinearMap.snd ℝ ℝ E).comp
      (fderiv ℝ (f : ℝ × E → ℝ × E) (r, a x))).comp (ContinuousLinearMap.inr ℝ ℝ E)) t :=
    (continuousAt_const.clm_comp hg).clm_comp continuousAt_const
  apply (ContinuousLinearMap.continuous_det.continuousAt.comp hl).congr
  filter_upwards [hc] with r hr
  rw [tangent_sliceTransition k x a b hx _ hr, tangent, mfderiv_eq_fderiv]
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ X]

lemma locally_constant_sign : ∀ᶠ r in 𝓝 t,
    ((o.pull (k.step r)).positive a x ↔ (o.pull (k.step t)).positive a x) := by
  let B := ofChartAt E X (k.step t x)
  have hb := mem_ofChartAt_source E X (k.step t x)
  have hm : ∀ r : ℝ, k.step r x ∈ B.source →
      (((o.pull (k.step r)).positive a x ↔ o.positive B (k.step r x)) ↔
        0 < ((sliceTransition k a B r).tangent (a x)).det) := by
    intro r hy
    have hf := o.pull_preservesOrientation (k.step r) B x (by trivial) hy
    exact (by rw [show o.positive B (k.step r x) = _ from propext hf.symm]
              exact (o.pull _).compatible _ _ _ hx ⟨by trivial,hy⟩)
  have he : ContinuousAt (fun r => k.step r x) t :=
    (k.smooth.continuous.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousAt
  have hv : ∀ᶠ r in 𝓝 t,
      (0 < ((sliceTransition k a B r).tangent (a x)).det ↔ 0 < ((sliceTransition k a B t).tangent (a x)).det) := by
    have hn := tangent_det_ne_zero (a := (sliceTransition k a B t)) (x := a x)
      (show a x ∈ (sliceTransition k a B t).source from ⟨a.mem_target hx, by
        change a.symm (a x) ∈ ((k.step t).toPartialDiffeomorph.trans B).source; rw [a.symm_apply_apply hx]; exact ⟨by trivial,hb⟩⟩)
    rcases lt_or_gt_of_ne hn with h|h
    · exact ((k.continuousAt_tangent x a B hx t hb).eventually (gt_mem_nhds h)).mono fun _ hy =>
        iff_of_false hy.not_gt h.not_gt
    exact ((k.continuousAt_tangent x a B hx t hb).eventually (lt_mem_nhds h)).mono fun _ hy =>
        iff_of_true hy h
  filter_upwards [he.eventually (o.local_const B (k.step t x) hb),
    he.eventually (B.open_source.mem_nhds hb), hv] with r hr hv hw
  have hu := hm t hb
  have hu' := hm r hv
  tauto

omit hx x a
lemma preserves_orientation : o.PreservesOrientation o (k.step t).toPartialDiffeomorph := by
  intro b y _ hy
  let c := (k.step t).toPartialDiffeomorph.trans b
  have hx : y ∈ c.source := ⟨by trivial, hy⟩
  let A := {r : ℝ | (o.pull (k.step r)).positive c y ↔ o.positive c y}
  have he : IsClopen A := by
    constructor
    · rw [← isOpen_compl_iff]
      apply isOpen_iff_mem_nhds.mpr
      intro u hu
      filter_upwards [k.locally_constant_sign o y c hx u] with z hz
      exact fun h => hu (hz.symm.trans h)
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    filter_upwards [k.locally_constant_sign o y c hx u] with z hz
    exact hz.trans hu
  have h0 : 0 ∈ A := by
    change (o.pull _).positive _ _ ↔ _; rw [k.starts]
    exact o.positive_congr (a := (refl E X).trans c) ⟨by trivial, hx⟩ hx (EventuallyEq.refl _ _)
  have ht : t ∈ A := (he.eq_univ ⟨0, h0⟩).symm ▸ (mem_univ _)
  exact (show _ ↔ _ from ht.symm).trans (o.pull_preservesOrientation (k.step t) b y (by trivial) hy)

end Positive

def realizes {W : Type} [TopologicalSpace W] [ChartedSpace Skein.AmbientSpace W] {L : Set W}
    (r : Family Skein.AmbientSpace L) : Skein.Isotopy (r.step 1) :=
  ⟨r.step, r.starts, rfl, r.smooth, r.smooth_inv⟩

end Family

end

end OAI.Geometry.Manifold.SupportedIsotopy

/-! ## Isotopies for inserting cylinders -/

namespace OAI.Geometry.Manifold.SupportedIsotopy.RealLine

open scoped _root_.Topology _root_.Manifold ContDiff
open Function Set Filter Metric OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

/-- Positive time reindexing. -/
structure IncreasingDiffeomorph where
  map : ℝ ≃ₘ[ℝ] ℝ
  positive_deriv (x) : 0 < deriv map x

namespace IncreasingDiffeomorph

instance : CoeFun IncreasingDiffeomorph (fun _ => ℝ → ℝ) := ⟨fun c => c.map⟩

variable (f g : IncreasingDiffeomorph)

lemma smooth : ContDiff ℝ ∞ f := f.map.contMDiff.contDiff

lemma deriv_pos (x : ℝ) : 0 < deriv f x := f.positive_deriv _

lemma hasDerivAt (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (f.smooth.differentiable (by simp) _).hasDerivAt

lemma mono : StrictMono f := strictMono_of_deriv_pos f.deriv_pos

protected def comp : IncreasingDiffeomorph where
  map := g.map.trans f.map
  positive_deriv x := by
    change 0 < deriv ((f : ℝ → ℝ) ∘ (g : ℝ → ℝ)) x
    rw [((f.hasDerivAt _).comp x (g.hasDerivAt x)).deriv]
    exact mul_pos (f.positive_deriv _) (g.positive_deriv _)

protected def inv : IncreasingDiffeomorph where
  map := f.map.symm
  positive_deriv x := by
    let g := (f.map.symm : ℝ → ℝ)
    have he : HasDerivAt g (deriv g x) x :=
      (f.map.symm.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt
    have hk := ((f.hasDerivAt (g x)).comp x he).deriv
    rw [show ((f : ℝ → ℝ) ∘ g) = id from funext f.map.apply_symm_apply, deriv_id] at hk
    change 0 < deriv g x; exact pos_of_mul_pos_right (hk ▸ (show (0 : ℝ) < 1 by norm_num)) (f.deriv_pos _).le

@[simp] lemma comp_apply (x) : f.comp g x = f (g x) := rfl

@[simp] lemma apply_inv (x) : f (f.inv x) = x := f.map.apply_symm_apply _

@[simp] lemma inv_apply (x) : f.inv (f x) = x := f.map.symm_apply_apply _

def identity : IncreasingDiffeomorph where
  map := Diffeomorph.refl _ _ _
  positive_deriv x := by change 0 < deriv id (x:ℝ); simp

@[simp] lemma identity_apply (x : ℝ) : identity x = x := rfl

theorem of_pos {k : ℝ → ℝ} (h : ∀ x, 0 < deriv k x) (hc : ContDiff ℝ ∞ k)
    (hs : Surjective k) : ∃ f : IncreasingDiffeomorph, ⇑f = k := by
  have H (x) :
      HasFDerivAt k (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv k x)
            (h x).ne')).toContinuousLinearMap x := by
    exact (hc.differentiable (by simp) x).hasDerivAt.hasFDerivAt
  have ho : IsOpenMap k := isOpenMap_of_hasStrictFDerivAt_equiv fun (x : ℝ) =>
    hc.contDiffAt.hasStrictFDerivAt' (H x) (by simp)
  let m :=
    (Equiv.ofBijective _ ⟨(strictMono_of_deriv_pos h).injective, hs⟩).toHomeomorphOfContinuousOpen
    hc.continuous ho
  exact ⟨⟨{ m with
            contMDiff_toFun := hc.contMDiff
            contMDiff_invFun := (m.contDiff_symm (fun x => H x) hc).contMDiff }, h⟩, rfl⟩

-- Surjectivity of a spliced map given the behavior at infinity.
lemma surjective_of_tails {l u : IncreasingDiffeomorph} {L U : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ x ≤ L, g x = l x) (hv : ∀ x, U ≤ x → g x = u x) : Surjective g := by
  intro y
  let a := min L (l.inv y); let b := max (max a U) (u.inv y)
  have hb : U ≤ b := le_trans (le_max_right ..) (le_max_left ..)
  have hn : a ≤ b := (le_max_left ..).trans (le_max_left (max a U) _)
  suffices y ∈ g '' (Icc a b) by
    obtain ⟨x, _, hx⟩ := this; exact ⟨x, hx⟩
  refine intermediate_value_Icc hn hg.continuousOn ?_
  rw [h _ (min_le_left ..), hv _ hb]
  exact ⟨le_trans (l.mono.monotone (min_le_right ..)) (l.apply_inv _).le,
    le_trans (u.apply_inv _).symm.le (u.mono.monotone (le_max_right ..))⟩

section Splicing
variable (x y : ℝ)

private def cutoff (x y t : ℝ) := Real.smoothTransition ((t-x)/(y-x))

private lemma cutoff_smooth : ContDiff ℝ ∞ (cutoff x y) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma convex_calc {u a b c : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) : 0 < (1-u)*a+u*b+c := by
  rcases hu with ⟨h,H⟩; rcases H.eq_or_lt with H|H
  · subst u; simp; linarith
  have ha := mul_pos (sub_pos.mpr H) ha
  linarith [mul_nonneg h hb.le]

private lemma exists_blend {x y : ℝ} (h : x < y) (f g : IncreasingDiffeomorph)
    (hon : ∀ t ∈ Icc x y, f t ≤ g t) :
    ∃ v : IncreasingDiffeomorph, (∀ t ≤ x, v t = f t) ∧ ∀ t, y ≤ t → v t = g t := by
  let K := cutoff x y
  have hc : ContDiff ℝ ∞ K := cutoff_smooth _ _
  have hm : Monotone K := Real.smoothTransition.monotone.comp
    (f := fun t => (t-x)/(y-x)) (by intro a b he; dsimp; gcongr)
  let Z (t : ℝ) := (1-K t)*f t + K t*g t
  have Hz : ContDiff ℝ ∞ Z := ((contDiff_const.sub hc).mul f.smooth).add (hc.mul g.smooth)
  have left : ∀ t ≤ x, Z t = f t := by
    intro t ht
    have he : K t = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht) (sub_nonneg.mpr h.le))
    simp [Z, he]
  have right : ∀ t, y ≤ t → Z t = g t := by
    intro t ht
    have he : K t = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (sub_pos.mpr h)]; linarith)
    simp [Z, he]
  have pos t : 0 < deriv Z t := by
    rcases lt_or_ge t x with he|he
    · have he' : Z =ᶠ[𝓝 t] f := (gt_mem_nhds he).mono fun _ hx => left _ (le_of_lt hx)
      rw [he'.deriv_eq]; exact f.deriv_pos _
    rcases lt_or_ge y t with hv|hv
    · have he' : Z =ᶠ[𝓝 t] g := (lt_mem_nhds hv).mono fun _ hx => right _ (le_of_lt hx)
      rw [he'.deriv_eq]; exact g.deriv_pos _
    have ht := hon t ⟨he, hv⟩
    have hK := (hc.differentiable (by simp) t).hasDerivAt
    rw [show deriv Z t = _ from (((hK.const_sub 1).mul (f.hasDerivAt t)).add
          (hK.mul (g.hasDerivAt t))).deriv]
    convert convex_calc (u := K t) ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      (f.deriv_pos t) (g.deriv_pos t) (mul_nonneg (hm.deriv_nonneg (x := t)) (sub_nonneg.mpr ht)) using 1
    ring
  obtain ⟨v, hv⟩ := of_pos pos Hz (surjective_of_tails Hz.continuous left right)
  refine ⟨v, fun t h => ?_, fun t h => ?_⟩
  · rw [hv]; exact left _ h
  rw [hv]; exact right _ h

/-- Interpolate keeping prescribed values on rays. -/
theorem splice {f g : IncreasingDiffeomorph} {x y : ℝ} (h : x < y) (he : f x < g y) :
    ∃ v : IncreasingDiffeomorph, (∀ t ≤ x, v t = f t) ∧ ∀ t, y ≤ t → v t = g t := by
  obtain ⟨a, hl, ht⟩ := exists_between he
  obtain ⟨b, hab, hb⟩ := exists_between ht
  let c := (b-a)/(y-x)
  let p : ℝ → ℝ := fun t => a+c*(t-x)
  have hc : 0 < c := div_pos (sub_pos.mpr hab) (sub_pos.mpr h)
  have H (w) : HasDerivAt p c w := by
    have he : HasDerivAt p (c*1) w := ((((hasDerivAt_id w).sub_const x).const_mul c).const_add a)
    rwa [mul_one] at he
  obtain ⟨F, hF⟩ := of_pos (k := p) (fun x => (H x).deriv.symm ▸ hc)
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    (show Surjective p by intro z; exact ⟨(z-a)/c+x, by dsimp only [p]; field_simp; ring⟩)
  have hf : f x < F x := by simp [hF,p,hl]
  have hg : F y < g y := by rw [hF]; dsimp only [p,c]; rw [div_mul_cancel₀ _ (sub_pos.mpr h).ne']; linarith
  have hu := isOpen_lt f.smooth.continuous F.smooth.continuous
  have hv := isOpen_lt F.smooth.continuous g.smooth.continuous
  obtain ⟨v, hp, hq⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hf)
  obtain ⟨w, hw, hr⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds hg)
  obtain ⟨t, ta, tb⟩ := exists_between (lt_min (show x < x+v by linarith) h)
  rw [lt_min_iff] at tb
  obtain ⟨u, ua, ub⟩ := exists_between (max_lt tb.2 (show y-w < y by linarith))
  rw [max_lt_iff] at ua
  obtain ⟨f', ha, hb'⟩ := exists_blend ta f F fun z hz => by
    obtain ⟨hz, hz'⟩ := hz
    apply le_of_lt; apply hq
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [tb.1]
  obtain ⟨g', hV, hG⟩ := exists_blend ub f' g fun z ⟨hz, hz'⟩ => by
    rw [hb' _ (le_trans ua.1.le hz)]
    apply le_of_lt; apply hr
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ua.2]
  exact ⟨g', fun z h => (hV z ((h.trans ta.le).trans ua.1.le)).trans (ha z h), hG⟩

end Splicing

private abbrev transition (s : ℝ) := Real.smoothTransition s

private def interpolate (s : ℝ) (x : ℝ) := (1-transition s)*x + transition s * f x

private lemma hasDerivAt_interpolate (x s) :
    HasDerivAt (interpolate f s) ((1-transition s)*1 + transition s * deriv f x) x :=
  ((hasDerivAt_id _).const_mul _).add ((f.hasDerivAt _).const_mul _)

private lemma deriv_interpolate_pos (x s) : 0 < deriv (interpolate f s) x := by
  rw [(hasDerivAt_interpolate f x s).deriv]
  rw [← add_zero ((1-transition s)*1+transition s*deriv f x)]
  exact convex_calc ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ zero_lt_one
    (f.deriv_pos x) le_rfl

private lemma interpolate_fixed {x} (h : f x = x) s : interpolate f s x = x := by
  unfold interpolate; rw [h]; ring

private lemma bijective_interpolate (s : ℝ) {L U} (off : ∀ x ∉ Icc L U, f x = x) :
    Bijective (interpolate f s) := by
  have ht (x) := deriv_interpolate_pos f x s
  refine ⟨(strictMono_of_deriv_pos ht).injective, surjective_of_tails
    (l := identity) (u := identity) (L := L-1) (U := U+1)
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_interpolate f x s).continuousAt) ?_ ?_⟩
  · intro x hx; exact interpolate_fixed f (off x (fun hh => by linarith [hh.1])) s
  intro x hx; exact interpolate_fixed f (off x (fun hh => by linarith [hh.2])) s

private def interpolationGraph (p : ℝ × ℝ) : ℝ × ℝ := (p.1, interpolate f p.1 p.2)

private lemma contDiff_interpolationGraph : ContDiff ℝ ∞ (interpolationGraph f) := by
  have hj : ContDiff ℝ ∞ (fun p : ℝ×ℝ => transition p.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact contDiff_fst.prodMk (((contDiff_const.sub hj).mul contDiff_snd).add
      (hj.mul (f.smooth.comp contDiff_snd)))

private lemma hasInvertibleFDerivAt_graph (p : ℝ × ℝ) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, HasFDerivAt (interpolationGraph f) A.toContinuousLinearMap p := by
  let F := interpolationGraph f
  let A := fderiv ℝ F p
  have h : HasFDerivAt F A p :=
    ((contDiff_interpolationGraph f).differentiable (by simp) p).hasFDerivAt
  have he : Prod.fst ∘ F = Prod.fst := rfl
  have h1 : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp A = ContinuousLinearMap.fst ℝ ℝ ℝ := by
    have hh := hasFDerivAt_fst.comp p h
    rw [he] at hh; exact hh.unique hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : ℝ => (p.1, x)) (ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 :=
    (hasFDerivAt_const ..).prodMk (hasFDerivAt_id _)
  let k := deriv (interpolate f p.1) p.2
  have hk : 0 < k := deriv_interpolate_pos f p.2 p.1
  have h3 : (A (0, 1)).2 = k := by
    have H := ((hasFDerivAt_snd.comp p h).comp p.2 h2).fderiv
    change _ = (fderiv ℝ (interpolate f p.1) p.2) 1
    exact DFunLike.congr_fun H.symm 1
  have hi : Injective A := by
    apply (injective_iff_map_eq_zero ..).2
    rintro ⟨x, y⟩ wh
    have H : x = 0 := by
      have hr := DFunLike.congr_fun h1 (x, y)
      rw [ContinuousLinearMap.comp_apply, wh] at hr
      exact hr.symm
    subst x
    have HG := congrArg Prod.snd (A.map_smul y (0, 1))
    change (A (_*0, y*1)).2 = y * (A (0, 1)).2 at HG
    rw [mul_zero, mul_one, h3, wh] at HG
    exact Prod.ext rfl ((mul_eq_zero.mp HG.symm).resolve_right hk.ne')
  let g := LinearEquiv.ofInjectiveEndo A.toLinearMap hi
  exact ⟨g.toContinuousLinearEquiv, h⟩

-- Use the same path in `Family` (and both forward and inverse are jointly smooth).
theorem exists_supported_isotopy (L U) (h : ∀ x ∉ Icc L U, f x = x) :
    ∃ g : Family ℝ (Icc L U), g.step 1 = f.map := by
  have hh : Bijective (interpolationGraph f) := by
    constructor
    · rintro ⟨x, y⟩ ⟨z, w⟩ e; obtain rfl : x = z := congrArg Prod.fst e
      exact Prod.ext rfl ((bijective_interpolate f _ h).1 (congrArg Prod.snd e))
    rintro ⟨p, s⟩; obtain ⟨x, hx⟩ := (bijective_interpolate f p h).2 s
    exact ⟨(p, x), Prod.ext rfl hx⟩
  choose c hc using f.hasInvertibleFDerivAt_graph
  let F :=
    (Equiv.ofBijective _ hh).toHomeomorphOfContinuousOpen f.contDiff_interpolationGraph.continuous
    (isOpenMap_of_hasStrictFDerivAt_equiv fun x => f.contDiff_interpolationGraph.contDiffAt.hasStrictFDerivAt' (hc x) (by simp))
  have HF :=
    F.contDiff_symm (fun x => hc x) (show ContDiff ℝ ∞ F from f.contDiff_interpolationGraph)
  have h1 (s x : ℝ) : (F.symm (s, x)).1 = s := congrArg Prod.fst (F.apply_symm_apply (s, x))
  let q (s : ℝ) : ℝ ≃ₘ[ℝ] ℝ := {
    toFun := fun x => (F (s, x)).2
    invFun := fun x => (F.symm (s, x)).2
    left_inv := by
      intro x; exact congrArg Prod.snd (F.symm_apply_apply (s, x))
    right_inv := by
      intro x; dsimp only; rw [show (s, (F.symm (s, x)).2) = F.symm (s, x) from Prod.ext (h1 s x).symm rfl]
      exact congrArg Prod.snd (F.apply_symm_apply (s, x))
    contMDiff_toFun := (contDiff_snd.comp (f.contDiff_interpolationGraph.comp (contDiff_const.prodMk contDiff_id))).contMDiff
    contMDiff_invFun := (contDiff_snd.comp (HF.comp (contDiff_const.prodMk contDiff_id))).contMDiff }
  refine ⟨⟨q, ?_, fun t x hx => interpolate_fixed f (h x hx) t, ?_, ?_⟩, ?_⟩
  · ext x : 1; change (1-transition 0)*x+_ = x
    change (1-transition 0)*x+transition 0 * f x = x; simp [transition]
  · change ContMDiff _ _ _ (fun p : ℝ × ℝ => (F p).2)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact (contDiff_snd.comp f.contDiff_interpolationGraph).contMDiff
  · change ContMDiff _ _ _ (Prod.snd ∘ F.symm)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact (contDiff_snd.comp HF).contMDiff
  ext x : 1
  change (1-transition 1)*x+transition 1*f x = _; simp [transition]

end IncreasingDiffeomorph

end

end OAI.Geometry.Manifold.SupportedIsotopy.RealLine

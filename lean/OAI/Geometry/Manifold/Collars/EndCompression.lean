import OAI.Geometry.Manifold.Collars.AnnulusAttachments
import OAI.Geometry.Manifold.Collars.IntersectingCuts

/-!
Depth profiles and collars compress the ends of a page away from the middle cut.
-/

/-! ## Reparameterizing page collars -/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

open ExoticSphere.Pages.PlanarCurves Surface Skein.FramedFamily TopologicalSpace

structure DepthProfile where
  profile : IncreasingDiffeo
  edge : 0 ≤ profile 0
  deep : ∃ r : ℝ, r < 4 ∧ ∀ d, r ≤ d → profile d = d

namespace DepthProfile

/-- Raw collar depth. -/
def length : Opens ℝ := ⟨Ioo 0 4, isOpen_Ioo⟩

abbrev axis : OpenManifold 1 := R.restrict length

variable (p : DepthProfile)

lemma four : p.profile 4 = 4 := by
  obtain ⟨_, k, e⟩ := p.deep
  exact e 4 k.le

lemma move_axis (t : ℝ) {d : ℝ} (h : d ∈ length) :
    ProfileIsotopy.atTime p.profile t d ∈ length :=
  ProfileIsotopy.interval p.profile p.edge p.four.le t h

def isotopy : Isotopy axis :=
  (ProfileIsotopy.isotopy p.profile).via (SmoothStructure.localDiffeoAt_inclusion length)
    Subtype.val_injective
    (fun t d => ⟨_, p.move_axis t d.prop⟩) (fun _ _ => rfl)

private lemma thick_exists :
    ∃ q : DepthProfile, ∀ d : ℝ, d ≤ 1 → q.profile d = 3+d/4 := by
  let a := IncreasingDiffeo.affine (1/4) 3 (by norm_num)
  obtain ⟨b, l, u⟩ := a.splice' IncreasingDiffeo.refl (show (1 : ℝ) < 7/2 by norm_num)
    (show (1/4 : ℝ)*1+3 < 7/2 by norm_num)
  have z : 0 ≤ b 0 := by
    rw [l _ (by norm_num)]; change 0 ≤ (1/4 : ℝ)*0+3; norm_num
  refine ⟨⟨b, z, ⟨_, by norm_num, u⟩⟩, fun d h => (l d h).trans ?_⟩
  change 1/4*d+3 = _; ring

def thick := thick_exists.choose

lemma thick_one {d} (h : d ≤ 1) : thick.profile d = 3+d/4 :=
  thick_exists.choose_spec d h

lemma thick_zero : thick.profile 0 = 3 := by rw [thick_one (by norm_num)]; ring

private lemma thin_exists :
    ∃ q : DepthProfile, ∀ d : ℝ, d ≤ 3 → q.profile d = d/2 := by
  let a := IncreasingDiffeo.affine (1/2) 0 (by norm_num)
  obtain ⟨b, l, u⟩ := a.splice' IncreasingDiffeo.refl (show (3 : ℝ) < 7/2 by norm_num)
    (show (1/2 : ℝ)*3+0 < 7/2 by norm_num)
  have z : 0 ≤ b 0 := by
    rw [l _ (by norm_num)]; change 0 ≤ (1/2 : ℝ)*0+0; norm_num
  refine ⟨⟨b, z, ⟨_, by norm_num, u⟩⟩, fun d h => (l d h).trans ?_⟩
  change 1/2*d+0 = _; ring

def thin := thin_exists.choose

lemma thin_three {d} (h : d ≤ 3) : thin.profile d = d/2 :=
  thin_exists.choose_spec d h

lemma thin_le (t) {d : ℝ} (h₀ : 0 < d) (h : d ≤ 3) :
    ProfileIsotopy.atTime thin.profile t d ≤ d :=
  ProfileIsotopy.convex thin.profile (convex_Iic d) t (le_refl d) (show thin.profile d ≤ d by
    rw [thin_three h]; linarith)

end DepthProfile

namespace ThreeEnds
variable {n : ℕ} (T : ThreeEnds n)
open DepthProfile

abbrev endCircle : OpenManifold 1 := DiscreteProduct.manifold (Fin 3) smoothCircle

abbrev collar : OpenManifold 2 := endCircle.prod axis

private lemma width {d} (h : d ∈ length) : d ∈ Ioc (0 : ℝ) 8 :=
  ⟨h.1, h.2.le.trans (by norm_num)⟩

def endChart (x : collar.X) : (page n).X := cuff (T.endIndex x.1.1) (x.1.2, x.2.val)

lemma endChart_localDiffeo : collar.atlas.LocalDiffeo (page n).atlas T.endChart := by
  rintro ⟨⟨i, θ⟩, d⟩
  apply SmoothStructure.LocalDiffeoAt.cancel_right (LocalDiffeoAt.prod (A := smoothCircle)
      (B := endCircle)
    (DiscreteProduct.includeFiber_local smoothCircle.atlas i θ) (localDiffeoAt_id (A := axis) (x := d)))
  change LocalDiffeoAt (smoothCircle.prod axis) (page n).toOpenManifold (cuff (T.endIndex i) ∘
      Prod.map id Subtype.val) _
  exact LocalDiffeoAt.comp (B := smoothCircle.prod R) (positiveAt_cuff T.numEnds_le_three
      (T.endIndex i) (width d.prop)).regular
    (localDiffeoAt_id.prod (SmoothStructure.localDiffeoAt_inclusion length d))

lemma endChart_injective : Injective T.endChart := by
  intro x y e
  obtain ⟨j, d⟩ := cuff_inj T.numEnds_le_three (width x.2.prop) (width y.2.prop) e
  exact Prod.ext (Prod.ext (T.distinct j) (congrArg Prod.fst d))
    (Subtype.ext (congrArg Prod.snd d))

lemma depth_endChart (x) : T.minDepth (T.endChart x) = x.2.val :=
  T.minDepth_cuff x.1.1 (width x.2.prop)

lemma endChart_iff (y) : y ∈ range T.endChart ↔ T.minDepth y < 4 := by
  constructor
  · rintro ⟨x, rfl⟩; rw [T.depth_endChart]; exact x.2.prop.2
  intro h
  obtain ⟨i, θ, e⟩ := T.found (h.le.trans (by norm_num))
  exact ⟨((i, θ), ⟨_, T.minDepth_pos y, h⟩), e⟩

private lemma closed_endChart {d : ℝ} (h : d < 4) :
    IsClosed (T.endChart '' {x | d ≥ x.2.val}) := by
  convert isClosed_le T.minDepth_continuous (continuous_const (y := d)) using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (T.depth_endChart x).le.trans hx
  intro (hy : T.minDepth y ≤ d)
  obtain ⟨x, rfl⟩ := (T.endChart_iff y).mpr (hy.trans_lt h)
  exact ⟨x, (T.depth_endChart x).ge.trans hy, rfl⟩

variable (p : DepthProfile)

/-- Reparameterize all three collars. -/
def deformEnds : Isotopy (page n).toOpenManifold :=
  ((Isotopy.constant endCircle).prod p.isotopy).extend T.endChart_localDiffeo T.endChart_injective
    (by
    obtain ⟨r, k, e⟩ := p.deep
    exact ⟨_, T.closed_endChart k, fun t x hx => Prod.ext rfl
      (Subtype.ext (ProfileIsotopy.fixed _ _ (e _ (le_of_not_ge hx))))⟩)

lemma deformEnds_endChart (t x) :
    (T.deformEnds p).f t (T.endChart x) = T.endChart (x.1, p.isotopy.f t x.2) :=
  Isotopy.in_extend ..

lemma deformEnds_closedDeepInclusion (t) {y} (h : 4 ≤ T.minDepth y) :
    (T.deformEnds p).f t y = y :=
  Isotopy.outward_extend _ _ _ _ t ((T.endChart_iff y).not.mpr (not_lt.mpr h))

lemma deformEnds_minDepth (t y) :
    T.minDepth ((T.deformEnds p).f t y) = ProfileIsotopy.atTime p.profile t (T.minDepth y) := by
  by_cases h : T.minDepth y < 4
  · obtain ⟨x, rfl⟩ := (T.endChart_iff y).mpr h
    rw [T.deformEnds_endChart, T.depth_endChart, T.depth_endChart]
    rfl
  rw [T.deformEnds_closedDeepInclusion _ _ (le_of_not_gt h)]
  obtain ⟨r, k, e⟩ := p.deep
  exact (ProfileIsotopy.fixed _ _ (e _ (k.le.trans (le_of_not_gt h)))).symm

lemma deformEnds_cuff (t i θ) {d} (hd : d ∈ length) :
    (T.deformEnds p).f t (cuff (T.endIndex i) (θ, d)) =
      cuff (T.endIndex i) (θ, ProfileIsotopy.atTime p.profile t d) :=
  T.deformEnds_endChart p t ((i, θ), ⟨_, hd⟩)

lemma deformEnds_range (y) :
    y ∈ range ((T.deformEnds p).f 1) ↔ p.profile 0 < T.minDepth y := by
  constructor
  · rintro ⟨x, rfl⟩; rw [T.deformEnds_minDepth, ProfileIsotopy.finish]
    exact p.profile.strict (T.minDepth_pos x)
  intro h
  by_cases k : 4 ≤ T.minDepth y
  · exact ⟨_, T.deformEnds_closedDeepInclusion _ _ k⟩
  obtain ⟨i, θ, e⟩ := T.found ((lt_of_not_ge k).le.trans (by norm_num))
  obtain ⟨d, ed⟩ := p.profile.onto (T.minDepth y)
  have hd : d ∈ length :=
    ⟨p.profile.strict.lt_iff_lt.mp (by rwa [ed]),
      p.profile.strict.lt_iff_lt.mp (by rw [ed,p.four]; exact lt_of_not_ge k)⟩
  refine ⟨cuff (T.endIndex i) (θ, d), ?_⟩
  rw [T.deformEnds_cuff _ _ _ _ hd, ProfileIsotopy.finish, ed, e]

def inset : OrientedEmbedding (page n) (page n) :=
  (T.deformEnds thick).place 1

lemma inset_iff (y) : y ∈ range T.inset.f ↔ 3 < T.minDepth y := by
  simpa only [thick_zero] using! T.deformEnds_range thick y

lemma inset_isotopic :
    Isotopic (OrientedEmbedding.refl _) (sweep T.inset) := by
  let f : Isotopy (slab (page n)).toOpenManifold :=
    (T.deformEnds thick).prod (Isotopy.constant openBand)
  exact ⟨f.place, OrientedEmbedding.ext_fun f.start, OrientedEmbedding.ext_fun rfl, f.sm⟩

lemma inset_endCollar (x) :
    (sweep T.inset).f (T.endCollar.innerCollar x) =
      T.send (x.1, 3+x.2.val/4) := by
  refine Prod.ext ?_ rfl
  have k : x.2.val ∈ length :=
    ⟨x.2.prop.1, x.2.prop.2.trans (by norm_num)⟩
  change (T.deformEnds thick).f 1 (cuff _ (_, x.2.val)) = cuff _ _
  rw [T.deformEnds_cuff _ _ _ _ k, ProfileIsotopy.finish, thick_one x.2.prop.2.le]
  rfl

structure PreservesEnds (g : OrientedEmbedding (page n) (page n)) : Prop where
  shallow (x) : min (T.minDepth (g.f x)) 4 = min (T.minDepth x) 4
  commute (p : DepthProfile) (t x) : g.f ((T.deformEnds p).f t x) = (T.deformEnds p).f t (g.f x)

lemma preservesEnds_of_cuffs (g : OrientedEmbedding (page n) (page n))
    (invol : Involutive g.f)
    (h : ∀ i θ, ∃ j ψ, ∀ d ∈ length,
      g.f (cuff (T.endIndex i) (θ, d)) = cuff (T.endIndex j) (ψ, d)) :
    T.PreservesEnds g := by
  have s x (k : T.minDepth x < 4) : T.minDepth (g.f x) = T.minDepth x := by
    obtain ⟨i, θ, e⟩ := T.found (k.le.trans (by norm_num))
    obtain ⟨j, ψ, r⟩ := h i θ
    have hd : T.minDepth x ∈ length := ⟨T.minDepth_pos x, k⟩
    rw [← congrArg g.f e, r _ hd, T.minDepth_cuff _ (width hd)]
  have d x (k : 4 ≤ T.minDepth x) : 4 ≤ T.minDepth (g.f x) := by
    by_contra! a
    have b := s _ a
    rw [invol x] at b
    exact (k.trans b.le).not_gt a
  constructor
  · intro x
    rcases lt_or_ge (T.minDepth x) 4 with k|k
    · rw [s x k]
    rw [min_eq_right k, min_eq_right (d x k)]
  · intro q t x
    rcases lt_or_ge (T.minDepth x) 4 with k|k
    · obtain ⟨⟨⟨i, θ⟩, r⟩, rfl⟩ := (T.endChart_iff x).mpr k
      obtain ⟨j, ψ, e⟩ := h i θ
      simp only [endChart]
      rw [T.deformEnds_cuff _ _ _ _ r.prop, e _ r.prop,
        T.deformEnds_cuff _ _ _ _ r.prop, e _ (q.move_axis t r.prop)]
    rw [T.deformEnds_closedDeepInclusion _ _ k, T.deformEnds_closedDeepInclusion _ _ (d x k)]

end ThreeEnds

end

end OAI.Geometry.Manifold.Collars.InteriorCuts

/-! If a page slab is placed in a hall with the depth-≥2 part closed, cut at depth 3. -/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

open ExoticSphere.Pages.PlanarCurves TopologicalSpace

lemma closed_piece {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (e : IsInducing f) {U V : Set A} (h : IsClosed (f '' U))
    (k : IsClosed V) (d : V ⊆ U) :
    IsClosed (f '' V) := by
  obtain ⟨_, c, rfl⟩ := e.isClosed_iff.mp k
  rw [← inter_eq_self_of_subset_right d, image_inter_preimage]
  exact h.inter c

variable {n : ℕ} (T : ThreeEnds n) {M : OrientedManifold 3}

namespace ThreeEnds

abbrev pageCylinder (n : ℕ) := slab (page n)

private def bandDepth (w : Band) := 3+w.val/4

private lemma bandDepth_ok (w) : bandDepth w ∈ Ioc (0 : ℝ) 8 := by
  unfold bandDepth
  constructor <;> linarith [w.prop.1, w.prop.2]

def collarAtDepth : OrientedEmbedding (slab threeAnnuli) (pageCylinder n) where
  f p := T.send (p.1, bandDepth p.2)
  preservesOrientation := by
    rw [slab_dir]
    have k :
        Orientation.PreservesOrientation Orientation.bandOrientation Orientation.realOrientation
          bandDepth :=
      Orientation.positive_band_val.comp
        (Orientation.positive_real (f := fun t => 3+t/4) (by fun_prop) (by intro; norm_num))
    exact Orientation.positive_of fun p => (((Orientation.PreservesOrientation.identity _).prod
          k).pointwise p).comp
      (T.send_pos (bandDepth_ok p.2))
  inj := by
    intro p q e
    obtain ⟨a, w⟩ := Prod.mk.inj (T.send_injective (bandDepth_ok p.2) (bandDepth_ok q.2) e)
    exact Prod.ext a (Subtype.ext (by linarith))

lemma minDepth_collarAtDepth (p) : T.minDepth (T.collarAtDepth.f p).1 = 3+p.2.val/4 :=
  T.minDepth_send (bandDepth_ok _)

lemma collarAtDepth_find (y : (pageCylinder n).X) (w : Band)
    (e : T.minDepth y.1 = 3+w.val/4) :
    ∃ x, T.collarAtDepth.f (x, w) = y := by
  have h : T.minDepth y.1 ≤ 8 := e.le.trans (bandDepth_ok w).2
  obtain ⟨x, k⟩ := T.attain (x := y) h
  rw [e] at k
  exact ⟨x, k⟩

def ClosedDeepInclusion (j : OrientedEmbedding (pageCylinder n) M) : Prop :=
  IsClosed (j.f '' {p | 2 ≤ T.minDepth p.1})

variable {T} {j : OrientedEmbedding (pageCylinder n) M}

namespace ClosedDeepInclusion
variable (h : T.ClosedDeepInclusion j)
include h

lemma closed (S : Set (pageCylinder n).X) (c : IsClosed S) (d : ∀ p ∈ S, 2 ≤ T.minDepth p.1) :
    IsClosed (j.f '' S) :=
  closed_piece j.embedding.isInducing h c d

def band : OrientedBicollar threeAnnuli M where
  band := T.collarAtDepth.comp j
  proper d := by
    let t (y : (pageCylinder n).X) := 4*(T.minDepth y.1 - 3)
    have e : T.collarAtDepth.f '' {p | |p.2.val| ≤ d.val} = {y | |t y| ≤ d.val} := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        have : t (T.collarAtDepth.f p) = p.2.val := by
          unfold t; rw [T.minDepth_collarAtDepth]; ring
        rw [mem_ofPred_eq, this]; exact hp
      intro (hy : |t y| ≤ d.val)
      obtain ⟨x, k⟩ := T.collarAtDepth_find y ⟨t y, abs_lt.mp (hy.trans_lt d.prop.2)⟩ (by
        change T.minDepth y.1 = 3+t y/4
        unfold t; ring)
      exact ⟨_, hy, k⟩
    simp only [OrientedEmbedding.comp, image_comp, e]
    exact h.closed _ (isClosed_le
      (continuous_const.mul ((T.minDepth_continuous.comp continuous_fst).sub continuous_const)).abs
      continuous_const) (by
        intro y hy
        have a := abs_le.mp (show |4*(T.minDepth y.1 - 3)| ≤ d.val from hy)
        linarith [d.prop.2])

def boundaryAttachment : Opens M.X :=
  ⟨(j.f '' {p | 3 ≤ T.minDepth p.1})ᶜ,
    (h.closed _ (isClosed_le continuous_const (T.minDepth_continuous.comp continuous_fst))
      (fun _ hp => le_trans (by norm_num : (2:ℝ) ≤ 3) hp)).isOpen_compl⟩

abbrev attachmentInterior := openPart M h.boundaryAttachment

abbrev west := openInclusion M h.boundaryAttachment

abbrev east (_ : T.ClosedDeepInclusion j) := (sweep T.inset).comp j

lemma west_iff (y) :
    y ∈ range h.west.f ↔ y ∉ j.f '' {p | 3 ≤ T.minDepth p.1} := by
  erw [Subtype.range_val]; rfl

lemma east_iff (y) :
    y ∈ range h.east.f ↔ y ∈ j.f '' {p | 3 < T.minDepth p.1} := by
  have e : range (sweep T.inset).f = {p | 3 < T.minDepth p.1} := by
    ext p
    rw [mem_ofPred_eq, ← T.inset_iff]
    exact ⟨fun ⟨q, k⟩ => ⟨q.1, congrArg Prod.fst k⟩,
      fun ⟨x, k⟩ => ⟨(x, p.2), Prod.ext k rfl⟩⟩
  simp only [east, OrientedEmbedding.comp, range_comp, e]

lemma center_iff (y) :
    y ∈ range h.band.midsection ↔ y ∈ j.f '' {p | T.minDepth p.1 = 3} := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨T.collarAtDepth.f (x, 0), (T.minDepth_collarAtDepth _).trans (by
      change 3 + (0 : ℝ)/4 = _; ring), rfl⟩
  rintro ⟨p, hp, rfl⟩
  obtain ⟨x, k⟩ := T.collarAtDepth_find p 0 ((show T.minDepth p.1 = 3 from hp).trans
    (by change 3 = 3+(0:ℝ)/4; ring))
  exact ⟨x, congrArg j.f k⟩

lemma cover :
    range h.west.f ∪ range h.east.f = (range h.band.midsection)ᶜ := by
  ext y
  rw [mem_union, h.west_iff, h.east_iff, mem_compl_iff, h.center_iff]
  by_cases k : y ∈ range j.f
  · obtain ⟨p, rfl⟩ := k
    rw [j.inj.mem_set_image, j.inj.mem_set_image, j.inj.mem_set_image]
    simp only [mem_ofPred_eq, not_le, ← ne_iff_lt_or_gt, Ne]
  exact iff_of_true (.inl (fun a => k (image_subset_range _ _ a)))
    (fun a => k (image_subset_range _ _ a))

lemma disj : Disjoint (range h.west.f) (range h.east.f) := by
  rw [disjoint_left]
  intro y w e
  apply (h.west_iff y).mp w
  obtain ⟨p, hp, k⟩ := (h.east_iff y).mp e
  exact ⟨p, (show 3 < T.minDepth p.1 from hp).le, k⟩

lemma lower (x) : h.band.band.f (negativeSide x) ∈ range h.west.f := by
  rw [h.west_iff]
  change j.f (T.collarAtDepth.f (negativeSide x)) ∉ _
  rw [j.inj.mem_set_image, mem_ofPred_eq, T.minDepth_collarAtDepth]
  change ¬ 3 ≤ 3 + -x.2.val/4
  linarith [x.2.prop.1]

def separatingCut : SeparatingCut threeAnnuli M h.attachmentInterior (pageCylinder n) where
  toOrientedBicollar := h.band
  west := h.west
  east := h.east
  cover := h.cover
  disj := h.disj
  openCollarW := h.band.side h.west (by rw [← h.cover]; exact subset_union_left)
    h.band.negativeCollar h.lower
  meetW _ := h.band.side_innerCollar ..
  openCollarE := T.endCollar
  meetE x := congrArg j.f (T.inset_endCollar x)

end ClosedDeepInclusion
end ThreeEnds

end

end OAI.Geometry.Manifold.Collars.InteriorCuts

/-! ## The arch and its `SplitCylinder` -/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

open ExoticSphere.Pages.PlanarCurves TopologicalSpace

variable {n : ℕ}

section
open Skein.FramedFamily
open scoped ContDiff

def Isotopy.retime {A : OpenManifold n} (p : Isotopy A)
    (t : ℝ → ℝ) (z : t 0 = 0) (sm : ContDiff ℝ ∞ t) : Isotopy A where
  f u := p.f (t u)
  start := by rw [z,p.start]
  inj _ := p.inj _
  regular := fun ⟨u, x⟩ =>
    ((p.smoothAt _).comp (((smoothAt_of_global (A := R) (B := R) sm.contMDiff _).comp smoothAt_fst).pair
      smoothAt_snd)).localDiffeoAt_over (p.localDiffeoAt (t u) x)

end

open Crossing

namespace ThreeEnds
variable (T : ThreeEnds n)

def endRegion : Opens (pageCylinder n).X :=
  ⟨{y | 1/3 < |y.2.val| ∨ T.minDepth y.1 < 2},
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd).abs).union
      (isOpen_lt (T.minDepth_continuous.comp continuous_fst) continuous_const)⟩

abbrev openEnds := openPart _ T.endRegion

abbrev into := openInclusion _ T.endRegion

lemma region (p : T.openEnds.X) :
    1/3 < |p.val.2.val| ∨ T.minDepth p.val.1 < 2 := p.prop

lemma contains_pair (x) : (xu (page n)).f x ∈ range T.into.f :=
  ⟨⟨_, .inl ((xu_iff _).mp (mem_range_self x))⟩, rfl⟩

def cross : OrientedEmbedding (pair (page n)) T.openEnds :=
  pull _ _ T.contains_pair

lemma cross_into : T.cross.comp T.into = xu _ :=
  pull_then ..

lemma cross_iff (p : T.openEnds.X) :
    p ∈ range T.cross.f ↔ 1/3 < |p.val.2.val| := by
  rw [← xu_iff, ← T.cross_into]
  simp only [OrientedEmbedding.comp, range_comp]
  exact T.into.inj.mem_set_image.symm

abbrev a := (ax (page n)).comp T.cross

abbrev b := (bx (page n)).comp T.cross

lemma a_val (y) : (T.a.f y).val = (west (page n)).f y :=
  congrArg (fun j => j.f ((ax (page n)).f y)) T.cross_into

lemma b_val (y) : (T.b.f y).val = (east (OrientedEmbedding.refl (page n))).f y :=
  (congrArg (fun j => j.f ((bx (page n)).f y)) T.cross_into).trans (ub y)

lemma bpart (p : T.openEnds.X) (d : ℝ) :
    p ∈ T.b.f '' {y | d ≤ T.minDepth y.1} ↔
      1/3 < p.val.2.val ∧ d ≤ T.minDepth p.val.1 := by
  constructor
  · rintro ⟨y, k, rfl⟩
    rw [T.b_val]
    exact ⟨hi_gt _, k⟩
  rintro ⟨k, h⟩
  obtain ⟨y, e⟩ := (east_iff (OrientedEmbedding.refl (page n)) surjective_id p.val).mpr k
  rw [← e] at h
  exact ⟨y, h, Subtype.ext ((T.b_val y).trans e)⟩

lemma closedDeepInclusion : T.ClosedDeepInclusion T.b := by
  have k : IsClosed {p : (pageCylinder n).X | 1/3 ≤ p.2.val ∧ 2 ≤ T.minDepth p.1} :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le continuous_const (T.minDepth_continuous.comp continuous_fst))
  unfold ClosedDeepInclusion
  convert k.preimage T.into.embedding.continuous using 1
  ext p
  rw [T.bpart]
  refine ⟨fun ⟨k, h⟩ => ⟨k.le, h⟩, ?_⟩
  change _ ∧ _ → _
  rintro ⟨k, h⟩
  change 1/3 ≤ p.val.2.val at k
  have q := (T.region p).resolve_right (not_lt.mpr h)
  rw [abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/3).trans k)] at q
  exact ⟨q, h⟩

abbrev leftAttachmentInterior := T.closedDeepInclusion.attachmentInterior

abbrev leftEmbedding : OrientedEmbedding T.leftAttachmentInterior (pageCylinder n) :=
  T.closedDeepInclusion.west.comp T.into

lemma leftEmbedding_iff (y) :
    y ∈ range T.leftEmbedding.f ↔
      y.2.val < -(1/3) ∨ T.minDepth y.1 < 2 ∨ (1/3 < y.2.val ∧ T.minDepth y.1 < 3) := by
  have k (p : T.openEnds.X) :
      p.val ∈ range T.leftEmbedding.f ↔ (1/3 < p.val.2.val → T.minDepth p.val.1 < 3) := by
    simp only [leftEmbedding, OrientedEmbedding.comp, range_comp]
    change T.into.f p ∈ _ ↔ _
    rw [T.into.inj.mem_set_image, T.closedDeepInclusion.west_iff, T.bpart, not_and, not_le]
  constructor
  · rintro ⟨x, rfl⟩
    let p := T.closedDeepInclusion.west.f x
    rcases T.region p with q|q
    · rcases (thirds_or _).mp q with v|v
      · exact .inr (.inr ⟨v, (k p).mp ⟨x, rfl⟩ v⟩)
      exact .inl v
    exact .inr (.inl q)
  · rintro (h|h|⟨h,v⟩)
    · exact (k ⟨y, .inl ((thirds_or _).mpr (.inr h))⟩).mpr
        (fun hh => by exfalso; change 1/3 < y.2.val at hh; linarith)
    · exact (k ⟨y, .inr h⟩).mpr (fun _ => h.trans (by norm_num))
    · exact (k ⟨y, .inl ((thirds_or _).mpr (.inl h))⟩).mpr (fun _ => v)

def head : OrientedEmbedding (pageCylinder n) T.leftAttachmentInterior :=
  pull (west _) T.leftEmbedding (fun _ =>
    (T.leftEmbedding_iff _).mpr (.inl (lo_lt _)))

lemma head_leftEmbedding : T.head.comp T.leftEmbedding = west _ :=
  pull_then ..

lemma head_iff (x) :
    x ∈ range T.head.f ↔ (T.leftEmbedding.f x).2.val < -(1/3) := by
  rw [← west_iff, ← T.head_leftEmbedding]
  change _ ↔ _ ∈ range (T.leftEmbedding.f ∘ _)
  rw [range_comp, T.leftEmbedding.inj.mem_set_image]

namespace OpenEnds

open Real (smoothTransition)
open DepthProfile

private def early (t : ℝ) := smoothTransition (2*t)

private def late (t : ℝ) := smoothTransition (2*t-1)

private def shiftTime := IncreasingDiffeo.affine (1/3) (-(2/3)) (by norm_num)

private lemma shiftTime_neg : shiftTime (-1) = -1 := by
  change 1/3*(-1)+-(2/3 : ℝ) = _; norm_num

private lemma shiftTime_pos : shiftTime 1 = -(1/3) := by
  change 1/3*(1 : ℝ)+-(2/3) = _; norm_num

private def motion : Isotopy (pageCylinder n).toOpenManifold :=
  ((T.deformEnds thin).retime early (by simp [early])
    (Real.smoothTransition.contDiff.comp (by fun_prop))).prod
  ((ProfileIsotopy.band shiftTime shiftTime_neg.ge (shiftTime_pos.le.trans (by norm_num))).retime late
    (Real.smoothTransition.zero_of_nonpos (by norm_num))
    (Real.smoothTransition.contDiff.comp (by fun_prop)))

private lemma timed (t y) :
    ((motion T).f t y).2.val = ProfileIsotopy.atTime shiftTime (late t) y.2.val := rfl

private lemma rated (t y) :
    T.minDepth ((motion T).f t y).1 =
      ProfileIsotopy.atTime thin.profile (early t) (T.minDepth y.1) :=
  T.deformEnds_minDepth ..

private lemma stays (t y) (k : y.2.val < -(1/3)) :
    ((motion T).f t y).2.val < -(1/3) :=
  ProfileIsotopy.convex shiftTime (convex_Iio (-(1/3))) _ k
    ((shiftTime.strict y.2.prop.2).trans_le shiftTime_pos.le)

private lemma restricts (t) :
    MapsTo ((motion T).f t) (range T.leftEmbedding.f) (range T.leftEmbedding.f) := by
  intro y hy
  rw [T.leftEmbedding_iff] at hy ⊢
  rcases hy with h|h|⟨h,v⟩
  · exact .inl (stays T _ _ h)
  · right; left
    rw [rated]
    exact (thin_le _ (T.minDepth_pos _) (h.le.trans (by norm_num))).trans_lt h
  · right
    rw [rated, timed]
    rcases le_total t (1/2) with a|a
    · rw [show late t = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
        ProfileIsotopy.start]
      exact .inr ⟨h, (thin_le _ (T.minDepth_pos _) v.le).trans_lt v⟩
    · rw [show early t = 1 from Real.smoothTransition.one_of_one_le (by linarith),
        ProfileIsotopy.finish, thin_three v.le]
      left; linarith

lemma compress : T.head.Compresses := by
  apply ((motion T).pull T.leftEmbedding.preservesOrientation.regular T.leftEmbedding.inj
    (fun t x => restricts T t (mem_range_self x))).compress
  · intro t x h
    rw [T.head_iff] at h ⊢
    rw [Isotopy.via_pull (i := T.leftEmbedding.f)]
    exact stays T _ _ h
  · intro x
    rw [T.head_iff, Isotopy.via_pull (i := T.leftEmbedding.f), timed,
      show late 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num),ProfileIsotopy.finish]
    exact (shiftTime.strict (T.leftEmbedding.f x).2.prop.2).trans_le shiftTime_pos.le

end OpenEnds

def splitCylinder : SplitCylinder (page n) threeAnnuli T.endCollar where
  R := T.openEnds
  Left := T.leftAttachmentInterior
  separatingCut := T.closedDeepInclusion.separatingCut
  openCollar := rfl
  aLeft := T.head
  compresses := OpenEnds.compress T
  into := T.into
  a := T.a
  b := T.b

  west := OrientedEmbedding.ext_fun (funext fun y => T.into.inj
    ((congrArg (fun j => j.f y) T.head_leftEmbedding).trans (T.a_val y).symm))
  thirds := by
    change Thirds ((ax _).comp (T.cross.comp T.into))
      ((bx _).comp (T.cross.comp T.into)) _
    rw [T.cross_into]
    exact uthirds _
  inset := sweep T.inset
  east := rfl
  isotopic := T.inset_isotopic

end ThreeEnds

end

end OAI.Geometry.Manifold.Collars.InteriorCuts

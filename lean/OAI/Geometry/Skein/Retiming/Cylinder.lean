import OAI.Geometry.Skein.Retiming.PhasedFillings
import OAI.Geometry.Skein.SeparatingCut.ParallelTori

/-!
The cylinder of a phased link acts by changing cut heights. Equivalent cuts give linearly isomorphic
modules.
-/

namespace OAI.Geometry.Skein.Retiming

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph

open Skein SeparatingCut SeparatingCut.Phases
variable {S : Ambient}
section sheet

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Euclidean 3) Y]
  (F : FramedSubmanifold (Euclidean 3) Y 1)

local instance : ChartedSpace (ℝ × Euclidean 3) (ℝ × Y) := prodChartedSpace ℝ ℝ (Euclidean 3) Y

private def cylCoords (c : Manifold.SmoothPartialEquiv (Euclidean 3) (SliceModel 1) Y
      (SliceModel 1)) :
    Manifold.SmoothPartialEquiv (ℝ × Euclidean 3) (SliceModel 2) (ℝ × Y) (SliceModel 2) :=
  let L : (ℝ × Euclidean 1) ≃L[ℝ] Euclidean 2 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean])
  let D : (ℝ × SliceModel 1) ≃L[ℝ] SliceModel 2 :=
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ (Euclidean 1) (Euclidean 2)).symm.trans
      (L.prodCongr (ContinuousLinearEquiv.refl ℝ _))
  let b := (refl ℝ ℝ).toOpenPartialHomeomorph.prod c.toOpenPartialHomeomorph
  let F :
      Manifold.SmoothPartialEquiv (ℝ × Euclidean 3) (ℝ × SliceModel 1) (ℝ × Y) (ℝ × SliceModel 1) :=
        {
    __ := b.toPartialEquiv
    open_target := b.open_target
    open_source := b.open_source
    contMDiffOn_toFun := by
      have hh : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × SliceModel 1) ∞
          (fun (x : (ℝ × Y)) => (x.1, c x.2)) b.source :=
        (contMDiffOn_prod_module_iff _).mpr
          ⟨contMDiff_fst.contMDiffOn, c.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ hx => hx.2)⟩
      rw [← modelWithCornersSelf_prod] at hh
      exact hh
    contMDiffOn_invFun := by
      have hh : ContMDiffOn 𝓘(ℝ, ℝ × SliceModel 1) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
          (fun (x : ℝ × SliceModel 1) => (x.1, c.symm x.2)) b.target :=
        (contMDiffOn_prod_iff _).mpr
          ⟨contDiff_fst.contMDiff.contMDiffOn, c.symm.contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hx => hx.2)⟩
      rw [← modelWithCornersSelf_prod] at hh
      exact hh }
  F.trans (ofLinearEquiv D)

private def sndMap : (ℝ × Euclidean 3) →L[ℝ] Euclidean 3 :=
  ContinuousLinearMap.snd ℝ _ _

private lemma smooth_snd : ContMDiff 𝓘(ℝ, (ℝ × Euclidean 3)) (𝓡 3) ∞ (Prod.snd : (ℝ × Y) → Y) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (Prod.snd : ℝ × Y → Y) :=
    contMDiff_snd
  rwa [← modelWithCornersSelf_prod] at h

private lemma tangent_snd (x : (ℝ × Y)) :
    mfderiv 𝓘(ℝ, (ℝ × Euclidean 3)) (𝓡 3) (Prod.snd : (ℝ × Y) → Y) x = sndMap := by
  have h := mfderiv_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (x := x)
  rw [← modelWithCornersSelf_prod] at h
  exact h

private lemma normal_cyl (c : Manifold.SmoothPartialEquiv (Euclidean 3) (SliceModel 1) Y
      (SliceModel 1))
    {x : (ℝ × Y)} (hx : x.2 ∈ c.source) :
    (Skein.normalProjection 2).comp ((cylCoords c).tangent x) =
      ((Skein.normalProjection 1).comp (c.tangent x.2)).comp sndMap := by
  have hc : x ∈ (cylCoords c).source := ⟨⟨by trivial, hx⟩, by trivial⟩
  let f := fun z : (ℝ × Y) => ((cylCoords c) z).2
  have h :
      mfderiv 𝓘(ℝ, (ℝ × Euclidean 3)) (𝓡 2) ((Skein.normalProjection 2 : SliceModel 2 →
            Euclidean 2) ∘
        (cylCoords c : (ℝ × Y) → SliceModel 2)) x = mfderiv 𝓘(ℝ, (ℝ × Euclidean 3)) (𝓡 2) ((Skein.normalProjection 1 : SliceModel 1 → Euclidean 2) ∘
        ((c : Y → SliceModel 1) ∘ Prod.snd)) x := rfl
  rw [mfderiv_comp _ ((Skein.normalProjection 2).contMDiff.mdifferentiable (n := ∞) (by simp) _)
      (Manifold.PartialDiffeomorph.mdifferentiableAt (cylCoords c) hc),
    mfderiv_comp _ ((Skein.normalProjection 1).contMDiff.mdifferentiable (n := ∞) (by simp) _)
      ((Manifold.PartialDiffeomorph.mdifferentiableAt c hx).comp _ (Retiming.smooth_snd.mdifferentiable (by simp) x)),
    mfderiv_comp x (Manifold.PartialDiffeomorph.mdifferentiableAt c hx) (Retiming.smooth_snd.mdifferentiable (by simp) x),
    Retiming.tangent_snd, mfderiv_eq_fderiv, (Skein.normalProjection 2).hasFDerivAt.fderiv, mfderiv_eq_fderiv,
    (Skein.normalProjection 1).hasFDerivAt.fderiv] at h
  exact h

def product_sheet : FramedSubmanifold (ℝ × Euclidean 3) (ℝ × Y) 2 where
  support := Prod.snd ⁻¹' F.support
  frame x := (F.frame x.2).comp sndMap
  frame_zero_off_support x h := by rw [F.frame_zero_off_support x.2 h, ContinuousLinearMap.zero_comp]
  exists_flattening_chart x hx := by
    obtain ⟨c, hc, h⟩ := F.exists_flattening_chart x.2 hx
    refine ⟨cylCoords c, ⟨⟨by trivial, hc⟩, by trivial⟩, ?_⟩
    intro y hy
    refine ⟨(h _ hy.1.2).1, fun hu => ?_⟩
    rw [normal_cyl c hy.1.2, (h _ hy.1.2).2 hu]

end sheet

abbrev Height := (levels : Type)

structure PhasedLink (S : Ambient) where
  link : Link S
  phaseFn : S.Y → Circle
  phase : PhaseOn link.sheet univ phaseFn

namespace PhasedLink
variable (D : PhasedLink S) (t r : Height)

abbrev cut : Cut S := ⟨t, D.link, t.prop⟩

abbrev face : Boundary S := (D.cut t).face

abbrev color : PhasedBoundary (D.face t) := ⟨D.phaseFn, D.phase⟩

lemma sync {f : SupportedClock} (h : f.clock t.val = r.val) :
    RetimesCut f (D.color t) (D.color r) :=
  ⟨⟨rfl, h⟩, rfl⟩

variable (S) in
def empty : PhasedLink S := ⟨S.nilLink, 1, (PhasedBoundary.low S).phase⟩

variable {t r}

def cylinder : FramedSubmanifold AmbientSpace S.X 2 :=
  (product_sheet D.link.sheet).pushforward S.collar

lemma cylinder_frame (t : Height) (x) (hx : x ∈ S.collar.target) :
    D.cylinder.frame x = (D.face t).frame x :=
  (product_sheet D.link.sheet).pushforward_frame _ hx

lemma productAt_cylinder (t : Height) (x) (hx : x ∈ S.collar.target) :
    ProductAt S.collar D.cylinder D.link.sheet x := by
  refine ⟨hx, ?_⟩
  filter_upwards [S.collar.open_target.mem_nhds hx] with y hy
  exact fun v => DFunLike.congr_fun (D.cylinder_frame t _ hy) v

lemma mem_collar_target (x) (hx : x ∈ S.slab (D.face t).time (D.face r).time) :
    x ∈ S.collar.target := by
  rw [S.collar_target]; exact levels_subset_collarInterval ⟨lt_of_lt_of_le t.prop.1 hx.1, hx.2.trans_lt r.prop.2⟩

lemma collared_cylinder : (D.face t).Collared D.cylinder := by
  intro x hx
  filter_upwards [S.collar.open_target.mem_nhds ((D.face t).target hx)] with y
    q using D.cylinder_frame t _ q

lemma support_cylinder :
    exteriorSupport (D.face t) (D.face r) [] D.cylinder = S.collar ''
      (Icc t.val r.val ×ˢ D.link.sheet.support) := by
  unfold exteriorSupport exterior; rw [holes_nil, sdiff_empty]
  have k : ∀ u : ℝ × S.Y, u ∈ Icc t.val r.val ×ˢ D.link.sheet.support → u ∈ S.collar.source := by
    intro u q; rw [S.collar_source]; exact levels_subset_collarInterval ⟨lt_of_lt_of_le t.prop.1 q.1.1, q.1.2.trans_lt r.prop.2⟩
  ext x; constructor
  · intro ⟨u, g⟩
    obtain ⟨m, hm, rfl⟩ := S.collar.toPartialEquiv.surjOn (D.mem_collar_target x g)
    rw [S.mem_slab, S.collar_height _ hm] at g
    exact ⟨m, ⟨g, (FramedSubmanifold.mem_pushforward_apply _ S.collar hm).mp u⟩, rfl⟩
  rintro ⟨m, i, rfl⟩
  refine ⟨(FramedSubmanifold.mem_pushforward_apply _ S.collar (k _ i)).mpr i.2, ?_⟩
  rw [S.mem_slab, S.collar_height _ (k _ i)]; exact i.1

def cylinderRep (h : t < r) : RelativeFilling (D.face t) (D.face r) := {
  slots := []
  sheet := D.cylinder
  valid := {
    lt := h
    apart := List.Pairwise.nil
    fits := by simp
    matchSlots := by simp
    floor := D.collared_cylinder
    ceiling := D.collared_cylinder
    bounded := by
      rw [support_cylinder]; apply (isCompact_Icc.prod D.link.closed.isCompact).image_of_continuousOn
      apply S.collar.contMDiffOn.continuousOn.mono
      rw [S.collar_source]; exact fun x q => levels_subset_collarInterval ⟨lt_of_lt_of_le t.prop.1 q.1.1, q.1.2.trans_lt r.prop.2⟩ } }

lemma cylinderRegion_eq (h : t < r) : (D.cylinderRep h).puncturedSlab = S.slab t.val r.val := by
  unfold RelativeFilling.puncturedSlab exterior; rw [show (D.cylinderRep h).slots=[] from rfl, holes_nil, sdiff_empty]; rfl

def identityRep (h : t < r) : PhasedFilling (D.color t) (D.color r) := {
  rep := D.cylinderRep h
  u := D.phaseFn ∘ coreY S.collar
  phase := D.phase.pull (fun x hx => (D.productAt_cylinder t x (@mem_collar_target S D t r x (by
                change x ∈ S.slab t.val r.val; rwa [D.cylinderRegion_eq h] at hx))).pullsBackFrame) (fun y _ => mem_univ _)
  low := fun _ _ => EventuallyEq.rfl
  high := fun _ _ => EventuallyEq.rfl }

lemma id_frame (h : t < r) (x) (hx : x ∈ S.collar.target) :
    (D.identityRep h).rep.frame x = (D.face t).frame x := D.cylinder_frame _ _ hx

lemma identityRep_empty (h : t < r) :
    (empty S).identityRep h = vacuum (a := (empty S).face t) (b := (empty S).face r) rfl rfl h := by
  apply PhasedFilling.ext; apply RelativeFilling.ext
  · rfl
  · change (product_sheet S.nilLink.sheet).pushforward S.collar = emptySheet S
    rw [show product_sheet S.nilLink.sheet = FramedSubmanifold.empty _ _ _ from FramedSubmanifold.ext_frame _ _ rfl]; exact FramedSubmanifold.pushforward_empty _
  rfl

end PhasedLink

end

end OAI.Geometry.Skein.Retiming

/-! ## Thin and thick identities -/

namespace OAI.Geometry.Skein.Retiming

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut
variable {S : Ambient} (D : PhasedLink S) {t r : Height} (g : t < r)
variable {b : Boundary S} {β : PhasedBoundary b} {f : SupportedClock}
namespace PhasedLink
local notation "J" => (f.move S)
private lemma retime_glue_upper (F : PhasedFilling (D.color r) β) {l} (m : r.val < l)
    (_v : l < b.time)
    (e : ∀ x ∈ Icc r.val l, ProductAtHeight F (D.color r) x)
    (q : f.clock r.val = t.val) (k : RetimesCut f β β) (y : SupportIn f.clock (Iio l)) :
    ((sync D r t q).retimeFilling k F).cls = (F.glue (D.identityRep g)).cls := by
  let p := sync D r t q
  let G := p.retimeFilling k F; let I := D.identityRep g
  have cases_ x (hx : x ∈ S.slab t.val b.time) :
      G.rep.frame x = (F.glue I).rep.frame x ∧ G.u x = (F.glue I).u x := by
    let u := I.rep
    by_cases h : S.height x ≤ l
    · have s : f.inv.clock l = l := y.inv.off (by simp)
      have hX : S.height ((J).f.symm x) ∈ Icc r.val l := by
        rw [SupportedClock.pre_height']; exact ⟨p.face.rev.time.ge.trans (f.inv.clock.mono.monotone (show t.val ≤ _ from hx.1)), (f.inv.clock.mono.monotone h).trans s.le⟩
      have T := p.retimeFilling_hom k p (x := x) (e _ hX); change G.rep.frame x = (D.face t).frame x ∧ G.u x = _ at T
      rcases le_total r.val (S.height x) with w|w
      · rw [PhasedFilling.glue_rep, RelativeFilling.glue_left (b := D.face r) _ _ w,
            PhasedFilling.glue_left _ _ w]
        exact ⟨T.1.trans ((e _ ⟨w, h⟩).frame x rfl).symm, T.2.trans ((e _ ⟨w, h⟩).color x rfl).symm⟩
      rw [PhasedFilling.glue_rep, RelativeFilling.glue_right (b := D.face r) _ _ w,
          PhasedFilling.glue_right _ _ w]
      exact ⟨T.1.trans (D.id_frame g _ (@mem_collar_target S D t r x ⟨hx.1, w⟩)).symm, T.2⟩
    have w : r.val ≤ S.height x := (lt_trans m (lt_of_not_ge h)).le
    rw [PhasedFilling.glue_rep, RelativeFilling.glue_left (b := D.face r) _ _ w,
        PhasedFilling.glue_left _ _ w]
    have y0 := f.move_isotopicIn S y
    have d : x ∉ (S.height ⁻¹' Iio l) := fun j => h (le_of_lt (show _ from j))
    exact ⟨(y0.within.fixed d F.rep.sheet).self_of_nhds, congrArg _ (show _ =
          x from y0.within.symm.apply d)⟩
  have slots : List.Forall₂ Slot.Reparam G.rep.slots (F.glue I).rep.slots := by
    change List.Forall₂ Slot.Reparam (F.rep.slots.map _) (F.rep.slots ++ [])
    rw [List.append_nil]; exact fixed_slotL _ _ fun x d => (f.move_isotopicIn S y).within x (by
      exact fun p => (lower_body_lt (a := D.face r) e x d).not_gt p)
  exact PhasedFilling.cls_reparam (F := G) (G := F.glue I) ⟨slots, fun x w => (cases_ x w.1).1⟩
    (fun x w => (cases_ x w.1).2)

private lemma retime_glue_lower (F : PhasedFilling β (D.color t)) {l} (m : l < t.val)
    (e : ∀ x ∈ Icc l t.val, ProductAtHeight F (D.color t) x)
    (q : f.clock t.val = r.val) (k : RetimesCut f β β) (y : SupportIn f.clock (Ioi l)) :
    (k.retimeFilling (sync D t r q) F).cls = ((D.identityRep g).glue F).cls := by
  let p := sync D t r q
  let G := k.retimeFilling p F; let I := D.identityRep g
  have cases_ x (hx : x ∈ S.slab b.time r.val) :
      G.rep.frame x = (I.glue F).rep.frame x ∧ G.u x = (I.glue F).u x := by
    by_cases h : l ≤ S.height x
    · have s : f.inv.clock l = l := y.inv.off (by simp)
      have hX : S.height ((J).f.symm x) ∈ Icc l t.val := by
        rw [SupportedClock.pre_height']; exact ⟨s.ge.trans (f.inv.clock.mono.monotone h), (f.inv.clock.mono.monotone (show _ ≤ r.val from hx.2)).trans p.face.rev.time.le⟩
      have T := k.retimeFilling_hom p p (x := x) (e _ hX); change G.rep.frame x = (D.face r).frame x ∧ G.u x = _ at T
      rcases le_total t.val (S.height x) with w|w
      · rw [PhasedFilling.glue_rep, RelativeFilling.glue_left (b := D.face t) _ _ w,
            PhasedFilling.glue_left _ _ w]
        exact ⟨T.1.trans (D.id_frame g _ (@mem_collar_target S D t r x ⟨w, hx.2⟩)).symm, T.2⟩
      rw [PhasedFilling.glue_rep, RelativeFilling.glue_right (b := D.face t) _ _ w,
          PhasedFilling.glue_right _ _ w]
      exact ⟨T.1.trans ((e _ ⟨h, w⟩).frame x rfl).symm, T.2.trans ((e _ ⟨h, w⟩).color x rfl).symm⟩
    have w : S.height x ≤ t.val := (lt_trans (lt_of_not_ge h) m).le
    rw [PhasedFilling.glue_rep, RelativeFilling.glue_right (b := D.face t) _ _ w,
        PhasedFilling.glue_right _ _ w]
    have y0 := f.move_isotopicIn S y
    have d : x ∉ (S.height ⁻¹' Ioi l) := fun j => h (le_of_lt (show _ from j))
    exact ⟨(y0.within.fixed d F.rep.sheet).self_of_nhds, congrArg _ (show _ =
          x from y0.within.symm.apply d)⟩
  have slots : List.Forall₂ Slot.Reparam G.rep.slots (I.glue F).rep.slots := by
    change List.Forall₂ Slot.Reparam (F.rep.slots.map _) ([] ++ F.rep.slots)
    rw [List.nil_append]; exact fixed_slotL _ _ fun x d => (f.move_isotopicIn S y).within x (by
      exact fun p => (upper_body_gt (b := D.face t) e x d).not_gt p)
  exact PhasedFilling.cls_reparam (F := G) (G := I.glue F) ⟨slots, fun x w => (cases_ x w.1).1⟩
    (fun x w => (cases_ x w.1).2)

lemma adjust_class_right (i : RetimesCut f (D.color r) (D.color t)) (j : RetimesCut f β β)
    (F : PhasedFilling (D.color r) β) :
    i.adjust j F.cls = gluePhased F.cls (D.identityRep g).cls := by

  obtain ⟨l, m, k⟩ :=
    exists_between (lt_min (show r.val < b.time from F.rep.valid.lt)
        (levels_subset_collarInterval r.prop).2)
  obtain ⟨l', z, v, y⟩ := lower_product_interval F (show (D.face r).time < l from m)
  let T := Ioo (-2 : ℝ) l'
  have l2 : l' < 2 := v.trans (lt_min_iff.mp k).2
  obtain ⟨p, P, h⟩ :=
    SupportedClock.interpolate_one (Subset.rfl (s := collarInterval)) (Ioo_subset_Ioo_right l2.le)
    (show r.val ∈ T from ⟨(levels_subset_collarInterval r.prop).1, z⟩) (show t.val ∈ T from ⟨(levels_subset_collarInterval t.prop).1, lt_trans g z⟩)
  have qb : RetimesCut p β β :=
    ⟨⟨rfl, P.off (fun q => (v.trans (lt_min_iff.mp k).1).not_gt q.2)⟩, rfl⟩
  rw [i.independent_clock j (sync D r t h) qb, RetimesCut.adjust_cls, gluePhased_cls]; exact D.retime_glue_upper g F z (v.trans (lt_min_iff.mp k).1) y h qb (P.mono (fun _ k => k.2))

lemma adjust_class_left (i : RetimesCut f (D.color t) (D.color r)) (j : RetimesCut f β β)
    (F : PhasedFilling β (D.color t)) :
    j.adjust i F.cls = gluePhased (D.identityRep g).cls F.cls := by
  obtain ⟨l, k, m⟩ :=
    exists_between (max_lt (show b.time < t.val from F.rep.valid.lt)
        (levels_subset_collarInterval t.prop).1)
  obtain ⟨l', z, v, y⟩ := upper_product_interval F (show l < (D.face t).time from m)
  let T := Ioo l' (2 : ℝ)
  have l2 : -2 < l' := (max_lt_iff.mp k).2.trans v
  obtain ⟨p, P, h⟩ :=
    SupportedClock.interpolate_one (Subset.rfl (s := collarInterval)) (Ioo_subset_Ioo_left l2.le)
    (show t.val ∈ T from ⟨z, (levels_subset_collarInterval t.prop).2⟩) (show r.val ∈ T from ⟨lt_trans z g, (levels_subset_collarInterval r.prop).2⟩)
  have qb : RetimesCut p β β :=
    ⟨⟨rfl, P.off (fun q => ((max_lt_iff.mp k).1.trans v).not_gt q.1)⟩, rfl⟩
  rw [j.independent_clock i qb (sync D t r h), RetimesCut.adjust_cls, gluePhased_cls]; exact D.retime_glue_lower g F z y h qb (P.mono (fun _ k => k.1))

/-- Actual stretching as a unit. -/
lemma adjust_eq_glue_right (i : RetimesCut f (D.color r) (D.color t)) (j : RetimesCut f β β)
    (x : PhasedModule (D.color r) β) :
    i.adjust j x = gluePhased x (D.identityRep g).cls := DFunLike.congr_fun
      (PhasedModule.linear_ext (f := i.adjust j)
     (g := gluePhased.flip (D.identityRep g).cls) (adjust_class_right D g i j)) x

lemma adjust_eq_glue_left (i : RetimesCut f (D.color t) (D.color r)) (j : RetimesCut f β β)
    (x : PhasedModule β (D.color t)) :
    j.adjust i x = gluePhased (D.identityRep g).cls x := DFunLike.congr_fun
      (PhasedModule.linear_ext (adjust_class_left D g i j)) x

end PhasedLink

end

end OAI.Geometry.Skein.Retiming

/-! ## Parametrize both cylinder ends -/

namespace OAI.Geometry.Skein.Retiming

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph

open Skein SeparatingCut
variable {S : Ambient} {a b c d u v x y : Boundary S}
    {α : PhasedBoundary a} {β : PhasedBoundary b} {γ : PhasedBoundary c} {δ : PhasedBoundary d}
    {μ : PhasedBoundary u} {ν : PhasedBoundary v} {X : PhasedBoundary x} {Y : PhasedBoundary y}

def EquivalentCuts (α : PhasedBoundary a) (β : PhasedBoundary b) (γ : PhasedBoundary c)
    (δ : PhasedBoundary d) :=
  ∃ f : SupportedClock, RetimesCut f α γ ∧ RetimesCut f β δ

namespace EquivalentCuts
variable (h : EquivalentCuts α β γ δ)

lemma rev : EquivalentCuts α β γ δ → EquivalentCuts γ δ α β :=
  fun ⟨f, a, b⟩ => ⟨f.inv, a.rev, b.rev⟩

include h in
lemma trans (g : EquivalentCuts γ δ μ ν) : EquivalentCuts α β μ ν := by
  obtain ⟨f, r, t⟩ := h; obtain ⟨p, u, v⟩ := g; exact ⟨p.comp f, r.seq u, t.seq v⟩

lemma refl : EquivalentCuts α β α β := ⟨SupportedClock.neutral, .ident, .ident⟩

def change : PhasedModule α β →ₗ[ℂ] PhasedModule γ δ :=
  RetimesCut.adjust ((Exists.choose_spec (show ∃ _f, _ from h)).1)
    ((Exists.choose_spec (show ∃ _f, _ from h)).2)

lemma change_eq_adjust {f} (e : RetimesCut f α γ) (k : RetimesCut f β δ) : h.change = e.adjust k :=
  RetimesCut.independent_clock (Exists.choose_spec h).1 (Exists.choose_spec h).2 e k

lemma change_trans (k : EquivalentCuts γ δ μ ν) : k.change.comp h.change = (h.trans k).change := by
  obtain ⟨f, r, t⟩ := (show ∃ f, RetimesCut f α γ ∧ RetimesCut f β δ from h)
  obtain ⟨p, j, w⟩ := (show ∃ f, RetimesCut f γ μ ∧ RetimesCut f δ ν from k)
  rw [k.change_eq_adjust j w, h.change_eq_adjust r t, (h.trans k).change_eq_adjust (r.seq j)
      (t.seq w), r.adjust_order t j w]

lemma change_trans_apply (k : EquivalentCuts γ δ μ ν) (j : EquivalentCuts α β μ ν) (z) :
    k.change (h.change z) = j.change z := DFunLike.congr_fun (h.change_trans k) z

lemma change_id (h : EquivalentCuts α β α β) : h.change = LinearMap.id := by
  rw [h.change_eq_adjust RetimesCut.ident RetimesCut.ident]; exact LinearMap.ext RetimesCut.adjust_id

lemma left_inv (z) : h.rev.change (h.change z) = z := by
  rw [change_trans_apply h h.rev EquivalentCuts.refl, change_id]; rfl

lemma change_glue
    (t : ∃ f, RetimesCut f α γ ∧ RetimesCut f β δ ∧ RetimesCut f μ ν)
    (k : EquivalentCuts β μ δ ν) (g : EquivalentCuts α μ γ ν) (p : PhasedModule β μ)
      (q : PhasedModule α β) :
    g.change (gluePhased p q) = gluePhased (k.change p) (h.change q) := by
  obtain ⟨f, r, z, v⟩ := t; rw [h.change_eq_adjust r z, k.change_eq_adjust z v, g.change_eq_adjust r v]; exact r.glue z v q p

lemma change_self (g : EquivalentCuts α β α β) (x) : g.change x = x := by rw [g.change_id]; rfl

end EquivalentCuts

abbrev LowerModule (a : PhasedLink S) (x : Height) :=
  PhasedModule (PhasedBoundary.low S) (a.color x)

abbrev UpperModule (a : PhasedLink S) (x : Height) :=
  PhasedModule (a.color x) (PhasedBoundary.high S)

abbrev CylinderModule (a b : PhasedLink S) (x y : Height) := PhasedModule (a.color x) (b.color y)

namespace PhasedLink
variable {D E B : PhasedLink S} {t r u v m n : Height}

lemma equivalentCuts (k : t < r) (w : u < v) :
    EquivalentCuts (D.color t) (E.color r) (D.color u) (E.color v) := by
  obtain ⟨p, j, d⟩ := SupportedClock.shift_two t.prop u.prop r.prop v.prop k w
  exact ⟨p, sync _ _ _ j, sync _ _ _ d⟩

lemma equivalent_upper :
    EquivalentCuts (D.color t) (PhasedBoundary.high S) (D.color u) (PhasedBoundary.high S) := by
  obtain ⟨p, j⟩ := SupportedClock.shift_one t.prop u.prop
  exact ⟨p, sync _ _ _ j, .high⟩

lemma equivalent_lower :
    EquivalentCuts (PhasedBoundary.low S) (D.color t) (PhasedBoundary.low S) (D.color u) := by
  obtain ⟨p, j⟩ := SupportedClock.shift_one t.prop u.prop
  exact ⟨p, .low, sync _ _ _ j⟩

lemma triple (k : t < m) (w : m < r) (p : u < n) (q : n < v) :
    ∃ f, RetimesCut f (D.color t) (D.color u) ∧ RetimesCut f (E.color m) (E.color n) ∧
      RetimesCut f (B.color r) (B.color v) := by
  obtain ⟨f, h, d, e⟩ :=
    SupportedClock.shift_three t.prop u.prop r.prop v.prop m.prop n.prop k p w q
  exact ⟨f, D.sync _ _ h, E.sync _ _ d, B.sync _ _ e⟩

lemma interpolate_lower (k : t < r) (w : u < v) :
    ∃ f, RetimesCut f (PhasedBoundary.low S) (PhasedBoundary.low S) ∧ RetimesCut f (D.color t)
      (D.color u) ∧ RetimesCut f (E.color r) (E.color v) := by
  obtain ⟨f, g, q⟩ := equivalentCuts k w (D := D) (E := E); exact ⟨f, .low, g, q⟩

lemma retime_lower_glue (k : t < r) (w : u < v) (z : CylinderModule D E t r) (a : LowerModule D t) :
    (equivalent_lower (u := v)).change (gluePhased z a) = gluePhased ((equivalentCuts k w).change z)
      (equivalent_lower.change a) :=
  (EquivalentCuts.change_glue equivalent_lower (interpolate_lower k w)
      (equivalentCuts k w) equivalent_lower z a)

lemma glue_identity_upper (i : t < m) (x : UpperModule D m) :
    gluePhased x (D.identityRep i).cls = equivalent_upper.change x := by
  obtain ⟨f, d, l⟩ := @equivalent_upper _ D m t
  erw [EquivalentCuts.change_eq_adjust _ d l]; exact (D.adjust_eq_glue_right i d l x).symm

lemma glue_identity_lower (i : t < m) (x : LowerModule D t) :
    gluePhased (D.identityRep i).cls x = equivalent_lower.change x := by
  obtain ⟨f, d, l⟩ := @equivalent_lower _ D t m
  erw [EquivalentCuts.change_eq_adjust _ d l]; exact (D.adjust_eq_glue_left i l d x).symm

end PhasedLink

end

end OAI.Geometry.Skein.Retiming

namespace OAI.Geometry.Skein.Retiming

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut
namespace Fixed
open PhasedLink hiding retime_lower_glue

-- Fix these conventions for comparison.

def zero : Height := ⟨0, by norm_num [levels]⟩

def early : Height := ⟨-(1/2 : ℝ), by norm_num [levels]⟩

def late : Height := ⟨1/2, by norm_num [levels]⟩

def start : Height := ⟨-(3/4 : ℝ), by norm_num [levels]⟩

lemma zero_lt_late : zero < late := (show (0 : ℝ) < 1/2 by norm_num)

lemma early_lt_zero : early < zero := (show -(1/2 : ℝ) < 0 by norm_num)

lemma start_lt_early : start < early := (show -(3/4 : ℝ) < -(1/2 : ℝ) by norm_num)

variable {S : Ambient} {a b c d : PhasedLink S} {s t u v : Height}

abbrev Hom (a b : PhasedLink S) := CylinderModule a b zero late

def one (a : PhasedLink S) : Hom a a := (a.identityRep zero_lt_late).cls

end Fixed

end

end OAI.Geometry.Skein.Retiming

/-! This uses all lifted cylinders, relative to `Ambient`, including through arbitrary lifted
links. -/

namespace OAI.Geometry.Skein.Retiming

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut
variable {S : Ambient} (C : GradingRule S)
    {a b : Boundary S} {α : PhasedBoundary a} {β : PhasedBoundary b}

namespace Fixed
open PhasedLink
abbrev time {c : Cut S} (_z : PhasedBoundary c.face) : Height := ⟨c.time, c.level⟩

def boundaryLink {c : Cut S} (z : PhasedBoundary c.face) : PhasedLink S := ⟨c.link, z.f, z.phase⟩

end Fixed

end

end OAI.Geometry.Skein.Retiming

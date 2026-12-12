import OAI.Geometry.Skein.DiskReading

/-!
Cutting out a ball expresses the diagram class as the exterior gluing map applied to the evaluation
of the enclosed filling.
-/

namespace OAI.Geometry.Skein.BallSplitting.Substitution

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open SeparatingCut DiskReading Sector Sector.Region Sector.Region.Filling BallExterior
variable {S : Ambient} {A : Region S} {f : EmbeddedBall S.orientation} {L : FramedLink}
  {t : Region.Filling A} {l r : List (SeparatingCut.Slot S)}

lemma ball_subset_interior (u : bodies r ⊆ f.inside) {s : SeparatingCut.Slot S} (p : s ∈ r) :
    s.port.body ⊆ f.inside :=
  fun _ h => u ((mem_bodies _).mpr ⟨s, p, h⟩)

lemma exterior_eq (F : Region.Filling A) (e : F.slots = r ++ l) (i : bodies r ⊆ f.inside) :
    F.sheet.support∩ (A.carrier \ (f.inside ∪ holes l)) = (F.sheet.support∩ F.puncturedRegion) \
      f.inside := by
  rw [Filling.puncturedRegion, e, holes_append, inter_sdiff_assoc, sdiff_sdiff, union_assoc]
  rw [show holes r ∪ _ = f.inside∪holes l from ?_]
  rw [← union_left_comm, union_eq_right.mpr ((holes_subset _).trans i)]
  exact union_comm ..

structure BallCut (t : Region.Filling A) (l r : List (SeparatingCut.Slot S))
    (f : EmbeddedBall S.orientation) (L : FramedLink) :
    Prop where
  ball_subset : f.body ⊆ A.freeRegion
  slots_eq : t.slots = r ++ l
  inside_subset : bodies r ⊆ f.inside
  outside_disjoint : Disjoint f.body (bodies l)
  matches_link : ∀ x ∈ f.boundary, t.frame =ᶠ[𝓝 x] (L.cone.pushforward f.chart).frame

namespace BallCut
variable (v : BallCut t l r f L)
include v
protected lemma exterior : BallExterior A t.sheet l f L where
  ball_subset := v.ball_subset
  slots_subset := fun x p => t.bodies (by simpa [v.slots_eq] using (Or.inr p : x ∈ bodies r ∪ bodies l))
  disjoint_slots := v.outside_disjoint
  pairwise_disjoint := (List.pairwise_append.mp (v.slots_eq ▸ t.apart)).2.1
  slots_match _ i := t.matchSlots _ (v.slots_eq.symm ▸ List.mem_append.mpr (Or.inr i))
  collar := t.collar
  matches_link := v.matches_link
  compact_exterior := exterior_eq t v.slots_eq v.inside_subset |>.symm ▸ t.bound.inter_right f.inside_open.isClosed_compl

variable {s : SeparatingCut.Slot S}

private lemma subset_target (p : s ∈ r) : s.port.body ⊆ f.chart.target :=
  ((ball_subset_interior v.inside_subset p).trans f.inside_sub).trans f.body_sub_target

def pullSlot (s : SeparatingCut.Slot S) (p : s ∈ r) : DiskReading.Slot S.ballData :=
  ⟨s.port.place f.chart.symm ((Manifold.ChartOrientation.standard
          AmbientSpace).preservesOrientation_symm f.preserves_orientation) (subset_target v p),
      s.link, s.deg, s.label⟩

lemma pullSlot_inside (p : s ∈ r) : (v.pullSlot s p).port.body ⊆ disk 4 := by
  simp only [pullSlot]; erw [EmbeddedBall.place_body]
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨z, h, rfl⟩ := ball_subset_interior v.inside_subset p y
  change f.chart.symm (f.chart z) ∈ _; rwa [f.chart.symm_apply_apply (f.disk_subset_source (Metric.ball_subset_closedBall h))]

private lemma within_hole (p : s ∈ r) {x} (i : x ∈ closedDisk 4) :
    x ∈ (v.pullSlot s p).port.inside ↔ f.chart x ∈ s.port.inside := by
  simp only [pullSlot]; erw [EmbeddedBall.place_inside]; constructor
  · rintro ⟨y, u, g⟩
    erw [←g, show (f.chart _) = _ from f.chart.apply_symm_apply (v.subset_target p (s.port.inside_sub u))]; exact u
  exact fun k => ⟨_, k, f.chart.symm_apply_apply (f.disk_subset_source i)⟩

local notation "🏙" => t.sheet.pushforward f.chart.symm
lemma pull_matches_cone : ∀ x ∈ closedDisk 4 \ disk 4, (🏙).frame=ᶠ[𝓝 x] L.cone.frame := by
  intro x p
  have i : x ∈ unitSphere 4 :=
    (show x ∈ disk 4 ∪ unitSphere
        4 by simpa only [disk, closedDisk, unitSphere, Metric.ball_union_sphere] using p.1).resolve_left
      p.2
  have h := f.disk_subset_source p.1
  filter_upwards [f.chart.open_source.mem_nhds h, (f.chart.continuousAt h).eventually
      (v.matches_link _ ⟨x, i, rfl⟩)] with w k u
  ext y : 1
  rw [t.sheet.pushforward_frame f.chart.symm (show w ∈ _ from k), ContinuousLinearMap.comp_apply]; change t.frame (f.chart w) _ = _;
  rw [show t.frame _ = _ from u]; exact L.cone.pushforward_frame_apply _ k _

def innerSheet : FramedSubmanifold AmbientSpace AmbientSpace 2 :=
  SheetGluing.sheet Metric.isOpen_ball Metric.isClosed_closedBall Metric.ball_subset_closedBall
    v.pull_matches_cone

lemma pullSlot_matches (s : SeparatingCut.Slot S) (p : s ∈ r) :
    (v.pullSlot s p).Matches v.innerSheet := by
  have h := t.matchSlots s (v.slots_eq.symm ▸ List.mem_append.mpr (Or.inl p))
  have k : (v.pullSlot s p).Matches (🏙) := by
    constructor
    · exact mt ((t.sheet.mem_pushforward_apply f.chart.symm (subset_target v p
              (s.port.center_body _))).mp) h.omitted
    intro z zh zn
    filter_upwards [(v.pullSlot s p).port.chart.open_source.mem_nhds
        ((v.pullSlot s p).port.disk_subset_source zh), h.collar z zh zn] with y u c

    exact (PuncturedSurface.ball_comp f.chart.symm s.port.chart t.sheet u).trans c
  exact k.congr (v.pullSlot s p)
    (fun _ p' => (SheetGluing.inside (C := disk 4) (D := closedDisk 4) Metric.isOpen_ball Metric.isClosed_closedBall _
      v.pull_matches_cone (Metric.ball_subset_closedBall (v.pullSlot_inside p p'))).symm)

abbrev innerSlot (i : Fin r.length) := v.pullSlot (r.get i) (List.get_mem ..)

private lemma disjoint_innerSlot {i j} (p : i < j) :
    DiskReading.Slot.Apart (v.innerSlot i) (v.innerSlot j) := by
  have k : r.Pairwise SeparatingCut.Slot.Apart := (List.pairwise_append.mp (v.slots_eq ▸ t.apart)).1
  rw [← List.ofFn_get r] at k

  simp only [innerSlot, pullSlot, DiskReading.Slot.Apart]; erw [EmbeddedBall.place_body, EmbeddedBall.place_body]
  rw [Set.disjoint_left]; rintro _ ⟨x, l, rfl⟩ ⟨y, m, h⟩
  exact Set.disjoint_left.mp (List.pairwise_ofFn.mp k p) l (f.chart.symm.injOn_source
      (subset_target v (List.get_mem r j) m) (subset_target v (List.get_mem r i) l) h ▸ m)

private lemma mem_innerSheet {x} (i : x ∈ closedDisk 4) :
    x ∈ v.innerSheet.support ↔ f.chart x ∈ t.sheet.support := by
  unfold innerSheet; rw [← FramedSubmanifold.frame_ne, (SheetGluing.inside _ _ _ _ i).self_of_nhds, FramedSubmanifold.frame_ne]; exact FramedSubmanifold.mem_pushforward _ _ (f.disk_subset_source i)

lemma beyond_hole {x} (i : x ∈ closedDisk 4) :
    x ∈ slotInteriors (List.ofFn v.innerSlot) ↔ f.chart x ∈ holes t.slots := by
  have h := v.outside_disjoint.mono_right (holes_subset l)
  rw [v.slots_eq, holes_append, mem_union, or_iff_left (Set.disjoint_left.mp h ⟨x, i, rfl⟩),
      slotInteriors_ofFn]
  simp only [innerSlot, within_hole v _ i, mem_iUnion]
  rw [mem_holes]; refine ⟨fun ⟨j, v⟩ => ⟨_, List.get_mem r j, v⟩, ?_⟩
  rintro ⟨s, u, v⟩; obtain ⟨j, rfl⟩ := List.mem_iff_get.mp u; exact ⟨j, v⟩

private lemma compact_innerSheet :
    IsCompact ((v.innerSheet.support∩(slotInteriors (List.ofFn v.innerSlot))ᶜ)∩ closedDisk 4) := by
  rw [show ((v.innerSheet.support∩(slotInteriors (List.ofFn v.innerSlot))ᶜ)∩ closedDisk 4) =
      f.chart.symm '' ((t.sheet.support ∩ t.puncturedRegion)∩ f.body) from ?_]
  · exact (t.bound.inter_right f.body_closed).image_of_continuousOn (f.chart.symm.continuousOn.mono
        (inter_subset_right.trans f.body_sub_target))
  ext x; constructor
  · rintro ⟨⟨k, h⟩, m⟩; have s := @Set.mem_image_of_mem _ _ f.chart _ _ m
    exact ⟨_, ⟨⟨(v.mem_innerSheet m).mp k, A.freeRegion_subset (v.ball_subset s),
            mt (v.beyond_hole m).mpr h⟩, s⟩, f.chart.symm_apply_apply (f.disk_subset_source m)⟩
  rintro ⟨x, ⟨⟨h, m⟩, ⟨y, u, rfl⟩⟩, rfl⟩; rw [f.chart.symm_apply_apply (f.disk_subset_source u)]; exact ⟨⟨(v.mem_innerSheet u).mpr h, mt (v.beyond_hole u).mp m.2⟩, u⟩

def innerFilling : DiskReading.IndexedFilling S.ballData L :=
  IndexedFilling.ofList v.innerSlot v.innerSheet {
  apart := List.pairwise_ofFn.mpr (fun i j h => v.disjoint_innerSlot h)
  fits _ r := by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp r; exact v.pullSlot_inside ..
  matching _ r := by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp r; exact v.pullSlot_matches ..
  outerCollar x i := SheetGluing.outside _ _ _ v.pull_matches_cone i
  compact := v.compact_innerSheet }

private lemma reparam_child (i : Fin r.length) :
    (r.get i).Reparam ((fillingPlug v.innerFilling f).child i) := by
  refine SeparatingCut.Slot.reparam_of_same _ _ ?_
  intro x p
  let h := (v.pullSlot (r.get i) (List.get_mem ..)).port
  have k :=
    ((((fillingPlug v.innerFilling f).child i).port.chart).open_source).mem_nhds
      ((((fillingPlug v.innerFilling f).child i).port).disk_subset_source p)
  filter_upwards [k] with w a
  exact (f.chart.apply_symm_apply (show (r.get i).port.chart w ∈ _ from a.1.2)).symm

lemma class_insert_innerFilling : t.cls = (v.exterior.insertFilling v.innerFilling).cls := by
  apply respects.reparametrization; constructor
  · change List.Forall₂ _ _ ((fillingPlug v.innerFilling f).children ++ l); rw [v.slots_eq]
    apply List.rel_append _ (List.forall₂_refl _)
    have w :=
      (show ∀ {n} (f g : Fin n → SeparatingCut.Slot S), (∀ i, (f i).Reparam (g i)) →
          List.Forall₂ SeparatingCut.Slot.Reparam (List.ofFn f) (List.ofFn g) from fun {_} f g
          h => List.forall₂_iff_get.mpr
          ⟨by simp, fun i e p => by simpa using h ⟨i, by simpa using e⟩⟩) r.get
        ((fillingPlug v.innerFilling f).child) (reparam_child v)
    rwa [List.ofFn_get] at w
  intro x a
  by_cases h : x ∈ f.inside; swap; exact (v.exterior.insertFilling_outside _ h).self_of_nhds.symm
  rw [(v.exterior.insertFilling_inside v.innerFilling (f.inside_sub h)).self_of_nhds]
  obtain ⟨y, i, rfl⟩ := h
  have w := f.disk_subset_source (Metric.ball_subset_closedBall i)
  ext b : 1
  obtain ⟨b, rfl⟩ := (f.chart.tangentIso w).surjective b
  change t.frame (f.chart y) _ = (v.innerSheet.pushforward f.chart).frame (f.chart y) _
  erw [v.innerSheet.pushforward_frame_apply f.chart w]; exact (DFunLike.congr_fun ((SheetGluing.inside _ _ _ v.pull_matches_cone
    (Metric.ball_subset_closedBall i)).self_of_nhds.trans (t.sheet.pushforward_frame f.chart.symm w)) b).symm

lemma class_eq_map_evaluation : t.cls = v.exterior.mapFiber v.innerFilling.list.evaluation :=
  v.class_insert_innerFilling.trans (v.exterior.class_insertFilling _)

end BallCut

end

end OAI.Geometry.Skein.BallSplitting.Substitution

/-! ## Blank areas and p=0 ball plus split-link relations -/

namespace OAI.Geometry.Skein.BallSplitting

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open DiskReading
section
variable (H : BallOperations) (q : AmbientSpace →L[ℝ] ℝ) {L : FramedLink}

def LinkAvoidsHyperplane := q ≠ 0 ∧ Disjoint L.sheet.support ((q ∘ Subtype.val) ⁻¹' {0})

def FillingAvoidsHyperplane (D : IndexedFilling H L) :=
  Disjoint (closedDisk 4 ∩ q ⁻¹' {0}) (D.ball.surface.support ∪ D.ball.ballUnion)

def SplitFillingsSpan :=
  ∀ (q : AmbientSpace →L[ℝ] ℝ) (L : FramedLink), LinkAvoidsHyperplane (L := L) q →
  ∀ x : Fiber H L,x∈Submodule.span ℂ {x | ∃ D : IndexedFilling H L,FillingAvoidsHyperplane H q D ∧ x=D.list.evaluation}

end
namespace Substitution
open SeparatingCut DiskReading Sector Sector.Region Sector.Region.Filling BallExterior
variable {S : Ambient} {A : Region S} {f : EmbeddedBall S.orientation} {L : FramedLink}
  {t : Region.Filling A} {r : List (SeparatingCut.Slot S)}

def EmptyBoundary (A : Region S) := ∀ x ∈ A.edge, A.boundaryFrame x =ᶠ[𝓝 x] 0

namespace EmptyBoundary
variable (v : EmptyBoundary A)

def vacuum : Region.Filling A where
  slots := []
  sheet := emptySheet S
  bodies := by simp
  apart := .nil
  collar _ i := (v _ i).symm
  matchSlots := by simp
  bound := by simp [emptySheet,FramedSubmanifold.empty]

def totalSupport (F : Region.Filling A) :=
  (F.sheet.support ∩ F.puncturedRegion) ∪ SeparatingCut.bodies F.slots

lemma totalSupport_compact (F : Region.Filling A) : IsCompact (totalSupport F) :=
  F.bound.union (bodies_compact _)

lemma frame_eq_zero_off_support (F : Region.Filling A) {x : S.X} (i : x ∈ A.carrier)
    (g : x ∉ totalSupport F) :
    F.frame x = 0 := by
  apply F.sheet.frame_zero_off_support
  exact fun y => g (Or.inl ⟨y, i, fun p => g (Or.inr (holes_subset _ p))⟩)
include v
lemma frame_zero_near_edge (F : Region.Filling A) : ∀ x ∈ A.edge, F.frame =ᶠ[𝓝 x] 0 :=
  fun x i => (F.collar _ i).trans (v x i)

lemma totalSupport_subset_free (F : Region.Filling A) : totalSupport F ⊆ A.freeRegion := by
  rintro x (⟨p,s,t⟩|h); swap; exact F.bodies h
  by_contra r; exact F.sheet.frame_ne.mpr p ((v.frame_zero_near_edge F x ⟨s, r⟩).self_of_nhds)

omit v

variable (u : S.ballData.VacuumAxioms)
include u
private def emptyFilling : DiskReading.IndexedFilling S.ballData FramedLink.empty :=
  ⟨0, Diagram.vacuumLinks, 0, BallOperations.emptyDiagram, Diagram.vacuumVal S.ballData⟩

private lemma eq_smul_empty (x : Fiber S.ballData FramedLink.empty) :
    ∃ c : ℂ, x = c • includeLabel S.ballData FramedLink.empty 0 u.unitLabel := by
  refine DirectSum.induction_on x ⟨0, by simp⟩ (fun j a => ?_) ?_
  · by_cases h : j = 0
    · subst j; obtain ⟨y, rfl⟩ := u.exists_smul_unitLabel a; exact ⟨y, map_smul (includeLabel S.ballData _ _) ..⟩
    let := u.subsingleton_of_ne_zero j h; use 0; change includeLabel _ _ _ a = _; rw [Subsingleton.elim a 0, map_zero, zero_smul]
  exact fun _ _ ⟨a, i⟩ ⟨b, e⟩ => ⟨a+b, by rw [i, e, add_smul]⟩

private lemma evaluation_emptyFilling :
    (EmptyBoundary.emptyFilling (S := S)).list.evaluation = includeLabel S.ballData FramedLink.empty
      0 u.unitLabel := by
  rw [Filling.evaluation_list]
  have k : (EmptyBoundary.emptyFilling (S:=S)).degree=0 := by simp [EmptyBoundary.emptyFilling,IndexedFilling.degree,outputDegree,u.shift_zero]; try rfl
  have lift (i j : Bidegree) (x : S.ballData.Label FramedLink.empty i) (y : S.ballData.Label FramedLink.empty j) (h : i=j) (g : HEq x y) : includeLabel _ _ _ x=includeLabel _ _ _ y := by subst j; cases eq_of_heq g; rfl
  exact lift _ _ _ _ k u.unit_eval

include v
lemma mem_vacuum_span_of_enclosed (i : f.body ⊆ A.freeRegion) (g : totalSupport t ⊆ f.inside) :
    t.cls ∈ Submodule.span ℂ {v.vacuum.cls} := by
  have b : BallCut t [] t.slots f FramedLink.empty := by
    refine ⟨i, (List.append_nil _).symm, subset_union_right.trans g, by simp, ?_⟩
    intro x y
    rw [FramedLink.empty_cone, FramedSubmanifold.pushforward_empty]; change t.frame=ᶠ[𝓝 x] 0
    filter_upwards [(totalSupport_compact t).isClosed.isOpen_compl.mem_nhds
        (fun a => Set.disjoint_left.mp f.inside_disj_boundary (g a) y), A.freeRegion_open.mem_nhds
        (i (f.boundary_sub y))] with x j l
    exact frame_eq_zero_off_support t (A.freeRegion_subset l) j
  obtain ⟨x, hx⟩ := eq_smul_empty u b.innerFilling.list.evaluation
  let F := b.exterior.insertFilling (EmptyBoundary.emptyFilling (S := S)); have a : F.cls = v.vacuum.cls := by
    apply respects.reparametrization; refine .of_agree rfl ?_
    intro x m; by_cases h : x ∈ f.inside; swap; exact (b.exterior.insertFilling_outside _ h).self_of_nhds.trans (frame_eq_zero_off_support t m (mt (fun x => g x) h))
    refine (b.exterior.insertFilling_inside (EmptyBoundary.emptyFilling (S := S))
        (f.inside_sub h)).self_of_nhds.trans ?_
    change (FramedSubmanifold.pushforward (FramedSubmanifold.empty AmbientSpace AmbientSpace 2) f.chart).frame x = _; rw [FramedSubmanifold.pushforward_empty]; rfl
  rw [b.class_eq_map_evaluation, hx, ← evaluation_emptyFilling u, map_smul,
      ← b.exterior.class_insertFilling, a]
  exact (Submodule.span ℂ _).smul_mem _ (Submodule.subset_span rfl)

def Avoids (Y : Set S.X) := Disjoint (totalSupport t) Y

def avoidanceSpan (Y : Set S.X) : Submodule ℂ (SkeinModule A) := Submodule.span ℂ {x | ∃ F : Region.Filling A, Avoids (t:=F) Y ∧ x=F.cls}

variable (Y : Set S.X) (b : BallCut t t.slots [] f L) (q : AmbientSpace →L[ℝ] ℝ)
    (hyp : Disjoint (SeparatingCut.bodies t.slots) Y) (eq : ∀ x ∈ closedDisk 4, f.chart x ∈ Y ↔
        q x = 0)
    (blank : ∀ x ∈ Y, x ∈ A.carrier → x ∉ f.inside → t.frame x = 0)
omit v u

include b eq blank in
lemma link_avoids (l : q ≠ 0) : LinkAvoidsHyperplane (L := L) q := by
  use l; apply Set.disjoint_left.mpr
  intro x p d
  have g := Metric.sphere_subset_closedBall x.prop
  have m : f.chart x ∈ f.boundary := ⟨_, x.prop, rfl⟩
  have y :=
    blank _ ((eq _ g).mpr d) (A.freeRegion_subset (b.ball_subset (f.boundary_sub m)))
      (Set.disjoint_right.mp f.inside_disj_boundary m)
  have a : (f.chart x) ∈ (L.cone.pushforward f.chart).support :=
    (L.cone.mem_pushforward_apply _ (f.disk_subset_source g)).mpr
      (by simpa using ((L.cone_radial 0 x).mpr p))
  exact (FramedSubmanifold.frame_ne _).mpr a ((b.matches_link _ m).self_of_nhds.symm.trans y)

include b eq blank hyp
private lemma inserted_avoids (D : DiskReading.IndexedFilling S.ballData L)
    (t' : FillingAvoidsHyperplane S.ballData q D) :
    Avoids (t := b.exterior.insertFilling D) Y := by
  apply Set.disjoint_left.mpr
  let d := Set.disjoint_left.mp t'

  rintro x (⟨p,s⟩|j) k
  · by_cases u : x ∈ f.inside; swap; exact (FramedSubmanifold.frame_ne _).mpr p ((b.exterior.insertFilling_outside D u).self_of_nhds.trans (blank x k s.1 u))
    obtain ⟨y, g, rfl⟩ := u; have t := Metric.ball_subset_closedBall g
    apply d (show y ∈ _ from ⟨t, (eq y t).mp k⟩)
    apply Or.inl; rw [← FramedSubmanifold.mem_pushforward_apply _ f.chart (f.disk_subset_source t), ← FramedSubmanifold.frame_ne]; exact (b.exterior.insertFilling_inside D (mem_image_of_mem _ t)).self_of_nhds ▸ (FramedSubmanifold.frame_ne _).mpr p
  change x∈ SeparatingCut.bodies ((fillingPlug D f).children ++ t.slots) at j; rw [bodies_append] at j; rcases j with i|i; swap; exact Set.disjoint_left.mp hyp i k
  obtain ⟨_, i, s⟩ := (mem_bodies _).mp i; obtain ⟨r, rfl⟩ := List.mem_ofFn.mp i
  change x ∈ (Substitution.childPort (fillingPlug D f) r).body at s; rw [Substitution.childPort, EmbeddedBall.place_body] at s
  obtain ⟨y, m, rfl⟩ := s; have t := Metric.ball_subset_closedBall (D.ball.interior _ m); exact d (show y ∈ _ from ⟨t, (eq y t).mp k⟩) (Or.inr ((subset_iUnion _ _) m))

lemma mem_avoidanceSpan (hn : q ≠ 0) (h : SplitFillingsSpan S.ballData) :
    t.cls ∈ avoidanceSpan Y := by
  have w : b.innerFilling.list.evaluation ∈ _ :=
    h q L (link_avoids Y b q eq blank hn) b.innerFilling.list.evaluation
  rw [b.class_eq_map_evaluation]
  refine Submodule.span_induction (p := fun x (_ : x ∈ Submodule.span ℂ _) => b.exterior.mapFiber
      x ∈ avoidanceSpan Y) ?_ ?_ ?_ ?_ w
  · rintro _ ⟨D, u, rfl⟩; rw [← b.exterior.class_insertFilling]; exact Submodule.subset_span ⟨_, inserted_avoids Y b q hyp eq blank D u, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ x' y'; rw [map_add]; exact Submodule.add_mem _ x' y'
  intro x y _ i; rw [map_smul]; exact Submodule.smul_mem _ x i

end EmptyBoundary
end Substitution

end

end OAI.Geometry.Skein.BallSplitting

namespace OAI.Geometry.Skein.BallSplitting

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum ENNReal
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open DiskReading SeparatingCut SeparatingCut.Straightening Substitution Sector Sector.Region
  Sector.Region.Filling
open RadialCoordinates

variable {S : Ambient} {A : Region S} {c : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace
    AmbientSpace S.X}
    {Y : Set S.X} {L : FramedLink} {x y : ℝ}

theorem cone_invariant_under_scaling (L : FramedLink) (x : ℝ) :
    L.cone.pushforward (ofLinearEquiv (radialDilation x)) = L.cone := by
  apply FramedSubmanifold.ext_frame; funext y; ext i : 1
  obtain ⟨z, rfl⟩ := (radialDilation x).surjective y
  let e := tangentIso (ofLinearEquiv (radialDilation x)) (x := z) (by trivial)
  obtain ⟨i, rfl⟩ := e.surjective i
  change (L.cone.pushforward (ofLinearEquiv (radialDilation x))).frame (radialDilation x z)
    ((ofLinearEquiv (radialDilation x)).tangent z _) = L.cone.frame _
    ((ofLinearEquiv (radialDilation x)).tangent z _)
  erw [FramedSubmanifold.pushforward_frame_apply L.cone _ (show z ∈ (ofLinearEquiv (radialDilation x)).source from trivial), tangent_ofLinearEquiv]; exact (DFunLike.congr_fun (cyl_pull L x z) i).symm

structure RadialChart (S : Ambient) (A : Region S) where
  chart : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace AmbientSpace S.X
  source_eq : chart.source = univ
  target_subset : chart.target ⊆ A.freeRegion
  preserves_orientation : ℬ.PreservesOrientation S.orientation chart

namespace RadialChart
variable (T : RadialChart S A)

def ball (x : ℝ) :=
  (roundPort x).place T.chart T.preserves_orientation (T.source_eq.symm ▸ subset_univ _)

lemma body (x) :
    (T.ball x).body = T.chart '' Metric.closedBall (0 : AmbientSpace) (Real.exp x) := by
  rw [ball, EmbeddedBall.place_body, body_roundPort]

lemma inside (x) : (T.ball x).inside = T.chart '' Metric.ball (0 : AmbientSpace) (Real.exp x) := by
  rw [ball, EmbeddedBall.place_inside, inside_roundPort]

lemma ball_subset (x : ℝ) : (T.ball x).body ⊆ A.freeRegion := by
  rw [body]; rintro _ ⟨y, i, rfl⟩; exact T.target_subset (T.chart.mem_target (by simp [T.source_eq]))

lemma ball_mono (h : x ≤ y) :
    (T.ball x).inside ⊆ (T.ball y).inside ∧ (T.ball x).body ⊆ (T.ball y).body := by
  rw [inside, inside, body, body]; constructor <;> gcongr

lemma enclose {K} (h : K ⊆ T.chart.target) (k : IsCompact K) : ∃ x, K ⊆ (T.ball x).inside := by
  obtain ⟨r, t, v⟩ :=
    ((k.image_of_continuousOn (T.chart.symm.continuousOn.mono h)).isBounded.subset_ball_lt 0 0)
  refine ⟨Real.log r, ?_⟩; rw [T.inside, Real.exp_log t]; exact fun x m => ⟨_, v (mem_image_of_mem _ m), T.chart.apply_symm_apply (h m)⟩

def cylinderChart : Manifold.SmoothPartialEquiv CylinderModel AmbientSpace SphereCylinder S.X :=
  radial.trans T.chart

@[simp] lemma cylinderChart_source : T.cylinderChart.source = univ := by
  simp [cylinderChart, T.source_eq, radial]

def radialBand (I : Set ℝ) := T.cylinderChart '' (I ×ˢ (univ : Set ThreeSphere))

lemma mem_ball_of_le {z : SphereCylinder} {t : ℝ} (u : z.1 ≤ t) :
    T.cylinderChart z ∈ (T.ball t).body := by
  rw [body]; exact mem_image_of_mem _ (show radial z ∈ _ by rw [← body_roundPort]; exact radial_mem_body.mpr u)

lemma not_mem_interior_of_ge {z : SphereCylinder} {t : ℝ} (u : t ≤ z.1) :
    T.cylinderChart z ∉ (T.ball t).inside := by
  rw [inside, ← inside_roundPort]; exact mt ((T.chart.injOn_source.mem_image_iff (T.source_eq.symm ▸ subset_univ _) (by rw [T.source_eq]; exact Set.mem_univ (radial z))).mp)
    (mt radial_mem_inside.mp (not_lt.mpr u))

variable (F : Region.Filling A) (d : Disjoint (T.radialBand (Icc x y))
    (SeparatingCut.bodies F.slots))
    (q : AmbientSpace →L[ℝ] ℝ)
    (v : ∀ (z : AmbientSpace), T.chart z ∈ Y ↔ q z = 0)
    (z : Disjoint (EmptyBoundary.totalSupport F ∩ ((T.ball x).inside)ᶜ) Y)
    (u : x < y)

lemma radialBand_compact (L : Set ℝ) (i : IsCompact L) : IsCompact (T.radialBand L) :=
  (i.prod isCompact_univ).image_of_continuousOn (T.cylinderChart.continuousOn.mono
      (T.cylinderChart_source.symm ▸ subset_univ _))

include d in
lemma compact_slice :
    IsCompact (((Icc x y) ×ˢ univ)∩ (F.sheet.pushforward T.cylinderChart.symm).support) := by
  rw [show _ ∩ _ = T.cylinderChart.symm '' ((F.sheet.support∩ F.puncturedRegion) ∩
        T.radialBand (Icc x y)) from ?_]
  · apply (F.bound.inter_right (T.radialBand_compact _
          isCompact_Icc).isClosed).image_of_continuousOn
    exact T.cylinderChart.symm.continuousOn.mono (by rintro _ ⟨p, z, s, rfl⟩; exact T.cylinderChart.mem_target (by simp))
  ext z; constructor
  · intro ⟨a, b⟩; have g := T.cylinderChart.mem_target (x := z) (by simp)
    have v : T.cylinderChart z ∈ T.radialBand (Icc x y) := mem_image_of_mem _ a
    exact ⟨_, ⟨⟨(FramedSubmanifold.mem_pushforward F.sheet _ (show z ∈
            T.cylinderChart.source by simp)).mp b, A.freeRegion_subset (T.target_subset g.1),
      Set.disjoint_left.mp (d.mono_right (holes_subset _)) v⟩,v⟩,T.cylinderChart.symm_apply_apply (by simp)⟩
  rintro ⟨_, ⟨s, w, p, rfl⟩, rfl⟩; rw [T.cylinderChart.symm_apply_apply (by simp)]; exact ⟨p, (FramedSubmanifold.mem_pushforward F.sheet _ (show w ∈ T.cylinderChart.source by simp)).mpr s.1⟩

include d in
lemma exists_straight_slice (v : x < y) :
    ∃ t ∈ Ioo x y, RegularSlice (F.sheet.pushforward T.cylinderChart.symm) t := by
  let K :=
    (Icc x y ×ˢ (univ : Set ThreeSphere)) ∩ (F.sheet.pushforward T.cylinderChart.symm).support
  have k : IsCompact K := T.compact_slice F d
  have g :=
    Straightening.critical_values_bound Prod.fst Straightening.TimeSpace.sm_fst (K := K) k
      (p := F.sheet.pushforward T.cylinderChart.symm) inter_subset_right
  have a : (2: ENNReal)/3< Module.finrank ℝ ℝ := by rw [Module.finrank_self,ENNReal.div_lt_iff] <;> norm_num
  obtain ⟨t, s, h⟩ :=
    (dense_compl_of_dimH_lt_finrank (g.trans_lt a)).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr v)
  refine ⟨t, h, ⟨fun w p => ?_, fun w p => ?_⟩⟩
  · by_contra i; exact s ⟨(t, w), ⟨⟨⟨Ioo_subset_Icc_self h, trivial⟩, p⟩, p, i⟩, rfl⟩
  filter_upwards [k.isClosed.isOpen_compl.mem_nhds (show (t, w) ∈ Kᶜ from fun s => p s.2),
    (continuousAt_fst (p := (t, w))).eventually (isOpen_Ioo.mem_nhds h)] with z w v
  exact fun s => w ⟨⟨Ioo_subset_Icc_self v, trivial⟩, s⟩

private lemma boundary_subset_range (t : ℝ) :
    (T.ball t).boundary ⊆ range (fun z : ThreeSphere => T.cylinderChart (t, z)) := by
  rintro _ ⟨y, p, rfl⟩; exact ⟨⟨y, p⟩, rfl⟩

namespace Straighten
variable {m : PositiveDiffeomorph S} {t : ℝ}
  (w : RegularSlice (F.sheet.pushforward T.cylinderChart.symm) t) (f : SphereCylinder → ThreeSphere)
  (h : m.SupportedIn A.freeRegion)
    (a : ∀ i, Straightening.StraightensFrame (F.sheet.pushforward T.cylinderChart.symm).frame
        (Straightening.TimeSpace.prod w.strand.frame) f t i)
    (b : ∀ i : ThreeSphere, m.f.symm ∘ T.cylinderChart=ᶠ[𝓝 (t, i)] T.cylinderChart ∘
        Straightening.TimeSpace.tag f)
open SeparatingCut.FrameField
include a b
lemma product_frame (i) :
    FrameField.pull CylinderModel T.cylinderChart (F.push m h).frame =ᶠ[𝓝 (t, i)]
      Straightening.TimeSpace.prod w.strand.frame := by
  rw [show (F.push m h).frame = FrameField.pull AmbientSpace m.f.symm F.frame from funext
      (Filling.push_frame F m h)]
  have j := (T.cylinderChart_source).symm ▸ Set.mem_univ (t, i)
  calc
    _ =ᶠ[𝓝 (t, i)] FrameField.pull CylinderModel (m.f.symm∘ T.cylinderChart) F.frame := pull_comp _ (.of m.f.symm.contMDiff) (chartSM _ j)
    _ =ᶠ[𝓝 (t, i)] FrameField.pull CylinderModel (T.cylinderChart∘ Straightening.TimeSpace.tag f) F.frame := pull_congr _ _ (b i)
    _ =ᶠ[𝓝 (t, i)] FrameField.pull CylinderModel (Straightening.TimeSpace.tag f) (FrameField.pull CylinderModel T.cylinderChart F.frame) :=
      (through _ (chartSM T.cylinderChart j) (Straightening.TimeSpace.smooth_tag (a i).smoothNear) (a i).tag_id).symm
    _ =ᶠ[𝓝 (t, i)] FrameField.pull CylinderModel (Straightening.TimeSpace.tag f) (F.sheet.pushforward T.cylinderChart.symm).frame :=
      FrameField.pull_eventuallyEq _ (a i).tendsto
        (Eventually.of_forall fun s => (F.sheet.pushforward_frame T.cylinderChart.symm (show s ∈ T.cylinderChart.source by simp)).symm)
    _ =ᶠ[𝓝 (t, i)] Straightening.TimeSpace.prod w.strand.frame := (a i).pull

abbrev link (k : RegularSlice (F.sheet.pushforward T.cylinderChart.symm) t) : FramedLink :=
  ⟨k.strand, k.closed⟩

lemma aligned :
    ∀ z ∈ (T.ball t).boundary, (F.push m h).frame =ᶠ[𝓝 z] ((link T F w).cone.pushforward
        (T.ball t).chart).frame := by
  have e (L : FramedLink) :
      L.cone.pushforward (T.ball t).chart = L.cylinder.pushforward T.cylinderChart := by
    change L.cone.pushforward ((ofLinearEquiv (radialDilation t)).trans T.chart) = (L.cylinder.pushforward _); rw [← FramedSubmanifold.pushforward_pushforward, cone_invariant_under_scaling, cylinderChart, ← FramedSubmanifold.pushforward_pushforward]; rfl
  intro wpt hwpt; obtain ⟨z, rfl⟩ := boundary_subset_range T t hwpt; rw [e]
  apply (T.cylinderChart.eventually_iff_comp (x := (t, z)) (by simp)).mpr
  filter_upwards [product_frame T F w f h a b z] with p e
  apply ContinuousLinearMap.ext; intro i
  obtain ⟨i, rfl⟩ := (T.cylinderChart.tangentIso (x := p) (by simp)).surjective i
  rw [Straightening.TimeSpace.prod_formula] at e
  exact (DFunLike.congr_fun e i).trans ((link T F w).cylinder.pushforward_frame_apply _
      (show p ∈ _ from T.cylinderChart_source.symm ▸ Set.mem_univ p) i).symm

end Straighten

variable {t : ℝ}

private def offHyperplane (q : AmbientSpace →L[ℝ] ℝ) := {y : ThreeSphere | q y ≠ 0}

include v in
lemma mem_offHyperplane_iff (s : ℝ) (p : ThreeSphere) :
    T.cylinderChart (s, p) ∉ Y ↔ p ∈ offHyperplane q := by
  change T.chart (Real.exp s • (p : AmbientSpace)) ∉ _ ↔ q p ≠ 0
  rw [v, map_smul]; simp [Real.exp_ne_zero]

include v z in
private lemma support_subset_offHyperplane (p : x ≤ t)
    (w : RegularSlice (F.sheet.pushforward T.cylinderChart.symm) t) :
    w.strand.support ⊆ offHyperplane q := by
  intro i g; apply (T.mem_offHyperplane_iff q v t i).mp; intro f
  have h := (w.strand_mem _).mp g
  have g :=
    (F.sheet.mem_pushforward T.cylinderChart.symm (show (t, i) ∈ T.cylinderChart.source by simp)).mp
      h
  have a : T.cylinderChart (t, i) ∈ A.carrier := A.freeRegion_subset (T.target_subset (T.chart.mem_target (by rw [T.source_eq]; exact Set.mem_univ (radial (t, i)))))
  exact Set.disjoint_left.mp z ⟨by
    by_contra e; exact F.sheet.frame_ne.mpr g (EmptyBoundary.frame_eq_zero_off_support F a e), T.not_mem_interior_of_ge (show _ from p)⟩ f

include v z
lemma exists_cut_avoiding (b : Disjoint (T.ball y).body (SeparatingCut.bodies F.slots)) (u : x < y)
    (hn : q ≠ 0) (r : Disjoint (SeparatingCut.bodies F.slots) Y)
    (h : SplitFillingsSpan S.ballData) : F.cls ∈ EmptyBoundary.avoidanceSpan Y := by
  let D := (Icc x y) ×ˢ offHyperplane q
  have d : Disjoint (T.radialBand (Icc x y)) (SeparatingCut.bodies F.slots) := b.mono_left (by
    rintro _ ⟨p, i, rfl⟩; exact T.mem_ball_of_le i.1.2)
  obtain ⟨t, i, k⟩ := T.exists_straight_slice F d u
  have o : IsOpen (offHyperplane q) :=
    (isClosed_singleton.preimage (q.continuous.comp continuous_subtype_val)).isOpen_compl
  obtain ⟨m, a, f, l, p⟩ := realize_by_isotopy (P := Euclidean 3) T.cylinderChart k (show D ⊆ T.cylinderChart.source by rw [T.cylinderChart_source]; exact subset_univ _)
    (Icc_mem_nhds i.1 i.2) isCompact_Icc k.closed.isCompact o (support_subset_offHyperplane T F q v z i.1.le k)
  have d' :=
    d.mono_left (show T.cylinderChart '' D ⊆ _ from image_mono (prod_mono Subset.rfl
          (subset_univ _)))
  have w : m.IsotopicIn A.freeRegion := a.mono (by rintro _ ⟨p, i, rfl⟩; exact T.target_subset (T.chart.mem_target (by rw [T.source_eq]; exact Set.mem_univ (radial p))))
  let g := F.push m w.within
  have e : SeparatingCut.bodies g.slots = SeparatingCut.bodies F.slots := by
    unfold g; rw [push_slots, push_bodies, EqOn.image_eq (s := SeparatingCut.bodies F.slots) (f₁ := (⇑m.f)) (f₂ := id) (fun x i =>
      a.within.apply (Set.disjoint_right.mp d' i)), Set.image_id]
  let s := Straighten.link T F k
  have u : BallCut g g.slots [] (T.ball t) s := {
    ball_subset := T.ball_subset t
    slots_eq := rfl
    inside_subset := by simp
    outside_disjoint := e.symm ▸ b.mono_left (T.ball_mono i.2.le).2
    matches_link := Straighten.aligned T F k f w.within l (fun i=> p i (by simp)) }
  rw [respects.move F m w]; apply EmptyBoundary.mem_avoidanceSpan Y u q (e.symm ▸ r) _ _ hn h
  · intro x k; change T.chart (Real.exp t • x) ∈ Y ↔ _; rw [v, map_smul]; simp [Real.exp_ne_zero]
  intro p u m n
  have j : p ∉ T.cylinderChart '' D := by
    rintro ⟨⟨p, q⟩, j, rfl⟩; exact ((mem_offHyperplane_iff T _ v _ _).mpr j.2) u
  exact (a.within.fixed j F.sheet).self_of_nhds.trans (EmptyBoundary.frame_eq_zero_off_support _ m
      (fun k => Set.disjoint_left.mp z ⟨k, mt (fun p => (T.ball_mono i.1.le).1 p) n⟩ u))

end RadialChart

end

end OAI.Geometry.Skein.BallSplitting

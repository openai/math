import OAI.Geometry.Skein.ArityExtension.BallPullback

/-!
Transport and insertion in disk coordinates give the corresponding laws for evaluating fillings in
embedded balls up to a fixed arity.
-/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

lemma forall₂_iff_of_correspondence {α β γ δ : Type} {R : α→γ→Prop} {S : β→δ→Prop} {P : α→β→Prop}
    {Q : γ→δ→Prop}
    (g : ∀ {a b c d}, R a c→S b d→(P a b ↔ Q c d)) {s t x y}
    (e : List.Forall₂ R s x) (m : List.Forall₂ S t y) :
    List.Forall₂ P s t ↔ List.Forall₂ Q x y := by
  induction e generalizing t y <;> cases m
  · exact iff_of_true .nil .nil
  · exact iff_of_false (by rintro h; cases h) (by rintro h;cases h)
  · exact iff_of_false (by rintro h; cases h) (by rintro h;cases h)
  rename_i i _ ih _ _ _ _ j v
  simpa only [List.forall₂_cons] using (and_congr (g i j) (ih v))

variable {f : AmbientBall S} {L : FramedLink}

namespace CorrespondingSlot
variable {u v : DiskReading.Slot S.ballData} {x y : SeparatingCut.Slot S}
  (p : CorrespondingSlot f u x) (q : CorrespondingSlot f v y)
include p q

lemma reparam_iff (g : SphereDiffeomorph) :
    u.port.Reparametrization v.port g ↔ x.port.Reparametrization y.port g := by
  constructor
  · rintro ⟨a, b, c⟩;refine ⟨?_, ?_, ?_⟩
    · rw [←p.image_body, a, q.image_body]
    · rw [←p.image_inside, b, q.image_inside]
    · intro r
      exact (p.chart_germ _ (Metric.sphere_subset_closedBall r.prop)).self_of_nhds.symm.trans
        ((congrArg _ (c r)).trans (q.chart_germ _ (Metric.sphere_subset_closedBall (g r).prop)).self_of_nhds)

  rintro ⟨a, b, c⟩
  have i : u.port.body ⊆ f.chart.source :=
    p.insideDisk.trans (Metric.ball_subset_closedBall.trans f.disk_subset_source)
  have j : v.port.body ⊆ f.chart.source :=
    q.insideDisk.trans (Metric.ball_subset_closedBall.trans f.disk_subset_source)
  refine ⟨f.chart.injOn_source.image_eq_image_iff i j |>.mp
      ((p.image_body.trans a).trans q.image_body.symm),
    f.chart.injOn_source.image_eq_image_iff (u.port.inside_sub.trans i) (v.port.inside_sub.trans j) |>.mp
      ((p.image_inside.trans b).trans q.image_inside.symm), ?_⟩
  intro r
  exact f.chart.injOn_source (i ⟨_, Metric.sphere_subset_closedBall r.prop, rfl⟩)
    (j ⟨_, Metric.sphere_subset_closedBall (g r).prop, rfl⟩)
    ((p.chart_germ _ (Metric.sphere_subset_closedBall r.prop)).self_of_nhds.trans
      ((c r).trans (q.chart_germ _ (Metric.sphere_subset_closedBall (g r).prop)).self_of_nhds.symm))

lemma reparamSlot_iff :
    u.Reparam v ↔ x.Reparam y := by
  rw [p.label_eq, q.label_eq]; constructor
  · rintro ⟨⟨g, h, a⟩⟩; exact ⟨g, (reparam_iff p q _).mp h,
      congrArg (fun t : DiskReading.Slot S.ballData => Slot.mk y.port t.link t.deg t.label) a⟩
  rintro ⟨g, h, a⟩; exact ⟨g, (reparam_iff p q _).mpr h,
    congrArg (fun s : SeparatingCut.Slot S => Slot.mk v.port s.link s.deg s.label) a⟩

end CorrespondingSlot

variable {F G : BallFilling f L} {u v : DiskReading.Filling S.ballData L}
    (r : CorrespondingFilling F u) (s : CorrespondingFilling G v)
namespace CorrespondingFilling
include r s

lemma reparam_iff :
    u.Reparam v ↔ F.Reparametrization G := by
  have i :=
    forall₂_iff_of_correspondence CorrespondingSlot.reparamSlot_iff r.slots_match s.slots_match
  constructor
  · rintro ⟨e, h⟩; refine ⟨i.mp e, ?_⟩
    rintro _ ⟨⟨x, w, rfl⟩, y⟩
    ext a : 1
    obtain ⟨a, rfl⟩ := (f.chart.tangentIso (f.disk_subset_source w)).surjective a
    exact DFunLike.congr_fun ((r.pullback_frame x w).symm.trans
      ((h (mt (r.mem_holes_iff w).mp y)).trans (s.pullback_frame x w))) a
  rintro ⟨e, h⟩; refine ⟨i.mpr e, ?_⟩
  intro x a
  by_cases w : x ∈ disk 4
  · have j := Metric.ball_subset_closedBall w
    rw [r.pullback_frame _ j, s.pullback_frame _ j, h (x := f.chart x) ⟨⟨x, j, rfl⟩,
          mt (r.mem_holes_iff j).mpr a⟩]
  rw [(u.valid.outerCollar _ w).self_of_nhds, (v.valid.outerCollar _ w).self_of_nhds]

end CorrespondingFilling

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open DiskReading.Filling
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace AmbientSpace M] [ChartedSpace AmbientSpace N]

lemma frame_move_germ_iff {f g : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace M N} {x}
    (i : x ∈ f.source) (j : x ∈ g.source)
    (r : (f : M→N)=ᶠ[𝓝 x] g) {U V : FramedSubmanifold AmbientSpace M 2} :
    (U.pushforward f).frame=ᶠ[𝓝 (f x)](V.pushforward g).frame ↔ U.frame=ᶠ[𝓝 x] V.frame := by
  refine (f.eventually_iff_comp i).trans ?_
  have h :
      ∀ᶠ w in 𝓝 x, ((U.pushforward f).frame (f w) = (V.pushforward g).frame (f w) ↔ U.frame w =
          V.frame w) := by
    filter_upwards [f.open_source.mem_nhds i, g.open_source.mem_nhds j, r.eventually_nhds] with w a
      b h
    have w₁ : f w = g w := h.self_of_nhds
    have t := tangent_congr f g h
    constructor <;> intro d
    · ext u : 1
      rw [← U.pushforward_frame_apply _ a, ← V.pushforward_frame_apply _ b, d, w₁, t]
    ext u : 1
    obtain ⟨u, rfl⟩ := (f.tangentIso a).surjective u
    rw [tangentIso_apply, U.pushforward_frame_apply _ a, t, w₁, V.pushforward_frame_apply _ b, d]
  exact eventually_congr h

variable {f g : AmbientBall S} {L : FramedLink}
    (d : DiskIsotopy) (ψ : AmbientChart S)
    (way : ∀ x ∈ closedDisk 4, (ψ ∘ f.chart)=ᶠ[𝓝 x] (g.chart ∘ d.diffeo))

include way in
lemma CorrespondingSlot.transportsSlot_iff {u v : DiskReading.Slot S.ballData}
    {s t : SeparatingCut.Slot S} (p : CorrespondingSlot f u s) (q : CorrespondingSlot g v t) :
    Slot.Same (shift u d.diffeo d.oriented) v ↔ TransportsSlot ψ s t := by
  have val :
      (v = (shift u d.diffeo d.oriented).rechart v.port) ↔ t = ⟨t.port, s.link, s.deg, s.label⟩ := by
    rw [p.label_eq, q.label_eq]
    exact ⟨fun i => congrArg (fun x : DiskReading.Slot S.ballData => Slot.mk t.port x.link x.deg
          x.label) (a₂ := (shift u d.diffeo d.oriented).rechart v.port) i,
      fun i => congrArg (fun x : SeparatingCut.Slot S => Slot.mk v.port x.link x.deg x.label) i⟩
  rw [Slot.Same, TransportsSlot, val]; refine and_congr_right fun _ => ?_
  unfold EmbeddedBall.SameGerm
  refine forall_congr' (fun x => forall_congr' fun i => eventually_congr ?_)
  have j : ∀ᶠ w in 𝓝 x, ψ (f.chart (u.port.chart w)) = g.chart (d.diffeo (u.port.chart w)) :=
    (u.port.chart.continuousAt (u.port.disk_subset_source i)).eventually
      (way _ (Metric.ball_subset_closedBall (p.insideDisk ⟨_, i, rfl⟩)))
  have n (a : DiskReading.Slot S.ballData) (z : InsideDisk a.port) :
      ∀ᶠ w in 𝓝 x, a.port.chart w ∈ disk 4 :=
    (a.port.chart.continuousAt (a.port.disk_subset_source i)).eventually (Metric.isOpen_ball.mem_nhds (z ⟨_, i, rfl⟩))
  filter_upwards [p.chart_germ x i, q.chart_germ x i, j, n u p.insideDisk, n v q.insideDisk] with w
    a b h r u'

  change _ ↔ ψ (s.port.chart w) = _
  rw [←show f.chart _ = _ from a, ←show g.chart _ = _ from b, h]
  exact Iff.symm (g.chart.injOn_source.eq_iff (g.disk_subset_source (Metric.ball_subset_closedBall
          ((d.mem_disk_iff _).mpr r)))
    (g.disk_subset_source (Metric.ball_subset_closedBall u')))

namespace CorrespondingFilling
variable {u v : DiskReading.Filling S.ballData L} {F : BallFilling f L} {G : BallFilling g L}
   (p : CorrespondingFilling F u) (q : CorrespondingFilling G v)
include p q way

lemma transport_slots_iff :
    List.Forall₂ Slot.Same (u.holes.map fun k => shift k d.diffeo d.oriented) v.holes ↔
    List.Forall₂ (TransportsSlot ψ) F.slots G.slots := by
  rw [List.forall₂_map_left_iff]; refine forall₂_iff_of_correspondence ?_ p.slots_match q.slots_match; exact CorrespondingSlot.transportsSlot_iff d ψ way

lemma frame_germ_iff (src : f.body ⊆ ψ.source)
    {x} (i : x ∈ closedDisk 4) :
    (G.frame=ᶠ[𝓝 (ψ (f.chart x))] (F.sheet.pushforward ψ).frame) ↔
      v.sheet.frame=ᶠ[𝓝 (d.diffeo x)] (u.sheet.pushforward
          d.diffeo.toPartialDiffeomorph).frame := by
  have y := src ⟨x, i, rfl⟩
  have z := g.disk_subset_source ((d.mem_closedDisk_iff _).mpr i)
  have hi :
      (F.sheet.pushforward ψ).frame=ᶠ[𝓝 (ψ (f.chart x))]
        ((u.sheet.pushforward d.diffeo.toPartialDiffeomorph).pushforward g.chart).frame := by
    refine (FillingTransport.frame_move_congr ψ (Z := F.sheet) y (p.frame_germ i)).trans ?_

    rw [FramedSubmanifold.pushforward_pushforward, FramedSubmanifold.pushforward_pushforward]
    exact (frame_move_germ_iff (f := f.chart.trans ψ) (g := d.diffeo.toPartialDiffeomorph.trans
          g.chart)
      ⟨f.disk_subset_source i, y⟩ ⟨trivial, z⟩ (way x i)).mpr EventuallyEq.rfl
  rw [show ψ (f.chart x) = g.chart (d.diffeo x) from (way x i).self_of_nhds] at hi ⊢
  have h :=
    frame_move_germ_iff (U := v.sheet) (V := u.sheet.pushforward d.diffeo.toPartialDiffeomorph) z z
      EventuallyEq.rfl
  exact ⟨fun i' => h.mp ((q.frame_germ ((d.mem_closedDisk_iff _).mpr i)).symm.trans (i'.trans hi)),
    fun i' => (q.frame_germ ((d.mem_closedDisk_iff _).mpr i)).trans ((h.mpr i').trans hi.symm)⟩

lemma transport_sheet_iff (src : f.body ⊆ ψ.source) :
    u.sheet.pushforward d.diffeo.toPartialDiffeomorph = v.sheet ↔
    ∀ x ∈ f.body, G.frame=ᶠ[𝓝 (ψ x)] (F.sheet.pushforward ψ).frame := by
  constructor
  · rintro w _ ⟨x, i, rfl⟩; exact (frame_germ_iff d ψ way p q src i).mpr (by rw [w])
  intro w
  apply FramedSubmanifold.ext_frame
  funext y
  obtain ⟨x, rfl⟩ := d.diffeo.surjective y
  by_cases i : x ∈ closedDisk 4
  · exact ((frame_germ_iff d ψ way p q src i).mp (w _ ⟨x, i, rfl⟩)).self_of_nhds.symm

  have t : x ∉ disk 4 := mt (fun h => Metric.ball_subset_closedBall h) i
  have h : v.sheet.frame=ᶠ[𝓝 x] u.sheet.frame :=
    (v.valid.outerCollar x t).trans (u.valid.outerCollar x t).symm
  have k := (frame_move_germ_iff (U := u.sheet) (V := v.sheet)
    (f := d.diffeo.toPartialDiffeomorph) (g := refl AmbientSpace _)
    trivial trivial (d.eventuallyEq_id t)).mpr h.symm
  rw [FramedSubmanifold.pushforward_refl] at k
  exact k.self_of_nhds

omit way

lemma isotopy_iff_transport : Nonempty (u.Isotopy v) ↔ Nonempty (FillingTransport F G) := by
  constructor
  · rintro ⟨c⟩
    let d : DiskIsotopy := ⟨c.e, c.positive, c.move, c.fixed_off_disk⟩
    let ψ := f.chart.symm.trans (c.e.toPartialDiffeomorph.trans g.chart)
    have here : f.body ⊆ ψ.source := by
      rintro _ ⟨x, i, rfl⟩
      refine ⟨f.chart.mem_target (f.disk_subset_source i), trivial, ?_⟩
      change c.e (f.chart.symm (f.chart x)) ∈ g.chart.source; rw [f.chart.symm_apply_apply (f.disk_subset_source i)]
      exact g.disk_subset_source ((d.mem_closedDisk_iff _).mpr i)
    have way : ∀ x ∈ closedDisk 4, (ψ ∘ f.chart)=ᶠ[𝓝 x] (g.chart ∘ d.diffeo) := by
      intro x i
      filter_upwards [f.chart.open_source.mem_nhds (f.disk_subset_source i)] with w m
      exact congrArg (fun y => g.chart (c.e y)) (f.chart.symm_apply_apply m)
    exact ⟨d, ψ, S.orientation.preservesOrientation_comp
        ((Manifold.ChartOrientation.standard AmbientSpace).preservesOrientation_symm
          f.preserves_orientation)
      (ℬ.preservesOrientation_comp c.positive g.preserves_orientation), here, way, (transport_slots_iff d ψ way p q).mp c.slots, (transport_sheet_iff d ψ way p q here).mp c.transportsSheet⟩

  rintro ⟨c⟩
  exact ⟨c.diskIsotopy.diffeo, c.diskIsotopy.oriented, c.diskIsotopy.isotopy,
      c.diskIsotopy.supported, (transport_slots_iff c.diskIsotopy c.chart c.chart_comp p q).mpr
      c.transports_slots,
    (transport_sheet_iff c.diskIsotopy c.chart c.chart_comp p q c.body_subset_source).mpr c.frame_germ⟩

omit q in
lemma exists_transport (q : CorrespondingFilling G u) : Nonempty (FillingTransport F G) :=
  (isotopy_iff_transport p q).mp ⟨DiskIsotopy.refl.diffeo, DiskIsotopy.refl.oriented,
      DiskIsotopy.refl.isotopy, DiskIsotopy.refl.supported,
    List.forall₂_map_left_iff.mpr (List.forall₂_iff_get.mpr ⟨rfl,
      fun _ _ _ => ⟨rfl, fun _ _ => EventuallyEq.rfl⟩⟩), FramedSubmanifold.pushforward_refl _⟩

end CorrespondingFilling

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

variable {H : BallOperations} {L A : FramedLink}

structure BallInsertion (p g : DiskReading.Filling H L) {A : FramedLink}
    (u : DiskReading.IndexedFilling H A) (t : EmbeddedBall ℬ)
    (l r : List (DiskReading.Slot H)) (x : H.Label A u.degree) : Prop where
  collapsed_slots : p.holes = l ++ ⟨t, A, u.degree, x⟩ :: r
  expanded_slots : List.Forall₂ Slot.Same (l ++ u.children t ++ r) g.holes
  frame_outside : EqOn p.sheet.frame g.sheet.frame t.insideᶜ
  frame_inside : EqOn (u.ball.surface.pushforward t.chart).frame g.sheet.frame t.inside

variable {p g : DiskReading.Filling H L} {u : DiskReading.IndexedFilling H A} {t : EmbeddedBall ℬ}
namespace BallInsertion
variable {l r} {x : H.Label A u.degree} (v : BallInsertion p g u t l r x)
include v

lemma mem_slots : Slot.mk t A u.degree x ∈ p.holes :=
  v.collapsed_slots ▸ List.mem_append.mpr (Or.inr (List.mem_cons_self ..))

lemma insideDisk : InsideDisk t := p.valid.fits _ v.mem_slots

lemma collapsed_pullback_frame {a} (i : a ∈ closedDisk 4) :
    A.cone.frame a = (p.sheet.frame (t.chart a)).comp (t.chart.tangent a) := by
  have h := p.valid.matching _ v.mem_slots
  by_cases k : a = 0
  · subst a
    rw [p.sheet.frame_zero_off_support (t.chart 0) h.omitted, A.cone.frame_zero_off_support _
        (A.zero_not_mem_cone)]
    rfl
  exact (h.collar a i k).self_of_nhds.symm

lemma collapsed_collar {a} (i : a ∈ t.boundary) :
    p.sheet.frame =ᶠ[𝓝 a] (A.cone.pushforward t.chart).frame := by

  obtain ⟨b, w, rfl⟩ := i
  have j := Metric.sphere_subset_closedBall w
  have s := t.disk_subset_source j
  have d:b≠0:=by intro i; rw [i, unitSphere,Metric.mem_sphere] at w; simp at w
  apply (t.chart.eventually_iff_comp s).mpr
  filter_upwards [(p.valid.matching _ v.mem_slots).collar b j d,
      t.chart.open_source.mem_nhds s] with r h k
  ext c : 1
  obtain ⟨c, rfl⟩ := (t.chart.tangentIso k).surjective c
  rw [tangentIso_apply, A.cone.pushforward_frame_apply _ k]
  exact DFunLike.congr_fun h c

lemma expanded_collar {a} (i : a ∈ t.boundary) :
    g.sheet.frame =ᶠ[𝓝 a] (A.cone.pushforward t.chart).frame := by
  have k :
      (u.ball.surface.pushforward t.chart).frame=ᶠ[𝓝 a] (A.cone.pushforward t.chart).frame := by
    obtain ⟨b, j, rfl⟩ := i; have e := t.disk_subset_source (Metric.sphere_subset_closedBall j)
    exact (frame_move_germ_iff e e EventuallyEq.rfl).mpr
      (u.ball.outer_collar b (by simp [disk, show dist _ _ = 1 from j]))
  filter_upwards [k, v.collapsed_collar i] with y h j
  by_cases e : y ∈ t.inside
  · exact (v.frame_inside e).symm.trans h
  exact (v.frame_outside e).symm.trans j

lemma expanded_pullback_frame {a} (i : a ∈ closedDisk 4) :
    u.ball.surface.frame a = (g.sheet.frame (t.chart a)).comp (t.chart.tangent a) := by
  have w : (u.ball.surface.pushforward t.chart).frame (t.chart a) = g.sheet.frame (t.chart a) := by
    by_cases h : a ∈ disk 4
    · exact v.frame_inside ⟨_, h, rfl⟩
    have q := t.disk_subset_source i
    exact ((frame_move_germ_iff q q EventuallyEq.rfl).mpr
        (u.ball.outer_collar a h)).self_of_nhds.trans
      (v.expanded_collar (a := t.chart a) ⟨_, (show a ∈ disk 4∪unitSphere 4 by simpa [disk, closedDisk, unitSphere, Metric.ball_union_sphere] using i).resolve_left h, rfl⟩).self_of_nhds.symm
  rw [←w]
  exact (DFunLike.ext _ _ (u.ball.surface.pushforward_frame_apply _ (t.disk_subset_source i))).symm

end BallInsertion

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

variable {f : AmbientBall S} {L A : FramedLink} {t : EmbeddedBall ℬ}

lemma corresponds_congr {l k : List (DiskReading.Slot S.ballData)} {r}
    (a : List.Forall₂ Slot.Same l k)
    (b : List.Forall₂ (CorrespondingSlot f) k r) : List.Forall₂ (CorrespondingSlot f) l r := by
  induction a generalizing r with
  | nil => cases b; exact .nil
  | @cons x y _ _ p _ ih =>
    cases b with
    | @cons _ z _ _ h t =>
      refine .cons ⟨by unfold InsideDisk; rw [p.2.body];exact h.insideDisk, h.label_eq.trans (by rw [p.1];rfl), ?_⟩ (ih t)
      intro a i; exact ((p.2 a i).fun_comp f.chart).trans (h.chart_germ a i)

lemma corresponds_children {u : DiskReading.IndexedFilling S.ballData A}
    {r : List (SeparatingCut.Slot S)} (h : InsideDisk t)
    (b : List.Forall₂ (CorrespondingSlot f) (u.children t) r) :
    List.Forall₂ (CorrespondingSlot (pushBall f t)) u.list.holes r := by
  obtain ⟨i, j⟩ := List.forall₂_iff_get.mp b
  apply List.forall₂_iff_get.mpr; change (List.ofFn u.slot).length = r.length ∧ _
  change (List.ofFn (u.child t)).length = r.length at i

  refine ⟨by simpa using i, ?_⟩; change ∀ (n : ℕ) p q, CorrespondingSlot (pushBall f t) ((List.ofFn u.slot)[n]'p) (r[n]'q)
  intro n p q;let w:n<u.n:=by simpa using p
  have k:n<(u.children t).length:=by simp [IndexedFilling.children,w]
  have v := j n k q; simp only [IndexedFilling.children, List.get_eq_getElem, List.getElem_ofFn] at v ⊢
  exact ⟨u.ball.interior _, v.label_eq, by rw[pushBall_eq h]; exact v.chart_germ⟩

lemma exists_preimage_of_forall₂ {α β : Type} {R : α→β→Prop} {m l}
    (h : List.Forall₂ R m l) {b} (p : b ∈ l) : ∃ a ∈ m, R a b := by
  induction h with
  | nil => cases p
  | cons i r ih =>
    rcases List.mem_cons.mp p with u|u
    · exact ⟨_, List.mem_cons_self .., u.symm ▸ i⟩
    obtain ⟨a, v, w⟩ := ih u
    exact ⟨a, List.mem_cons.mpr (Or.inr v), w⟩

lemma forall₂_split_append {α β : Type} {R : α→β→Prop} {s k l} (h : List.Forall₂ R (s++k) l) :
    ∃ a b, l = a++b ∧ List.Forall₂ R s a ∧ List.Forall₂ R k b := by
  induction s generalizing l with
  | nil => exact ⟨[],l,rfl,.nil,h⟩
  | cons x s ih =>
    simp only [List.cons_append] at h
    cases h with
    | cons p q =>
      obtain ⟨a, b, d, e, f⟩ := ih q
      exact ⟨_ :: a, b, congrArg (_ :: ·) d, .cons p e, f⟩

namespace BallInsertion
variable {F : BallFilling f L} {p g : DiskReading.Filling S.ballData L}
  {u : DiskReading.IndexedFilling S.ballData A} {n} {x}
    (v : BallInsertion p g u t [] n x) (h : CorrespondingFilling F g)
include v h

lemma exists_slot_partition :
    ∃ r l, F.slots = r++l ∧ List.Forall₂ (CorrespondingSlot (pushBall f t)) u.list.holes r ∧
      List.Forall₂ (CorrespondingSlot f) n l := by
  have i := corresponds_congr v.expanded_slots h.slots_match
  rw [List.nil_append] at i
  obtain ⟨r, l, j, k, m⟩ := forall₂_split_append i
  exact ⟨r, l, j, corresponds_children v.insideDisk k, m⟩

variable {r l : List (SeparatingCut.Slot S)}
   (i : F.slots = r++l) (j : List.Forall₂ (CorrespondingSlot (pushBall f t)) u.list.holes r)
     (k : List.Forall₂ (CorrespondingSlot f) n l)

include i j k in
lemma subballCut : SubballCut F r l (pushBall f t) A where
  ball_subset := by rw [pushBall_eq v.insideDisk,EmbeddedBall.place_body]; exact Set.image_mono v.insideDisk
  slots_eq := i

  inside_subset := by
    intro y a
    obtain ⟨z, i', b⟩ := (mem_bodies _).mp a
    obtain ⟨s, -, p⟩ := exists_preimage_of_forall₂ j i'
    rw [←p.image_body] at b
    exact Set.image_mono p.insideDisk b

  outside_disjoint := by
    rw [Set.disjoint_left, pushBall_eq v.insideDisk, EmbeddedBall.place_body]
    rintro _ ⟨y, a, rfl⟩ c
    obtain ⟨z, s, w⟩ := (mem_bodies _).mp c
    obtain ⟨u', q, h⟩ := exists_preimage_of_forall₂ k s
    rw [← h.image_body] at w
    have m := p.valid.apart
    rw [v.collapsed_slots, List.nil_append, List.pairwise_cons] at m
    obtain ⟨e, u', g⟩ := w
    cases f.chart.injOn_source (f.disk_subset_source (Metric.ball_subset_closedBall (h.insideDisk u'))) (f.disk_subset_source (Metric.ball_subset_closedBall (v.insideDisk a))) g
    exact Set.disjoint_left.mp (m.1 _ q) a u'
  matches_link b a := by
    rw [pushBall_eq v.insideDisk, EmbeddedBall.place_boundary] at a
    obtain ⟨c, i, rfl⟩ := a
    let m := Metric.ball_subset_closedBall (v.insideDisk (t.boundary_sub i))
    refine (h.frame_germ m).trans ?_
    rw [pushBall_eq v.insideDisk]
    exact ((frame_move_germ_iff (f.disk_subset_source m) (f.disk_subset_source m)
          EventuallyEq.rfl).mpr
      (v.expanded_collar i)).trans (by rw [FramedSubmanifold.pushforward_pushforward]; exact EventuallyEq.rfl)

variable (c : SubballCut F r l (pushBall f t) A)

include j in
lemma corresponds_inner : CorrespondingFilling c.inner u.list where
  slots_match := j
  pullback_frame y i := by
    change u.ball.surface.frame _ = (F.frame _).comp _
    rw [pushBall_eq v.insideDisk]
    rw [v.expanded_pullback_frame i, h.pullback_frame _ (Metric.ball_subset_closedBall
          (v.insideDisk ⟨y, i, rfl⟩))]
    rw [show (t.place f.chart f.preserves_orientation _).chart = t.chart.trans f.chart from rfl,
      tangent_trans _ _ ⟨t.disk_subset_source i, f.disk_subset_source (Metric.ball_subset_closedBall (v.insideDisk ⟨y, i, rfl⟩))⟩];rfl

include k in
lemma corresponds_collapse : CorrespondingFilling (c.collapse u.degree x) p where
  slots_match := by rw [v.collapsed_slots,SubballCut.slots_collapse,List.nil_append]; exact List.Forall₂.cons (CorrespondingSlot.pushSlot v.insideDisk) k
  pullback_frame y i := by
    have m := CorrespondingSlot.pushSlot (f := f) (u := Slot.mk t A u.degree x) v.insideDisk
    by_cases a : y ∈ t.inside; swap
    · rw [v.frame_outside a, h.pullback_frame _ i]
      rw [(c.frame_collapse_outside _ _ (mt (m.mem_inside_iff i).mpr a)).self_of_nhds]
    obtain ⟨z, n, rfl⟩ := a
    rw [(c.frame_collapse_inside _ _ ((pushBall f t).inside_sub ((m.mem_inside_iff i).mp
            ⟨z, n, rfl⟩))).self_of_nhds]

    rw [pushBall_eq v.insideDisk]
    ext b : 1
    have j := t.disk_subset_source (Metric.ball_subset_closedBall n)
    obtain ⟨b, rfl⟩ := (t.chart.tangentIso j).surjective b
    change p.sheet.frame (t.chart z) (t.chart.tangent z b) =
      (A.cone.pushforward (t.chart.trans f.chart)).frame _ (f.chart.tangent _ (t.chart.tangent z b))
    rw [←FramedSubmanifold.pushforward_pushforward, FramedSubmanifold.pushforward_frame_apply _ _
        (f.disk_subset_source i), FramedSubmanifold.pushforward_frame_apply _ _ j]
    exact DFunLike.congr_fun (v.collapsed_pullback_frame (Metric.ball_subset_closedBall n)).symm b

end BallInsertion

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

variable {N : ℕ}

structure BallLawsUpTo (H : BallOperations) (N : ℕ) : Prop where
  eval_swap {K} {f g : DiskReading.Filling H K} l s t r : f.holes = l++s::t::r → g.holes = l++t::s::r → f.sheet = g.sheet →
    f.holes.length ≤ N → f.evaluation = koszulSign s.deg.1 t.deg.1 • g.evaluation
  eval_reparam {K : FramedLink} {f g : DiskReading.Filling H K} : f.Reparam g → f.holes.length ≤ N → f.evaluation = g.evaluation
  eval_insertion {K : FramedLink} {f g : DiskReading.Filling H K} : (q : f.Substitution g) → q.l=[] →
    f.holes.length ≤ N → g.holes.length ≤ N → f.evaluation = g.evaluation
  eval_isotopy {K : FramedLink} {f g : DiskReading.Filling H K} : f.Isotopy g → f.holes.length ≤ N → f.evaluation = g.evaluation
  eval_identity {K : FramedLink} (t : ℝ) (f : DiskReading.Filling H K) (j : Bidegree) (x : H.Label K j) : t < 0 →
    f.holes=[⟨roundPort t, K, j, x⟩] → f.sheet = K.cone → f.evaluation = includeLabel H K j x

namespace BallLawsUpTo
variable {H : BallOperations} {L : FramedLink}

lemma linear_first {A : FramedLink} (p : EmbeddedBall ℬ) (j : Bidegree)
    (x y : H.Label A j) (c d : ℂ) {f g h : DiskReading.Filling H L} (m : List (DiskReading.Slot H))
    (i : f.holes = ⟨p, A, j, c • x+d • y⟩ :: m)
    (t : g.holes = ⟨p, A, j, x⟩ :: m)
    (w : h.holes = ⟨p, A, j, y⟩ :: m)
    (n : f.sheet = g.sheet) (k : f.sheet = h.sheet) :
    f.evaluation = c • g.evaluation + d • h.evaluation := by
  let v : H.Label A j → DiskReading.Slot H := fun z => ⟨p, A, j, z⟩
  let u : Fin (m.length + 1) → DiskReading.Slot H := Fin.cons (v (c • x + d • y)) m.get
  let a := IndexedFilling.ofList u f.sheet (L := L) (e := by
    simp only [u, List.ofFn_succ, Fin.cons_succ, Fin.cons_zero, List.ofFn_get]; exact (i ▸ f.valid))
  have b (z : H.Label A j) : (a.updateLabel (0 : Fin (m.length+1)) z).list.holes = v z :: m := by
    unfold IndexedFilling.list; dsimp only
    erw [List.ofFn_succ];congr 1;exact List.ofFn_get _
  rw [show f = (a.updateLabel (0 : Fin (m.length+1)) _).list from Filling.ext
      (i.trans (b _).symm) rfl, show g = (a.updateLabel (0 : Fin (m.length+1))
        x).list from Filling.ext (t.trans (b _).symm) n.symm,
    show h = (a.updateLabel (0 : Fin (m.length+1)) y).list from Filling.ext (w.trans (b _).symm) k.symm]
  exact a.linear ..

open BallPullback BallIsotopy.EnclosingCut

variable {f : AmbientBall S} {F G : BallFilling f L}

lemma pullback_sheet_congr (e : F.sheet = G.sheet) :
    (BallPullback.filling F).sheet = (BallPullback.filling G).sheet :=
  FramedSubmanifold.ext_frame _ _ (funext fun x => by
    by_cases i : x ∈ disk 4
    · let h := Metric.ball_subset_closedBall i
      rw [(corresponds_filling F).pullback_frame x h, (corresponds_filling G).pullback_frame x h,
          Filling.frame, e]
    rw [((BallPullback.filling F).valid.outerCollar _ i).self_of_nhds, ((BallPullback.filling G).valid.outerCollar _ i).self_of_nhds])

def linearEvaluation (S : Ambient) (N : ℕ) : LinearEvaluation S where
  eval r := if r.slots.length ≤ N then (BallPullback.filling r).evaluation else 0
  linear_first {p K F G J m} b A j x y c d s t k g h := by
    by_cases i : m.length+1 ≤ N
    · rw [ite_eq_left (by simp[s];omega), ite_eq_left (by simp[t];omega), ite_eq_left (by simp[k];omega)]
      exact linear_first (pullBall p b) j x y c d (m.map (BallIsotopy.EnclosingCut.pullSlot p))
        (by rw[holes_filling, s];rfl) (by rw[holes_filling, t];rfl) (by rw[holes_filling, k];rfl) (pullback_sheet_congr g) (pullback_sheet_congr h)
    simp [s, t, k, i]

lemma linearEvaluation_eq (i : F.slots.length ≤ N) :
    (linearEvaluation S N).eval F = (BallPullback.filling F).evaluation :=
  ite_eq_left i

variable (g : BallLawsUpTo S.ballData N)

def truncatedEvaluation : TruncatedEvaluation S N where
  toLinearEvaluation := linearEvaluation S N
  zero_of_gt i := ite_eq_right (not_le.mpr i)
  eval_swap {p K F J} l r s t a b e := by
    by_cases i : F.slots.length ≤ N
    · rw [linearEvaluation_eq i, linearEvaluation_eq (by simpa [b, a] using i)]
      exact g.eval_swap (l.map (BallIsotopy.EnclosingCut.pullSlot p)) _ _
        (r.map (BallIsotopy.EnclosingCut.pullSlot p))
        (by rw[holes_filling, a, List.map_append, List.map_cons, List.map_cons])
        (by rw[holes_filling, b, List.map_append, List.map_cons, List.map_cons]) (pullback_sheet_congr e) (by rw[(corresponds_filling F).slots_match.length_eq];exact i)
    have j:¬J.slots.length≤N:=by simpa[a,b] using i
    simp [linearEvaluation, i, j]
  eval_reparam {p K F J} a := by
    unfold linearEvaluation; dsimp only
    exact if_ctx_congr (by rw[a.slots.length_eq])
      (fun i => g.eval_reparam (((corresponds_filling F).reparam_iff (corresponds_filling J)).mpr a)
        (by rwa[(corresponds_filling F).slots_match.length_eq,a.slots.length_eq])) (fun _=>rfl)
  eval_transport {p q K F J} c := by
    unfold linearEvaluation;dsimp only
    exact if_ctx_congr (by rw[c.transports_slots.length_eq])
      (fun i => g.eval_isotopy ((((corresponds_filling F).isotopy_iff_transport (corresponds_filling J)).mpr ⟨c⟩).some)
        (by rwa[(corresponds_filling F).slots_match.length_eq,c.transports_slots.length_eq])) (fun _=>rfl)

  eval_cut {p a K A F r l} v i m := by
    have q:F.slots.length≤N:=by simpa[v.slots_eq] using i
    erw [linearEvaluation_eq q, linearEvaluation_eq (show v.inner.slots.length ≤
          N from (show r.length ≤ _ by omega)),
      show (BallPullback.filling v.inner).evaluation = includeLabel _ _
        (BallPullback.filling v.inner).degree (BallPullback.filling v.inner).label from rfl,
        LinearEvaluation.cutMap_inclusion,
      linearEvaluation_eq (by erw[SubballCut.slots_collapse,List.length_cons];exact m)]
    exact (g.eval_insertion (SubballCut.insertion v) rfl
      (by simp only[SubballCut.collapsedFilling, (corresponds_filling _).slots_match.length_eq];exact m)
      (by rwa[(corresponds_filling _).slots_match.length_eq])).symm

lemma eval_eq (v : DiskReading.Filling S.ballData L) (p : CorrespondingFilling F v)
    (i : v.holes.length ≤ N) :
    g.truncatedEvaluation.eval F = v.evaluation := by
  rw [truncatedEvaluation, linearEvaluation_eq (by rwa[←p.slots_match.length_eq])]
  exact g.eval_reparam ((CorrespondingFilling.reparam_iff (corresponds_filling F) p).mpr
      ⟨List.forall₂_refl _, fun _ _ => rfl⟩)
    (by rwa[(corresponds_filling F).slots_match.length_eq, ←p.slots_match.length_eq])

end BallLawsUpTo

end

end OAI.Geometry.Skein.ArityExtension

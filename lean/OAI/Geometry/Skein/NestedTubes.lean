import OAI.Geometry.ExoticSphere.ApertureAlgebra.Rescaling
import OAI.Geometry.Skein.FiberContraction

/-!
For nested convex tubes, inclusion by empty extension is an isomorphism on the skein and phased
modules.
-/

/-! ## Relative boundary comparisons for the Q window -/

namespace OAI.Geometry.Skein.NestedTubes.Compression

open Function Filter Set Manifold.PartialDiffeomorph _root_.Manifold
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Skein SeparatingCut
open ExoticSphere.ParallelCore Retiming Sector Sector.Region
open AnnularTrace
open ExoticSphere.SlotChart.Framing.AmbientSlide (Slides)
open ExoticSphere.ApertureAlgebra

noncomputable section

variable {S : Ambient} {A B C D : Region S}
local notation "H" => ExoticSphere.SlotFraming.PieceInclusion.Inclusion -- Not `Patch` Hom.

section Raw

namespace FillingTransport
variable {m : PositiveDiffeomorph S} (k : RegionTransport m A B) {x y z : Region.Filling A}
open Sector.Region.Filling

private lemma map_eqOn (F G : Region.Filling A) {s t : Set S.X} (v : MapsTo m.f.symm s t)
    (e : EqOn F.frame G.frame t) :
   EqOn (k.pushFilling F).frame (k.pushFilling G).frame s := fun x h => by rw [k.pushFilling_frame,k.pushFilling_frame,e (v h)]

private lemma map_eqOn_carrier (F G : Region.Filling A) (v : EqOn F.frame G.frame A.carrier) :
   EqOn (k.pushFilling F).frame (k.pushFilling G).frame B.carrier := map_eqOn k F G
     (fun x => (k.symm_mem_carrier x).2) v

private lemma map_reparametrization (p : x.Reparametrization y) :
    (k.pushFilling x).Reparametrization (k.pushFilling y) where
 slots := List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (p.slots.imp (fun _ _ v => Slot.Reparam.push m v)))
 frame := map_eqOn k x y (fun i => (k.mem_puncturedRegion_pushFilling _ i).1) p.frame

private def mapLinearCombination {a b : ℂ} (p : LinearCombination a b x y z) :
   LinearCombination a b (k.pushFilling x) (k.pushFilling y) (k.pushFilling z) where
 prefixSlots := p.prefixSlots.map (Slot.push m)
 suffixSlots := p.suffixSlots.map (Slot.push m)
 port := pushPort m p.port
 link := p.link
 deg := p.deg
 x := p.x
 y := p.y
 combined_slots := by simp [p.combined_slots,Slot.push]
 left_slots := by simp [p.left_slots,Slot.push]
 right_slots := by simp [p.right_slots,Slot.push]
 left_frame := map_eqOn_carrier k _ _ p.left_frame
 right_frame := map_eqOn_carrier k _ _ p.right_frame

private def mapSwap (p : Swap x y) :
   Swap (k.pushFilling x) (k.pushFilling y) where
 prefixSlots := p.prefixSlots.map (Slot.push m)
 suffixSlots := p.suffixSlots.map (Slot.push m)
 firstSlot := p.firstSlot.push m
 secondSlot := p.secondSlot.push m
 slots_eq := by simp [p.slots_eq]
 slots_swapped := by simp [p.slots_swapped]
 frame_eq := map_eqOn_carrier k _ _ p.frame_eq

private def mapSubstitution (e : Filling.Substitution x y) :
    Filling.Substitution (k.pushFilling x) (k.pushFilling y) where
 prefixSlots := e.prefixSlots.map (Slot.push m)
 suffixSlots := e.suffixSlots.map (Slot.push m)
 substitution := {e.substitution with port := pushPort m e.substitution.port}
 parent_slots := by simp [e.parent_slots, Slot.push, Substitution.parent]
 child_slots := by simp [e.child_slots, Substitution.children_push]
 away := map_eqOn k _ _ (by simp only [pushPort_inside]
                            exact fun z p => ⟨(k.symm_mem_carrier z).2 p.1, fun q => p.2 ⟨_, q, m.f.apply_symm_apply _⟩⟩) e.away
 body := by
   simp only [pushPort_inside]; rintro _ ⟨z, h, rfl⟩
   rw [Substitution.insert_push, FramedSubmanifold.pushforward_frame _ _ (by trivial),
       RegionTransport.pushFilling_frame, show m.chart.symm (m.f z) = z from m.f.symm_apply_apply z,
     Diffeomorph.symm_apply_apply, e.body h]

private lemma map_push (f g : PositiveDiffeomorph S) (p q) (e : m.trans g = f.trans m) :
    k.pushFilling (x.push f p) = (k.pushFilling x).push g q := by
  apply Filling.ext
  · change (x.slots.map (Slot.push f)).map _ = (x.slots.map _).map _
    rw [List.map_map, List.map_map]
    congr 1; funext i; rw [comp_apply, comp_apply, ← Slot.push_trans, ← Slot.push_trans, e]
  change (x.sheet.pushforward f.chart).pushforward m.chart =
    (x.sheet.pushforward m.chart).pushforward _
  rw [Diagram.surface_move_diff_comp, Diagram.surface_move_diff_comp]; exact congrArg (fun t : PositiveDiffeomorph S => x.sheet.pushforward t.chart) e.symm

lemma respects_relations : Filling.Respects (fun x => (k.pushFilling x).cls) where
 linearCombination p := Filling.respects.linearCombination (mapLinearCombination k p)
 plug p := Filling.respects.plug (mapSubstitution k p)
 swap p := Filling.respects.swap (mapSwap k p)
 reparametrization p := Filling.respects.reparametrization (map_reparametrization k p)
 move x f p := by
    let u := (m.symm.trans f).trans m
    have t : u.IsotopicIn B.freeRegion := k.supported_conjugate f p
    refine ((Filling.respects.move (k.pushFilling x) u t)).trans
      (congrArg cls (map_push (x := x) k f u p.within t.within ?_).symm)
    unfold u; rw [← PositiveDiffeomorph.trans_assoc, ← PositiveDiffeomorph.trans_assoc, PositiveDiffeomorph.trans_symm, PositiveDiffeomorph.refl_trans]

def skeinMap : SkeinModule A →ₗ[ℂ] SkeinModule B :=
  SkeinModule.lift (FillingTransport.respects_relations k)

@[simp] lemma skeinMap_class (x : Region.Filling A) : skeinMap k x.cls = (k.pushFilling x).cls :=
  SkeinModule.lift_cls ..

abbrev extend (p : H A B) (x : Region.Filling A) :=
  p.gluing.glueFilling x ExoticSphere.SlotFraming.PieceInclusion.Inclusion.empty.underlying

lemma slots_extend (p : H A B) (x : Region.Filling A) : (extend p x).slots = x.slots :=
  List.append_nil _

lemma extend_on_carrier {x} (r : H A B) (p : Region.Filling A) (hx : x ∈ A.carrier) :
    (extend r p).frame x = p.frame x := (r.gluing.glueFilling_left _
        ExoticSphere.SlotFraming.PieceInclusion.Inclusion.empty.underlying x hx).self_of_nhds

lemma extend_outside {x} (r : H A B) (p : Region.Filling A) (hx : x ∈ B.carrier)
    (e : x ∉ A.freeRegion) :
    (extend r p).frame x = 0 := (r.gluing.glueFilling_right _
        ExoticSphere.SlotFraming.PieceInclusion.Inclusion.empty.underlying x ⟨hx, e⟩).self_of_nhds

lemma inclusion_comp (p : H A B) (q : H B C) :
    q.includeUnphased ∘ₗ p.includeUnphased = (p.comp q).includeUnphased := by
  refine SkeinModule.linear_ext fun x => ?_
  rw [LinearMap.comp_apply, p.includeUnphased_class, q.includeUnphased_class,
      (p.comp q).includeUnphased_class]
  apply Filling.respects.reparametrization (F := extend q (extend p x)) (G := extend (p.comp q) x)
  refine .of_agree (by rw [slots_extend, slots_extend, slots_extend]) ?_
  intro y h
  by_cases a : y ∈ A.carrier
  · rw [extend_on_carrier q _ (p.carrier_subset a), extend_on_carrier p _ a,
        extend_on_carrier _ _ a]
  rw [extend_outside _ _ h (mt (fun t => A.freeRegion_subset t) a)]
  by_cases b : y ∈ B.carrier
  · rw [extend_on_carrier q _ b, extend_outside _ _ b (mt (fun t => A.freeRegion_subset t) a)]
  exact extend_outside q _ h (mt (fun t => B.freeRegion_subset t) b)

lemma inclusion_comp_skeinMap (q : H B D) (p : H A C) (r : RegionTransport m C D) :
    q.includeUnphased.comp (skeinMap k) = (skeinMap r).comp p.includeUnphased := by
  refine SkeinModule.linear_ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, p.includeUnphased_class, skeinMap_class,
      skeinMap_class, q.includeUnphased_class]
  refine Filling.respects.reparametrization (F := extend q (k.pushFilling x))
    (G := r.pushFilling (extend p x)) (.of_agree ?_ ?_)
  · rw [slots_extend, RegionTransport.pushFilling_slots, RegionTransport.pushFilling_slots,
        slots_extend]
  intro y v
  let i := (r.symm_mem_carrier y).2 v
  rw [RegionTransport.pushFilling_frame]
  by_cases t : y ∈ B.carrier
  · rw [extend_on_carrier q _ t, RegionTransport.pushFilling_frame, extend_on_carrier p _
        ((k.symm_mem_carrier y).2 t)]
  rw [extend_outside q _ v (mt (fun i => B.freeRegion_subset i) t), extend_outside p _ i
      (mt (fun b => (k.symm_mem_carrier _).1 (A.freeRegion_subset b)) t)]
  exact (ContinuousLinearMap.zero_comp _).symm

structure CompactSupport (x : Region.Filling A) (P : Set S.X) : Prop where
 compact : IsCompact P
 subset_free : P ⊆ A.freeRegion
 slots_subset : bodies x.slots ⊆ P
 frame_eq_zero (i) (h : i ∈ A.carrier) (w : i ∉ P) : x.frame i = 0

namespace CompactSupport

lemma exists_support (n : A.TrivialBoundary) (x : Region.Filling A) : ∃ P, CompactSupport x P := by
  let U := interior {p | x.frame p=0}
  have v : A.edge ⊆ U := fun p h => mem_interior_iff_mem_nhds.mpr
    ((x.collar p h).trans (n.frame p h))
  let P := bodies x.slots ∪ (A.carrier \ U)
  refine ⟨P, ⟨((bodies_closed _).union (A.closed.sdiff isOpen_interior)).isCompact,
        union_subset x.bodies ?_, subset_union_left, fun p h w => ?_⟩⟩
  · rintro p ⟨a, b⟩; by_contra t; exact b (v ⟨a, t⟩)
  exact show p∈{p|x.frame p=0} from interior_subset (show p∈U from not_not.mp fun t=> w (Or.inr ⟨h,t⟩))

end CompactSupport

theorem class_extend_transport {i : H B A} {P : Set S.X} (c : CompactSupport x P)
    (f : PositiveDiffeomorph S) (e : f.IsotopicIn A.freeRegion)
    (s : ∀ x ∈ P, m.f=ᶠ[𝓝 x] (f.f : S.X→S.X)) :
    (extend i (k.pushFilling x)).cls = x.cls := by
  refine Eq.trans (Filling.respects.reparametrization (G := x.push f e.within) ?_)
    (Filling.respects.move x f e).symm
  refine ⟨?_, fun y u => ?_⟩
  · rw [slots_extend, RegionTransport.pushFilling_slots, push_slots]
    exact Retiming.same_slots m f x.slots fun x i => s _ (c.slots_subset i)
  have h := u.1
  have v : m.f '' P = f.f '' P := image_congr fun x e => (s x e).self_of_nhds
  by_cases d : y ∈ m.f '' P
  · obtain ⟨z, t, rfl⟩ := d
    have d := s z t; have u := d.self_of_nhds
    rw [extend_on_carrier i _ ((k.mem_carrier z).2 (A.freeRegion_subset (c.subset_free t)))]
    apply ContinuousLinearMap.ext; intro v
    obtain ⟨w, rfl⟩ := (m.chart.tangentIso (by trivial : z ∈ m.chart.source)).surjective v
    change (x.sheet.pushforward m.chart).frame (m.f z) (m.chart.tangent z w) =
      (x.sheet.pushforward f.chart).frame (m.f z) (m.chart.tangent z w)
    refine (x.sheet.pushforward_frame_apply m.chart (x := z) trivial w).trans ?_
    rw [tangent_congr m.chart f.chart d, u]
    exact (x.sheet.pushforward_frame_apply f.chart (x := z) trivial w).symm
  rw [push_frame, c.frame_eq_zero (f.f.symm y) (e.within.symm.mapsTo A.freeRegion_subset h)
      (fun t => d (v.symm ▸ (show y ∈ f.f '' P from ⟨_, t, f.f.apply_symm_apply y⟩))),
      ContinuousLinearMap.zero_comp]
  by_cases a : y ∈ B.carrier
  · rw [extend_on_carrier i _ a, RegionTransport.pushFilling_frame, c.frame_eq_zero (m.f.symm y)
        ((k.symm_mem_carrier y).2 a) (fun t => d ⟨_, t, m.f.apply_symm_apply y⟩),
        ContinuousLinearMap.zero_comp]
  exact extend_outside i _ h (mt (fun t => B.freeRegion_subset t) a)

end FillingTransport
end Raw

open Sector.PhasedSupport

structure LocalizedMove (m : PositiveDiffeomorph S) (A B : Region S) where
  transport : RegionTransport m A B
  inclusion : H B A
  localize (K : Set S.X) (h : IsCompact K) (e : K ⊆ A.freeRegion) :
    ∃ g : PositiveDiffeomorph S, g.IsotopicIn A.freeRegion ∧ ∀ x ∈ K, m.f=ᶠ[𝓝 x] (g.f : S.X→S.X)

namespace LocalizedMove
variable {m : PositiveDiffeomorph S} (c : LocalizedMove m A B)

lemma inclusion_comp_phasedMap :
    c.inclusion.includePhased.comp c.transport.linearMap = LinearMap.id := by
 refine Region.PhasedModule.linear_ext fun x => ?_
 rw [LinearMap.comp_apply, RegionTransport.linearMap_cls,
     ExoticSphere.SlotFraming.PieceInclusion.Inclusion.includePhased_class]
 obtain ⟨K, h⟩ := CompactSupport.exists_support c.transport.source_trivialBoundary x
 obtain ⟨f, e, w⟩ := c.localize K h.compact h.subset_freeRegion
 let y := TransportsOn.pushPhased c.transport h
 have t := y.trans (TransportsOn.extend c.inclusion y.target_support)
 refine (TransportsOn.cls_eq_of_isotopy c.inclusion.target_empty (TransportsOn.id h) t e
     (fun i s => ?_)).symm
 exact (w i s).symm

lemma inclusion_comp_skeinMap :
    c.inclusion.includeUnphased.comp (FillingTransport.skeinMap c.transport) = LinearMap.id := by
 refine Filling.SkeinModule.linear_ext fun x => ?_
 rw [LinearMap.comp_apply, FillingTransport.skeinMap_class,
     ExoticSphere.SlotFraming.PieceInclusion.Inclusion.includeUnphased_class]
 obtain ⟨K, h⟩ := FillingTransport.CompactSupport.exists_support c.transport.source_trivialBoundary x; obtain ⟨f, e, w⟩ := c.localize K h.compact h.subset_free
 exact FillingTransport.class_extend_transport (i := c.inclusion) c.transport h f e w

end LocalizedMove

/-- Construct both inverses at once. -/
structure Inverses (i : H A B) where
  skein : Filling.SkeinModule B →ₗ[ℂ] Filling.SkeinModule A
  phased : Region.PhasedModule B →ₗ[ℂ] Region.PhasedModule A
  skein_left_inv : skein.comp i.includeUnphased = LinearMap.id
  phased_left_inv : phased.comp i.includePhased = LinearMap.id
  skein_right_inv : i.includeUnphased.comp skein = LinearMap.id
  phased_right_inv : i.includePhased.comp phased = LinearMap.id

namespace Inverses
variable {m : PositiveDiffeomorph S}
variable {i : H A B}

def ofLocalizedMoves (i : H A B) (a : LocalizedMove m A C) (b : LocalizedMove m B D) (k : H C D)
    (u : H D A) :
    Inverses i := by
 refine ⟨u.includeUnphased.comp (FillingTransport.skeinMap b.transport),
     u.includePhased.comp b.transport.linearMap, ?_, ?_, ?_, ?_⟩
 · rw [LinearMap.comp_assoc, ← FillingTransport.inclusion_comp_skeinMap a.transport k i b.transport,
       ← LinearMap.comp_assoc, FillingTransport.inclusion_comp]
   exact a.inclusion_comp_skeinMap
 · refine Region.PhasedModule.linear_ext fun x => ?_
   rw [LinearMap.comp_apply, LinearMap.comp_apply]
   have t :
       b.transport.linearMap (i.includePhased x.cls) = k.includePhased
         (a.transport.linearMap x.cls) := by
     rw [ExoticSphere.SlotFraming.PieceInclusion.Inclusion.includePhased_class, RegionTransport.linearMap_cls, RegionTransport.linearMap_cls, ExoticSphere.SlotFraming.PieceInclusion.Inclusion.includePhased_class]; exact (a.transport.pushPhased_extend i k b.transport x).cls_eq.symm
   rw [t, k.includePhased_comp]; exact DFunLike.congr_fun a.inclusion_comp_phasedMap x.cls
 · rw [← LinearMap.comp_assoc, FillingTransport.inclusion_comp]; exact b.inclusion_comp_skeinMap
 refine LinearMap.ext fun x => ?_
 rw [LinearMap.comp_apply, LinearMap.comp_apply, u.includePhased_comp]
 exact DFunLike.congr_fun b.inclusion_comp_phasedMap x

def skeinEquiv (b : Inverses i) : Filling.SkeinModule A ≃ₗ[ℂ] Filling.SkeinModule B :=
  LinearEquiv.ofLinearMap i.includeUnphased b.skein b.skein_right_inv b.skein_left_inv

def phasedEquiv (b : Inverses i) : Region.PhasedModule A ≃ₗ[ℂ] Region.PhasedModule B :=
  LinearEquiv.ofLinearMap i.includePhased b.phased b.phased_right_inv b.phased_left_inv

end Inverses

end

end OAI.Geometry.Skein.NestedTubes.Compression

namespace OAI.Geometry.Skein.NestedTubes.ConvexTube

open Function Filter Set Manifold.PartialDiffeomorph _root_.Manifold
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Skein SeparatingCut
open ExoticSphere.ParallelCore Retiming Sector Sector.Region
open AnnularTrace
open ExoticSphere.WesternCollar
open ExoticSphere.ApertureAlgebra

noncomputable section

open FiberContraction Compression

variable {S : Ambient} {A B : Region S} {m : PositiveDiffeomorph S}

local notation "H" => ExoticSphere.SlotFraming.PieceInclusion.Inclusion

def imagePiece (m : PositiveDiffeomorph S) (A : Region S) : Region S :=
  Region.withEmptyBoundary (m.f '' A.carrier) (m.f '' A.freeRegion)
  (m.f.toHomeomorph.isClosedMap _ A.closed) (m.f.toHomeomorph.isOpenMap _ A.freeRegion_open)
  (Set.image_mono A.freeRegion_subset)

lemma transport_imagePiece (m : PositiveDiffeomorph S) (e : A.TrivialBoundary) :
    RegionTransport m A (imagePiece m A) :=
  ⟨e, TrivialBoundary.idle, fun _ => (show Injective m.f from m.f.injective).mem_set_image,
    fun _ => (show Injective m.f from m.f.injective).mem_set_image⟩

variable (c : Manifold.SmoothPartialEquiv TubeModel AmbientSpace TorusTube S.X) (o : Fiber)
/-- Fibers in the *one actual chart*, with a chosen common center. -/
structure Fibers (A : Region S) where
 inner : Set Fiber
 outer : Set Fiber
 isOpen_inner : IsOpen inner
 center_mem : o ∈ inner
 convex_inner : Convex ℝ inner
 isCompact_outer : IsCompact outer
 convex_outer : Convex ℝ outer
 inner_subset_outer : inner ⊆ outer
 carrier_eq : A.carrier = c '' (tube outer)
 free_eq : A.freeRegion = c '' (tube inner)

variable {c o}
namespace Fibers
variable {U : Set Fiber} (v : Convex ℝ U) (w : IsOpen U) (u : o ∈ U) (p : tube U ⊆ c.source)
variable (r : Fibers c o A) (n : r.outer ⊆ U) (g : Scale)

local notation "Ω" => (isotopy g o c p v u w)
local notation "op(" T ")" => tube T
include n in
lemma tube_subset : op(r.outer) ⊆ op(U) := Set.prod_mono subset_rfl n

lemma contract_mem_carrier {x : TorusTube} (i : x ∈ op(r.outer)) (t : ℝ) :
    c (contract g o t x) ∈ A.carrier := by
  rw [r.carrier_eq]; exact mem_image_of_mem _ (contract_mem_tube g o t r.convex_outer (r.inner_subset_outer r.center_mem) x i)

lemma contract_mem_free {x : TorusTube} (i : x ∈ op(r.inner)) (t : ℝ) :
    c (contract g o t x) ∈ A.freeRegion := by
  rw [r.free_eq]; exact mem_image_of_mem _ (contract_mem_tube g o t r.convex_inner r.center_mem x i)

variable (e : ∀ x ∈ op(r.outer), m.f ∘ c =ᶠ[𝓝 x] fun y => c (contract g o 1 y))

include v w u p e n
private theorem exists_localized_move (D : Set S.X) (h : IsCompact D) (i : D ⊆ A.freeRegion) :
    ∃ f : PositiveDiffeomorph S, f.IsotopicIn A.freeRegion ∧ ∀ x ∈ D,
      m.f=ᶠ[𝓝 x] (f.f : S.X→S.X) := by

  have t (x : S.X) (j : x ∈ D) : ∃ y ∈ tube r.inner, c y = x :=
    show x ∈ c '' tube r.inner from r.free_eq ▸ (i j)
  have a : tube r.inner ⊆ tube r.outer := Set.prod_mono subset_rfl r.inner_subset_outer
  have b : tube r.outer ⊆ c.source := (r.tube_subset n).trans p
  have d (x : S.X) (j : x ∈ D) : c.symm x ∈ tube r.inner ∧ x ∈ c.target := by
    obtain ⟨y, s, l⟩ := t x j; rw [← l, c.symm_apply_apply (b (a s))]; exact ⟨s, c.mem_target (b (a s))⟩
  let Z := c.symm '' D; have z : Z ⊆ tube r.inner := image_subset_iff.mpr fun x j => (d x j).1
  obtain ⟨f, h, l⟩ :=
    ExoticSphere.SlotChart.Framing.AmbientSlide.slides_of_isPreconnected
      (h.image_of_continuousOn (c.symm.continuousOn.mono (fun x j => (d x j).2)))
    (z.trans (a.trans (r.tube_subset n))) A.freeRegion_open (b := Ω)
    (fun t => image_subset_iff.mpr fun x h => r.contract_mem_free g (z h) t) 0 1
  refine ⟨f, h, fun x j => ?_⟩
  have k : c.symm x ∈ Z := mem_image_of_mem _ j
  have t : m.f ∘ c =ᶠ[𝓝 (c.symm x)] f.f ∘ c := (e _ (a (z k))).trans
    (EventuallyEq.symm ((l _ k).mono fun x (h : f.f (c (contract g o 0 x)) = c (contract g o 1 x)) => by
      rw [contract_zero] at h; exact h))
  filter_upwards [c.symm.continuousAt (d x j).2 |>.eventually t, c.open_target.mem_nhds
      (d x j).2] with y l r
  change m.f (c (c.symm y)) = _ at l
  exact (show m.f y = f.f y from by simpa only [comp_apply, c.apply_symm_apply r] using l)

theorem compression (b : A.TrivialBoundary) : LocalizedMove m A (imagePiece m A) where
  transport := transport_imagePiece _ b
  inclusion := ⟨TrivialBoundary.idle, b, (by
      rintro x ⟨y, t, rfl⟩; rw [r.carrier_eq] at t; obtain ⟨x, t, rfl⟩ := t
      rw [show m.f (c x)=c (contract g o 1 x) from (e x t).self_of_nhds]; exact r.contract_mem_carrier g t 1), by
      rintro x ⟨y, t, rfl⟩; rw [r.free_eq] at t; obtain ⟨x, t, rfl⟩ := t
      have k : x ∈ op(r.outer) := ⟨trivial, r.inner_subset_outer t.2⟩
      rw [show m.f (c x) = c (contract g o 1 x) from (e x k).self_of_nhds]; exact r.contract_mem_free g t 1⟩
  localize := exists_localized_move v w u p r n g e

end Fibers

variable {U : Set Fiber} (v : Convex ℝ U) (w : IsOpen U) (u : o ∈ U) (p : tube U ⊆ c.source)
include v w u p
/-- The full-window comparison. -/
theorem nonempty_inverses (i : H A B) (a : Fibers c o A) (b : Fibers c o B) (h : a.outer ⊆ b.outer)
    (e : b.outer ⊆ U) :
    Nonempty (Inverses i) := by
  obtain ⟨g, y⟩ :=
    exists_dilate_subset o b.outer a.inner b.isCompact_outer (a.isOpen_inner.mem_nhds a.center_mem)
  obtain ⟨m, -, t⟩ := (isotopy g o c p v u w).extendsChange (isCompact_univ.prod b.isCompact_outer)
    (b.tube_subset e) 0 1
  have l : ∀ x ∈ tube b.outer, m.f ∘ c =ᶠ[𝓝 x] fun y => c (contract g o 1 y) :=
    fun x j => (t x j).mono
    fun y (d : m.f (c (contract g o 0 y))=c (contract g o 1 y)) => by rw [contract_zero] at d; exact d
  let x := a.compression v w u p (h.trans e) g (fun x j => l x ⟨trivial, h j.2⟩) i.source_empty
  let z := b.compression v w u p e g l i.target_empty
  refine ⟨Inverses.ofLocalizedMoves i (m := m) x z ⟨TrivialBoundary.idle, TrivialBoundary.idle,
        image_mono i.carrier_subset, image_mono i.free_subset⟩
    (.of_interior TrivialBoundary.idle i.source_empty ?_)⟩
  rintro x ⟨x, r, rfl⟩; rw [b.carrier_eq] at r; obtain ⟨x, r, rfl⟩ := r
  rw [a.free_eq, show m.f (c x) = c (contract g o 1 x) from (l x r).self_of_nhds]
  refine mem_image_of_mem _ ⟨trivial, ?_⟩
  change dilate _ _ _ ∈ _
  rw [factor_one]; exact y (mem_image_of_mem _ r.2)

end

end OAI.Geometry.Skein.NestedTubes.ConvexTube

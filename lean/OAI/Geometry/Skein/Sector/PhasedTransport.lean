import OAI.Geometry.ExoticSphere.ApertureAlgebra.MarkedSlab

/-!
Ambient diffeomorphisms induce linear maps on regional skein modules with phase. To compare two
transported classes it suffices to match the germs of the maps near a compact support up to
supported isotopy.
-/

namespace OAI.Geometry.Skein.Sector

open scoped ContDiff _root_.Manifold _root_.Topology Function ExoticSphere.Cap
open OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG SeparatingCut
  ExoticSphere.ParallelCore
open Retiming Sector
open RelativeFilling RelativeFilling.Presentation RelativeFilling.FreeModule
open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
noncomputable section

open Region
variable {S : Ambient} {A B C E : Region S} {m n : PositiveDiffeomorph S}

open AnnularTrace
namespace PhasedSupport

def framePhase (x : S.X) (p : Region.PhasedFilling A) := (p.frame x, p.phaseFn x)

lemma framePhase_extend {x} (r : ExoticSphere.SlotFraming.PieceInclusion.Inclusion A B)
    (p : Region.PhasedFilling A) (hx : x ∈ A.carrier) :
    framePhase x (r.extendFilling p) = framePhase x p :=
 Prod.ext ((r.gluing.glueFilling_left _
       ExoticSphere.SlotFraming.PieceInclusion.Inclusion.empty.underlying x hx).self_of_nhds)
    ((r.gluing.gluePhasedFilling_left _ ExoticSphere.SlotFraming.PieceInclusion.Inclusion.empty x
          hx).self_of_nhds)

lemma framePhase_extend_outside {x} (r : ExoticSphere.SlotFraming.PieceInclusion.Inclusion A B)
    (p : Region.PhasedFilling A) (hx : x ∈ B.carrier) (e : x ∉ A.freeRegion) :
    framePhase x (r.extendFilling p) = (0, 1) :=
  let z : x ∈ (B.complement A).carrier := ⟨hx, e⟩
  Prod.ext ((r.gluing.glueFilling_right _
        ExoticSphere.SlotFraming.PieceInclusion.Inclusion.empty.underlying x z).self_of_nhds)
    ((r.gluing.gluePhasedFilling_right _ ExoticSphere.SlotFraming.PieceInclusion.Inclusion.empty x
          z).self_of_nhds)

lemma framePhase_glue_left {x} (s : Gluing A B C) (p : Region.PhasedFilling A)
    (q : Region.PhasedFilling B) (hx : x ∈ A.carrier) :
    framePhase x (s.gluePhasedFilling p q) = framePhase x p :=
   Prod.ext ((s.glueFilling_left p.underlying q.underlying x hx).self_of_nhds)
     ((s.gluePhasedFilling_left p q x hx).self_of_nhds)

lemma framePhase_glue_right {x} (s : Gluing A B C) (p : Region.PhasedFilling A)
    (q : Region.PhasedFilling B) (hx : x ∈ B.carrier) :
    framePhase x (s.gluePhasedFilling p q) = framePhase x q :=
   Prod.ext ((s.glueFilling_right p.underlying q.underlying x hx).self_of_nhds)
     ((s.gluePhasedFilling_right p q x hx).self_of_nhds)

structure AgreeOnRegion (p q : Region.PhasedFilling A) : Prop where
   slots_eq : p.slots = q.slots
   framePhase_eq (x : S.X) (hx : x ∈ A.carrier) : framePhase x p = framePhase x q

namespace AgreeOnRegion
variable {p q : Region.PhasedFilling A} (v : AgreeOnRegion p q)

include v in
lemma cls_eq : p.cls = q.cls :=
  (Region.PhasedFilling.respects A).reparametrization (Filling.Reparametrization.of_agree v.slots_eq
      (fun x a => congrArg Prod.fst (v.framePhase_eq x a)))
    (F := p) (G := q) (fun x hx => congrArg Prod.snd (v.framePhase_eq x hx.1))

end AgreeOnRegion
end PhasedSupport

structure RegionTransport (m : PositiveDiffeomorph S) (A B : Region S) : Prop where
 source_trivialBoundary : A.TrivialBoundary
 target_trivialBoundary : B.TrivialBoundary
 mem_carrier x : m.f x ∈ B.carrier ↔ x ∈ A.carrier
 mem_freeRegion x : m.f x ∈ B.freeRegion ↔ x ∈ A.freeRegion

namespace RegionTransport
variable (k : RegionTransport m A B)
include k
lemma symm_mem_carrier x : m.f.symm x ∈ A.carrier ↔ x ∈ B.carrier := by
  rw [← k.mem_carrier, Diffeomorph.apply_symm_apply]

lemma symm_mem_freeRegion x : m.f.symm x ∈ A.freeRegion ↔ x ∈ B.freeRegion := by
  rw [← k.mem_freeRegion, Diffeomorph.apply_symm_apply]

lemma symm_mem_edge x : m.f.symm x ∈ A.edge ↔ x ∈ B.edge :=
  and_congr (k.symm_mem_carrier x) (not_congr (k.symm_mem_freeRegion x))

lemma carrier_diff_holes (p : List (Slot S)) :
    B.carrier \ holes (p.map (Slot.push m)) = m.f '' (A.carrier \ holes p) := by
  ext x; obtain ⟨x, rfl⟩ := (show Surjective m.f from m.f.surjective) x
  simp only [push_holes, Set.mem_sdiff, (show Injective m.f from m.f.injective).mem_set_image,
      k.mem_carrier]

protected theorem symm : RegionTransport m.symm B A :=
  ⟨k.target_trivialBoundary, k.source_trivialBoundary, fun x => k.symm_mem_carrier x,
      fun x => k.symm_mem_freeRegion x⟩

/-- Push a filling forward by the ambient diffeomorphism. -/
def pushFilling (p : Region.Filling A) : Region.Filling B where
 slots := p.slots.map (Slot.push m)
 sheet := p.sheet.pushforward m.chart
 apart := List.pairwise_map.mpr (p.apart.imp fun {_ _} t => t.push m _ _)
 bodies := by rw [push_bodies]; rintro _ ⟨x,h,rfl⟩; exact (k.mem_freeRegion _).2 (p.bodies h)
 matchSlots := fun _ t=> by obtain ⟨x,j,rfl⟩ := List.mem_map.mp t; exact (p.matchSlots x j).push ..
 bound := by
   rw [k.carrier_diff_holes, FramedSubmanifold.pushforward_diff_support,
       ← image_inter (show Injective m.f from m.f.injective)]
   exact p.bound.image m.f.continuous
 collar x h := by
   refine EventuallyEq.trans ?_ (k.target_trivialBoundary.frame x h).symm
   let v := (k.symm_mem_edge x).2 h
   filter_upwards [m.f.symm.continuous.continuousAt.eventually
     ((p.collar _ v).trans (k.source_trivialBoundary.frame _ v))] with y d
   rw [FramedSubmanifold.pushforward_frame _ _ (by trivial), show m.chart.symm y =
       m.f.symm y from rfl,
     (show p.sheet.frame (m.f.symm y) = 0 from d)]
   exact ContinuousLinearMap.zero_comp _

lemma puncturedRegion_pushFilling (p : Region.Filling A) :
    (k.pushFilling p).puncturedRegion = m.f '' p.puncturedRegion :=
  k.carrier_diff_holes p.slots

@[simp] lemma pushFilling_slots (p : Region.Filling A) :
    (k.pushFilling p).slots = p.slots.map (Slot.push m) := rfl

lemma pushFilling_frame (p : Region.Filling A) (x) :
    (k.pushFilling p).frame x = (p.frame (m.f.symm x)).comp (m.chart.symm.tangent x) :=
   p.sheet.pushforward_frame _ (by trivial)

lemma mem_puncturedRegion_pushFilling (p : Region.Filling A) (x) :
    x ∈ (k.pushFilling p).puncturedRegion ↔ m.f.symm x ∈ p.puncturedRegion := by
 rw [k.puncturedRegion_pushFilling, m.f.image_eq_preimage_symm]; rfl

def pushPhased (p : Region.PhasedFilling A) : Region.PhasedFilling B where
 underlying := k.pushFilling p.underlying
 phaseFn := p.phaseFn ∘ m.f.symm
 phase := p.phase.pull (fun x _ => {
      smooth := m.f.symm.contMDiff.contMDiffAt
      mem := .of_forall fun y => p.sheet.mem_pushforward m.chart (by trivial)
      frame := k.pushFilling_frame p.underlying x }) fun x h => (k.mem_puncturedRegion_pushFilling p.underlying x).1 h
 boundary_eq := fun x h => by
    let v := (k.symm_mem_edge x).2 h
    refine EventuallyEq.trans ?_ (k.target_trivialBoundary.color x h).symm
    exact m.f.symm.continuous.continuousAt.eventually ((p.boundary_eq _ v).trans
        (k.source_trivialBoundary.color _ v))

-- The pushforward preserves each defining skein relation.
variable {x y z : Region.PhasedFilling A}

private lemma frame_eqOn (F G : Region.Filling A) {s t : Set S.X} (v : MapsTo m.f.symm s t)
    (e : EqOn F.frame G.frame t) :
   EqOn (k.pushFilling F).frame (k.pushFilling G).frame s := fun x h => by rw [k.pushFilling_frame,k.pushFilling_frame,e (v h)]

private lemma frame_eqOn_carrier (F G : Region.Filling A) (v : EqOn F.frame G.frame A.carrier) :
   EqOn (k.pushFilling F).frame (k.pushFilling G).frame B.carrier := k.frame_eqOn F G
     (fun x => (k.symm_mem_carrier x).2) v

lemma phase_agreement (p : x.AgreesOnPhase y) : (k.pushPhased x).AgreesOnPhase (k.pushPhased y) :=
  fun _ h => p ((k.mem_puncturedRegion_pushFilling x.underlying _).1 h)

private lemma reparametrization (p : x.underlying.Reparametrization y.underlying) :
    (k.pushPhased x).underlying.Reparametrization (k.pushPhased y).underlying where
 slots := List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (p.slots.imp (fun _ _ v => Slot.Reparam.push m v)))
 frame := k.frame_eqOn x.underlying y.underlying (fun i => (k.mem_puncturedRegion_pushFilling _ i).1) p.frame

private def linearCombination {a b : ℂ} (p : Filling.LinearCombination a b x.underlying y.underlying
      z.underlying) :
   Filling.LinearCombination a b (k.pushFilling x.underlying) (k.pushFilling y.underlying)
     (k.pushFilling z.underlying) where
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
 left_frame := k.frame_eqOn_carrier _ _ p.left_frame
 right_frame := k.frame_eqOn_carrier _ _ p.right_frame

private def swap (p : Filling.Swap x.underlying y.underlying) :
   Filling.Swap (k.pushFilling x.underlying) (k.pushFilling y.underlying) where
 prefixSlots := p.prefixSlots.map (Slot.push m)
 suffixSlots := p.suffixSlots.map (Slot.push m)
 firstSlot := p.firstSlot.push m
 secondSlot := p.secondSlot.push m
 slots_eq := by simp [p.slots_eq]
 slots_swapped := by simp [p.slots_swapped]
 frame_eq := k.frame_eqOn_carrier _ _ p.frame_eq

private def substitution (e : Filling.Substitution x.underlying y.underlying) :
   Filling.Substitution (k.pushFilling x.underlying) (k.pushFilling y.underlying) where
 prefixSlots := e.prefixSlots.map (Slot.push m)
 suffixSlots := e.suffixSlots.map (Slot.push m)
 substitution := {e.substitution with port := pushPort m e.substitution.port}
 parent_slots := by simp [e.parent_slots, Slot.push, Substitution.parent]
 child_slots := by simp [e.child_slots, Substitution.children_push]
 away := k.frame_eqOn _ _ (by
   simp only [pushPort_inside]
   exact fun z p => ⟨(k.symm_mem_carrier z).2 p.1, fun q => p.2 ⟨_, q, m.f.apply_symm_apply _⟩⟩) e.away
 body := by
   simp only [pushPort_inside]; rintro _ ⟨z, h, rfl⟩
   rw [Substitution.insert_push, FramedSubmanifold.pushforward_frame _ _ (by trivial),
       pushFilling_frame, show m.chart.symm (m.f z) = z from m.f.symm_apply_apply z,
     Diffeomorph.symm_apply_apply, e.body h]

private def phaseChange (p : Region.PhasedFilling.PhaseChange x y) :
    Region.PhasedFilling.PhaseChange (k.pushPhased x) (k.pushPhased y) where
 same := congrArg k.pushFilling p.same
 θ := p.θ ∘ m.f.symm
 regular := p.regular.comp m.f.symm.continuous.continuousOn (fun z => (k.mem_puncturedRegion_pushFilling x.underlying z).1)
 zeroNearBoundary x p' := m.f.symm.continuous.continuousAt.eventually (p.zeroNearBoundary _ ((k.symm_mem_edge x).2 p'))
 eq := fun z h => p.eq ((k.mem_puncturedRegion_pushFilling x.underlying z).1 h)

private def conjugate (m f : PositiveDiffeomorph S) := (m.symm.trans f).trans m

lemma supported_conjugate (f : PositiveDiffeomorph S) (h : f.IsotopicIn A.freeRegion) :
    (conjugate m f).IsotopicIn B.freeRegion := by
 obtain ⟨s, t⟩ := h
 refine ⟨Isotopy.conj _ s _, fun x h => ?_⟩
 filter_upwards [m.f.symm.continuous.continuousAt.eventually
     (t (m.f.symm x) (mt (k.symm_mem_freeRegion _).1 h))] with y p
 intro v; change m.f (s.step v (m.f.symm y)) = y; rw [p, Diffeomorph.apply_symm_apply]

lemma pushPhased_conjugate (f : PositiveDiffeomorph S) (p q) :
    k.pushPhased (x.push f p) = (k.pushPhased x).push (conjugate m f) q := by
 let g := conjugate m f; have e : m.trans g = f.trans m := by
    dsimp [g, conjugate]; rw [← PositiveDiffeomorph.trans_assoc, ← PositiveDiffeomorph.trans_assoc, PositiveDiffeomorph.trans_symm, PositiveDiffeomorph.refl_trans]
 refine PhasedFilling.ext ?_ (by funext v; exact congrArg (fun t : PositiveDiffeomorph S => x.phaseFn (t.f.symm v)) e.symm)
 apply Filling.ext
 · change _ = ((x.slots.map _).map _)
   change (x.slots.map (Slot.push f)).map (Slot.push m) = _
   rw [List.map_map, List.map_map]
   congr 1; funext i; rw [comp_apply, comp_apply, ← Slot.push_trans, ← Slot.push_trans, e]
 change (x.sheet.pushforward f.chart).pushforward m.chart =
   (x.sheet.pushforward m.chart).pushforward _
 rw [Diagram.surface_move_diff_comp, Diagram.surface_move_diff_comp]; exact congrArg (fun t : PositiveDiffeomorph S => x.sheet.pushforward t.chart) e.symm

theorem respects_relations : Region.PhasedFilling.Respects (fun x => (k.pushPhased x).cls) where
 linearCombination := @fun _ _ x y z p s t => (Region.PhasedFilling.respects B).linearCombination (F := k.pushPhased x) (G := k.pushPhased y) (K := k.pushPhased z)
   (k.linearCombination (x := x) (y := y) (z := z) p) (k.phase_agreement s) (k.phase_agreement t)
 plug := @fun x y p s => (Region.PhasedFilling.respects B).plug (F := k.pushPhased x) (G := k.pushPhased y) (k.substitution (x := x) (y := y) p) (k.phase_agreement s)
 swap := @fun x y p s => (Region.PhasedFilling.respects B).swap (F := k.pushPhased x) (G := k.pushPhased y) (k.swap (x := x) (y := y) p) (k.phase_agreement s)
 reparametrization := @fun x y p s => (Region.PhasedFilling.respects B).reparametrization (k.reparametrization (x := x) (y := y) p) (k.phase_agreement s)
 phaseChange p := (Region.PhasedFilling.respects B).phaseChange (k.phaseChange p)
 move x f p := by
    let t := k.supported_conjugate f p
    exact ((Region.PhasedFilling.respects B).move _ _ t).trans (congrArg Region.PhasedFilling.cls
        (k.pushPhased_conjugate (x := x) f p.within t.within).symm)

def linearMap : Region.PhasedModule A →ₗ[ℂ] Region.PhasedModule B :=
  Region.PhasedModule.lift k.respects_relations

lemma linearMap_cls (x : Region.PhasedFilling A) : k.linearMap x.cls = (k.pushPhased x).cls :=
  Region.PhasedModule.lift_cls ..

open PhasedSupport

lemma pushPhased_extend (p : ExoticSphere.SlotFraming.PieceInclusion.Inclusion A C)
    (q : ExoticSphere.SlotFraming.PieceInclusion.Inclusion B E) (t : RegionTransport m C E)
    (x : Region.PhasedFilling A) :
    AgreeOnRegion (q.extendFilling (k.pushPhased x)) (t.pushPhased (p.extendFilling x)) := by
  constructor
  · change ((x.slots.map _)++[]) = (x.slots++[]).map _
    rw [List.append_nil, List.append_nil]
  intro y hy
  let f : (AmbientSpace →L[ℝ] Euclidean 2) × Circle → _ :=
    fun z => (z.1.comp (m.chart.symm.tangent y), z.2)
  have e {A B : Region S} (x : Region.PhasedFilling A) (j : RegionTransport m A B) :
      framePhase y (j.pushPhased x) = f (framePhase (m.f.symm y) x) :=
    Prod.ext (j.pushFilling_frame x.underlying y) rfl
  rw [e]
  by_cases v : y ∈ B.carrier
  · rw [framePhase_extend q _ v, e, framePhase_extend p _ ((k.symm_mem_carrier _).2 v)]
  have h := (t.symm_mem_carrier y).2 hy
  rw [framePhase_extend_outside q _ hy (mt (fun t => B.freeRegion_subset t) v),
      framePhase_extend_outside p _ h (mt (fun j => (k.symm_mem_carrier _).1
          (A.freeRegion_subset j)) v)]
  exact Prod.ext (ContinuousLinearMap.zero_comp _).symm rfl

end RegionTransport

end

namespace RegionTransport

open Region PhasedSupport

variable {S : Ambient} {i j f : PositiveDiffeomorph S} {A B C D E F : Region S}

theorem trans (e : RegionTransport i A B) (q : RegionTransport j B C) :
    RegionTransport (i.trans j) A C :=
  ⟨e.source_trivialBoundary, q.target_trivialBoundary, fun t => (q.mem_carrier (i.f t)).trans
      (e.mem_carrier t), fun t => (q.mem_freeRegion (i.f t)).trans (e.mem_freeRegion t)⟩

lemma pushPhased_id (t : RegionTransport (PositiveDiffeomorph.refl S) A A)
    (q : Region.PhasedFilling A) :
    t.pushPhased q = q := by
 refine PhasedFilling.ext (Filling.ext ?_ ?_) rfl
 · exact (congrArg (List.map · q.slots) (funext Slot.push_refl)).trans (List.map_id ..)
 exact FramedSubmanifold.pushforward_refl _

lemma pushPhased_trans (e : RegionTransport i A B) (q : RegionTransport j B C)
    (F : Region.PhasedFilling A) :
    q.pushPhased (e.pushPhased F) = (e.trans q).pushPhased F := by
 refine PhasedFilling.ext (Filling.ext ?_ ?_) rfl
 · change (F.slots.map (Slot.push i)).map _ = F.slots.map _
   exact (List.map_map ..).trans (congrArg (List.map · F.slots)
       (funext fun s => (Slot.push_trans s i j).symm))
 exact Diagram.surface_move_diff_comp _ _ _

lemma linearMap_congr (e : RegionTransport i A B) (q : RegionTransport j A B) (u : i = j) :
    e.linearMap = q.linearMap := by
  subst u; rfl

lemma linearMap_id (e : RegionTransport i A A) (p : i = PositiveDiffeomorph.refl S) :
    e.linearMap = LinearMap.id := by
  subst i; apply Region.PhasedModule.linear_ext; intro t; rw [e.linearMap_cls, e.pushPhased_id]; rfl

lemma linearMap_comp (e : RegionTransport i A B) (q : RegionTransport j B C) :
    q.linearMap ∘ₗ e.linearMap = (e.trans q).linearMap :=
  Region.PhasedModule.linear_ext fun s=> by rw [LinearMap.comp_apply,e.linearMap_cls,q.linearMap_cls,e.pushPhased_trans q, (e.trans q).linearMap_cls]

lemma linearMap_bijective (e : RegionTransport i A B) : Bijective e.linearMap := by
  apply bijective_iff_has_inverse.mpr; refine ⟨e.symm.linearMap, fun _ => ?_, fun _ => ?_⟩
  · rw [← LinearMap.comp_apply, e.linearMap_comp e.symm, (e.trans e.symm).linearMap_id (PositiveDiffeomorph.trans_symm _)]; rfl
  rw [← LinearMap.comp_apply, e.symm.linearMap_comp e, (e.symm.trans e).linearMap_id (PositiveDiffeomorph.symm_trans _)]; rfl

lemma pushPhased_glue {p q} (e : RegionTransport i A D) (g : RegionTransport i B E)
    (z : RegionTransport i C F) (m : Gluing A B C) (n : Gluing D E F) :
    AgreeOnRegion (z.pushPhased (m.gluePhasedFilling p q)) (n.gluePhasedFilling (e.pushPhased p)
        (g.pushPhased q)) := by
  refine ⟨?_, ?_⟩
  · exact List.map_append
  intro x h
  -- Compare the frame and phase on each side of the cut.
  let f : (AmbientSpace →L[ℝ] Euclidean 2) × Circle → _ :=
    fun z => (z.1.comp (i.chart.symm.tangent x), z.2)
  have w {A B : Region S} (t : Region.PhasedFilling A) (j : RegionTransport i A B) :
      framePhase x (j.pushPhased t) = f (framePhase (i.f.symm x) t) :=
    Prod.ext (j.pushFilling_frame t.underlying x) rfl
  rw [w]; rw [n.cover] at h; rcases h with h|h
  · rw [framePhase_glue_left _ _ _ ((e.symm_mem_carrier x).2 h), framePhase_glue_left _ _ _ h, w]
  rw [framePhase_glue_right _ _ _ ((g.symm_mem_carrier x).2 h), framePhase_glue_right _ _ _ h, w]

theorem linearMap_sew (e : RegionTransport i A D) (g : RegionTransport i B E)
    (z : RegionTransport i C F) (m : Gluing A B C) (n : Gluing D E F) (x y) :
   z.linearMap (m.sew x y) = n.sew (e.linearMap x) (g.linearMap y) := by
  refine DFunLike.congr_fun (DFunLike.congr_fun (Region.PhasedModule.linear_ext
        (u := m.sew.compr₂ z.linearMap) (v := n.sew.compl₁₂ e.linearMap g.linearMap) ?_) x) y
  intro d; apply Region.PhasedModule.linear_ext; intro h
  change z.linearMap (m.sew d.cls h.cls) = n.sew (e.linearMap _) (g.linearMap _)
  rw [m.sew_cls, z.linearMap_cls, e.linearMap_cls, g.linearMap_cls, n.sew_cls]; exact (e.pushPhased_glue g z m n).cls_eq

end RegionTransport

end OAI.Geometry.Skein.Sector

namespace OAI.Geometry.Skein.Sector.PhasedSupport

open scoped ContDiff _root_.Manifold _root_.Topology Function
open OAI.Algebra.BigradedComplex Skein SeparatingCut
open ExoticSphere.ParallelCore Retiming Sector
open AnnularTrace RelativeFilling RelativeFilling.Presentation
open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
noncomputable section

open Region

variable {S : Ambient} {A B C : Region S}
variable {m g f : PositiveDiffeomorph S}

structure CompactSupport (F : Region.PhasedFilling A) (K : Set S.X) : Prop where
  compact : IsCompact K
  subset_freeRegion : K ⊆ A.freeRegion
  bodies_subset : bodies F.slots ⊆ K
  trivial_outside (x) (i : x ∈ A.carrier) (h : x ∉ K) : framePhase x F = (0, 1)

namespace CompactSupport
variable {F : Region.PhasedFilling A}

theorem exists_support (e : A.TrivialBoundary) (F : Region.PhasedFilling A) :
    ∃ K, CompactSupport F K := by
  classical
  let U := interior {x : S.X | framePhase x F=(0,1)}
  have s : A.edge ⊆ U := by
    intro x hx; rw [mem_interior_iff_mem_nhds]
    have d := (F.underlying.collar x hx).trans (e.frame x hx); have p := (F.boundary_eq x hx).trans (e.color x hx)
    exact d.mp (p.mono fun u (v : F.phaseFn u = (1 : Circle)) w => Prod.ext w v)
  let K := bodies F.slots ∪ (A.carrier \ U)
  refine ⟨K, ⟨((bodies_closed _).union (A.closed.sdiff isOpen_interior)).isCompact,
        union_subset F.underlying.bodies ?_, subset_union_left, ?_⟩⟩
  · rintro x ⟨h, p⟩; by_contra t; exact p (s (show x ∈ A.edge from ⟨h, t⟩))
  intro x i h
  have q : x ∈ U := of_not_not (fun p => h (Or.inr ⟨i, p⟩))
  exact show x ∈ {x : S.X | framePhase x F=(0,1)} from interior_subset q

end CompactSupport

structure TransportsAt (m : PositiveDiffeomorph S) (F : Region.PhasedFilling A)
    (U : Region.PhasedFilling B) (x : S.X) :
    Prop where
  frame (v : AmbientSpace) : U.frame (m.f x) (m.chart.tangent x v) = F.frame x v
  phase : U.phaseFn (m.f x) = F.phaseFn x

namespace TransportsAt
variable {F : Region.PhasedFilling A} {U : Region.PhasedFilling B}
   {K : Set S.X} {x : S.X}

protected lemma id : TransportsAt (PositiveDiffeomorph.refl S) F F x :=
  ⟨fun
      v => by rw [show (PositiveDiffeomorph.refl S).chart.tangent x = ContinuousLinearMap.id ℝ AmbientSpace from ?_]; rfl; apply tangent_refl, rfl⟩

protected lemma trans {Z : Region.PhasedFilling C} (h : TransportsAt m F U x)
    (p : TransportsAt f U Z (m.f x)) :
    TransportsAt (m.trans f) F Z x := by
  constructor
  · intro v
    have k :=
      (m.chart).tangent_trans f.chart (show x ∈ (m.chart.trans f.chart).source from ⟨trivial,
            trivial⟩)
    have q : (m.trans f).chart.tangent x = (m.chart.trans f.chart).tangent x :=
      tangent_congr _ _ (.rfl)
    rw [q, k, ContinuousLinearMap.comp_apply]; exact (p.frame _).trans (h.frame _)
  exact p.phase.trans h.phase

lemma pushPhased (t : RegionTransport m A B) : TransportsAt m F (t.pushPhased F) x := ⟨fun v =>
  F.underlying.sheet.pushforward_frame_apply m.chart (x := x) trivial v, congrArg F.phaseFn (m.f.symm_apply_apply _ )⟩

lemma congr_target {G : Region.PhasedFilling C} (p : framePhase (m.f x) U = framePhase (m.f x) G)
    (h : TransportsAt m F U x) :
    TransportsAt m F G x := ⟨fun v => (DFunLike.congr_fun (congrArg Prod.fst p.symm) _).trans
        (h.frame v),
     (congrArg Prod.snd p.symm).trans h.phase⟩

lemma congr_germ (h : TransportsAt m F U x) (v : (m.f : S.X → S.X) =ᶠ[𝓝 x] g.f) :
    TransportsAt g F U x := by
  constructor
  · intro z; rw [← tangent_congr m.chart g.chart v, show g.f x = m.f x from v.self_of_nhds.symm]
    exact h.frame z
  rw [show g.f x = m.f x from v.self_of_nhds.symm]; exact h.phase

lemma framePhase_eq {t : Region.PhasedFilling B} (i : TransportsAt m F U x)
    (u : TransportsAt m F t x) :
    framePhase (m.f x) U = framePhase (m.f x) t := by
  refine Prod.ext ?_ (i.phase.trans u.phase.symm)
  change U.frame (m.f x) = t.frame _; ext v : 1
  obtain ⟨v, rfl⟩ := (m.chart.tangentIso (by trivial : x ∈ m.chart.source)).surjective v
  exact (i.frame v).trans (u.frame v).symm

lemma map_trivial {x} (i : TransportsAt m F U x) (w : framePhase x F = (0, 1)) :
    framePhase (m.f x) U = (0, 1) := by
  refine Prod.ext ?_ (i.phase.trans (congrArg Prod.snd w))
  change U.frame _ = 0; ext v : 1
  obtain ⟨v, rfl⟩ := (m.chart.tangentIso (by trivial : x ∈ m.chart.source)).surjective v
  exact (i.frame v).trans (DFunLike.congr_fun (congrArg Prod.fst w) v)

end TransportsAt

/-- The ordered slots, frames and phases are transported from `K` to its image. -/
structure TransportsOn (m : PositiveDiffeomorph S) (F : Region.PhasedFilling A) (K : Set S.X)
    (z : Region.PhasedFilling B) :
    Prop where
  source_support : CompactSupport F K
  target_support : CompactSupport z (m.f '' K)
  slots_eq : z.slots = F.slots.map (Slot.push m)
  transportsAt (x : S.X) (hx : x ∈ K) : TransportsAt m F z x

namespace TransportsOn
variable {F : Region.PhasedFilling A} {z : Region.PhasedFilling B} {P K : Set S.X}

protected lemma id (h : CompactSupport F K) : TransportsOn (PositiveDiffeomorph.refl S) F K F := by
 refine ⟨h, ?_, by simp only [funext Slot.push_refl]; exact Eq.symm (List.map_id _), fun _ _ => TransportsAt.id⟩
 change CompactSupport F (_root_.id '' K); rwa [image_id]

lemma pushPhased (t : RegionTransport m A B) (h : CompactSupport F K) :
    TransportsOn m F K (t.pushPhased F) := by
  refine ⟨h, ?_, rfl, fun x k => TransportsAt.pushPhased t⟩
  refine ⟨h.compact.image m.f.continuous, image_subset_iff.mpr (fun x p => (t.mem_freeRegion _).2
        (h.subset_freeRegion p)), ?_, ?_⟩
  · rw [show (t.pushPhased F).slots = F.slots.map (Slot.push m) from rfl, push_bodies]; exact image_mono h.bodies_subset
  intro x p q; obtain ⟨x, rfl⟩ := m.f.surjective x
  refine (TransportsAt.pushPhased t).map_trivial (h.trivial_outside x ((t.mem_carrier x).1 p)
      (fun u => q (mem_image_of_mem _ u)))

lemma extend (t : ExoticSphere.SlotFraming.PieceInclusion.Inclusion A B) (h : CompactSupport F K) :
    TransportsOn (PositiveDiffeomorph.refl S) F K (t.extendFilling F) := by
  have e : (t.extendFilling F).slots = F.slots := Extension.slots_glue_empty t.gluing .idle F
  refine ⟨h, ?_, ?_, fun x i => TransportsAt.id.congr_target (U := F) (G := t.extendFilling F)
      (framePhase_extend t F (A.freeRegion_subset (h.subset_freeRegion i))).symm⟩
  · change CompactSupport _ (_root_.id '' K); rw [image_id]
    refine ⟨h.compact, h.subset_freeRegion.trans t.free_subset, e.symm ▸ h.bodies_subset, ?_⟩
    intro x u p
    by_cases i : x ∈ A.carrier
    · rw [framePhase_extend t F i]; exact h.trivial_outside _ i p
    exact framePhase_extend_outside t F u (fun p => i (A.freeRegion_subset p))
  rw [e]; exact (TransportsOn.id h).slots_eq

lemma trans {Z : Region.PhasedFilling C} (i : TransportsOn m F K z)
    (j : TransportsOn f z (m.f '' K) Z) :
    TransportsOn (m.trans f) F K Z := by
   refine ⟨i.source_support, ?_, ?_, fun x v => (i.transportsAt x v).trans
       (j.transportsAt _ (mem_image_of_mem _ v))⟩
   · change CompactSupport _ ((f.f ∘ m.f) '' K); rw [image_comp]; exact j.target_support
   rw [j.slots_eq, i.slots_eq, List.map_map]; exact congrArg (List.map · F.slots) (funext fun s => (Slot.push_trans s _ _).symm)

lemma slots_reparam_of_germ {P : Region.PhasedFilling B} (i : TransportsOn m F K z)
    (j : TransportsOn g F K P) (h : ∀ x ∈ K, (m.f : S.X → S.X) =ᶠ[𝓝 x] g.f) :
    List.Forall₂ Slot.Reparam z.slots P.slots := by rw [i.slots_eq,j.slots_eq]; exact same_slots m g _ fun x a=>h _ (i.source_support.bodies_subset a)

lemma agree_of_germ {P : Region.PhasedFilling B} (i : TransportsOn m F K z)
    (j : TransportsOn g F K P) (h : ∀ x ∈ K, (m.f : S.X → S.X) =ᶠ[𝓝 x] g.f) :
   Filling.Reparametrization z.underlying P.underlying ∧ z.AgreesOnPhase P := by
  have d : m.f '' K = g.f '' K := image_congr fun x a => (h x a).self_of_nhds
  have e (x) (t : x ∈ B.carrier) : framePhase x z = framePhase x P := by
    by_cases p : x ∈ g.f '' K
    · obtain ⟨x, u, rfl⟩ := p; exact ((i.transportsAt x u).congr_germ (h x u)).framePhase_eq (j.transportsAt x u)
    rw [i.target_support.trivial_outside x t (d.symm ▸ p), j.target_support.trivial_outside x t p]
  exact ⟨⟨i.slots_reparam_of_germ j h, fun x p => congrArg Prod.fst (e x p.1)⟩,
      fun x p => congrArg Prod.snd (e x p.1)⟩

lemma trans_push (i : TransportsOn m F K z) (n : B.TrivialBoundary)
    (e : g.SupportedIn B.freeRegion) :
    TransportsOn (m.trans g) F K (z.push g e) :=
  i.trans (pushPhased (t := (show RegionTransport g B B from ⟨n, n,
          fun _ => e.mem B.freeRegion_subset, fun _ => e.mem Subset.rfl⟩)) i.target_support)

theorem cls_eq_of_isotopy {w : Region.PhasedFilling B} (n : B.TrivialBoundary)
    (i : TransportsOn m F K z) (j : TransportsOn g F K w) (u : f.IsotopicIn B.freeRegion)
    (h : ∀ x ∈ K, f.f ∘ m.f =ᶠ[𝓝 x] g.f) :
    z.cls = w.cls := by
  let W := (i.trans_push n u.within).agree_of_germ j h
  exact ((Region.PhasedFilling.respects _).move z f u).trans
    ((Region.PhasedFilling.respects _).reparametrization W.1 W.2)

end TransportsOn

end

end OAI.Geometry.Skein.Sector.PhasedSupport

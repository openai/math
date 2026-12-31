module

public import OAI.NumberTheory.Langlands.PostBox
public import OAI.NumberTheory.Langlands.BlochKato.Square.Seam
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forge.ForgeLaunch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic
import OAI.NumberTheory.Langlands.BlochKato.Square.SeamProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ForgeTwin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ForgeProduct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forge.ForgeSynthesis

/-!
# Binary synthesis anvil
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Spar
open _root_.Filter Forge BlochKato.Square
variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable {P Q : Post G ι} {F : Packets G ι}

lemma tri_induction (A : Slots G ι S) (P : Post G ι) (f : Profile G) {r : Cut S → Prop}
    (hc : IsClosed {x | r x}) (sup : ∀ ⦃x y⦄, r x → r y → r (x ⊔ y))
    (lo : r (P.box A).lo)
    (tile : ∀ i s t, Test f s t → r (A.tile P.h P.v i s t)) :
    r (A.tri P.h P.v f) := by
  apply A.tri_induction _ _ _ hc
  intro κ _ i s t ht
  classical
  suffices ∀ v : Finset κ, r ((P.box A).lo ⊔
      v.sup fun k => A.tile P.h P.v (i k) (s k) (t k)) from this Finset.univ
  intro v
  induction v using Finset.induction_on with
  | empty => simpa using lo
  | @insert k v _ ih =>
    rw [Finset.sup_insert,sup_left_comm]
    exact sup (tile _ _ _ (ht k)) ih

lemma rect (h : A.Seams) (P : Post G ι) (X Y) :
    A.rect P.h P.v X Y = P.slot A false X ⊓ P.slot A true Y :=
  Ivl.rect_eq (h.mds.has_slot ..) (h.mds.has_slot ..) (A.bare_obj _) (P.apart_objs h false)

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma wires (P : Post G ι) : P.wires = {P.h.wire} ∪ {P.v.wire} := by
  ext; simp [Post.wires,Post.h,Post.v,or_comm]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
private lemma dbl (d : Apart P Q) :
    Disjoint ({P.h.wire} ∪ ({Q.h.wire} : Set Wire)) ({P.v.wire} ∪ {Q.v.wire}) := by
  rw [Set.disjoint_union_left,Set.disjoint_union_right,Set.disjoint_union_right]
  simp only [Set.disjoint_singleton]
  exact ⟨⟨P.ne, Post.apart_ne d _ _⟩,Post.apart_ne d.symm _ _,Q.ne⟩

variable [T2Space G] [SecondCountableTopology G] [Infinite ι] [ZoomGeometry]

def forge (A : Slots G ι S) (P : Post G ι) (F : Packets G ι) : Target S 2 (ι × ι) :=
  (A.forge P.h (F false)).prod (A.forge P.v (F true))

section

variable (h : A.Stations) (hp : P.Pos) (hf : weight F = P.w)
include h hp hf

private lemma axis (i) : Ready (A.forge (P.get i) (F i)) :=
  h.ready (hp i) (congrFun hf i)

lemma ready : Ready (forge A P F) :=
  Ready.prod (axis h hp hf _) (axis h hp hf _) (Set.disjoint_singleton.2 P.ne)

lemma foil : Foil 2 P.wires (tab A P F) := by
  rw [wires]
  exact (ready h hp hf).foil

lemma link (d : Apart P Q) : Link (forge A P F) (Q.box A) Q.wires (band A P Q) := by
  rw [wires]
  exact Link.prod (axis h hp hf _) (axis h hp hf _)
    (h.link (Post.apart_ne d false false) _) (h.link (Post.apart_ne d true true) _) (dbl d)

end

variable [Zoom]

omit [Infinite ι] in
lemma theta_reach (h : A.Seams) (P Q : Post G ι) (F) :
    (delta A P Q).hi.diag ≤ theta A P Q F := by
  have a := (fwd_pitch P Q h F).diag_le_step
  have b := (fwd_pitch Q P h F).diag_le_step
  rw [theta,pitch_eq _ _ h,pitch_eq _ _ h,Cut.le_pair]
  intro x y hxy
  obtain ⟨_,rfl⟩ := Cut.pair_mem_diag.mp hxy
  refine Cut.pair_mem_seq.mpr ⟨x,Cut.pair_mem_rev.mpr (a hxy),b ?_⟩
  rw [delta_comm]
  exact hxy

lemma solve (h : A.Stations) (hp : P.Pos) (hf : weight F = P.w)
    (f : Profile G) (lt : A.tri P.h P.v f ≠ (P.box A).hi) :
    ∃ a, Solution (forge A P F) a ∧
      (A.tri P.h P.v f).map (zStd 2) ≤ a.ker := by
  have k := h.toSeams
  obtain ⟨g,d⟩ := P.move_apart P.supported
  let Q := g • P
  have hq : Q.Pos := hp
  have w : weight F = Q.w := hf
  have t := (seam_laws k d.symm hq hp).theta w hf
  have r : (forge A P F).s = P.wires := (wires P).symm
  let b : Forge.Twin (forge A P F) :=
    { ready := ready h hp hf
      J := Q.box A
      C := tab A Q F
      D := band A P Q
      r := Q.wires
      link := link h hp hf d.symm
      foil := foil h hq w
      quot := quot_zTab Q k F
      g := g
      moved := P.smul_box k g
      send := by
        intro x sx
        rw [r] at sx
        rw [show Q = g • P from rfl,Post.wires_smul]
        exact sx.smul _
      θ := theta A P Q F
      hom := t.iso.hom
      reach := by rw [(zRep_hi_delta k d.symm).zCut_eq]; exact theta_reach k P Q F }
  have sl i X : b.Equipped (P.slot A i X) := by
    refine ⟨P.has_slot k .., r.symm ▸ P.supports_slot k i X, ?_⟩
    rw [P.smul_slot k]
    exact (t.slot i X).le
  have re X Y : b.Equipped (A.rect P.h P.v X Y) :=
    rect k P X Y ▸ (sl false X).inf (sl true Y)
  have l := b.anvil (fun i e => re ..)
  have eq := tri_induction A P f b.closed (fun _ _ => Forge.Twin.Equipped.sup) b.low
    (fun _ _ _ _ => re ..)
  obtain ⟨a,s,le⟩ := l.solve _ (.of_forall fun _ => eq) eq lt
    (by simp)
  rw [(Cut.ZRep.std ..).zCut_eq] at le
  exact ⟨a,s,le⟩

/-! ## Binary stitch and launch -/

structure Cross (A : Slots G ι S) (P Q : Post G ι) (F : Packets G ι) : Prop
    extends A.Stations where
  d : Apart Q P
  hf : weight F = Q.w
  hq : Q.Pos
  hp : (P.cut F).Pos

namespace Cross

open Langlands

variable (c : Cross A P Q F)
include c

omit [T2Space G] [SecondCountableTopology G] [Infinite ι] [ZoomGeometry] [Zoom] in
lemma d' : Apart Q (P.cut F) := (P.apart_cut F).mpr c.d

def side {R : Post G ι} (d : Apart Q R) : Side S 2 where
  r := Q.wires
  B := tab A Q F
  foil := foil c.toStations c.hq c.hf
  I := R.box A
  bare := R.bare_box A
  apart := Q.wires_apart.mpr (d.boxP c.toSeams)

abbrev L := c.side c.d
abbrev R := c.side c.d'

structure Effect (f : Profile G) (a : Cut (zoom S 2)) : Prop where
  epic : a.Epic c.L.up c.R.up
  slot (i X) : a.image (c.L.payload (P.slot A i X)) ≤ c.R.payload ((P.cut F).slot A i X)
  kill (i) {s t} (ht : Test f s t) : c.L.payload (A.tile P.h P.v i s t) ≤ a.ker

private lemma stitchLaw : StitchLaws A P Q F :=
  (seam_laws c.toSeams c.d.symm c.hq
    (fun i => (c.hp i).trans_le (P.w_cut_le F i))).stitch c.hf c.hp

lemma launch :
    Launch (forge A Q F) (P.box A) ((P.cut F).box A) (P.cut F).wires (stitch A P Q F) := by
  refine Launch.of_iso (ready c.toStations c.hq c.hf) (link c.toStations c.hq c.hf c.d')
    (Ivl.isSub_sub ..) ?_ c.stitchLaw.iso
  rw [(zRep_hi_delta c.toSeams c.d').zCut_eq,delta_comm]
  rfl

private lemma toQ (i X) :
    (stitch A P Q F).image (c.L.payload (P.slot A i X)) ≤
      (Q.box A).ampSub (zBox A (P.cut F)) (Q.slot A i X) := by
  rcases lt_or_ge X.mass (Q.w i) with e|e
  · exact (c.stitchLaw.slot_right i e).trans_le inf_le_right
  rw [Q.slot_full c.toSeams e,Ivl.ampSub_hi,Ivl.amp,Ivl.tensor_comm]
  exact (c.launch.hom.rel.has_image _).2

lemma rect_toQ (X Y) :
    (stitch A P Q F).image (c.L.payload (A.rect P.h P.v X Y)) ≤
      (Q.box A).ampSub (zBox A (P.cut F)) (A.rect Q.h Q.v X Y) := by
  have h := c.toSeams
  have d : Apart (zBox A (P.cut F)) Q := (c.d'.boxP h).stdIvl.symm
  have ok : (Q.box A).AmpOK (zBox A (P.cut F)) := ⟨bare_zBox ..,d.boxP h⟩
  rw [rect h,rect h,ok.ampSub_inf (Q.has_slot h _ _) (Q.has_slot h _ _)
      (d.slotP h _ _) (d.slotP h _ _)]
  exact le_inf ((Cut.image_mono le_rfl (Ivl.ampSub_mono _ _ inf_le_left)).trans (c.toQ ..))
    ((Cut.image_mono le_rfl (Ivl.ampSub_mono _ _ inf_le_right)).trans (c.toQ ..))

lemma shoot (f : Profile G) (lt : A.tri Q.h Q.v f ≠ (Q.box A).hi) :
    ∃ a, c.Effect f a := by
  obtain ⟨a,s,kill⟩ := solve c.toStations c.hq c.hf f lt
  have h := c.toSeams
  refine ⟨_,c.launch.epic s,fun i X => ?_,fun i _ _ ht => ?_⟩
  · refine c.launch.pass s ((P.cut F).has_slot h i X) ((P.cut F).supports_slot h i X) ?_
    rcases lt_or_ge X.mass ((P.cut F).w i) with e|e
    · exact (c.stitchLaw.slot i e).trans_le inf_le_right
    rw [Post.slot_full _ h e,Ivl.ampSub_hi]
    exact (c.launch.hom.rel.has_image _).2
  · exact c.launch.kill s ((A.has_tile ..).ampSub _) kill ((c.rect_toQ ..).trans
      (Ivl.ampSub_mono _ _ (A.tile_le_tri _ _ i ht)))

end Cross

end Spar
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Negative.Exposure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Gallery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Desk.Exhibit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Steps.Injects

/-!
# Stages from negatives

Exhibit the stages as the panels using the relative rectangular
mesh.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

open scoped FastTower FastRoll
open Mobile

variable {C : Type u} [Category.{v} C] [HasCountableLimits C] [HasFilteredColimitsOfSize.{0,0} C]
variable [Abelian C] [SubobjectComplete C] [LengthInf C]

namespace Negative
variable [Fintype I]
variable {J : Finset ℝ} {A : C} {τ : Prop} {W V : Coloring}
variable (N : Negative J I p τ A)
variable {P Q R : Runs I p} {s t : Faces J} {a b : ℝ → Tile p W}
variable {i j : ℝ} {d e : Wind I}

variable [AB5OfSize.{0,0} C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]

open Radial Mesh

abbrev desk (a : ℝ → Tile p W) : Desk I p W C where
  B := N.B
  c := N.price
  sound := N.sound
  N := N.base
  tile i := a (N.name i)
  plate i := (a (N.name i)).event
  event _ := rfl

omit [AB5OfSize.{0,0} C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C] in
lemma Ok.card {N : Negative J I p τ A} (ok : N.Ok) : 7 ≤ Fintype.card I :=
  ok.size.trans (by rw [← Finset.card_image_iff.mpr N.inj]; exact Finset.card_le_univ _)

abbrev labFor (ok : N.Ok) (a : ℝ → Tile p W) : Lab J I τ (N.desk a).L where
  M := (N.desk a).mesh
  h := by
    let G := N.desk a
    exact G.mesh.steps.injects ok.card G.mesh.regular
      (G.mesh.canScale (G.large (ok.away _)))
  P := (N.desk a).basic
  e := N.axis
  inj := N.inj
  card := ok.card

attribute [local instance] Desk.mono_insert

abbrev roomFor (a : ℝ → Tile p W) := (N.desk a).mesh.room τ (N.desk a).basic

def enter (a : ℝ → Tile p W) (S : Finset I) :
    N.X ((N.desk a).row S) ≅ (N.roomFor a S : C) :=
  Subobject.isoOfMkEq ((N.desk a).insertFace τ S) _
    (by rw [← imageSubobject_mono, roomFor, room_face, Desk.face_eq])

lemma enter_arrow (a : ℝ → Tile p W) (S : Finset I) :
    (N.enter a S).hom ≫ (N.roomFor a S).arrow = (N.desk a).insertFace τ S := by
  rw [enter,Subobject.isoOfMkEq_hom,Subobject.ofMkLE_arrow]

lemma enter_inc (a : ℝ → Tile p W) {S T : Finset I} (h : S ⊆ T) :
    (N.enter a S).hom ≫ Subobject.ofLE _ _ ((N.desk a).mesh.room_mono h) =
      N.r ((N.desk a).row_le h) ≫ (N.enter a T).hom := by
  rw [← cancel_mono (N.roomFor a T).arrow,Category.assoc,Category.assoc,
    Subobject.ofLE_arrow,enter_arrow,enter_arrow]
  exact ((N.desk a).res_insert h).symm

def edge (hi : i ∈ s.val) (hj : j ∈ s.val) (n : i ≠ j) : Edge I :=
  ⟨N.axis i, N.axis j, N.ne hi hj n⟩

lemma line_room (hi : i ∈ s.val) (hj : j ∈ s.val) (n : i ≠ j) {g : ℝ} (hg : 0 < g) :
    (N.line s a i j g).push ((N.desk a).insertFace τ (N.axes s)) =
      N.roomFor a (N.axes s) ⊓ (N.desk a).mesh.K (N.edge hi hj n) g := by
  have eq : N.line s a i j g = (N.desk a).dust τ (N.axes s) (N.edge hi hj n) g := by
    change _ = N.B.dust _ (N.atRow s a) _ (N.axis i) (N.axis j)
      (a (N.name (N.axis i))) (a (N.name (N.axis j))) _
    rw [N.name_at hi,N.name_at hj]
  rw [eq,roomFor,room_face]
  exact (N.desk a).dust_face (N.here hi) (N.here hj) hg

lemma lock_room :
    (N.lock s a d).push ((N.desk a).insertFace τ (N.axes s)) =
      (N.desk a).mesh.rel (N.width a d) (N.axes s) (N.roomFor a (N.axes s)) := by
  have pos (i j) : 0 < N.sum a d i j := add_pos (N.width_pos ..) (N.width_pos ..)
  apply le_antisymm
  · rw [Subobject.push_le_iff_le_pull,N.lock_le]
    intro i hi j hj n
    rw [← Subobject.push_le_iff_le_pull,N.line_room hi hj n (pos ..)]
    exact (N.desk a).mesh.to_rel (N.edge hi hj n) (N.here hi) (N.here hj)
  · apply Finset.sup_le
    intro e he
    obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp (mem_edges.mp he).1
    obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp (mem_edges.mp he).2
    have n : i ≠ j := ne_of_apply_ne N.axis (by simpa [ei,ej] using e.ne)
    have ee : e = N.edge hi hj n := Edge.ext ei.symm ej.symm
    subst e
    exact (N.line_room hi hj n (pos ..)).ge.trans
      (Subobject.push_mono _ (N.line_lock hi hj n))

def send (s) (a : ℝ → Tile p W) (d) :
    (N.roomFor a (N.axes s) : C) ⟶ ((N.camera.lab W).stage a d).obj s :=
  (N.enter a _).inv ≫ (N.shutter s a).q d

@[reassoc] lemma enter_send :
    (N.enter a (N.axes s)).hom ≫ N.send s a d = (N.shutter s a).q d :=
  (N.enter ..).hom_inv_id_assoc _

lemma kernel_send :
    (kernelSubobject (N.send s a d)).push (N.roomFor a (N.axes s)).arrow =
      (N.desk a).mesh.rel (N.width a d) (N.axes s) (N.roomFor a (N.axes s)) := by
  have k : (kernelSubobject (N.send s a d)).pull (N.enter a (N.axes s)).hom = N.lock s a d := by
    rw [← Subobject.kernel_comp,enter_send]
    exact Subobject.kernel_proj _
  rw [← lock_room, ← enter_arrow, Subobject.push_comp, ← k,
    Subobject.push_pull, Subobject.image_eq_top_iff.mpr inferInstance,top_inf_eq]

lemma send_natural (f : s ⟶ t) :
    N.send s a d ≫ ((N.camera.lab W).stage a d).map f =
      Subobject.ofLE _ _ ((N.desk a).mesh.room_mono (N.axes_mono (leOfHom f))) ≫
        N.send t a d := by
  rw [← cancel_epi (N.enter a (N.axes s)).hom,enter_send_assoc,
    ← Category.assoc, N.enter_inc a (N.axes_mono (leOfHom f)),Category.assoc,enter_send]
  exact (N.camera.lab W).q_stage f

def baseIso (a : ℝ → Tile p W) : A ≅ (N.roomFor a ∅ : C) :=
  have : IsIso (N.entry ((N.desk a).row (∅ : Finset I))) := N.entry_iso Finset.coe_empty
  asIso (N.entry _) ≪≫ N.enter a ∅

lemma leg_send :
    ((N.camera.lab W).wire a d).app s =
      (N.baseIso a).hom ≫
        Subobject.ofLE _ _ ((N.desk a).mesh.room_mono (Finset.empty_subset _)) ≫ N.send s a d := by
  change N.entry (N.atRow s a) ≫ (N.shutter s a).q d =
    (N.entry _ ≫ (N.enter a ∅).hom) ≫ _ ≫ _
  rw [Category.assoc, ← Category.assoc (N.enter a ∅).hom,
      N.enter_inc a (Finset.empty_subset _),Category.assoc,enter_send,entry_r_assoc]

def panel (ok : N.Ok) (a : ℝ → Tile p W) (d : Wind I) :
    (N.labFor ok a).Panel .full (N.width a d) ((N.camera.lab W).wire a d) where
  wide _ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  q s := N.send s a d
  epi s := by unfold send; infer_instance
  kernel _ := N.kernel_send
  along := N.send_natural
  unit := N.baseIso a
  leg _ := N.leg_send

end Negative
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Junction.Standing.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Taut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Sweep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeelPlain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Tuning

/-!
# Raw recurrence pond with finite local coefficients

Finite-level recurrence, including axis.

The operations of Plain, except for arrivals which now use the
station transport. All routes preserve the operations. Here it
matters that we really used branch removal with its locality:
*unmatched* gauges introduce nonconstant labels at retained points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel
open _root_.CategoryTheory CategoryTheory Limits Common P3 Raw

variable {C : Context} {p : Voyage C}

/-- A finite raw station eligible for recurrence. -/
structure Ship (p : Voyage C) where
  n : Node
  room : p.Room n
  start : Station n
  full : start.seat.full = true

namespace Ship

variable (X Y : Ship p) {a b c d : p.Deck} {j r : ℝ}

abbrev here := X.start.force X.full
abbrev A := X.here.A
abbrev harbor := X.here.system p.D

abbrev plain := X.room.plain X.A
lemma simple : X.plain.Laws := X.room.plain_laws X.A

@[instance_reducible]
def twist : Pond p.tests p.W (Curr C) :=
  { X.plain with
    arr := fun h => X.harbor.map (homOfLE (X.room.cell_mono h)) }

lemma turn_eq (f : Route X.here Y.here) {F F'} (h : F ⊆ F')
    {i k : ℝ} (hi : i ∈ F) (hk : k ∈ F) :
    f.turn F' i k = f.turn F i k := by
  funext x
  obtain ⟨g,t⟩ := Seat.hit_full (s := Y.here.seat) (F := F') (x := x) rfl
  rw [f.turn_tags (h hi) (h hk) t, f.turn_tags hi hk (t.mono h)]

abbrev spin := Route.refl X.here

lemma arr (h : a ≤ b) : X.twist.arr h =
    X.plain.arr h ≫ X.room.act b (X.spin.turn b.face a.center b.center) :=
  X.here.system_map rfl p.D _ _ (homOfLE (X.room.cell_mono h))

lemma held (h : a ≤ b) (e : a.center = b.center) : X.twist.arr h = X.plain.arr h :=
  X.here.system_map_root rfl p.D _ _ (homOfLE (X.room.cell_mono h)) e

lemma laws : X.twist.Laws where
  arr_refl a := X.harbor.map_id (X.room.cell a)
  arr_trans f g := X.harbor.map_comp
    (homOfLE (X.room.cell_mono f)) (homOfLE (X.room.cell_mono g))
  cut_empty := X.simple.cut_empty
  cut_univ := X.simple.cut_univ
  cut_inter := X.simple.cut_inter
  cut_compl := X.simple.cut_compl
  support := X.simple.support
  arr_cut {a b} h _ hs := by
    rw [X.arr h]
    change (_ ≫ _) ≫ X.plain.cut _ _ = X.plain.cut _ _ ≫ _
    rw [Category.assoc, ← X.room.cut_act
      (X.spin.label_turn (h.1 a.mem) b.mem) (hs.mono h.1), X.simple.arr_cut_assoc h hs]
  arr_inv h := by
    rw [X.held _ h.center]
    exact X.simple.arr_inv h
  inv_arr h := by
    rw [X.held _ h.center]
    exact X.simple.inv_arr h
  section_remove m _ _ _ _ h := by
    rw [X.held _ h.center.symm]
    exact X.simple.section_remove m h
  remove_arr _ a b c d _ _ h k f g := by
    rw [X.arr f,X.arr g]
    change X.plain.remove () h ≫ _ = _ ≫ X.plain.remove () k
    rw [X.simple.remove_arr_assoc () h k f g, Category.assoc,
      X.room.rm_act k (X.spin.label_turn (f.1 a.mem) c.mem), h.center,k.center,
      X.turn_eq X X.spin k.le.1 (f.1 a.mem) c.mem]
  remove_cut := X.simple.remove_cut
  remove_comm := X.simple.remove_comm

lemma free (a : p.Deck) : (X.laws.toLaws.proj a).Free :=
  X.room.plain_free X.A a

lemma epic : X.twist.Epic :=
  fun _ _ h => (X.here.regular p.D).epic (homOfLE (X.room.cell_mono h.le)) h.face h.center

variable (f : Route X.here Y.here)

abbrev send (a : p.Deck) : X.twist.obj a ⟶ Y.twist.obj a :=
  (f.systemMap p.D).app (X.room.cell a)

lemma send_eq (a : p.Deck) : X.send Y f a =
    (p.gem a).j X.A f.change.le ≫ Y.room.act a (f.turn a.face a.center a.center) := by
  have h := f.systemMap_app rfl rfl p.D (X.room.cell a)
  rw [move_up] at h
  exact h

lemma keeps : X.twist.Keeps (Y := Y.twist) (X.send Y f) where
  arr h := (f.systemMap p.D).naturality (homOfLE (X.room.cell_mono h))
  remove _ a b _ _ h := by
    rw [X.send_eq,X.send_eq]
    change X.plain.remove () h ≫ _ = _ ≫ Y.plain.remove () h
    rw [X.room.rm_jump_assoc Y.room _ _ h, Category.assoc,
      Y.room.rm_act h (f.label_turn a.mem a.mem), h.center,
      X.turn_eq Y f h.le.1 a.mem a.mem]

def post : X.twist ⟶ Y.twist :=
  ⟨X.send Y f, Pond.step_square X.laws Y.laws X.epic Y.free _ (X.keeps Y f)⟩

/-! ## Raw recurrence -/

open Spiral Reverb SharedCat
open Rope (Sys program)

/-- Recurrence system on the stations themselves. -/
abbrev raw : Rope.Sys p.P (Curr C) :=
  (X.twist.rename p.board).rope () rfl

abbrev cable : X.raw ⟶ Y.raw :=
  ((X.post Y f).rename p.board).rope () rfl

lemma cable_refl : X.cable X (.refl _) = 𝟙 X.raw :=
  Sys.hom_ext (fun a => NatTrans.congr_app (Route.refl_systemMap X.here p.D) (X.room.ready.test a))

lemma cable_trans (Z : Ship p) (g : Route Y.here Z.here) :
    X.cable Z (f.trans g) = X.cable Y f ≫ Y.cable Z g :=
  Sys.hom_ext (fun a => NatTrans.congr_app (f.trans_systemMap g p.D) (X.room.ready.test a))

abbrev joint : Junction X.room.ready X.harbor X.raw where
  jet _ := 𝟙 _
  iso _ := by infer_instance
  naturality h := (Category.comp_id _).trans (Category.id_comp _).symm

abbrev limitFace := X.here.limit p.D

lemma standing : X.joint.Standing X.limitFace where
  laws := (X.laws.rename p.board).rope () rfl
  sx := (X.here.subdivision p.D).post Pro.const
  epi _ := X.here.epi_proj p.D _ rfl


lemma link : Junction.Link X.joint X.limitFace Y.joint Y.limitFace
    (f.faceMap p.D) (X.cable Y f) :=
  fun a => ⟨_,f.faceMap_proj p.D _ (X.room.ready.test a) Finset.Subset.rfl,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

lemma sound : (program p.P).Sound X.raw := X.standing.result.sound

/-- A choice of residual lanes. -/
abbrev Weave := (program p.P).Canon X.raw

/-- Default choice. -/
def rig : X.Weave := (X.sound.canon X.standing.laws).some

namespace Weave
variable {X Y} {Z : Ship p} (x : X.Weave) (y : Y.Weave) (z : Z.Weave)

abbrev complex := (Splice.air _).obj x.pair

lemma aimed : X.joint.HasProjection X.limitFace x.pair x.lines :=
  X.standing.result.sees x.realizes

/-- Axis to the raw recurrence, by projection to centers and readout. -/
abbrev axis : Axis Pro.const (coil p.D p.e X.here) x.complex := x.aimed.alight

abbrev wire (f : Route X.here Y.here) := x.arrow y (X.cable Y f)

abbrev hawser (f : Route X.here Y.here) : x.complex ⟶ y.complex :=
  (Splice.air _).map (x.wire y f)

lemma square (f : Route X.here Y.here) :
    x.axis.Square y.axis (coilMap p.D p.e f) (x.hawser y f) :=
  (X.link Y f).alight _ (x.inter y (X.cable Y f)) x.aimed y.aimed

lemma wire_refl : x.wire x (.refl _) = 𝟙 _ := by
  rw [wire,X.cable_refl,x.arrow_id]

lemma wire_trans (f : Route X.here Y.here) (g : Route Y.here Z.here) :
    x.wire z (f.trans g) = x.wire y f ≫ y.wire z g := by
  rw [wire, cable_trans X Y]
  exact x.arrow_comp y z ..

lemma hawser_refl : x.hawser x (.refl _) = 𝟙 _ := by
  rw [hawser,x.wire_refl]
  exact (Splice.air _).map_id _

lemma hawser_trans (f : Route X.here Y.here) (g : Route Y.here Z.here) :
    x.hawser z (f.trans g) = x.hawser y f ≫ y.hawser z g := by
  rw [hawser,x.wire_trans y]
  exact Functor.map_comp ..

end Weave

/-! ## The evaluation formula -/

open Rope (Center)
open P3.Paired

abbrev spoke (a : Rope.Test p.P) := X.room.ready.test a

lemma visible (a : Rope.Test p.P) : Visible p.e (X.spoke a).val.face :=
  (visible_iff ..).mpr ⟨(X.spoke a).val.nonempty, a.val.face, rfl⟩

lemma count (k j : ℕ) (i : Center ((j:ℤ)+1)) :
    (X.spoke (p.P.cell k ((j:ℤ)+1) i)).val.face.card = j+1 :=
  (Finset.card_map _).trans ((Relay.initial_card _).trans (by omega))

/-- Station read on descending face vertices at a center. -/
def absorb (k j : ℕ) (i : Center ((j:ℤ)+1)) :
    p.D.W.obj (X.here.ambient.X j) ⟶ X.raw.cell k ((j:ℤ)+1) i :=
  X.here.read p.D (X.spoke _) (FaceRead.vertices _ (X.count k j i)) (FaceRead.mem _ _)

lemma playAbsorbs (k j : ℕ) (i : Center ((j:ℤ)+1)) :
    (play p.D p.e X.here).f j ≫
      Junction.intake X.room.ready X.limitFace (-1) j (p.P.cell k ((j:ℤ)+1) i) =
        Pro.const.map (X.absorb k j i) :=
  play_read p.D p.e X.here _ (X.visible _) (X.count k j i)
    (X.spoke _) Finset.Subset.rfl

namespace Weave
variable {X} (x : X.Weave)

abbrev showMap := play p.D p.e X.here ≫ x.axis.hom

lemma clicks (j : ℕ) :
    x.showMap.f j = Pro.const.map
      (∑ i, X.absorb 1 j i ≫ (program p.P).read x.lines (std _) ((j:ℤ)+1) i) := by
  rw [showMap,axis,HomologicalComplex.comp_f,x.aimed.alight_f,Junction.flash]
  erw [Preadditive.comp_sum,Functor.map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  erw [← Category.assoc,X.playAbsorbs, ← Functor.map_comp]
  dsimp only [joint]
  rw [Category.id_comp]

lemma vertex :
    x.showMap.f 0 = Pro.const.map (X.absorb 0 0 Rope.first ≫ tipTo x.lines) := by
  erw [clicks x 0]
  change Pro.const.map
    (∑ i : Center 1, X.absorb 1 0 i ≫ (program p.P).read x.lines (std _) 1 i) = _
  rw [Fintype.sum_unique, Subsingleton.elim default Rope.first, read_one x.lines X.sound]
  have e : X.absorb 1 0 Rope.first ≫
      X.raw.arr (p.P.cellShrink (Nat.zero_le 1) 1 Rope.first).le =
      X.absorb 0 0 Rope.first :=
    X.here.read_res p.D (homOfLE (X.room.ready.mono
      (p.P.cellShrink (Nat.zero_le 1) 1 Rope.first).le)) _ _
  erw [← Category.assoc,e]
  rfl

lemma chord :
    x.showMap.f 1 = Pro.const.map (∑ i, X.absorb 1 1 i ≫ edgeTo x.lines i) := by
  erw [clicks x 1]
  simp_rw [read_hear]
  rfl

lemma vertexIso : IsIso (tipTo x.lines) := by
  let t := std x.pair.R 1
  have := x.taut.isIso
  have : IsIso t.inr := t.fixed.isIso_inr (x.taut.isZero _ (by omega))
  change IsIso (x.lines.give 1 Rope.first ≫ t.inr)
  infer_instance

end Weave
end Ship
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel

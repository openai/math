module

public import OAI.NumberTheory.Langlands.DG.Journey

/-! Isomorphisms expressed as cords linking two objects. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

variable {A B C : DGCat.{0}} {P Q : Shape}

namespace Cord

/-- An invertible cord with specified ends. -/
structure Links (x : Cord A) (s t : A.Obj) : Prop where
  src : x.src = s
  tgt : x.tgt = t
  inv : x.Invertible

variable {x y : Cord A} {s t u : A.Obj}

theorem links (i : s ≅ t) : (cord i.hom).Links s t :=
  ⟨rfl,rfl,inferInstanceAs (IsIso i.hom)⟩

theorem links_id (s : A.Obj) : (id s).Links s s := links (.refl s)

theorem Invertible.links (h : x.Invertible) : x.Links x.src x.tgt := ⟨rfl,rfl,h⟩

theorem isIso_iff (f : s ⟶ t) : IsIso f ↔ (cord f).Links s t :=
  ⟨fun h => ⟨rfl,rfl,h⟩, fun h => h.inv⟩

namespace Links

variable (h : x.Links s t)

def iso : x.Links s t → (s ≅ t) :=
  fun a => x.asIso a.src a.tgt a.inv

theorem iso_cord : cord h.iso.hom = x := asIso_cord ..

@[elab_as_elim]
theorem elim {motive : ∀ x : Cord A, x.Links s t → Prop}
    (x : Cord A) (h : x.Links s t)
    (iso : ∀ i : s ≅ t, motive (cord i.hom) (links i)) : motive x h :=
  Eq.mp (congrArg (fun x => ∀ h, motive x h) h.iso_cord) (fun _ => iso _) h

include h

theorem align (k : y.Links t u) : x.tgt = y.src := h.tgt.trans k.src.symm

theorem seq (k : y.Links t u) : (x ≫ₛ y).Links s u :=
  ⟨h.src,k.tgt,h.inv.seq k.inv (h.align k)⟩

theorem map (F : A.Obj ⥤ B.Obj) : (map F x).Links (F.obj s) (F.obj t) :=
  ⟨congrArg _ h.src, congrArg _ h.tgt,h.inv.map F⟩

theorem wire (F : Strict A B) : (F.wire x).Links (F.obj s) (F.obj t) := h.map F.h

theorem route (F : Enh A B) : (F.route x).Links (F.ob s) (F.ob t) := h.map F.h

theorem twin {y : Cord B} {u v} (k : y.Links u v) (F : Bia A B C) :
    (F.twin x y).Links (F.obj s u) (F.obj t v) := by
  rw [Bia.twin_eq, k.src, h.tgt]
  exact (h.route _).seq (k.route _)

theorem seq_id : x ≫ₛ id t = x := by rw [← h.tgt, Cord.seq_id]
theorem id_seq : id s ≫ₛ x = x := by rw [← h.src, Cord.id_seq]

def back : Cord A := cord h.iso.inv

theorem back_links : h.back.Links t s := links h.iso.symm

theorem back_seq : h.back ≫ₛ x = id t :=
  (congrArg _ h.iso_cord.symm).trans <| (seq_cord ..).trans <| congr h.iso.inv_hom_id

theorem seq_back : x ≫ₛ h.back = id s :=
  (congrArg (· ≫ₛ h.back) h.iso_cord.symm).trans <| (seq_cord ..).trans <| congr h.iso.hom_inv_id

theorem cancel_left {z : Cord A} (a : y.src = t) (b : z.src = t)
    (e : x ≫ₛ y = x ≫ₛ z) : y = z := by
  have r := congrArg (h.back ≫ₛ ·) e
  rw [← seq_assoc, ← seq_assoc, h.back_seq, ← a, Cord.id_seq, a, ← b, Cord.id_seq] at r
  exact r

theorem cancel_right {z : Cord A} (a : y.tgt = s) (b : z.tgt = s)
    (e : y ≫ₛ x = z ≫ₛ x) : y = z := by
  have r := congrArg (· ≫ₛ h.back) e
  rw [seq_assoc, seq_assoc, h.seq_back, ← a, Cord.seq_id, a, ← b, Cord.seq_id] at r
  exact r

/-- Solve for a left factor. -/
theorem factor (k : y.Links u t) :
    ∃ z : Cord A, z.Links u s ∧ z ≫ₛ x = y :=
  ⟨_, k.seq h.back_links, by rw [seq_assoc, h.back_seq, k.seq_id]⟩

omit h in
theorem of_wire (e : StrictIso B A) {v w : B.Obj} {y : Cord B}
    (h : (e.hom.wire y).Links (e.hom.obj v) (e.hom.obj w)) : y.Links v w := by
  have a := h.wire e.inv
  rwa [e.left_wire, e.left_obj, e.left_obj] at a

end Links

section Diagram

variable {X Y : Diag P A} {x : Cord (P ⤇ A)}

theorem Links.tip (h : x.Links X Y) (i : P.Obj) :
    (x.tip i).Links (X.ob i) (Y.ob i) := h.wire _

theorem Links.walk (h : x.Links X Y) (r : Q.Hom P) :
    (r.walk x).Links (r.act X) (r.act Y) := h.wire _

theorem Links.nat (h : x.Links X Y) (u : Journey P) :
    u.run X ≫ₛ x.tip u.tgt = x.tip u.src ≫ₛ u.run Y := by
  rw [← h.src, ← h.tgt, u.nat]

theorem tip_id (X : Diag P A) (i : P.Obj) : (id X).tip i = id (X.ob i) :=
  Strict.wire_id _ _

end Diagram

end Cord
end OAI.NumberTheory.Langlands.DG

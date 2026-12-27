module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Fetch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Anthem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ProtoQ

/-!
# Simultaneous plate projection

Exports a supported split epimorphism from the standard slot.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Log

section
variable {R : Type} [Ring R] {X Y Z : Raw R}
variable {S T : Subring R}

structure Onto (S : Subring R) (f : X ⟶ Y) : Prop where
  over : f.over S
  section' : ∃ g, g ≫ f = 𝟙 _ ∧ g.over S


namespace Onto

variable {f : X ⟶ Y} {g : Y ⟶ Z}

theorem epi (h : Onto S f) : Epi f :=
  let ⟨r,e,_⟩ := h.section'
  (SplitEpi.mk r e).epi

theorem mono (h : Onto S f) (e : S ≤ T) : Onto T f :=
  let ⟨r,a,b⟩ := h.section'
  ⟨fun i j => e (h.over i j), r,a,fun i j => e (b i j)⟩

theorem comp (h : Onto S f) (k : Onto S g) : Onto S (f ≫ g) :=
  let ⟨u,a,b⟩ := h.section'
  let ⟨v,c,d⟩ := k.section'
  ⟨h.over.comp k.over, v ≫ u,
    by rw [Category.assoc, ← Category.assoc u, a, Category.id_comp,c], d.comp b⟩

theorem ofEq (h : X = Y) (o : X.over S) : Onto S (eqToHom h) := by
  subst Y
  exact ⟨o.id, 𝟙 _, Category.id_comp _, o.id⟩

end Onto
end


namespace Backdrop

variable {C : Context} (D : Backdrop C) (Y : Primary)

abbrev warm (p : Packet) := (payQ C).obj (D.hot Y p).raw


@[expose] section

variable {p : Packet}

/-- The packet shot to simultaneous jets. -/
def shot (p : Packet) (P : Pool C) :
    D.warm Y p ⟶ (D.stalk p).prototype P Y :=
  (D.stalk p).shot P Y (n := Y.height) (P.hdr (D.anthem Y p))

theorem hdr_over (hp : Here C p.face) {P : Pool C} (e : Free P (D.foot p.face)) :
    (P.hdr (D.anthem Y p)).Over (C.inBlockQ (D.foot p.face ∪ P.active)) := by
  rw [Context.inBlockQ, C.model.spread_union]
  exact (D.hdr_anthem Y hp e).over

theorem onto_shot (hp : Here C p.face) {P : Pool C} (e : Free P (D.foot p.face)) :
    Onto (C.inBlockQ (D.foot p.face ∪ P.active)) (D.shot Y p P) := by
  have a := D.alive hp
  have h := D.hdr_over Y hp e
  have t := (D.hdr_anthem Y hp e).tight
  have eq {j} (l : j ≤ Y.height) := D.plumb_face (.lower p l) rfl hp
  let v : (D.stalk p).Hooks Y.height := fun {_} l => (eq l).choose
  have o {j} (_ : 0 < j) (l : j ≤ Y.height) :
      (v l).over (C.inBlockQ (D.foot p.face)) :=
    (eq l).choose_spec.2
  exact ⟨a.shot_over h, _, (D.zone hp e).rack_shot a t le_rfl v o
    (fun _ l => (eq l).choose_spec.1), a.rack_over h le_rfl v o⟩

theorem cell_evening (A : Plate) (ha : Here C A.face) :
    D.cell Y A = (D.stalk (.cell A)).prototype (D.reference (.cell A)) Y :=
  congrArg (payQ C).obj (D.evening Y A ha)

end

noncomputable def pellet (D : Backdrop C) (Y : Primary) (A : Plate) (ha : Here C A.face) :
    D.warm Y (.cell A) ⟶ D.cell Y A :=
  D.shot Y (.cell A) (D.reference (.cell A)) ≫ eqToHom (D.cell_evening Y A ha).symm

theorem onto_pellet (A : Plate) (ha : Here C A.face) :
    Onto (C.inBlockQ (C.halo (D.foot A.face))) (D.pellet Y A ha) := by
  have hp : Here C (Packet.cell A).face := ha
  refine Onto.mono ?_ (C.inBlockQ_mono (D.reference_foot hp))
  exact (D.onto_shot Y hp (D.reference_free _)).comp
    (.ofEq _ ((D.alive hp).prototype_over _ _))

@[reassoc]
theorem pellet_cast (A : Plate) (ha : Here C A.face) :
    D.pellet Y A ha ≫ eqToHom (D.cell_evening Y A ha) =
      D.shot Y (.cell A) (D.reference (.cell A)) := by
  simp [pellet]

end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

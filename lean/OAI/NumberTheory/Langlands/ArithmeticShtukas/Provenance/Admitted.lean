module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Commute
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Roofs
import OAI.NumberTheory.Langlands.ArithmeticShtukas.StarPower
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet

/-!
Eligibility of the face-widening gate, via a positive
polarization relation. Hence passports and isomorphisms.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]

variable {G : GGov g L} {x y : Parlor g} {i j : G.Pad mainU}
variable (v : RankSafe G)
include v

theorem OpenPad.side (hi : OpenPad G x i) {X : Face}
    (ne : X.Nonempty) (sub : X ⊆ x.shape) :
    G.Age mainU {i.card} X i.data :=
  hi.member.age (v x hi.allowed) ne (hi.face.symm ▸ sub)

theorem OpenPad.age (hi : OpenPad G x i) :
    G.Age mainU {i.card} x.shape i.data :=
  hi.side v hi.allowed.nonempty le_rfl

variable [Serre.Available.{0}] {D : Depot L}
variable {f : (salon G D x i).C ⟶ (salon G D y j).C}

omit v in
lemma Enters.slots (h : Enters G D x y i j f) :
    x.shape.slots = y.shape.slots := by
  obtain ⟨s,xs⟩ := h.src.allowed.unary
  obtain ⟨t,yt⟩ := h.dst.allowed.unary
  have le : x.shape.slots ⊆ y.shape.slots := Finset.image_subset_image h.edge.sub
  rw [xs,yt] at le ⊢
  simp at le
  rw [le]

variable (l : D.BasicLaw)
include l

lemma Enters.gate (h : Enters G D x y i j f) :
    D.Gate mainU (G.years _) (G.coupon _) g.dimensions x.shape y.shape j.data := by
  have a := (h.dst.age v).grown
  refine ⟨h.edge.sub, h.slots, (h.dst.side v h.src.allowed.nonempty h.edge.sub).grown,
    a, ?_⟩
  obtain ⟨col,_,n,w,e⟩ := h.expands
  refine n.admits (l.base.bench a) (Face.safe_route ..) (y := 1) ?_
    ((StarPower.extends_map col h.edge.sub w).trans e)
  exact fun _ => zero_lt_one

lemma Enters.passport (h : Enters G D x y i j f) :
    (salon G D x i).Passport (salon G D y j) (x.shape.route y.shape) 1 f := by
  obtain ⟨_,a,rfl⟩ := h.passage
  have := (a.passport (v y h.dst.allowed) l).comp (l.base.enter (h.gate v l))
  rw [one_mul] at this
  exact this

variable (p : D.Plus)
include p

lemma Enters.iso (h : Enters G D x y i j f) : IsIso f := by
  obtain ⟨_,a,rfl⟩ := h.passage
  have := a.iso (v y h.dst.allowed) l (h.src.time.2.trans h.dst.time.2.symm)
  have := p.enter_iso (h.gate v l)
    (h.dst.side v h.src.allowed.nonempty h.edge.sub) (h.dst.age v)
  infer_instance

lemma Commuting.iso {n} (h : Commuting G D n x y i j f) : IsIso f := by
  induction h with
  | entry _ _ h => exact h.iso v l p
  | trans => infer_instance
  | symm => infer_instance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

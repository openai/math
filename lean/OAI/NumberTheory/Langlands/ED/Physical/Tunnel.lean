module

public import OAI.NumberTheory.Langlands.ED.Physical.Scope

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

private def Look (s : Scalar R) (b : Bool) (X Y : Cargo R d) : Prop :=
  if b then View s X Y else View s Y X

private structure Mimic (s : Scalar R) (b : Bool) (x y : Torch R d) : Prop where
  a : x.a = y.a
  out : x.b = y.b
  q : x.q = y.q
  look : Look s b x.cargo y.cargo

variable {b : Bool} {p u : Tests R} (v : s.Valid)

private lemma single (g : ∀ q, Look s b (p q) (u q))
    {x} (hx : x ∈ bank p) : ∃ y ∈ bank u, Mimic s b x y := by
  rcases hx with (⟨q,rfl⟩|⟨q,rfl⟩)
  · exact ⟨beam u q,.inl ⟨q,rfl⟩,rfl,rfl,rfl,g q⟩
  · exact ⟨(beam u q).back,.inr ⟨q,rfl⟩,rfl,rfl,rfl,g q⟩

variable [Division.Laws] [PencilExtension.{0}]
include v

private lemma Look.fuse {x y : Cargo R d} {x' y' : Cargo R e}
    (h : Look s b x y) (k : Look s b x' y') :
    Look s b (pair s x x') (pair s y y') := by
  cases b <;> exact View.jointly v h k

private lemma Mimic.next {x y : Torch R d} {x' y' : Torch R e}
    (h : Mimic s b x y) (k : Mimic s b x' y') : Mimic s b (snoc s x x') (snoc s y y') :=
  ⟨congrArg leftRow h.a,congrArg rightRow k.out,congrArg₂ (· * ·) k.q h.q,h.look.fuse v k.look⟩

private lemma imitate (g : ∀ q, Look s b (p q) (u q))
    {x : Torch R d} {r} (hx : Relay s (bank p) x r) :
    ∃ y, Relay s (bank u) y r ∧ Mimic s b x y := by
  induction hx with
  | one h =>
    obtain ⟨y,k,i⟩ := single g h
    exact ⟨y,.one k,i⟩
  | more _ h ih =>
    obtain ⟨y,k,i⟩ := ih
    obtain ⟨z,k',i'⟩ := single g h
    rw [i.out,i'.a]
    exact ⟨_,.more k k',i.next v i'⟩

private lemma copies (g : ∀ q, Look s b (p q) (u q))
    (hu : Cycles s (bank u)) : Cycles s (bank p) := by
  intro d _ x r hx
  obtain ⟨y,k,i⟩ := imitate v g hx
  have eq : x.cargo.rk = y.cargo.rk := by
    cases b
    · exact (View.rank v i.look).symm
    · exact View.rank v i.look
  rw [i.a,i.out,i.q,eq]
  exact hu k

lemma view_cycles (g : ∀ q, View s (p q) (u q)) :
    Cycles s (bank p) ↔ Cycles s (bank u) :=
  ⟨copies v (b := false) g,copies v (b := true) g⟩

end OAI.NumberTheory.Langlands.ED.Physical

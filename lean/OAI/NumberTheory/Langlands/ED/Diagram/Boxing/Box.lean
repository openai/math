module

public import OAI.NumberTheory.Langlands.ED.Diagram.Proj
public import OAI.NumberTheory.Langlands.ED.Ext
public import OAI.NumberTheory.Langlands.ED.Splitting
import OAI.NumberTheory.Langlands.ED.BoxBasic

/-!
# Lifting a split event to all widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open CategoryTheory.Langlands

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}

open Set

variable {e : Type} [Fintype e]

abbrev Boxing (A : Diagram d R.B) (B : Diagram e R.B) (X : Diagram (d ⊕ e) R.B) :=
  Splitting (tensorBi R.B) univ univ A B X

namespace Boxing

variable {A : Diagram d R.B} {B : Diagram e R.B} {X : Diagram (d ⊕ e) R.B}
variable (i : Boxing A B X)

def atPair (W V) : IsoA (X (W.sum V)) (A W ⊗ₒ B V) :=
  i.iso (mem_univ _) (mem_univ _)

def base : IsoA (X 0) (A 0 ⊗ₒ B 0) :=
  i.isoAt (mem_univ _) (mem_univ _) (by simp)

theorem nat {W W' V V'} (a : Division.Arrow W W') (b : Division.Arrow V V') :
    X.map (Division.box a b) ≫ₐ (i.atPair W' V').hom =
      (i.atPair W V).hom ≫ₐ A.map a ⊗ₐ B.map b :=
  i.natural trivial trivial trivial trivial a b

variable [PencilExtension.{0}] [Division.Laws] {s : Scalar R}
variable {S : Type*} [MeasurableSpace S] {k : X.EMeter S} {E : Set S}

/-- A test for lifting an event: enough to define natural projectors on
split widths that give the right projection at the base. -/
structure Test (k : X.EMeter S) (E : Set S)
    (f : ∀ W V, Mor (A W ⊗ₒ B V) (A W ⊗ₒ B V)) : Prop where
  natural {W W' V V'} (a : Division.Arrow W W') (b : Division.Arrow V V') :
    A.map a ⊗ₐ B.map b ≫ₐ f W' V' = f W V ≫ₐ A.map a ⊗ₐ B.map b
  eq : k.proj E ≫ₐ R.gen.map i.base.hom = R.gen.map i.base.hom ≫ₐ R.gen.map (f 0 0)

namespace Test

variable {f} {i : Boxing A B X} (h : i.Test k E f) (hx : s.Family univ X)
    (hE : MeasurableSet E)
include h hx hE

private theorem exists_proj :
    ∃ g, X.Projects k E g ∧
      ∀ W V, g (W.sum V) ≫ₐ (i.atPair W V).hom = (i.atPair W V).hom ≫ₐ f W V := by
  let t (W : Width d) (V : Width e) :=
    ((i.atPair W V).hom ≫ₐ f W V) ≫ₐ (i.atPair W V).inv
  have sq W V : t W V ≫ₐ (i.atPair W V).hom = (i.atPair W V).hom ≫ₐ f W V :=
    (IsoA.seq_hom_eq_iff _).mpr rfl
  have p : IsPencil s.target (joint (univ : Set (Width d)) (univ : Set (Width e))) X :=
    by rw [joint_univ]; exact hx.pencil
  have nat {W W' V V'} (a : Division.Arrow W W') (b : Division.Arrow V V') :
      X.map (Division.box a b) ≫ₐ t W' V' = t W V ≫ₐ X.map (Division.box a b) := by
    apply (i.atPair W' V').hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc, sq, Mor.seq_assoc, nat, ← Mor.seq_assoc, nat,
      Mor.seq_assoc, h.natural, ← Mor.seq_assoc (t W V), sq, Mor.seq_assoc]
  obtain ⟨g,ng,eq⟩ := joint_full hx.effective .univ .univ p p (fun W _ V _ => t W V)
    (fun _ _ _ _ _ _ _ _ => nat)
  rw [joint_univ] at ng
  have comm W V : g (W.sum V) ≫ₐ (i.atPair W V).hom = (i.atPair W V).hom ≫ₐ f W V := by
    rw [eq W trivial V trivial, sq]
  have c {W V U} (e : U = W.sum V) :
      g U ≫ₐ (i.isoAt (mem_univ W) (mem_univ V) e).hom =
      (i.isoAt (mem_univ W) (mem_univ V) e).hom ≫ₐ f W V := by
    subst U
    simpa [Splitting.isoAt, atPair] using comm W V
  have c0 : g 0 ≫ₐ i.base.hom = i.base.hom ≫ₐ f 0 0 := c _
  refine ⟨g, Projects.of_gen hx.determined hE ng ?_, comm⟩
  have u : (R.gen.map i.base.hom).IsIso := (R.gen.iso i.base).hom_isIso
  apply u.cancel_right.mp
  rw [h.eq, ← R.gen.map_seq, ← R.gen.map_seq, c0]

theorem projects : ∃ g, X.Projects k E g := by
  obtain ⟨g,p,-⟩ := h.exists_proj hx hE
  exact ⟨g,p⟩

theorem sq (pk : X.Paints k) (W V) :
    X.proj k E (W.sum V) ≫ₐ (i.atPair W V).hom = (i.atPair W V).hom ≫ₐ f W V := by
  obtain ⟨g,p,c⟩ := h.exists_proj hx hE
  rw [pk.proj_eq hx.determined hE p.nat (p.gen hE)]
  exact c W V

end Test

variable {L T : Type*} [MeasurableSpace L] [MeasurableSpace T]
variable {m : A.EMeter L} {n : B.EMeter T} {F : Set L} {G : Set T}

/-- Event compatibility at width zero, generic projection level. -/
def Rectangle (k : X.EMeter S) (m : A.EMeter L) (n : B.EMeter T)
    (E : Set S) (F : Set L) (G : Set T) : Prop :=
  k.proj E ≫ₐ R.gen.map i.base.hom =
    R.gen.map i.base.hom ≫ₐ R.gen.map (A.proj m F 0 ⊗ₐ B.proj n G 0)

omit [PencilExtension.{0}] [Division.Laws] in
theorem Rectangle.test {i : Boxing A B X} (h : i.Rectangle k m n E F G) :
    i.Test k E (fun W V => A.proj m F W ⊗ₐ B.proj n G V) where
  natural a b := by
    rw [tMap_seq_tMap, tMap_seq_tMap, (nat_proj m F).univ, (nat_proj n G).univ]
  eq := h

end Boxing
end OAI.NumberTheory.Langlands.ED.Diagram

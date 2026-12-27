module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Table

/-! The bounded versions sufficient to assemble a joint system. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Joint

open _root_.CategoryTheory CategoryTheory SharedCat

structure Menu where
  K : Type
  [fin : Fintype K]
  slot : K ↪ PencilSlot
  geom (i) : (slot i).P.IsGeom

attribute [instance] Menu.fin

namespace Menu
variable (r : Menu)

abbrev pens := fun i => (r.slot i).P
abbrev a := fun i => (r.slot i).a

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  (W : Wire C) (p : Pole) (j : JetIndex → Score (Subobject (W.obj p)))

def flags := W.mark r.pens p (fun i x => j ⟨r.slot i,x⟩)

def Answered (u : Factorial) :=
  ∀ (e : Term (Marker r.pens)) t, size ((e.eval (r.flags W p j)).level t) =
    reference u r.pens r.a p.width e t
end Menu

/-- A full sharp system for comparison. -/
structure Witness where
  C : Type
  [cat : SmallCategory C]
  [ab : Abelian C]
  [length : Length C]
  [complete : Length.Complete C]
  V : PairSheet C
  sharp : V.IsSharp 1

attribute [instance] Witness.cat Witness.ab Witness.length Witness.complete

def Witness.translate (w : Witness) (σ : Pole) (h : σ.width = 0) : Witness where
  C := w.C
  V := w.V.translate (σ,σ)
  sharp := w.sharp.translate h h

structure Fragment where
  C : Type 1
  [cat : SmallCategory C]
  [ab : Abelian C]
  [lin : Linear ℚ C]
  [tensor : MonoidalCategory C]
  [sym : SymmetricCategory C]
  [exact_tensor : TensorExact C]
  [length : Length C]
  [mult : Length.Multiplicative C]
  [complete : Length.Complete C]

  cap : Pole
  W : Wire C
  lengths : W.HasLengthsBelow 1 cap

  compare : Witness
  table {p q} (hp : p ≤ cap) (hq : q ≤ cap) :
    W.square.table (p,q) = compare.V.table (p,q)

  j (p : Pole) : JetIndex → Score (Subobject (W.obj p))
  restricts : W.Restricts j
  nonneg (p) (i : JetIndex) : 0 ≤ j p i
  upper (p) (i : JetIndex) : j p i ≤ Score.const i.1.a
  dummy (p) (i : JetIndex) : ¬ i.1.P.IsGeom → j p i = 0

  entropy {ι : Type} [Finite ι] (R : ι → Pole) :
    (∀ i, R i ≤ cap) → EntropyLaw (W.onRect j R)

namespace Fragment

attribute [instance] cat ab lin tensor sym exact_tensor length mult complete

def Answers (f : Fragment) (u : Factorial) (r : Menu) :=
  ∀ p, p ≤ f.cap → r.Answered f.W p (f.j p) u

end Fragment

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Joint

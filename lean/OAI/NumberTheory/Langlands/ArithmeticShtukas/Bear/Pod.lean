module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
public import OAI.NumberTheory.Langlands.AssemblyDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row

/-! # Positive reading poses

A `Pod` is renewal output for a single (possibly paid) slot, over a domain of occupied packets. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Cache

variable {ι : Type} (U : Studio ι) {L : Lab ι} {c : Seal.Mode}
variable {M : Type}

/-- Everything unqualified: a row on each packet, based inside a seed reading by `pin`.
`Ω` (external) is the mask being assembled. -/
structure Pod (M : Type) (v : U.seed.Obj) where
  ok : U.test.Packet → Prop
  row : U.test.Packet → Row M U.heart.C
  μ : U.test.Packet → M → ℝ
  pin (p) : (row p).src ⟶ U.roll.obj v p

variable {U} {v : U.seed.Obj}

namespace Pod

variable (P : Pod U M v)

def Printed : Prop :=
  ∃ tr : ∀ {p q}, (p ⟶ q) → ((P.row p).tgt ⟶ (P.row q).tgt),
    U.test.Print P.ok (fun p => (P.row p).tgt) tr ∧
    ∀ {p q} (f : p ⟶ q), P.ok p → P.ok q →
      ∃ g : (P.row p).src ⟶ (P.row q).src,
        g ≫ P.pin q = P.pin p ≫ U.roll.map v f ∧
        ∀ m, (P.row p).cash m ≫ tr f = g ≫ (P.row q).cash m

structure Ready [GeneralizedBooleanAlgebra M] (Ω : M) : Prop where
  tail : U.test.Tail P.ok
  live : ∀ ⦃p⦄, P.ok p → U.roll.live v p
  mono : ∀ ⦃p⦄, P.ok p → Mor.Monic (P.pin p)
  assembly : ∀ ⦃p⦄, P.ok p → ∃ K, Assembly Ω K (P.μ p) (P.row p).cash
  printed : P.Printed

variable {Y : Mint U.heart} (d : U.Sightline L c Y)

/-- Source reading at one sightline and packet. The anchor in the seed controls the iso. -/
def Pins {X} (a : X ⟶ ((U.stage L).gen c).obj v)
    (p) (h : U.roll.live v p) : Prop :=
  ∃ i : (U.seen L c Y p).obj X ≅ Y.up.obj (P.row p).src,
    i.hom ≫ Y.up.map (P.pin p) = (U.seen L c Y p).map a ≫ (d.iso v p h).hom

/-- Entire row reading. -/
def Reads (R : Row M ((U.stage L).sec c).C.Obj)
    (a : R.src ⟶ ((U.stage L).gen c).obj v) (p) (h : U.roll.live v p) : Prop :=
  ∃ i : R.map (U.seen L c Y p) ≅ (P.row p).map Y.up,
    i.hom.src ≫ Y.up.map (P.pin p) = (U.seen L c Y p).map a ≫ (d.iso v p h).hom

def Based {X} (a : X ⟶ ((U.stage L).gen c).obj v) : Prop :=
  ∀ {Y : Mint U.heart} {r}, Y.Good r →
    ∀ (d : U.Sightline L c Y) (p h), P.ok p → P.Pins d a p h

def Issued (R : Row M ((U.stage L).sec c).C.Obj)
    (a : R.src ⟶ ((U.stage L).gen c).obj v) : Prop :=
  ∀ {Y : Mint U.heart} {r}, Y.Good r →
    ∀ (d : U.Sightline L c Y) (p h), P.ok p → P.Reads d R a p h

/-- Lift with prescribed src; conclusion of Pod issuance lemma. -/
def Issuable {X} (a : X ⟶ ((U.stage L).gen c).obj v) : Prop :=
  ∃ Z, ∃ cash : M → (X ⟶ Z), P.Issued ⟨X,Z,cash⟩ a

end Pod
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

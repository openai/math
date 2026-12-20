module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Bay
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zonal
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open OAI.NumberTheory.HeckeWeil.AR Sheet Filter
open scoped Topology

/-- A batch of summands specified by base cuts. -/
structure Batch (B : Bay) where
  J : Type
  [fintype : Fintype J]
  base : J → B.L

namespace Batch
attribute [instance] fintype

variable {B : Bay} (X : Batch B)

/-- Cuts on the constituents of a batch. -/
abbrev Bits := X.J → B.L

def Ok : Prop := ∀ j, B.cost (X.base j) = 0
def Over (x : X.Bits) : Prop := ∀ j, B.Over (X.base j) (x j)

def mass : ℝ :=
  ∑ j, (len (⊤ : B.L) - len (X.base j))

/-- Sum of lengths over bases. -/
def length (x : X.Bits) : ℝ :=
  ∑ j, (len (x j) - len (X.base j))

def bill (x : X.Bits) : ℝ :=
  ∑ j, B.fee (x j)

/-- Embedding of summands.
An arrow in primal convention, so order condition reversed. -/
structure MapsTo (Y : Batch B) (f : X.J → Y.J) : Prop where
  inj : Function.Injective f
  le (j) : Y.base (f j) ≤ X.base j

end Batch

abbrev Lineup {ι : Type} (B : ι → Bay) := ∀ i, Batch (B i)

variable {ι : Type} {B : ι → Bay}

namespace Lineup
variable (X : Lineup B)

abbrev Bits := ∀ i, (X i).Bits
def base : X.Bits := fun i => (X i).base
def mass (i : ι) := (X i).mass
def length (x : X.Bits) (i : ι) := (X i).length (x i)
def bill (x : X.Bits) (i : ι) := (X i).bill (x i)

structure Ok (U : Ultrafilter ι) : Prop where
  eventually_ok : ∀ᶠ i in U, (X i).Ok
  bounded : ∃ M, ∀ᶠ i in U, X.mass i ≤ M

abbrev IndexMap (Y : Lineup B) := ∀ i, (X i).J → (Y i).J

/-- Arrow in the diagram. -/
structure Step (Y : Lineup B) (U : Ultrafilter ι) (f : X.IndexMap Y) : Prop where
  src : X.Ok U
  tgt : Y.Ok U
  mapsTo : ∀ᶠ i in U, (X i).MapsTo (Y i) (f i)

end Lineup

/-- A realization diagram and relation, for the indicated family B of
second-side numerical lattices and the indicated final arithmetic system V.
Hypotheses on lineups implicit in `Cut`. Subscripts i index U and j
index summands within a batch. -/
structure Relay (U : Ultrafilter ι) (B : ι → Bay) (V : Coh) [V.Zonal] where
  obj : Lineup B → V.C.Ob
  arr (X Y : Lineup B) : X.IndexMap Y → V.C.Arr
  /-- Family of cuts over bases represents a bundle cut. -/
  Cut (X : Lineup B) : X.Bits → V.G.Cut → Prop
  neutral {X} : X.Ok U → V.Neutral (obj X)
  rank {X} : X.Ok U → Tendsto X.mass U (𝓝 (V.r (obj X)))
  arr_on {X Y f} : X.Step Y U f → (arr X Y f :ₒ obj X ⟶ obj Y)
  arr_mono {X Y f} : X.Step Y U f → (V.η.arr (arr X Y f)).Mono
  arr_id {X} : X.Ok U → arr X X (fun _ => id) = (obj X).id
  arr_comp {X Y Z f g h} : X.Step Y U f → Y.Step Z U g →
    X.Step Z U h →
    (∀ᶠ i in U, h i = g i ∘ f i) →
    arr X Z h = arr Y Z g ⊚ arr X Y f

  base {X} : X.Ok U → Cut X X.base (V.η.ob (obj X)).full
  exists_cut {X} (ok : X.Ok U) {x} (over : ∀ᶠ i in U, (X i).Over (x i))
    (bounded : ∃ M, ∀ᶠ i in U, X.bill x i ≤ M) : ∃ a, Cut X x a
  cut_ok {X x a} : Cut X x a → X.Ok U
  reg {X x a} : Cut X x a → V.Reg (obj X) a
  length {X x a} : Cut X x a →
    Tendsto (X.length x) U (𝓝 ((V.η.ob (obj X)).codim a))
  cost {X x a} : Cut X x a →
    ∀ {f : ι → ℝ} {d}, (∀ᶠ i in U, X.bill x i ≤ f i) → Tendsto f U (𝓝 d) →
      V.qdeg (obj X) a ≤ d
  sup {X x y a b} : Cut X x a → Cut X y b → Cut X (x ⊔ y) (a ⊓ b)
  inf {X x y a b} : Cut X x a → Cut X y b → Cut X (x ⊓ y) (a ⊔ b)
  le {X x y a b} : Cut X x a → Cut X y b → (∀ᶠ i in U, x i ≤ y i) → b ≤ a
  map_le {X Y x y a b f} : Cut X x a → Cut Y y b → X.Step Y U f →
    (∀ᶠ i in U, ∀ j, y i (f i j) ≤ x i j) →
      (V.η.arr (arr X Y f)).map a ≤ b

  apart {X x y a b} : Cut X x a → Cut X y b →
    ∀ {p : Nat.Primes} (s : Sector ⊥ (some p)) {z : ℝ}, 0 < z →
      (∀ᶠ i in U, ∀ j,
        (B i).δ p _ s z (x i j) (y i j) = z * len (X.base i j)) →
      (V.place p).spec z (obj X) a ⊔ (V.place p).spec z (obj X) b =
        ((V.place p).red z (obj X)).full
  under {X x y a b} : Cut X x a → Cut X y b →
    ∀ {p : Nat.Primes} {F} (s : Sector F (some p)) {z : ℝ}, 0 < z →
      (∀ᶠ i in U, ∀ j, (B i).δ p _ s z (x i j) (y i j) = z * len (y i j)) →
      V.part s.zone ((V.place p).red z (obj X)) ((V.place p).spec z (obj X) a) ≤
        (V.place p).spec z (obj X) b

namespace Relay
variable {U : Ultrafilter ι} {V : Coh} [V.Zonal]

open Classical in
/-- Cut produced when possible. -/
def cut (r : Relay U B V) (X : Lineup B) (x : X.Bits) : V.G.Cut :=
  if h : ∃ a, r.Cut X x a then h.choose else ⊥

end Relay
end OAI.NumberTheory.BSD.RADCOM.C04.FA

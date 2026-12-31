module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Crate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand.Scan
public import OAI.NumberTheory.Langlands.Requests

/-!
# Old charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith

@[instance_reducible] def Crate.reed {R : Arith} {v : R.Place} [v.Central] {A : R.Bundle}
    (c : Crate v A) : Reed (v.atL A.inB) :=
  ⟨⟨_,c.g.hom⟩, ⟨_,c.g.inv⟩⟩

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}
open Patchwork

namespace Harp

variable [Full B.R] {D : Type} (h : Harp B p N)
variable (L : LabelCat B.R.Bs (Shelf D)) [L.Law]
variable {A A' : Row B.R.Bs}

abbrev port (p : Nat.Primes) (A : Row B.R.Bs) :=
  (B.prime p).atL A.asB.obj

abbrev Chord (p : Nat.Primes) (A : Row B.R.Bs) := ℕ → Crate (B.prime p) A.asB.bdl

@[instance_reducible] def film := (h.stand L).film

@[instance_reducible] def string (r : ℕ → Reed (port p A)) : (h.film L).Strip (L.inclR.row A) where
  patch s := (r s).patch _ _

@[instance_reducible] def lyre (c : Chord p A) := h.string L (fun s => (c s).reed)

def strum (c : Chord p A) : (h.film L).charts (L.inclR.row A) :=
  (h.stand L).frame (h.lyre L c)

end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

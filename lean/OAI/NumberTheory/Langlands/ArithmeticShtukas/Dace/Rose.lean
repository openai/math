module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Pupil

/-!
# Rose receipts

A detected row paying the recipe at a prescribed batch,
with its source map given by a particular tape.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace



set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo
open Podium Galley DG _root_.CategoryTheory
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

open Cache
variable [Db.Law]

abbrev LotBatch (a : Room K r) := Batch a.bow.M.N

abbrev value (v : LotBatch a) : a.br.Bundle := a.bow.M.value v

abbrev medal (ρ : Jacquard a M) (Ω : M) (ℓ : Qty) (b : LotBatch a) :
    Row M a.br.C.Obj :=
  (Stand.due a.raw a.U a.recd ρ Ω ℓ b).map a.br.mint.up

/-- A receipt through a spot and an annual tape.
The payoff will be used at `b` when it is short. -/
def Rose (ρ : Jacquard a M) (Ω : M) (ℓ : Qty) (R : Row M a.br.C.Obj) {B : LotBatch a}
    {A : a.br.C.Obj} (s : Brine.Spot (value B) A)
    (u : R.src ⟶ A) {b : LotBatch a} (f : Tape a.bow.M B b) : Prop :=
  s.Clear ∧
  (a.br.Short (value b) →
    ∃ (g : A ⟶ (medal ρ Ω ℓ b).src),
      s.Seen (Brine.report (value b)) g f.fire ∧
      ∃ i : R ≅ medal ρ Ω ℓ b, i.hom.src = u ≫ g)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

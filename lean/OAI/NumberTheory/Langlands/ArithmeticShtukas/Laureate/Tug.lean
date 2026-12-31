module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Regalia
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Grove
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Booth
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Branch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Basis.SprigIso
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.SprigPost

/-!
# Booster basis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I : Type} {U : UFrame I}
  [Serre.Available.{0}] {x : Brine K S U} {z : Galley.Bow x}
  {F : Face} {L : Layout S}
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
variable {A : Dock z F L}
variable {L₀ : Layout S} {B : Dock z F L₀} (k : Wind L₀ L)

abbrev tow : Winch z F L₀ L := .boost k


abbrev belt {i j} (e : (z.plate F L₀).edge i j) :
    (copse (tow k).word).edge i j :=
  z.write F L ((tow k).turn (Galley.Bow.read e))

variable (t : (tow k).Tight B A)
include t

omit [Db.Law] in
lemma tow_speed : Speed (docket B) (docket A) 1 ((tow k).send B A) := fun i =>
  Pace.of_shows (t.shows one_pos (safe i))

omit [Db.Law] in
lemma tow_basis [MoritaLaw]
    (e : ((tow k).send B A).h.IsEquivalence)
    (h : Basis .direct (docket B) B.batch) (a : Rich .direct (docket A)) :
    Basis .direct (docket A) (droplet (tow k).word A) :=
  Basis.enlarge (belt k) ((h.post (tow_speed k t) a).iso
    (Graph.Rep.isoMk (fun i => t.grip i.y i.X) (fun f => t.edge f)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

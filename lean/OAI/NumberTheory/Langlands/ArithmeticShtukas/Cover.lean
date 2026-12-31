module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Leg

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Ferry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Brine.Spot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Sword

/-!
# The cover of a spool wire

Ferry notation for a pair of Brines along a gate from x to y.
Also, enhancement on coefficient categories used throughout.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Gate
open _root_.CategoryTheory DG
open scoped Ac

variable {A B : Ac.{0}} [Tensor A] [Tensor B] {S T : Store.{0}}
    {X : Stock A S} {Y : Stock B T} (g : Gate X Y)

theorem lawful_recipe : g.recipe.Lawful :=
  ⟨g.map_aid, g.map_seq, g.map_add⟩

abbrev pour : Enh (Db X.C) (Db Y.C) := g.recipe.stir

/-- Coefficient pier. -/
abbrev inlet : Hall.Pier := ⟨_, _, g.pour⟩

variable [Db.Law] [X.Sound]

abbrev shade : g.recipe.Fit g.pour := g.recipe.dye g.lawful_recipe

theorem shows_pour [Y.Sound] :
    (DMap.mk g.pour).Shows (Db.price X.C) (Db.price Y.C) 1 :=
  Press.Recipe.Fit.shows g.shade one_pos fun x => (g.rank x).symm.trans (one_mul _).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Gate

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

abbrev Brine.gantry (x : Brine K S U) : Gate x.Ws x.W := Gate.pull x.W x.t

abbrev pegleg (g : Gate x.W y.W) := x.gantry.seq g

abbrev Cover (g : Gate x.W y.W) : x.Spool → y.Spool → Type :=
  Ferry y.W (pegleg g).j y.t

namespace Cover

variable {g : Gate x.W y.W} {X Y Z : x.Spool} {X' Y' Z' : y.Spool}
    (c : Cover g X X') (d : Cover g Y Y') (e : Cover g Z Z')

abbrev unit (g : Gate x.W y.W) : Cover g (tUnit _) (tUnit _) :=
  Ferry.unit ..

-- For dot notation.
abbrev zip : Cover g (X ⊗ₒ Y) (X' ⊗ₒ Y') := Ferry.zip c d

def pass (f : x.Ws.arr X Y) : y.Ws.arr X' Y' := c.haul (pegleg g) d f

theorem pass_aid : c.pass c (aid _) = aid _ := c.haul_aid _

theorem pass_ratio (t : Cover g X Y') : c.pass t (aid _) = (c.ratio t).hom :=
  c.haul_ratio ..

theorem pass_seq (f : x.Ws.arr X Y) (h : x.Ws.arr Y Z) :
    c.pass e (f ≫ₐ h) = c.pass d f ≫ₐ d.pass e h :=
  c.haul_seq _ d e f h

theorem pass_wr (f : x.Ws.arr X Y) :
    (c.zip e).pass (d.zip e) (x.Ws.A.wr f Z) = y.Ws.A.wr (c.pass d f) Z' :=
  c.haul_wr ..

theorem pass_wl (f : x.Ws.arr X Y) :
    (e.zip c).pass (e.zip d) (x.Ws.A.wl Z f) = y.Ws.A.wl Z' (c.pass d f) :=
  c.haul_wl ..

theorem pass_move {m n} (h : g.Moves m n) (f : x.Ws.arr X Y) :
    c.pass d (x.Ws.stored.move m f) = y.Ws.stored.move n (c.pass d f) :=
  c.haul_move (pegleg g) d (Gate.Moves.seq (Gate.pull_moves x.t m) h) f

include c in
theorem rank : x.Ws.rank X = y.Ws.rank X' := by
  rw [(pegleg g).rank]
  rw [← Stock.len_eq, ← Stock.len_eq]
  exact (len y.E).iso c.bridge

@[instance_reducible] def walkway :
    y.W.wearing (g.j (x.t X)) ≅ wearing X' :=
  (Db.up y.E).mapIso ⟨c.hom, c.bridge.inv, c.bridge.hom_inv, c.bridge.inv_hom⟩

theorem walkway_hom : c.walkway.hom = (SSP.stain y.W).dye c.hom := rfl

theorem hom_pass (f : x.Ws.arr X Y) :
    c.hom ≫ₐ c.pass d f = g.map f ≫ₐ d.hom :=
  c.hom_ride d _

theorem walkway_pass (f : x.Ws.arr X Y) :
    c.walkway.hom ≫ dye (c.pass d f) =
      (SSP.stain y.W).dye (g.map f) ≫ d.walkway.hom := by
  let F := Db.up y.E
  change F.map c.hom ≫ F.map (c.pass d f) = F.map (g.map f) ≫ F.map d.hom
  erw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map (c.hom_pass d f)

variable [Db.Law]

/-- Enhanced crossing. -/
@[instance_reducible] def step : g.pour.ob (wearing X) ≅ wearing X' :=
  (g.shade.cmp (x.t X)).symm ≪≫ c.walkway

theorem shade_step :
    (g.shade.cmp (x.t X)).hom ≫ c.step.hom = (SSP.stain y.W).dye c.hom := by
  exact (g.shade.cmp _).hom_inv_id_assoc _

theorem step_pass (f : x.Ws.arr X Y) :
    g.pour.h.map (dye f) ≫ d.step.hom =
      c.step.hom ≫ dye (c.pass d f) := by
  have h : (g.shade.cmp (x.t X)).hom ≫ g.pour.h.map (dye f) =
      (SSP.stain y.W).dye (g.map f) ≫ (g.shade.cmp (x.t Y)).hom :=
    (g.shade.comm f).symm
  erw [← cancel_epi (g.shade.cmp (x.t X)).hom, ← Category.assoc, h, Category.assoc,
    shade_step, ← Category.assoc _ c.step.hom, shade_step]
  exact (c.walkway_pass d f).symm

end Cover

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

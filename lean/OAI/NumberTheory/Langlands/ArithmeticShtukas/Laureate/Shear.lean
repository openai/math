module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Opal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Garden
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Wall

/-!
# Clipping the mural
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.instCategoryObj
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

open SSP DG.Brand Vat
open scoped Ac

variable {X Y Z : x.Spool} {X' Y' Z' : x.Spool}

variable {b : U.Branch V} {H : Galley.Flight z w b g}
variable {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)

open Probe Filter
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable {a : Aperture z F d} {a' : Aperture w F d}
variable (R : Antenna H a a') (m : S.Move)


open Press
variable {T : Type} (t : T → z.Y F L)

variable {p m} {e : Stock.Tandem (warehouse p)}
variable {k : Ties p L d z F}

local notation "Rho" => rainbow p
local notation "little" => gem p a A m
variable {u : Cider p a A m}


local notation "pic" => mural p a m t
local notation "coreP" => vivid p t
local notation "clipper" => shears p t
local notation "lay" => Plate.colorChain (copse t) Rho
local notation "edgeInk" => Hue.rep (dew t u)
local notation "Lft" => light Rho e d

omit [Db.Law] [Serre.Available] in
lemma both_id {A B : DGCat.{0}} (G : Enh A B) {x y} (f : x ⟶ y) :
    both (𝟙 G) f = G.h.map f := by
  unfold both
  rw [atV_id, Category.id_comp]

lemma gleam_id (e : Stock.Tandem (warehouse p)) (Z) :
    Gleam Rho e (aid ((Rho).F Z)) (𝟙 _) := by
  intro Y
  rw [Stock.join_id, atV_id, show printWire Rho (aid ((Rho).F (Z ⊗ₒ Y))) = _ from (Rho).wires.map_id ((Rho).on _)]
  exact (band_fits Rho e Z Y).id

namespace Opal

variable [PrismLaw] [PIT.Rollout.Tools] [S.Pulls] (o : Opal a A m e k) (h : Fragrant u)
include o h

theorem sent (n : Snug L m) {i j} (g : (coreP).edge i j)
    {f : (Rho).arr Z Z'} {α} (r : Gleam Rho e f α) :
    Across (k Z (t i.y) i.X) (k Z' (t j.y) j.X)
      (both (post2 _ α) ((edgeInk).map g))
      ((edgeInk).map ((clipper n).send lay e f g)) := by
  apply o.reflect
  have c := trims p t o.ink.opens.photo_high n
  have cc : (lay).Clear pic := Print.colorChain_clear _ _
  filter_upwards [edge_mural t o.ink h g,edge_mural t o.ink h ((clipper n).send lay e f g),
    c.send cc e f g] with s h₁ h₂ d
  dsimp only
  refine ⟨_,?_,h₂⟩
  erw [atV_both α ((edgeInk).map g)]
  exact (neutral_across Rho d).trans (r.lumen_both h₁)


theorem sent_id (n : Snug L m) {i j} (g : (coreP).edge i j) (Z) :
    Across (k Z (t i.y) i.X) (k Z (t j.y) j.X)
      ((Lft Z).h.map ((edgeInk).map g))
      ((edgeInk).map ((clipper n).send lay e (aid ((Rho).F Z)) g)) := by
  have z := o.sent t h n g (gleam_id e Z)
  erw [post2_id, both_id] at z
  exact z

end Opal

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Opal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Garden

/-!
# Left and right edges in displayed calibration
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

variable [PrismLaw] (o : Opal a A m e k) (h : Fragrant u)
include o h

theorem Opal.face {f : (Rho).arr Z Z'} {α} (r : Gleam Rho e f α) (v X) :
    Across (k Z v X) (k Z' v X)
      (atV (post2 _ α) (little v X)) (u.act v ((Rho).A.wr ((Rho).stored.move e.l f) X)) := by
  apply o.reflect
  have ha : ∀ᶠ s in atTop, a.Sees v (bundle d s) := o.ink.opens.high v
  have hb := h v ((Rho).A.wr ((Rho).stored.move e.l f) X)
  rw [probeHigh, eventually_map] at hb
  filter_upwards [ha,hb] with s hs hw
  refine ⟨_,?_,hw⟩
  have w := r.lumen_at (well_fits (p := p) o.ink X hs)
  rw [Stock.join_aid] at w
  rw [atV_post2,atV_preMap]
  exact (neutral_across Rho ((Rho).A.wr_assoc ..)).trans w


variable [S.Pulls] [PIT.Rollout.Tools]

lemma Opal.lays (n : Snug L m) {i j} (g : (coreP).edge i j) (Z) :
    Across (k Z (t i.y) i.X) (k Z (t j.y) j.X)
      ((Lft Z).h.map ((edgeInk).map g))
      ((edgeInk).map ((clipper n).lay Z ((clipper n).move e.r g))) := by
  apply o.reflect
  have c := trims p t o.ink.opens.photo_high n
  filter_upwards [edge_mural t o.ink h g,
    edge_mural t o.ink h ((clipper n).lay Z ((clipper n).move e.r g)),
    c.lay Z ((clipper n).move e.r g),c.move e.r g] with s a b d l
  refine ⟨_,?_,b⟩
  erw [atV_post_enh (beacon Rho e Z) ((edgeInk).map g)]
  rw [l, ← Stock.aid_join] at d
  exact (neutral_across Rho d).trans (lumen_across e Z a)


abbrev slid (e : Stock.Tandem (warehouse p)) (n : Snug L m)
    (Z) {i j} (g : (z.plate F L).edge i j) :=
  (z.staff F L n).lay Z ((z.staff F L n).move (hum p e.r) g)

abbrev sky (p : Prize Λ g base core) (a : Aperture z F d) (A : Dock z F L) (m) :=
  (turret p d).j.comp (a.lamp A m)

attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.Obj.comp

theorem Opal.slid (n : Snug L m) {i j} (g : (z.plate F L).edge i j) (Z) :
    Across (k Z i.y i.X) (k Z j.y j.X)
      ((Lft Z).h.map ((sky p a A m).h.map (A.batch.map g)))
      ((sky p a A m).h.map (A.batch.map (slid e n Z g))) := by
  have l := o.lays (i := i) (j := j) (fun v => v) h n (.base g) Z
  exact l

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

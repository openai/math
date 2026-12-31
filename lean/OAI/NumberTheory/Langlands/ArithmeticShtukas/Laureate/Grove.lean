module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pigment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Slice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Skerry

/-!
# Skerry cut from the grove
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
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

variable {X Y Z : x.Spool} {X' Y' Z' : y.Spool}

variable {b : U.Branch V} {H : Galley.Flight z w b g}
variable {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)

open Probe Filter
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable {a : Aperture z F d} {a' : Aperture w F d}
variable (R : Antenna H a a') (m : S.Move)


open Press
variable {T : Type} (t : T → z.Y F L)


abbrev copse := slice t (z.plate F L)

abbrev vivid := (copse t).color (rainbow p)

abbrev grove (r : Derby z w F L) : Skerry r :=
  ⟨T,t,copse t,fun e => r.a.batch.map e⟩

variable (a)

abbrev mural :=
  (leaves t (a.photo m L)).color (pigment p)

abbrev muralTime :=
  (shade t (a.clock m L)).color (pigment p)

variable {a m}

abbrev shears (h : Snug L m) :=
  (buds t (z.staff F L h)).color (rainbow p) (hum p)

omit [Db.Law] [Fintype σ] in
lemma trims [S.Pulls] [PIT.Rollout.Tools] (q : a.High L) (h : Snug L m) :
    (shears p t h).Clear (mural p a m t) :=
  (graceful t (q.staff h)).color _ (fun n _ _ f => pigment_move p n f)

abbrev droplet (A : Dock z F L) := A.batch.pre (roots t)

variable {p}

abbrev dew (u : Cider p a A m) : Hue (rainbow p) (leaf (droplet t A))
    ((turret p d).j.comp (a.lamp A m)) :=
  ⟨fun v => u.act (t v)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

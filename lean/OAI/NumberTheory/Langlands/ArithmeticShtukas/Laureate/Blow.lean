module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Warp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Mark.Refraction

/-!
# Expand through the beams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj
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

open Press
variable {p} {m : S.Move} {e e' : Stock.Tandem (warehouse p)}
local notation "Rho" => rainbow p
variable [Db.Law]
local notation "wide" => Recipe.stir (expand p m)


variable (p m)
abbrev blown (X) := sig ((expandFit p m).cmp X)

lemma blowMark : Mark (expand p m) wide (blown p m) := mark _

abbrev spread (X) (v : Brand (Db p.Z.C).Obj) :=
  blown p m X * push wide v

variable {p} {x₀ y₀ : (Db p.Z.C).Obj} {v : Brand (Db p.Z.C).Obj}

lemma spread_fits (h : Fits v ((Rho).wearing X) x₀) :
    Fits (spread p m X v) ((Rho).wearing X) ((wide).ob x₀) :=
  ((blowMark p m).fits X).trans (h.push _)

lemma spread_neutral (i : IsoA X Y) (v) :
    spread p m X (neutral Rho i * v) = neutral Rho i * spread p m Y v := by
  rw [spread,spread,map_mul,← mul_assoc,← mul_assoc,
    (blowMark p m).neutralize i i ((Rho).stored.move_passive _ _)]

lemma spread_across {w : Brand (Db p.Z.C).Obj} {f : (Rho).arr X Y} {h : x₀ ⟶ y₀}
    (r : Across v w (printWire Rho f) h) :
    Across (spread p m X v) (spread p m Y w)
      (printWire Rho ((expand p m).map f)) ((wide).h.map h) :=
  ((blowMark p m).across f).trans (r.push _)

variable {m}


lemma spread_lumen (w : Warp m e e') (Z)
    {h : x₀ ⟶ y₀} {f : (Rho).arr X Y}
    (o : Fits v ((Rho).wearing X) x₀)
    (s : Flash (spread p m X v) (printWire Rho f) ((wide).h.map h)) :
    Flash (spread p m (Z ⊗ₒ X) (lumen Rho e Z X v))
      (printWire Rho ((Rho).join e' (aid ((Rho).F Z)) f))
      ((wide).h.map ((beacon Rho e Z).h.map h)) := by
  have eq : (ray Rho e Z).seq (expand p m) = (expand p m).seq (ray Rho e' Z) := by
    refine congrArg (Recipe.mk _) ?_
    funext _ _ g
    exact w.join _ _
  have a := mark (beam Rho e' Z)
  have b := blowMark p m
  have t := b.trans a
  rw [← eq] at t
  have c := t.bend ((mark (beam Rho e Z)).trans b) o (g := fun _ : Unit => h)
    (f := fun _ => printWire Rho ((Rho).join e' (aid ((Rho).F Z)) f))
  simp only [push_comp, DGCat.Obj.comp_h_map, mul_assoc, ← map_mul] at c
  exact c (a.spark s)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

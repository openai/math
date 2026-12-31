module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Vat

/-!
# Coefficient venue
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law]

open DG.Brand Press
open scoped Ac

namespace Vat

abbrev η (g : SSP.Gate x.W y.W) := (load g).stir
abbrev plain := (add p).stir
abbrev bell (i) := (pin p i).stir

abbrev loaded (g : SSP.Gate x.W y.W) (X) := sig ((loadFit g).cmp X)
abbrev added (X) := sig ((addFit p).cmp X)
abbrev pinned (i X) := sig ((pinFit p i).cmp X)

lemma loadMark (g : SSP.Gate x.W y.W) : Mark (load g) (η g) (loaded g) := mark _
lemma addMark : Mark (add p) (plain p) (added p) := mark _
lemma pinMark (i) : Mark (pin p i) (bell p i) (pinned p i) := mark _

lemma buckle (i) :
    ∃ w, Fits w ((bell p i).comp (plain p)) (η g) ∧
      ∀ X, (pinned p i X * push (bell p i) (added p X)) *
        vertex (x.W.wearing X) w = loaded g X := by
  have a := (addMark p).trans (pinMark p i)
  rw [chain] at a
  exact a.compare (loadMark g)

end Vat

open Vat

abbrev guild : Venue DyeIndex where
  A := Db x.W.C
  O := Db y.W.C
  η := η g
  C := Db p.Z.C
  P := Db y.W.C
  j := plain p
  d := (Db y.W.C).eta
  u := bell p
  bond i := (buckle p i).choose

theorem guildFits : (guild p).Fits :=
  fun i => (buckle p i).choose_spec.1.adjust rfl ((η g).eta_comp).symm

theorem guildBond (i X) :
    pinned p i X * push (bell p i) (added p X) *
      vertex (x.W.wearing X) ((guild p).bond i) = loaded g X :=
  (buckle p i).choose_spec.2 X

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

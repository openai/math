module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Easel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Stock
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Certainty via brightness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open LatticeModifications Fock Press
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {W : Stock K S} [W.Sound]
  {Y : Type} {P : Plate K Y}
  {σ : Type} [Fintype σ] {d : σ → ℕ}
  {A T : DGCat.{0}} [Stable A] [Stable T] {J : Type}
  {p : J → Price A.triCat} {q : J → Price (Probe.cat ℚ d T).triCat}
  {v : P.graph.Rep A.Obj} {F : Enh A (Probe.cat ℚ d T)}
  {R : Tincture W T}

namespace Easel.Prime

variable [Nonempty J] {e : Easel R v F} (b : e.Prime p q)
include b

lemma certain : ((R.probed d).pre F.h).Certain v where
  checks u w _ _ hh :=
    b.bright.faithful b.cured.speed u w ((e.frame.certain b.reads).checks u w hh)
  reflects u w f h := by
    have : IsIso (F.h.map f) := b.reads.reflects h
    have := (Speed.one.mp b.cured.speed (Classical.arbitrary J)).reflectsIsomorphisms
    exact isIso_of_reflects_iso _ F.h

end Easel.Prime

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

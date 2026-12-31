module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Frost
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Telescope.Wide
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Stock

/-!
# Gazing at big cells
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
variable [Probe.PricingAPI]

variable {p} {h : Helm p r d} {Q : Pot h}
open DG.Brand

namespace Pot

abbrev Dawn (Q : Pot h) (v : Enamel p Q.c) :=
  v.Gleams h.κ

namespace Fuel

variable (q : Q.Fuel) {v : Enamel p Q.c} (e : Q.Dawn v)
include q e

omit q e [Serre.Available] [Db.Law] [Probe.PricingAPI] in
private lemma ext {A C : DGCat.{0}} {j : Enh A C}
    {Y : Type} {x : Y → K → A.Obj} {W : Stock K S}
    {t u : Hue W x j} (z : ∀ y ⦃X Z⦄ (f : W.arr X Z), t.act y f = u.act y f) :
    t = u := by
  cases t; cases u; congr; funext y X Z f; exact z y f

lemma reduce : v.reduce h.s.ten = Q.t := by
  apply ext
  intro y X Z f
  refine (e.bright (h.s.ten y)).faithful (Speed.one.mpr (fun _ => q.clear.pin _ 1)) X Z ?_
  exact ((e.nods 1).across (h.s.ten y) f).symm.unique ((q.nod 1).across y f).symm

lemma telescope : Telescope r.priceA Q.c.priceC v := by
  apply Telescope.wide (ι := h.s.ten) _ e.bright
  rw [q.reduce e]
  exact q.scope

end Fuel

structure Pendant (Q : Pot h) where
  m : (ℕ ↪ ℕ) → DyeIndex → Enh Q.c.C Q.c.C
  thread : (ℕ ↪ ℕ) → DyeIndex → Brand (Enh r.a.D Q.c.C)

namespace Pendant

variable {v : Enamel p Q.c}


structure Shiny (l : Q.Pendant) (v : Enamel p Q.c) : Prop where
  speed (n s) : Speed Q.c.priceC Q.c.priceC 1 (l.m n s)
  across (n s) : v.To (v.recolor (glitter p n s)) (l.m n s) (l.thread n s)

lemma small (q : Q.Fuel) (e : Q.Dawn v) {l : Q.Pendant} (k : l.Shiny v) (n s) :
    Q.t.To (Q.t.recolor (glitter p n s)) (l.m n s) (l.thread n s) := by
  rw [← q.reduce e]
  exact (k.across n s).reduce _

end Pendant

end Pot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

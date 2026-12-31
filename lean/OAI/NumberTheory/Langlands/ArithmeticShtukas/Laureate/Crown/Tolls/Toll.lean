module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Wake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Bell

/-!
# Strike the unit bell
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
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable [Probe.PricingAPI]
variable {p} {b : U.Branch V} {H : Flight z w b g}
namespace Crown

open Arch


/-- Socket-calibrated spark (`Glyph.Strikes`). -/
def Tolls (c : Crown p r d) (W : Wake H r.a r.o r.η) {m} (h : Snug L m) : Prop :=
  ∃ e, e.hom = W.start ∅ (Cover.unit g) ∧
    ∃ bond, Spark r.η e p h c.cup.j c.cup.d c.cup.u bond

end Crown

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Stride
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Vantage
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.PorchProof

/-!
# Fuel for lifting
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

namespace Cup.Clear

variable {c : Cup r}

omit [Db.Law] [Probe.PricingAPI] in
lemma color (a : c.Clear) : Choir c.priceC := ⟨a.completeC,a.closeC⟩
omit [Db.Law] [Probe.PricingAPI] in
lemma deep (a : c.Clear) : Choir c.priceP := ⟨a.completeP,a.closeP⟩

end Cup.Clear

namespace Pot

/-- Pot ready to receive fuel for any offerings. -/
structure Fuel (Q : Pot h) : Prop extends Q.CuredPot where
  helm : h.Ready
  scope : Telescope r.priceA Q.c.priceC Q.t
  stair : Stair r.priceO Q.c.priceP Q.c.d
  stride : Stride r.priceO Q.c.priceP Q.c.d


lemma CuredPot.basis (q : Q.CuredPot) (e : h.Ready) :
    Basis .full Q.c.priceC Q.t.rep :=
  vantage e.anchored (Speed.one.mpr q.clear.plain) q.cured

lemma CuredPot.fuel [BUP.Law] (q : Q.CuredPot) (e : h.Ready) : Q.Fuel :=
  ⟨q, e, telescope e.anchored (Speed.one.mpr q.clear.plain) (q.basis e),
    q.porch.stair q.clear.deep, q.porch.stride q.clear.deep⟩

end Pot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

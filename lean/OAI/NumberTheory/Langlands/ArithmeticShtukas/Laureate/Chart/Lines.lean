module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Chart
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Flight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Currency.Circulation

/-!
# Chart choir
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
variable [Probe.PricingAPI]

variable {p} (a : Chart p F d)

namespace Chart

omit [Fintype σ] [Probe.PricingAPI] in
lemma fits (p : SSP.Prize Λ g base core) (d : σ → ℕ) : (turret p d).Fits :=
  (guildFits p).raise _

section
variable [Price.Brody]

lemma color : Choir a.onC := aired d a.currency.color _ a.positive

lemma pin : Choir a.onP := aired d a.currency.pin _ a.positive

end

variable [Probe.ComparisonAPI]

lemma plain : Speed a.onA a.onC 1 (turret p d).j :=
  Speed.one.mpr fun i => a.currency.colorful d (a.positive i)

lemma chime (i) : Speed a.onC a.onP 1 ((turret p d).u i) :=
  Speed.one.mpr fun j => a.currency.chime d (a.positive j) i

end Chart

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

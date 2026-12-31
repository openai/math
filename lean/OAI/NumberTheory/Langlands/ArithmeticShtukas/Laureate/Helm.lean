module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Skerry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Porch

/-!
# Ingredients for palette construction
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


set_option backward.isDefEq.respectTransparency.types false in
/-- Root probe data. -/
structure Helm (r : Derby z w F L) (d : σ → ℕ) where
  s : Skerry r
  a : Chart p F d
  f : Leg r.pier (turret p d).toPier
  κ : Chords p r
  u : Hue (rainbow p) r.a.cell ((turret p d).j.comp f.a)

namespace Helm

variable {p} (h : Helm p r d)

abbrev song : h.s.HueAt p ((turret p d).j.comp h.f.a) :=
  ⟨fun i => h.u.act (h.s.ten i)⟩

structure Ready : Prop where
  anchored : h.s.Anchored
  fits : h.f.Fits
  speed : Speed r.priceA h.a.onA 1 h.f.a
  offer : Offer (Y := turret p d) h.κ h.f h.u
  gateau : Gateau r.priceO h.a.onO h.f.o

end Helm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

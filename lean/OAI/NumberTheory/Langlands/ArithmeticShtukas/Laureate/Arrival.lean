module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Currency

/-!
# Arrival at probe prices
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

variable [Probe.PricingAPI] {p} {c : Cup r}

/-- Compatibility with probe prices on the indicated coordinates. -/
structure Arrival (l : Lift c.venue (turret p d)) (s : Lab.Stencil σ F) : Prop where
  color (w : Currency p) (t : Zone F) {q} (pos : q ∈ Probe.upper) (route : s.route q = t) :
    (c.priceC t).Display (w.colorPrice d q) l.c.h
  pin (w : Currency p) (t : Zone F) {q} (pos : q ∈ Probe.upper) (route : s.route q = t) :
    (c.priceP t).Display (w.pinPrice d q) l.p.h

abbrev Crown.Arrives (c : Crown p r d) (s : Lab.Stencil σ F) :=
  Arrival c.γ s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Guild

/-!
# Price maturity at coefficients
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
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

abbrev silver (x : Brine K S U) := Db.price x.W.C
abbrev gold := Db.price p.Z.C

structure Currency : Prop where
  source : (silver x).Complete
  color : (gold p).Complete
  pin : (silver y).Complete

namespace Currency

variable [Probe.PricingAPI] {p} (w : Currency p)

abbrev plainPrice (d : σ → ℕ) := Probe.price d ⟨_, w.source⟩
abbrev colorPrice (d : σ → ℕ) := Probe.price d ⟨_, w.color⟩
abbrev pinPrice (d : σ → ℕ) := Probe.price d ⟨_, w.pin⟩

end Currency

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

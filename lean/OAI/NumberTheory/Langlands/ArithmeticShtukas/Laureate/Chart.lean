module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Arrival
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Choir

/-!
# Chart of prices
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


structure Chart (F : Face) (d : σ → ℕ) where
  point : Zone F → σ → ℂ
  positive (i) : point i ∈ Probe.upper
  currency : Currency p

variable {p}

namespace Chart

variable (a : Chart p F d)

abbrev onA (i) := a.currency.plainPrice d (a.point i)
abbrev onC (i) := a.currency.colorPrice d (a.point i)
abbrev onO (i) := a.currency.pinPrice d (a.point i)
abbrev onP (i) := a.currency.pinPrice d (a.point i)

end Chart

namespace Derby

variable (r : Derby z w F L)

abbrev priceA (i : Zone F) := r.a.price i
abbrev priceO (i : Zone F) := r.o.price i

end Derby

instance : Nonempty (Zone F) := ⟨⟨fun _ => Complex.I, fun _ => le_rfl⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

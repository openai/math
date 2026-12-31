module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Chart
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Enamel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Palette

/-!
# Small seed basis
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


/-- A plate based on just the indicated cells. -/
structure Skerry (r : Derby z w F L) where
  Y : Type
  ten : Y → z.Y F L
  plate : Press.Plate x.Spool Y
  edge {a b : plate.graph.Obj} (e : plate.edge a b) :
    r.a.cell (ten a.y) a.X ⟶ r.a.cell (ten b.y) b.X

namespace Skerry

variable (s : Skerry r)

abbrev rep : s.plate.graph.Rep r.a.D.Obj :=
  ⟨fun a => r.a.cell (s.ten a.y) a.X, fun e => s.edge e⟩

abbrev HueAt {D : DGCat.{0}} (j : Enh r.a.D D) :=
  Hue (rainbow p) (leaf s.rep) j

abbrev Anchored := Basis .direct r.priceA s.rep

end Skerry

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

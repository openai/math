module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Paid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Strap

/-!
# Travel permits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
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

variable {L₀ : Layout S} {r₀ : Derby z w F L₀}
variable (c : Crown p r d)
  (W₀ : Wake H r₀.a r₀.o r₀.η) (W : Wake H r.a r.o r.η) (e : Leg r₀.pier r.pier)


def Licensed (f : Leg r.pier r.pier) (k : ℝ) : Prop :=
  ∃ l : Lift c.cup.venue c.cup.venue, (l.withLeg f).Fits ∧ Paid f k l

/-- Lift straps. -/
def Fleets (m : S.Move) : Prop :=
  ∀ (s : Strap z g F L L), s.Ready W W →
    ∀ n, S.Agree core n 1 → s.left.wind.ν * m = m * n →
    ∀ k, Funded (r := r) (r' := r) (s.leg W W) k → c.Licensed (s.leg W W) k

/-- Lift endo legs tested against straps from small. -/
def Ferries (r₀ : Derby z w F L₀) (W₀ : Wake H r₀.a r₀.o r₀.η)
    (W : Wake H r.a r.o r.η) (e : Leg r₀.pier r.pier) (m : S.Move) : Prop :=
  ∀ (s : Strap z g F L₀ L), s.Ready W₀ W →
    ∀ n, S.Agree core n 1 → s.left.wind.ν * m = m * n →
    ∀ (f : Leg r.pier r.pier), f.Fits →
      (∃ i j, (f.comp e).Compares (s.leg W₀ W) i j) →
    ∀ k, Funded f k → c.Licensed f k

end Crown

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

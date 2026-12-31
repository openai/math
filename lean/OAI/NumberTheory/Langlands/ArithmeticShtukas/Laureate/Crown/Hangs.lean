module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Yard

/-!
# Luff permits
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

variable (c : Crown p r d) (W : Wake H r.a r.o r.η)


def Hangs (m : S.Move) : Prop :=
  ∀ (l : Luff z F L) {X} (j : Cover g l.V X), l.Ready W j →
    ∀ n, S.Agree core n 1 → l.μ = m * n →
    ∃ v : Lift (guild p) c.cup.venue, (v.withLeg (l.leg W j)).Fits

end Crown

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

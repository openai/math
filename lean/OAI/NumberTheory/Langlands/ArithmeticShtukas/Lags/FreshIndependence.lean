module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags.FreshLag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags.Independence

/-!
# Lag independence over branches

Lifts the combinatorial reduction (`Single`) to arbitrary fresh branch
policies, for an observer unchanged by bridge pullback. Thus one-coordinate
checks need only be done in a product-frame layout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace Lags

variable {α I J : Type} {U : UFrame I} {V : UFrame J}

/-- Common branch for comparing two lag policies differing at a
single packet. -/
abbrev pairSchedule (U : UFrame I) {x : α} (c : I → Alternatives x) :=
  UFrame.Branch.left U fun i => (c i).u

abbrev PairIx (I α : Type) :=
  Sigma fun _ : I => ((α → ℤ) × (α → ℤ))

def pairLeft {x : α} (c : I → Alternatives x) (j : PairIx I α) :=
  (c j.1).l j.2

def pairRight {x : α} (c : I → Alternatives x) (j : PairIx I α) :=
  (c j.1).r j.2

lemma pairSchedule_fresh_left (U : UFrame I) {x : α} (c : I → Alternatives x) :
    Fresh (pairSchedule U c) (pairLeft c) :=
  fresh_left U (l := fun i => (c i).l) fun i => (c i).escL

lemma pairSchedule_fresh_right (U : UFrame I) {x : α} (c : I → Alternatives x) :
    Fresh (pairSchedule U c) (pairRight c) :=
  fresh_left U (l := fun i => (c i).r) fun i => (c i).escR

variable {X : Type*}
variable (read : ∀ ⦃J : Type⦄ ⦃V : UFrame J⦄,
  U.Branch V → (J → α → ℤ) → X)

/-- Step criterion: equality of readings for two alternatives. -/
def StepTest : Prop :=
  ∀ x (c : I → Alternatives x),
    read (pairSchedule U c) (pairLeft c) = read (pairSchedule U c) (pairRight c)

/-- Insensitivity to inserting extra parameters. -/
def Extra : Prop :=
  ∀ {J J' : Type} {V : UFrame J} {V' : UFrame J'}
    {b : U.Branch V} {b' : U.Branch V'} {k : J → α → ℤ} {g : J' → J},
    Fresh b k → b.Bridges b' id g → read b k = read b' (k ∘ g)

variable {read}

lemma StepTest.single (h : StepTest read) (extra : Extra read) :
    Single (fun l => read (schedule U l) Sigma.snd) := by
  intro x c
  refine Eq.trans ?_ ((h x c).trans (Eq.symm ?_))
  · exact extra (schedule_fresh U _) (.left (fun i => (c i).left.u)
      (fun i => (c i).u) id (g := fun i => (c i).l) (fun _ _ h => h))
  · exact extra (schedule_fresh U _) (.left (fun i => (c i).right.u)
      (fun i => (c i).u) id (g := fun i => (c i).r) (fun _ _ h => h))

lemma StepTest.fresh_eq [Finite α] (h : StepTest read) (extra : Extra read)
    (l : I → Lags α) {b : U.Branch V} {k : J → α → ℤ} (hk : Fresh b k) :
    read (schedule U l) Sigma.snd = read b k := by
  exact ((h.single extra).independence l hk.family).trans
    (extra (schedule_fresh U _) hk.bridges_family)

end Lags
end OAI.NumberTheory.Langlands.ArithmeticShtukas

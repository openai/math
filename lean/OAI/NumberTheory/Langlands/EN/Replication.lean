module

public import OAI.NumberTheory.Langlands.EN.EntropyWorld
public import OAI.NumberTheory.Langlands.EN.SplitDefs
public import OAI.NumberTheory.Langlands.EN.Motion
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Replication approximation

See Paper 7 wave-spaces Wv:interface:projection; Paper 1 specifications
realization:ordinary. One finite group can simultaneously pass any given
finite list of whole-action and projection tests. We allow variants as to
the sites at which projection tests are imposed and exactness of whole-action
tests.

A replication family additionally has disjoint-register compatibility
between its different groups (and within each group).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {V : Type}

/-- Simultaneous motions. -/
abbrev Motions (W : World K V) := ∀ p, Motion (W.geo p)

/-- Intertwining specialization and preserving height. -/
structure Preserves (W : World K V) (m : Motions W) : Prop where
  sun {A B : Lab K} (v : V) (x : State W.gen (A.prod B)) :
    W.sun v ((m .gen).left x) = (m (.loc v)).left (W.sun v x)
  height {A B : Lab K} (x : State W.gen (A.prod B)) :
    W.height ((m .gen).left x) = W.height x

/-- Finite group acting at all sites compatibly with specialization.
Compatibility of disjoint actions is separate. -/
structure RepGroup (W : World K V) where
  carrier : Type
  [group : Group carrier]
  [fintype : Fintype carrier]
  act : carrier →* Motions W
  lawful (g : carrier) (p) : (act g p).Lawful
  preserves (g : carrier) : Preserves W (act g)

namespace RepGroup

attribute [instance] group fintype

variable {W : World K V} (R : RepGroup W)

instance : CoeSort (RepGroup W) Type := ⟨carrier⟩
attribute [coe] carrier

/-- Compatibility of disjoint actions. -/
def Compatible (S : RepGroup W) : Prop :=
  ∀ g h p, (R.act g p).Compatible (S.act h p)

/-- Orbit barycenter at a given site, for the action on the first register. -/
def center (p : RefSite V) {A B : Lab K} (x : State (W.geo p) (A.prod B)) :
    State (W.geo p) (A.prod B) :=
  Classical.epsilon fun z => ∀ y,
    ∑ g : R, dist z ((R.act g p).left x) ^ 2 ≤
      ∑ g : R, dist y ((R.act g p).left x) ^ 2

end RepGroup

/-- Simultaneous approximation by groups from `F`: whole-action tests at all
sites and projection tests at sites from `sites`. If `exactWhole` holds, the
whole-action test must be exact. -/
def RepApprox (W : World K V) (sites : Set (RefSite V)) (exactWhole : Prop)
    (F : Set (RepGroup W)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∀ (ι : Type) [Finite ι] (p : ι → RefSite V) (A : ι → Lab K)
    (x : ∀ i, State (W.geo (p i)) (A i)),
  ∀ (κ : Type) [Finite κ] (q : κ → RefSite V) (_ : ∀ j, q j ∈ sites) (B C : κ → Lab K)
    (y : ∀ j, State (W.geo (q j)) ((B j).prod (C j))),
  ∃ R ∈ F,
    (∀ i g, dist ((R.act g (p i)).whole (x i)) (x i) ≤ ε) ∧
    (exactWhole → ∀ i g, (R.act g (p i)).whole (x i) = x i) ∧
    (∀ j, dist (R.center (q j) (y j)) (splitProj (y j)) ≤ ε)

/-- A family of replication groups, with disjoint-action compatibility
(including within each group). -/
structure RepFamily (W : World K V) (sites : Set (RefSite V)) (exactWhole : Prop)
    (F : Set (RepGroup W)) : Prop where
  compat : ∀ R ∈ F, ∀ S ∈ F, R.Compatible S
  approx : RepApprox W sites exactWhole F

/-- The replication condition, with tests at all sites. -/
def Replicates (W : World K V) : Prop :=
  ∃ F, RepFamily W Set.univ False F

end OAI.NumberTheory.Langlands.EN

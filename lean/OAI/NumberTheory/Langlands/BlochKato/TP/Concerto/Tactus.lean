module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Weight

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Amp
open scoped NNReal ENNReal Topology

namespace Concerto

variable {E : Point} (C : Concerto E Amp.w)

/-- Which edge-tests are valid (`OK`); which are boosters;
which are selected in the experiment of parameter η (`tests`);
and a family of cheapness predicates on varying edges.
`Cheap a f k` means the test f is cheap enough for stage k (costs
allowed to depend on chart a). -/
structure Tactus where
  OK : ∀ {x y}, C.Edge x y → Prop
  booster : ∀ {x y}, C.Edge x y → Prop
  tests : ℝ → C.Test
  Chart : Type
  Cheap : ∀ {x y}, Chart → C.Edge x y → ℕ → Prop

namespace Tactus

variable {C} (P : Tactus C)

/-- Chart-valid tests at a stage. -/
def Legal {x y} (a : P.Chart) (f : C.Edge x y) (k : ℕ) : Prop :=
  P.OK f ∧ P.Cheap a f k

/-- Tests with no eligibility violations. -/
def Genuine (t : C.Test) : Prop := ∀ x y, ∀ f ∈ t x y, P.OK f

/-- Stage-local and finite laws on tempo. No epoch. -/
structure Steady : Prop where
  lower (x) : C.LowerOK x
  finite (x k) : (C.voice x k).rank ≠ ∞
  framed {x y} {f : C.Edge x y} : P.OK f → C.Framed f
  stable {x y} {f : C.Edge x y} : P.OK f → ∀ k, E.Stable (C.gear f k)
  lag_mono {x y} {f : C.Edge x y} : P.OK f → Monotone (C.lag f)
  chart {x y} {f : C.Edge x y} :
    P.OK f → ∃ a, ∀ᶠ k in atTop, P.Cheap a f k
  legal_mono {x y a} {f : C.Edge x y} {j k} :
    P.Legal a f j → j ≤ k → P.Legal a f k
  lag_le {x y a} {f : C.Edge x y} {k} :
    P.Legal a f k → (2:ℕ)^C.lag f k ≤ (2^k)^2
  boost_ok {x y} {f : C.Edge x y} : P.booster f → P.OK f
  boost_lag {x y} {f : C.Edge x y} : P.booster f → ∀ k, C.lag f k = k-1
  genuine (η) : P.Genuine (P.tests η)
  boost {η x y} : 0 < η → x ≠ y → ∃ f ∈ P.tests η x y, P.booster f

/-- Improvement of the growth bound at deep stages on solution balls. -/
def Pressure (S : Finset ℕ) (η : ℝ) : Prop :=
  ∀ r x, x ∈ S → ∀ᶠ k in atTop, ∀ z ∈ C.Ball S (P.tests η) r,
    (C.voice x k).fee (z x k) (Amp.w k / Amp.g k) ≤ debit k

/-- A booster equation determines its root given the leaf. -/
def Determinism : Prop :=
  ∀ {x y} {f : C.Edge x y}, P.booster f →
  ∀ {u u' v}, u ∈ (C.tune x).tame → u' ∈ (C.tune x).tame → v ∈ (C.tune y).tame →
  C.Horizontal f u v → C.Horizontal f u' v → u = u'

/-- Recovery outcomes in the basic growth gauge. -/
structure Result : Prop where
  ready (S η) : C.Ready S (P.tests η)
  span {S : Finset ℕ} {η θ} (many : 2 ≤ S.card) (η' : 0 < η) (θ' : 0 < θ) (z) :
    C.Solution S (P.tests η) z ↔ C.Solution S (P.tests θ) z
  recovers {S R : Finset ℕ} {η} (η' : 0 < η) (sub : R ⊆ S) (many : 2 ≤ R.card) :
    C.Recovers S R (P.tests η)
  finite {S : Finset ℕ} {η} (η' : 0 < η) (many : 2 ≤ S.card) :
    (C.hall S (P.tests η)).rank ≠ ∞
  pressure {S : Finset ℕ} {η} (η' : 0 < η) (many : 2 ≤ S.card) : P.Pressure S η
  determines : P.Determinism

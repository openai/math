module

public import OAI.CategoryTheory.Langlands.Skew.Model
public import OAI.Logic.Langlands.Mix.Weights
public import OAI.NumberTheory.Langlands.ULPlan.Pi
public import OAI.NumberTheory.Langlands.ULPlan.Complete
public import OAI.NumberTheory.Langlands.UFrame.Spot
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Mixture limits for Skew: interface

We describe the inputs (`Batch`) and the part of the conclusion (`Batch.Limit`)
used for splitting. See `Model` for context on noncentral models.
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open Logic.Langlands

open NumberTheory.Langlands.Depths _root_.MeasureTheory Filter
open scoped NumberTheory.Langlands.Ac NNReal Topology

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]

/-- We take a mixture at each index, with an arbitrary probability law per component.
The laws need not be the original model measures. -/
structure Batch (M : ∀ i, J i → Model) where
  p : ∀ i, Mix.Weights (J i)
  law : ∀ i j, Measure (M i j).w.Ω
  prob : ∀ i j, IsProbabilityMeasure (law i j)
  /-- Width bound required on these evaluations too (e.g. all or none). -/
  extra : ∀ i j, Set (M i j).w.Ω

attribute [instance] Batch.prob

namespace Batch

open NumberTheory.Langlands

variable (M : ∀ i, J i → Model)

abbrev Colors (i : I) := Mix.Palette (fun j => (M i j).w.Ω)
abbrev Sample := Sigma (Colors M)
abbrev Stage (i : I) := Ac.pi (fun j => (M i j).C)

variable {M} (B : Batch M)

def μ (i : I) : Measure (Colors M i) := (B.p i).mix (B.law i)

instance (i) : IsProbabilityMeasure (B.μ i) :=
  (inferInstance : IsProbabilityMeasure ((B.p i).mix (B.law i)))

theorem ae (i) (P : Colors M i → Prop) :
    (∀ᵐ x ∂B.μ i, P x) ↔ ∀ j, (B.p i).w j ≠ 0 → ∀ᵐ e ∂B.law i j, P ⟨j, e⟩ :=
  (B.p i).ae _ _

theorem expectation (i) {f : Colors M i → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂B.μ i =
      ∑ j, ((B.p i).w j : ℝ) * ∫ e, f ⟨j, e⟩ ∂B.law i j :=
  (B.p i).expectation _ hf

def mean (i) (X : Stage M i) : ℝ :=
  ∫ x, (M i x.1).w.ev x.2 (X x.1) ∂B.μ i

def Also (i) (P : Colors M i → Prop) : Prop :=
  (∀ᵐ x ∂B.μ i, P x) ∧ ∀ j e, e ∈ B.extra i j → P ⟨j, e⟩

variable (U : UFrame I)

/-- We bound profile width on the law and optionally on extra evaluations;
we also bound initial profile height on the law. -/
def Moderate (x : ∀ i, Stage M i) : Prop :=
  (∃ d ≥ (0 : ℝ), ∀ᶠ i in U.f, B.Also i fun y =>
    ((M i y.1).w.ev y.2).profile (x i y.1) d = 0) ∧
  (∃ b, ∀ᶠ i in U.f, ∀ᵐ y ∂B.μ i,
    ((M i y.1).w.ev y.2).profile (x i y.1) 0 ≤ b)

variable [Serre.Available.{0}]

/-- We ask for a categorical ultralimit on moderate families, using mean lengths;
we ask for a model on it compatible with the depths at components. Every new evaluation
comes with a reading ultrafilter on evaluations at components. (Profile convergence uses
an outer limit from the right, since profiles need not be continuous.) -/
structure Limit where
  P : ULPlan U (Stage M)
  ok (x) : P.ok x ↔ B.Moderate U x
  [finite : P.FiniteMass]
  [mul : P.full.MulClosed]
  [monoidal : P.Monoidal]
  [depths : Depths P.cat]
  data : ModelData P.cat
  subPi_D (X : P.cat) (t : ℝ) : P.subPi X (fun i j => D t (X.rep i j)) = D t X
  subPi_K (X : P.cat) (t : ℝ) : P.subPi X (fun i j => K t (X.rep i j)) = K t X
  tendsto_mean (X : P.cat) :
    Tendsto (fun i => B.mean i (X.rep i)) U.f (𝓝 (len _ X))
  read : data.Ω → U.Spot B.μ
  tendsto_ev (e) (X : P.cat) :
    Tendsto (fun z : Sample M => (M z.1 z.2.1).w.ev z.2.2 (X.rep z.1 z.2.1))
      (read e).f (𝓝 (data.ev e X))
  tendsto_h (e) (X : P.cat) (t : ℝ) :
    Tendsto (fun z : Sample M => ((M z.1 z.2.1).w.ev z.2.2).h (X.rep z.1 z.2.1) t)
      (read e).f (𝓝 ((data.ev e).h X t))
  tendsto_profile (e) (X : P.cat) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun z : ℝ × Sample M =>
      ((M z.2.1 z.2.2.1).w.ev z.2.2.2).profile (X.rep z.2.1 z.2.2.1) z.1)
      ((𝓝[>] t).curry (read e).f) (𝓝 ((data.ev e).profile X t))

namespace Limit
attribute [instance] finite mul monoidal depths

variable {U B} (L : B.Limit U)

@[instance_reducible] def N : Model where
  C := L.P.cat
  w := L.data

instance [U.CI] : LengthComplete L.N.C :=
  (inferInstance : LengthComplete L.P.cat)

instance [∀ i j, QLinear (M i j).C] : QLinear L.N.C :=
  (inferInstance : QLinear L.P.cat)

variable (e : L.data.Ω) (X : L.P.cat) (s : ∀ i j, Sb (X.rep i j))

theorem tendsto_ev_sub :
    Tendsto (fun z : Sample M => (M z.1 z.2.1).w.ev z.2.2 (s z.1 z.2.1).obj)
      (L.read e).f (𝓝 (L.data.ev e (L.P.subPi X s).obj)) := by
  rw [← Length.iso _ (L.P.srcPiIso X s)]
  exact L.tendsto_ev e (L.P.srcPi X s)

theorem tendsto_h_sub (t : ℝ) :
    Tendsto (fun z : Sample M => ((M z.1 z.2.1).w.ev z.2.2).h (s z.1 z.2.1).obj t)
      (L.read e).f (𝓝 ((L.data.ev e).h (L.P.subPi X s).obj t)) := by
  rw [← Length.h_iso _ (L.P.srcPiIso X s)]
  exact L.tendsto_h e (L.P.srcPi X s) t

theorem tendsto_profile_sub {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun z : ℝ × Sample M =>
      ((M z.2.1 z.2.2.1).w.ev z.2.2.2).profile (s z.2.1 z.2.2.1).obj z.1)
      ((𝓝[>] t).curry (L.read e).f)
      (𝓝 ((L.data.ev e).profile (L.P.subPi X s).obj t)) := by
  rw [← Length.profile_iso _ (L.P.srcPiIso X s)]
  exact L.tendsto_profile e (L.P.srcPi X s) ht

end Limit

end Batch

end OAI.CategoryTheory.Langlands.Skew

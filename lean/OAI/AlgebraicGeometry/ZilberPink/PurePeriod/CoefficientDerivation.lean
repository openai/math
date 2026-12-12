module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DerivativeRules
public import OAI.NumberTheory.Transcendence.Shared.CDer
import OAI.AlgebraicGeometry.ZilberPink.AG.ChartTangent

/-!
# The coefficientDeriv of a wild derivative

The operation called D (or D') in Plan. Cf. e.g. the discrepancy calculations
of prior work (OAI.NumberTheory.Transcendence.IteratedPeriods.J.Connection). Here in our plots context
with charts. We want the commutator with partials.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Matrix Set Filter Topology
open AG
variable {X I : Type} [TopologicalSpace X] [Fintype I] {x : X} {z : X → I → ℂ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Action of a field derivation on values (a connection along that derivation). -/
structure Slot (δ : CDer) (E : Type) [AddCommGroup E] [Module ℂ E] where
  act : E →+ E
  rule (c : ℂ) (e : E) : act (c • e) = c • act e + δ c • e

def sc (δ : CDer) : Slot δ ℂ where
  act := δ.toLinearMap.toAddMonoidHom
  rule c e := by change δ (c * e) = _; rw [δ.leibniz,smul_eq_mul e,mul_comm e]; rfl

variable {δ : CDer} {s : X → Slot δ E} {f g : X → E}

/-- FourierGates: discrepancy operator (value action minus directional derivative). -/
def coefficientDeriv (z : X → I → ℂ) (s : X → Slot δ E) (f : X → E) (x : X) :=
  (s x).act (f x) - chartDeriv z f x (δ ∘ z x)

abbrev scalarDeriv (z : X → I → ℂ) (δ : CDer) :=
  coefficientDeriv z (fun _ => sc δ)

lemma coefficientDeriv_const (z : X → I → ℂ) (s : X → Slot δ E) (e : E) (x) :
    coefficientDeriv z s (fun _ => e) x = (s x).act e := by rw [coefficientDeriv,chart_const,sub_zero]

lemma coefficientDeriv_zero (z : X → I → ℂ) (s : X → Slot δ E) (x) :
    coefficientDeriv z s (fun _ => 0) x = 0 := by rw [coefficientDeriv_const,map_zero]

lemma scalarDeriv_const (z : X → I → ℂ) (δ : CDer) (c : ℂ) (x) :
    scalarDeriv z δ (fun _ => c) x = δ c := coefficientDeriv_const z (fun _ => sc δ) c x

variable [Plots X]

lemma coefficientDeriv_congr (hz : HolIsoAt z x) (h : f =ᶠ[𝓝 x] g) (s : X → Slot δ E) :
    coefficientDeriv z s f x = coefficientDeriv z s g x := by rw [coefficientDeriv,coefficientDeriv,h.self_of_nhds,chartDeriv_congr hz h]

lemma coefficientDeriv_eventuallyEq (hz : HolIsoAt z x) (h : f =ᶠ[𝓝 x] g) (s : X → Slot δ E) :
    coefficientDeriv z s f =ᶠ[𝓝 x] coefficientDeriv z s g := by
  filter_upwards [hz.eventually,h.eventuallyEq_nhds] with y hy e using coefficientDeriv_congr hy e s

lemma coefficientDeriv_coord (hz : HolIsoAt z x) (δ : CDer) (i) :
    scalarDeriv z δ (fun y => z y i) x = 0 := by
  rw [scalarDeriv,coefficientDeriv,chartDeriv_coord hz]; exact sub_self _

lemma coefficientDeriv_pull {Y : Type} [TopologicalSpace Y] [Plots Y] {y : Y} {p : Y → X}
    (hp : HolIsoAt p y) (hz : HolIsoAt z (p y)) (s : X → Slot δ E) (f : X → E) :
    coefficientDeriv (z ∘ p) (s ∘ p) (f ∘ p) y = coefficientDeriv z s f (p y) := by
  rw [coefficientDeriv,chart_pull hp hz]; rfl

variable [NormedSpace ℝ E] [Plots E] [IsHolModel E] [CompleteSpace E]

lemma coefficientDeriv_add (hz : HolIsoAt z x) (hf : HolAt f x) (hg : HolAt g x)
    (s : X → Slot δ E) :
    coefficientDeriv z s (fun y => f y + g y) x = coefficientDeriv z s f x + coefficientDeriv z s g x := by
  rw [coefficientDeriv,map_add,chart_add hz hf hg,coefficientDeriv,coefficientDeriv]; abel

lemma coefficientDeriv_sub (hz : HolIsoAt z x) (hf : HolAt f x) (hg : HolAt g x)
    (s : X → Slot δ E) :
    coefficientDeriv z s (fun y => f y - g y) x = coefficientDeriv z s f x - coefficientDeriv z s g x := by
  rw [coefficientDeriv,map_sub,chart_sub hz hf hg,coefficientDeriv,coefficientDeriv]; abel

lemma coefficientDeriv_smul (hz : HolIsoAt z x) {a : X → ℂ} (ha : HolAt a x) (hf : HolAt f x)
    (s : X → Slot δ E) :
    coefficientDeriv z s (fun y => a y • f y) x = a x • coefficientDeriv z s f x + scalarDeriv z δ a x • f x := by
  rw [coefficientDeriv,(s x).rule,chart_smul hz ha hf,coefficientDeriv,scalarDeriv,coefficientDeriv,sub_smul,smul_sub,
    show (sc δ).act (a x) = δ (a x) from rfl]; abel

lemma coefficientDeriv_sum {J : Type} (hz : HolIsoAt z x) {f : J → X → E} (hf : ∀ j, HolAt (f j) x)
    (t : Finset J) (s : X → Slot δ E) :
    coefficientDeriv z s (fun y => ∑ j ∈ t, f j y) x = ∑ j ∈ t, coefficientDeriv z s (f j) x := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty,coefficientDeriv_zero]
  | insert j t h ih =>
    simp only [Finset.sum_insert h]
    rw [coefficientDeriv_add hz (hf _) (.sum fun j _ => hf j),ih]

lemma coefficientDeriv_change [DecidableEq I] {J : Type} [Fintype J] {w : X → J → ℂ}
    (hz : HolIsoAt z x) (hw : HolIsoAt w x) (hf : HolAt f x)
    (s : X → Slot δ E) :
    coefficientDeriv w s f x = coefficientDeriv z s f x +
      ∑ i, scalarDeriv w δ (fun y => z y i) x • ax z i f x := by
  rw [coefficientDeriv,coefficientDeriv,chart_change hw hz hf,sub_add]
  congr 1
  rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,← map_sub,chart_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [scalarDeriv,coefficientDeriv,chart_apply hw hz.holAt]; rfl

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod

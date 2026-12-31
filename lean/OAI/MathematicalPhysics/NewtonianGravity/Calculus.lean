module

public import OAI.MathematicalPhysics.NewtonianGravity.Ul.Vector
public import OAI.MathematicalPhysics.NewtonianGravity.Gauge.Scale.CoarseScale
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ultrapower calculus

For ODE estimates (Paper I), ultrapower versions of continuous-at (`UContinuousAt`) and
derivative (`UDeriv`). Core applications:
* `Fence`: convenient bootstraps for systems of inequalities on intervals.
* `umvt`: Cauchy mean-value estimate (for integrating bounds on derivatives).

Also some large-scale estimates, with the notation ≼₀ etc.
-/

@[expose] public section
noncomputable section

open Set

namespace OAI.MathematicalPhysics.NewtonianGravity
open Ul

variable [World]
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x : Ul X}
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {a b t : Ul ℝ}

/-- Internal function continuous at `x`. -/
@[ultra] def UContinuousAt (f : Ul X → Ul Y) (x : Ul X) : Prop :=
  Internal f ∧ std ContinuousAt (pack f) x

/-- Internal function with derivative `v` at `t`. -/
@[ultra] def UDeriv [NormedSpace ℝ E] (f : Ul ℝ → Ul E) (v : Ul E) (t : Ul ℝ) : Prop :=
  Internal f ∧ std HasDerivAt (pack f) v t

namespace UContinuousAt

theorem const (y : Ul Y) : UContinuousAt (fun _ => y) x := by
  transfer
  exact ⟨trivial, continuousAt_const⟩

theorem id : UContinuousAt (fun x => x) x := by
  transfer
  exact ⟨trivial, continuousAt_id⟩

theorem comp {f : Ul X → Ul Y} {g : Ul Y → Ul Z} (hg : UContinuousAt g (f x))
    (hf : UContinuousAt f x) : UContinuousAt (fun x => g (f x)) x := by
  obtain ⟨_, rfl⟩ := hg.1
  obtain ⟨_, rfl⟩ := hf.1
  transfer [hg.2, hf.2]
  exact fun hg hf => ⟨trivial, hg.comp hf⟩

section
variable {f g : Ul X → Ul E} {p q : Ul X → Ul ℝ}

theorem add (hf : UContinuousAt f x) (hg : UContinuousAt g x) :
    UContinuousAt (fun x => f x + g x) x := by
  obtain ⟨_, rfl⟩ := hf.1
  obtain ⟨_, rfl⟩ := hg.1
  transfer [hf.2, hg.2]
  exact fun hf hg => ⟨trivial, hf.add hg⟩

theorem sub (hf : UContinuousAt f x) (hg : UContinuousAt g x) :
    UContinuousAt (fun x => f x - g x) x := by
  obtain ⟨_, rfl⟩ := hf.1
  obtain ⟨_, rfl⟩ := hg.1
  transfer [hf.2, hg.2]
  exact fun hf hg => ⟨trivial, hf.sub hg⟩

theorem neg (hf : UContinuousAt f x) :
    UContinuousAt (fun x => -f x) x := by
  obtain ⟨_, rfl⟩ := hf.1
  transfer [hf.2]
  exact fun hf => ⟨trivial, hf.neg⟩

theorem mul (hp : UContinuousAt p x) (hq : UContinuousAt q x) :
    UContinuousAt (fun x => p x * q x) x := by
  obtain ⟨_, rfl⟩ := hp.1
  obtain ⟨_, rfl⟩ := hq.1
  transfer [hp.2, hq.2]
  exact fun hp hq => ⟨trivial, hp.mul hq⟩

theorem smul [NormedSpace ℝ E] (hp : UContinuousAt p x) (hf : UContinuousAt f x) :
    UContinuousAt (fun x => p x • f x) x := by
  obtain ⟨_, rfl⟩ := hp.1
  obtain ⟨_, rfl⟩ := hf.1
  transfer [hp.2, hf.2]
  exact fun hp hf => ⟨trivial, hp.smul hf⟩

theorem div (hp : UContinuousAt p x) (hq : UContinuousAt q x) (h : q x ≠ 0) :
    UContinuousAt (fun x => p x / q x) x := by
  obtain ⟨_, rfl⟩ := hp.1
  obtain ⟨_, rfl⟩ := hq.1
  transfer [hp.2, hq.2, h]
  exact fun hp hq h => ⟨trivial, hp.div hq h⟩

theorem inv (hp : UContinuousAt p x) (h : p x ≠ 0) :
    UContinuousAt (fun x => (p x)⁻¹) x := by
  obtain ⟨_, rfl⟩ := hp.1
  transfer [hp.2, h]
  exact fun hp h => ⟨trivial, hp.inv₀ h⟩

theorem pow (hp : UContinuousAt p x) (n : ℕ) :
    UContinuousAt (fun x => p x ^ n) x := by
  obtain ⟨_, rfl⟩ := hp.1
  transfer [hp.2]
  exact fun hp => ⟨trivial, hp.pow _⟩

theorem log (hp : UContinuousAt p x) (h : p x ≠ 0) :
    UContinuousAt (fun x => log (p x)) x := by
  obtain ⟨_, rfl⟩ := hp.1
  transfer [hp.2, h]
  exact fun hp h => ⟨trivial, hp.log h⟩

theorem sqrt (hp : UContinuousAt p x) :
    UContinuousAt (fun x => sqrt (p x)) x := by
  obtain ⟨_, rfl⟩ := hp.1
  transfer [hp.2]
  exact fun hp => ⟨trivial, hp.sqrt⟩

theorem un (hf : UContinuousAt f x) :
    UContinuousAt (fun x => un (f x)) x := by
  obtain ⟨_, rfl⟩ := hf.1
  transfer [hf.2]
  exact fun hf => ⟨trivial, hf.norm⟩

end

end UContinuousAt

namespace UDeriv

variable [NormedSpace ℝ E]

section
variable {f g : Ul ℝ → Ul E} {p q : Ul ℝ → Ul ℝ}
variable {f' g' : Ul E} {p' q' : Ul ℝ}

theorem clm [NormedSpace ℝ F] (hf : UDeriv f f' t) (L : E →L[ℝ] F) :
    UDeriv (fun t => std (fun x => L x) (f t)) (std (fun x => L x) f') t := by
  obtain ⟨_, rfl⟩ := hf.1
  transfer [hf.2]
  exact fun hf => ⟨trivial, L.hasFDerivAt.comp_hasDerivAt _ hf⟩

theorem continuous (hf : UDeriv f f' t) : UContinuousAt f t := by
  obtain ⟨_, rfl⟩ := hf.1
  transfer [hf.2]
  exact fun hf => ⟨trivial, hf.continuousAt⟩

theorem unique (hf : UDeriv f f' t) (hg : UDeriv f g' t) : f' = g' := by
  obtain ⟨_, rfl⟩ := hf.1
  transfer [hf.2, hg.2]
  exact fun hf hg => hf.unique hg

theorem congr (hf : UDeriv f f' t) (h : f' = g') : UDeriv f g' t := h ▸ hf

theorem const (v : Ul E) : UDeriv (fun _ => v) 0 t := by
  transfer
  exact ⟨trivial, hasDerivAt_const ..⟩

theorem id : UDeriv (fun t => t) 1 t := by
  transfer
  exact ⟨trivial, hasDerivAt_id ..⟩

theorem comp (hf : UDeriv f f' (p t)) (hp : UDeriv p p' t) :
    UDeriv (fun t => f (p t)) (p' • f') t := by
  obtain ⟨_, rfl⟩ := hf.1
  obtain ⟨_, rfl⟩ := hp.1
  transfer [hf.2, hp.2]
  exact fun hf hp => ⟨trivial, hf.scomp _ hp⟩

theorem add_const (hf : UDeriv f f' t) (v : Ul E) :
    UDeriv (fun t => f t + v) f' t := by
  obtain ⟨_, rfl⟩ := hf.1
  transfer [hf.2]
  exact fun hf => ⟨trivial, hf.add_const _⟩

theorem sub_const (hf : UDeriv f f' t) (v : Ul E) :
    UDeriv (fun t => f t - v) f' t := by
  obtain ⟨_, rfl⟩ := hf.1
  transfer [hf.2]
  exact fun hf => ⟨trivial, hf.sub_const _⟩

theorem smul_const (hp : UDeriv p p' t) (v : Ul E) :
    UDeriv (fun t => p t • v) (p' • v) t := by
  obtain ⟨_, rfl⟩ := hp.1
  transfer [hp.2]
  exact fun hp => ⟨trivial, hp.smul_const _⟩

theorem const_smul (hf : UDeriv f f' t) (c : Ul ℝ) :
    UDeriv (fun t => c • f t) (c • f') t := by
  obtain ⟨_, rfl⟩ := hf.1
  transfer [hf.2]
  exact fun hf => ⟨trivial, hf.const_smul _⟩

theorem add (hf : UDeriv f f' t) (hg : UDeriv g g' t) :
    UDeriv (fun t => f t + g t) (f' + g') t := by
  obtain ⟨_, rfl⟩ := hf.1
  obtain ⟨_, rfl⟩ := hg.1
  transfer [hf.2, hg.2]
  exact fun hf hg => ⟨trivial, hf.add hg⟩

theorem sub (hf : UDeriv f f' t) (hg : UDeriv g g' t) :
    UDeriv (fun t => f t - g t) (f' - g') t := by
  obtain ⟨_, rfl⟩ := hf.1
  obtain ⟨_, rfl⟩ := hg.1
  transfer [hf.2, hg.2]
  exact fun hf hg => ⟨trivial, hf.sub hg⟩

theorem neg (hf : UDeriv f f' t) :
    UDeriv (fun t => -f t) (-f') t := by
  obtain ⟨_, rfl⟩ := hf.1
  transfer [hf.2]
  exact fun hf => ⟨trivial, hf.neg⟩

theorem mul (hp : UDeriv p p' t) (hq : UDeriv q q' t) :
    UDeriv (fun t => p t * q t) (p' * q t + p t * q') t := by
  obtain ⟨_, rfl⟩ := hp.1
  obtain ⟨_, rfl⟩ := hq.1
  transfer [hp.2, hq.2]
  exact fun hp hq => ⟨trivial, hp.mul hq⟩

theorem smul (hp : UDeriv p p' t) (hf : UDeriv f f' t) :
    UDeriv (fun t => p t • f t) (p t • f' + p' • f t) t := by
  obtain ⟨_, rfl⟩ := hp.1
  obtain ⟨_, rfl⟩ := hf.1
  transfer [hp.2, hf.2]
  exact fun hp hf => ⟨trivial, hp.smul hf⟩

theorem div (hp : UDeriv p p' t) (hq : UDeriv q q' t) (h : q t ≠ 0) :
    UDeriv (fun t => p t / q t) ((p' * q t - p t * q') / q t ^ 2) t := by
  obtain ⟨_, rfl⟩ := hp.1
  obtain ⟨_, rfl⟩ := hq.1
  transfer [hp.2, hq.2, h]
  exact fun hp hq h => ⟨trivial, hp.div hq h⟩

theorem inv (hp : UDeriv p p' t) (h : p t ≠ 0) :
    UDeriv (fun t => (p t)⁻¹) (-p' / p t ^ 2) t := by
  obtain ⟨_, rfl⟩ := hp.1
  transfer [hp.2, h]
  exact fun hp h => ⟨trivial, hp.inv h⟩

theorem pow (hp : UDeriv p p' t) (n : ℕ) :
    UDeriv (fun t => p t ^ n) (n * p t ^ (n - 1) * p') t := by
  obtain ⟨_, rfl⟩ := hp.1
  transfer [hp.2]
  exact fun hp => ⟨trivial, hp.pow _⟩

theorem log (hp : UDeriv p p' t) (h : p t ≠ 0) :
    UDeriv (fun t => log (p t)) (p' / p t) t := by
  obtain ⟨_, rfl⟩ := hp.1
  transfer [hp.2, h]
  exact fun hp h => ⟨trivial, hp.log h⟩

theorem sqrt (hp : UDeriv p p' t) (h : p t ≠ 0) :
    UDeriv (fun t => sqrt (p t)) (p' / (2 * sqrt (p t))) t := by
  obtain ⟨_, rfl⟩ := hp.1
  transfer [hp.2, h]
  exact fun hp h => ⟨trivial, hp.sqrt h⟩

end

end UDeriv

/-! ### Inner products -/

section
variable {d : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace UContinuousAt

variable {f g : Ul X → Ul H}

theorem inn (hf : UContinuousAt f x) (hg : UContinuousAt g x) :
    UContinuousAt (fun x => inn (f x) (g x)) x := by
  obtain ⟨_, rfl⟩ := hf.1
  obtain ⟨_, rfl⟩ := hg.1
  transfer [hf.2, hg.2]
  exact fun hf hg => ⟨trivial, hf.inner hg⟩

end UContinuousAt

namespace UDeriv

variable {f g : Ul ℝ → Ul H} {f' g' : Ul H}

omit [World] in
private theorem norm_deriv {f : ℝ → H} {v : H} {t : ℝ}
    (hf : HasDerivAt f v t) (h : f t ≠ 0) :
    HasDerivAt (fun t => ‖f t‖) (inner ℝ (f t) v / ‖f t‖) t := by
  simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero' ℝ)]
    using hf.norm_sq.sqrt (pow_ne_zero _ (norm_ne_zero_iff.mpr h))

theorem un (hf : UDeriv f f' t) (h : f t ≠ 0) :
    UDeriv (fun t => un (f t)) (inn (f t) f' / Ul.un (f t)) t := by
  obtain ⟨_, rfl⟩ := hf.1
  transfer [hf.2, h]
  exact fun hf h => ⟨trivial, norm_deriv hf h⟩

theorem un_sq (hf : UDeriv f f' t) :
    UDeriv (fun t => Ul.un (f t) ^ 2) (2 * inn (f t) f') t := by
  obtain ⟨_, rfl⟩ := hf.1
  transfer [hf.2]
  exact fun hf => ⟨trivial, hf.norm_sq⟩

theorem inn (hf : UDeriv f f' t) (hg : UDeriv g g' t) :
    UDeriv (fun t => inn (f t) (g t)) (inn (f t) g' + inn f' (g t)) t := by
  obtain ⟨_, rfl⟩ := hf.1
  obtain ⟨_, rfl⟩ := hg.1
  transfer [hf.2, hg.2]
  exact fun hf hg => ⟨trivial, hf.inner ℝ hg⟩

end UDeriv

theorem UContinuousAt.uwedge {f g : Ul X → Ul (V d)}
    (hf : UContinuousAt f x) (hg : UContinuousAt g x) :
    UContinuousAt (fun t => uwedge (f t) (g t)) x := by
  obtain ⟨_, rfl⟩ := hf.1
  obtain ⟨_, rfl⟩ := hg.1
  transfer [hf.2, hg.2]
  exact fun hf hg => ⟨trivial, (wedge.continuous.continuousAt.comp hf).clm_apply hg⟩

theorem UDeriv.uwedge {f g : Ul ℝ → Ul (V d)} {f' g' : Ul (V d)}
    (hf : UDeriv f f' t) (hg : UDeriv g g' t) :
    UDeriv (fun t => uwedge (f t) (g t)) (uwedge (f t) g' + uwedge f' (g t)) t := by
  obtain ⟨_, rfl⟩ := hf.1
  obtain ⟨_, rfl⟩ := hg.1
  transfer [hf.2, hg.2]
  exact fun hf hg => ⟨trivial, ContinuousLinearMap.hasDerivAt_of_bilinear
    (B := wedge) (fun _ => hf) (fun _ => hg)⟩

end

/-! ### Extrema and fences -/

omit [World] in
private theorem first_eq {α : Type*} [TopologicalSpace α]
    [ConditionallyCompleteLinearOrder α] [OrderTopology α] [DenselyOrdered α]
    {a b : α} {f g : α → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (ha : f a ≤ g a) (hb : g b ≤ f b) :
    ∃ c ∈ Icc a b, f c = g c ∧ ∀ t ∈ Ico a c, f t < g t := by
  obtain ⟨c, ⟨hc, hgc⟩, hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le hg hf)
      (fun _ h => h.1)).exists_isLeast ⟨b, right_mem_Icc.mpr hab, hb⟩
  have sub := Icc_subset_Icc (le_refl a) hc.2
  refine ⟨c, hc, ?_, fun t ht => lt_of_not_ge fun h =>
    ht.2.not_ge (hmin ⟨sub ⟨ht.1, ht.2.le⟩, h⟩)⟩
  obtain ⟨d, hd, he⟩ := isPreconnected_Icc.intermediate_value₂
    (left_mem_Icc.mpr hc.1) (right_mem_Icc.mpr hc.1) (hf.mono sub) (hg.mono sub) ha hgc
  exact (hd.2.antisymm (hmin ⟨sub hd, he.ge⟩)) ▸ he

omit [World] in
private theorem last_eq {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, ContinuousAt f t) (hg : ∀ t ∈ Icc a b, ContinuousAt g t)
    (ha : g a ≤ f a) (hb : f b ≤ g b) :
    ∃ c ∈ Icc a b, f c = g c ∧ ∀ t ∈ Ioc c b, f t < g t := by
  obtain ⟨c, hc, he, h⟩ := first_eq (α := ℝᵒᵈ) (a := b) (b := a) (f := f) (g := g) hab
    (fun t ht => (hf t ⟨ht.2, ht.1⟩).continuousWithinAt)
    (fun t ht => (hg t ⟨ht.2, ht.1⟩).continuousWithinAt) hb ha
  exact ⟨c, ⟨hc.2, hc.1⟩, he, fun t ht => h t ⟨ht.2, ht.1⟩⟩

section
variable {f g : Ul ℝ → Ul ℝ}

/-- First equality (intermediate value theorem). -/
theorem ufirst (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, UContinuousAt f t)
    (hg : ∀ t ∈ Icc a b, UContinuousAt g t)
    (ha : f a ≤ g a) (hb : g b ≤ f b) :
    ∃ c ∈ Icc a b, f c = g c ∧ ∀ t ∈ Ico a c, f t < g t := by
  obtain ⟨_, rfl⟩ := (hf _ (left_mem_Icc.mpr hab)).1
  obtain ⟨_, rfl⟩ := (hg _ (left_mem_Icc.mpr hab)).1
  transfer [hab, hf, hg, ha, hb]
  exact fun hab hf hg ha hb => first_eq hab
    (fun x hx => (hf x hx).2.continuousWithinAt)
    (fun x hx => (hg x hx).2.continuousWithinAt) ha hb

/-- Last equality. -/
theorem ulast (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, UContinuousAt f t)
    (hg : ∀ t ∈ Icc a b, UContinuousAt g t)
    (ha : g a ≤ f a) (hb : f b ≤ g b) :
    ∃ c ∈ Icc a b, f c = g c ∧ ∀ t ∈ Ioc c b, f t < g t := by
  obtain ⟨_, rfl⟩ := (hf _ (left_mem_Icc.mpr hab)).1
  obtain ⟨_, rfl⟩ := (hg _ (left_mem_Icc.mpr hab)).1
  transfer [hab, hf, hg, ha, hb]
  exact fun hab hf hg ha hb => last_eq hab
    (fun x hx => (hf x hx).2) (fun x hx => (hg x hx).2) ha hb

theorem umaxOn (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, UContinuousAt f t) :
    ∃ c ∈ Icc a b, ∀ t ∈ Icc a b, f t ≤ f c := by
  obtain ⟨_, rfl⟩ := (hf _ (left_mem_Icc.mpr hab)).1
  transfer [hab, hf]
  intro hab hf
  obtain ⟨c, hc, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (fun x hx => (hf x hx).2.continuousWithinAt)
  exact ⟨c, hc, fun _ hx => h hx⟩

theorem uminOn (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, UContinuousAt f t) :
    ∃ c ∈ Icc a b, ∀ t ∈ Icc a b, f c ≤ f t := by
  obtain ⟨c, hc, h⟩ := umaxOn hab fun t ht => (hf t ht).neg
  exact ⟨c, hc, fun t ht => neg_le_neg_iff.mp (h t ht)⟩

end

/-- Crossing behavior of a predicate `p` in terms of a stricter predicate `q`, on `[a, b]`.
Composes for conjunctions of continuous inequalities. Useful for bootstrapping: given
a starting point and an improvement step pattern, `p` remains true. -/
def Fence (a b : Ul ℝ) (p q : Ul ℝ → Prop) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, p x → ¬ p y →
  ∃ z ∈ uIcc x y, (∀ t ∈ uIcc x z, p t) ∧ ¬ q z

namespace Fence

theorem le {f g : Ul ℝ → Ul ℝ}
    (hf : ∀ t ∈ Icc a b, UContinuousAt f t)
    (hg : ∀ t ∈ Icc a b, UContinuousAt g t) :
    Fence a b (fun t => f t ≤ g t) (fun t => f t < g t) := by
  intro x hx y hy h₁ h₂
  rcases le_total x y with h | h
  · rw [uIcc_of_le h]
    have sub := Icc_subset_Icc hx.1 hy.2
    obtain ⟨z, hz, e, hz'⟩ := ufirst h (fun t ht => hf t (sub ht))
      (fun t ht => hg t (sub ht)) h₁ (le_of_not_ge h₂)
    refine ⟨z, hz, ?_, e.ge.not_gt⟩
    rw [uIcc_of_le hz.1]
    intro t ht
    rcases ht.2.eq_or_lt with rfl | h
    · exact e.le
    · exact (hz' t ⟨ht.1, h⟩).le
  · rw [uIcc_of_ge h]
    have sub := Icc_subset_Icc hy.1 hx.2
    obtain ⟨z, hz, e, hz'⟩ := ulast h (fun t ht => hf t (sub ht))
      (fun t ht => hg t (sub ht)) (le_of_not_ge h₂) h₁
    refine ⟨z, hz, ?_, e.ge.not_gt⟩
    rw [uIcc_of_ge hz.2]
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · exact e.le
    · exact (hz' t ⟨h, ht.2⟩).le

variable {p q p' q' : Ul ℝ → Prop}

/-- Obtain an initial segment through the endpoint or to the failure of the
stricter predicate. -/
theorem cut (h : Fence a b p q) {x y : Ul ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hp : p x) : ∃ z ∈ uIcc x y, (∀ t ∈ uIcc x z, p t) ∧ (q z → z = y) := by
  by_cases h' : ∀ t ∈ uIcc x y, p t
  · exact ⟨y, right_mem_uIcc, h', fun _ => rfl⟩
  obtain ⟨t, ht⟩ := not_forall.mp h'
  obtain ⟨ht, hn⟩ := Classical.not_imp.mp ht
  obtain ⟨z, hz, hp, hq⟩ := h x hx t (uIcc_subset_Icc hx hy ht) hp hn
  exact ⟨z, uIcc_subset_uIcc left_mem_uIcc ht hz, hp, fun h => (hq h).elim⟩

theorem and (h : Fence a b p q) (h' : Fence a b p' q') :
    Fence a b (fun t => p t ∧ p' t) (fun t => q t ∧ q' t) := by
  intro x hx y hy hp hn
  obtain ⟨z, hz, hp₁, hq₁⟩ := h.cut hx hy hp.1
  obtain ⟨w, hw, hp₂, hq₂⟩ := h'.cut hx (uIcc_subset_Icc hx hy hz) hp.2
  refine ⟨w, uIcc_subset_uIcc left_mem_uIcc hz hw, fun t ht =>
    ⟨hp₁ t (uIcc_subset_uIcc left_mem_uIcc hw ht), hp₂ t ht⟩, fun h => ?_⟩
  obtain rfl := hq₂ h.2
  obtain rfl := hq₁ h.1
  exact hn ⟨hp₁ _ right_mem_uIcc, hp₂ _ right_mem_uIcc⟩

theorem all {ι : Sort*} [Finite ι] {p q : ι → Ul ℝ → Prop}
    (h : ∀ i, Fence a b (p i) (q i)) :
    Fence a b (fun t => ∀ i, p i t) (fun t => ∀ i, q i t) := by
  have aux (n : ℕ) (e : Fin n → ι) :
      Fence a b (fun t => ∀ i, p (e i) t) (fun t => ∀ i, q (e i) t) := by
    induction n with
    | zero => exact fun _ _ _ _ _ hn => (hn (fun i => Fin.elim0 i)).elim
    | succ n ih =>
      simp only [Fin.forall_fin_succ]
      exact and (h _) (ih (fun i => e i.succ))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  simp only [e.forall_congr_left]
  exact aux n e.symm

theorem stop (h : Fence a b p q) (hab : a ≤ b) (ha : p a) :
    ∃ z ∈ Icc a b, (∀ t ∈ Icc a z, p t) ∧ (q z → z = b) := by
  obtain ⟨z, hz, hp, hq⟩ := h.cut (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) ha
  rw [uIcc_of_le hab] at hz
  rw [uIcc_of_le hz.1] at hp
  exact ⟨z, hz, hp, hq⟩

theorem stop_rev (h : Fence a b p q) (hab : a ≤ b) (hb : p b) :
    ∃ z ∈ Icc a b, (∀ t ∈ Icc z b, p t) ∧ (q z → z = a) := by
  obtain ⟨z, hz, hp, hq⟩ := h.cut (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab) hb
  rw [uIcc_of_ge hab] at hz
  rw [uIcc_of_ge hz.2] at hp
  exact ⟨z, hz, hp, hq⟩

theorem bootstrap (h : Fence a b p q) (ha : p a)
    (improve : ∀ z ∈ Icc a b, (∀ t ∈ Icc a z, p t) → q z) :
    ∀ t ∈ Icc a b, p t := by
  intro t ht
  obtain ⟨z, hz, hp, hq⟩ := h.stop (ht.1.trans ht.2) ha
  obtain rfl := hq (improve z hz hp)
  exact hp t ht

theorem bootstrap_rev (h : Fence a b p q) (hb : p b)
    (improve : ∀ z ∈ Icc a b, (∀ t ∈ Icc z b, p t) → q z) :
    ∀ t ∈ Icc a b, p t := by
  intro t ht
  obtain ⟨z, hz, hp, hq⟩ := h.stop_rev (ht.1.trans ht.2) hb
  obtain rfl := hq (improve z hz hp)
  exact hp t ht

end Fence

/-! ### Mean-value estimates -/

omit [World] in
private theorem meanReal (f g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∃ t ∈ Icc a b, ∀ v r, HasDerivAt f v t → HasDerivAt g r t →
      (f b - f a) * r = (g b - g a) * v := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨a, left_mem_Icc.mpr le_rfl, fun _ _ _ _ => by rw [sub_self, sub_self, zero_mul, zero_mul]⟩
  by_contra! h
  have d (t) (ht : t ∈ Icc a b) : HasDerivAt f (deriv f t) t ∧ HasDerivAt g (deriv g t) t := by
    obtain ⟨_, _, hf, hg, _⟩ := h t ht
    rw [hf.deriv, hg.deriv]
    exact ⟨hf, hg⟩
  obtain ⟨t, ht, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (deriv f) hab
    (fun x hx => (d x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (d x (Ioo_subset_Icc_self hx)).1)
    g (deriv g) (fun x hx => (d x hx).2.continuousAt.continuousWithinAt)
    (fun x hx => (d x (Ioo_subset_Icc_self hx)).2)
  obtain ⟨_, _, hf, hg, ne⟩ := h t (Ioo_subset_Icc_self ht)
  rw [hf.deriv, hg.deriv] at e
  exact ne e.symm

variable [NormedSpace ℝ E]

omit [World] in
private theorem meanNorm (f : ℝ → E) (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∃ t ∈ Icc a b, ∀ v r, HasDerivAt f v t → HasDerivAt g r t →
      ‖f b - f a‖ * |r| ≤ |g b - g a| * ‖v‖ := by
  obtain ⟨L, hL, e⟩ := exists_dual_vector'' ℝ (f b - f a)
  obtain ⟨t, ht, h⟩ := meanReal (fun s => L (f s)) g hab
  refine ⟨t, ht, fun v r hf hg => ?_⟩
  have m := h (L v) r (L.hasFDerivAt.comp_hasDerivAt t hf) hg
  change (L (f b) - L (f a)) * _ = _ at m
  change L _ = ‖_‖ at e
  rw [← map_sub, e] at m
  rw [← abs_norm (f b - f a), ← abs_mul, m, abs_mul]
  exact mul_le_mul_of_nonneg_left ((L.le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)) (abs_nonneg _)

/-- Cauchy mean-value estimate for a vector `f` and scalar `g`. No hypotheses on either:
the conclusion is vacuous at `t` lacking one of the derivatives. To use, obtain this single
sample time, then compute derivatives there and estimate them. Choose `g` with nowhere vanishing
derivative to get useful estimates. -/
theorem umvt (f : Ul ℝ → Ul E) (g : Ul ℝ → Ul ℝ) (hab : a ≤ b) :
    ∃ t ∈ Icc a b, ∀ ⦃v r⦄, UDeriv f v t → UDeriv g r t →
      un (f b - f a) * |r| ≤ |g b - g a| * un v := by
  by_cases h : Internal f ∧ Internal g
  · obtain ⟨⟨f, rfl⟩, ⟨g, rfl⟩⟩ := h
    transfer [hab]
    rename_i i
    intro hab
    obtain ⟨t, ht, h⟩ := meanNorm (f.rep i) (g.rep i) hab
    exact ⟨t, ht, fun v r hf hg => h v r hf.2 hg.2⟩
  · exact ⟨a, left_mem_Icc.mpr hab, fun _ _ hf hg => (h ⟨hf.1, hg.1⟩).elim⟩

theorem umvt_id (f : Ul ℝ → Ul E) (hab : a ≤ b) :
    ∃ t ∈ Icc a b, ∀ ⦃v⦄, UDeriv f v t →
      un (f b - f a) ≤ (b - a) * un v := by
  obtain ⟨t, ht, h⟩ := umvt f (fun t => t) hab
  refine ⟨t, ht, fun v hf => ?_⟩
  simpa only [abs_of_nonneg zero_le_one, mul_one, abs_of_nonneg (sub_nonneg.mpr hab)] using
    h hf UDeriv.id

theorem umvt_sub (f : Ul ℝ → Ul E) (w : Ul E) {a b : Ul ℝ} (hab : a ≤ b) :
    ∃ t ∈ Icc a b, ∀ ⦃v⦄, UDeriv f v t →
      un (f b - f a - (b - a) • w) ≤ (b - a) * un (v - w) := by
  obtain ⟨t, ht, h⟩ := umvt_id (fun t => f t - t • w) hab
  refine ⟨t, ht, fun _ hd => ?_⟩
  rw [sub_smul, sub_sub_sub_comm]
  simpa only [one_smul] using h (hd.sub (UDeriv.id.smul_const w))

theorem umvt_real_ratio (f g : Ul ℝ → Ul ℝ) (hab : a ≤ b) :
    ∃ t ∈ Icc a b, ∀ ⦃v r⦄, UDeriv f v t → UDeriv g r t →
      (f b - f a) * r = (g b - g a) * v := by
  by_cases h : Internal f ∧ Internal g
  · obtain ⟨⟨f, rfl⟩, ⟨g, rfl⟩⟩ := h
    transfer [hab]
    rename_i i
    intro hab
    obtain ⟨t, ht, h⟩ := meanReal (f.rep i) (g.rep i) hab
    exact ⟨t, ht, fun v r hf hg => h v r hf.2 hg.2⟩
  · exact ⟨a, left_mem_Icc.mpr hab, fun _ _ hf hg => (h ⟨hf.1, hg.1⟩).elim⟩

theorem umvt_real (f : Ul ℝ → Ul ℝ) (hab : a ≤ b) :
    ∃ t ∈ Icc a b, ∀ ⦃v⦄, UDeriv f v t → f b - f a = (b - a) * v := by
  obtain ⟨t, ht, h⟩ := umvt_real_ratio f (fun t => t) hab
  exact ⟨t, ht, fun _ hf => (mul_one _).symm.trans (h hf UDeriv.id)⟩

theorem ule_of_deriv {f : Ul ℝ → Ul ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ v, UDeriv f v t ∧ 0 ≤ v) :
    f a ≤ f b := by
  obtain ⟨t, ht, e⟩ := umvt_real f hab
  obtain ⟨v, hv, hv'⟩ := h t ht
  rw [← sub_nonneg, e hv]
  exact mul_nonneg (sub_nonneg.mpr hab) hv'

end OAI.MathematicalPhysics.NewtonianGravity

/-! ### Large scales and logs -/

namespace OAI.MathematicalPhysics.NewtonianGravity.One
open Ul Filter
open scoped Gauge

scoped notation:50 x " ≼₀ " y:50 => x ≼⟦⊥⟧ y
scoped notation:50 x " ≺₀ " y:50 => x ≺⟦⊥⟧ y
scoped notation:50 x " ≍₀ " y:50 => x ≍⟦⊥⟧ y

variable [World]

/-- Positive unlimited quantity. -/
theorem exists_unlimited : ∃ x : Ul ℝ, 0 < x ∧ 1 ≺₀ x := by
  obtain ⟨n, hn⟩ := World.countIncomp
  let x := seq fun i => (n i : ℝ)
  have big (k : ℕ) : (k : Ul ℝ) < x :=
    Filter.Germ.coe_lt.mpr ((hn.eventually (eventually_gt_atTop k)).mono
      fun _ => Nat.cast_lt.mpr)
  refine ⟨x, Nat.cast_zero (R := Ul ℝ) ▸ big 0, fun h => ?_⟩
  obtain ⟨k, hk⟩ := Gauge.bot_le_iff.mp h
  rw [abs_one, mul_one] at hk
  exact (big k).not_ge ((le_abs_self x).trans hk)

end OAI.MathematicalPhysics.NewtonianGravity.One

namespace OAI.MathematicalPhysics.NewtonianGravity.Ul
open scoped Gauge OAI.MathematicalPhysics.NewtonianGravity.One

variable [World]

lemma log_nn {x : Ul ℝ} (hp : 1 ≤ x) : 0 ≤ log x := by transfer [hp]; exact Real.log_nonneg

lemma log_inf {x : Ul ℝ} (h : 0 < x ∧ 1 ≺₀ x) :
    0 < log x ∧ 1 ≺₀ log x := by
  have hi (n : ℕ) : std (n : ℝ) < log x := by
    have e : std (Real.exp (n : ℝ)) < x := by trop [h]
    transfer [e, h.1]
    exact fun e pos => (Real.lt_log_iff_exp_lt pos).mpr e
  have hi (n : ℕ) : (n : Ul ℝ) < log x := by transfer [hi n]; exact id
  refine ⟨by simpa using hi 0, fun bad => ?_⟩
  obtain ⟨n, hn⟩ := Gauge.bot_le_iff.mp bad
  rw [abs_one, mul_one] at hn
  exact (hi n).not_ge ((le_abs_self _).trans hn)

lemma log_pow_bound {x : Ul ℝ} (hp : 1 ≤ x) (n : ℕ) : log x ^ n ≼₀ x := by
  refine Gauge.bot_le_iff.mpr ⟨n.factorial, ?_⟩
  rw [abs_of_nonneg (pow_nonneg (log_nn hp) n), abs_of_pos (zero_lt_one.trans_le hp)]
  transfer [hp]
  intro hp
  have h := Real.pow_div_factorial_le_exp _ (Real.log_nonneg hp) n
  rwa [Real.exp_log (zero_lt_one.trans_le hp), div_le_iff₀' (by positivity)] at h

lemma log_ratio_bound {x y : Ul ℝ} {n : ℕ} (hx : 1 ≤ x)
    (hy : 0 < y ∧ 1 ≺₀ y) (bound : x ≼₀ y ^ n) : log x ≼₀ log y := by
  have le : x ≤ y ^ (n + 1) := by
    have p := pow_pos hy.1 n
    rw [pow_succ]
    trop [hy, p, bound]
  have ratio : log x ≤ std (↑(n + 1 : ℕ) : ℝ) * log y := by
    transfer [hx, le]
    intro hx le
    exact (Real.log_le_log (zero_lt_one.trans_le hx) le).trans_eq (Real.log_pow _ _)
  trop [log_nn hx, ratio]

/-- Gauge ignoring subexponential factors at unlimited positive height `h`. -/
abbrev fog (h : Ul ℝ) := (Gauge.Scale.ofHeight h).gauge

theorem exp_large {h : Ul ℝ} (hp : 0 < h) (hi : 1 ≺₀ h) :
    1 ≺⟦fog h⟧ exp h := by
  have eq : exp h = Gauge.Scale.ofHeight h (-1) := by
    rw [Gauge.Scale.ofHeight_apply]
    transfer
    rw [Rat.cast_neg, Rat.cast_one, neg_mul_neg, mul_one]
  have lt := (Gauge.Scale.ofHeight_small hp hi).lt
    (neg_lt_zero.mpr (zero_lt_one' ℚ))
  rw [Gauge.Scale.zero] at lt
  rw [eq]
  exact lt

theorem fog_log {x : Ul ℝ} (h : 0 < x ∧ 1 ≺₀ x) : 1 ≺⟦fog (log x)⟧ x := by
  obtain ⟨p, i⟩ := log_inf h
  have e : exp (log x) = x := by transfer [h.1]; exact Real.exp_log
  simpa only [e] using exp_large p i

end OAI.MathematicalPhysics.NewtonianGravity.Ul

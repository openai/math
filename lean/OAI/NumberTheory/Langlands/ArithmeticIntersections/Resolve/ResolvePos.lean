module

public import OAI.NumberTheory.Langlands.UnitaryDualUnit
public import OAI.MeasureTheory.Langlands.HaarProb
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.URep.URepBasic
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Variational argument on finitely many modes

Finite analogue of the minimization argument of P1 modes:resolvent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Resolve

open MeasureTheory.Langlands
open Complex
open _root_.MeasureTheory Filter
open scoped ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma ci {E : Type*} [NormedAddCommGroup E] {f : G → E} (hf : Continuous f) :
    Integrable f (haarProb G) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Real character coefficient. -/
def cf (ρ : UDual G) : C(G,ℝ) →+ ℝ where
  toFun f := ∫ x, (ρ.char x).re * f x ∂haarProb G
  map_zero' := by simp
  map_add' f g := by
    have hc : Continuous (fun x => (ρ.char x).re) :=
      continuous_re.comp ρ.urep.continuous_char
    simp only [ContinuousMap.add_apply, mul_add]
    exact integral_add (ci (hc.mul f.continuous)) (ci (hc.mul g.continuous))

/-- Synthesis formula on finite modes. -/
def Expansion (s : Finset (UDual G)) (f : C(G,ℝ)) : Prop :=
  ∀ x, (f x : ℂ) = ∑ ρ ∈ s, cf ρ f * ρ.char x

/-- Finite-mode quadratic form. -/
def form (D : UDual G → ℝ) (s : Finset (UDual G)) (f : C(G,ℝ)) : ℝ :=
  ∑ ρ ∈ s, D ρ * (cf ρ f)^2

/-- Markov contraction on polynomials. -/
def Contracts (D : UDual G → ℝ) : Prop :=
  ∀ s, 1 ∈ s → ∀ f, Expansion s f → form D s |f| ≤ form D s f

lemma cf_one (f : C(G,ℝ)) : cf 1 f = ∫ x, f x ∂haarProb G := by simp [cf]

variable {s : Finset (UDual G)} {f g : C(G,ℝ)} {D : UDual G → ℝ}

lemma cf_eq (ρ : UDual G) (f : C(G,ℝ)) :
    cf ρ f = (∫ x, f x * conj (ρ.char x) ∂haarProb G).re := by
  have hi : Integrable (fun x => f x * conj (ρ.char x)) (haarProb G) :=
    ci ((continuous_ofReal.comp f.continuous).mul
      (continuous_conj.comp ρ.urep.continuous_char))
  refine Eq.trans ?_ (integral_re hi)
  change _ = ∫ x, (f x * conj (ρ.char x)).re ∂haarProb G
  simp [cf,mul_comm]

lemma cf_of_expansion (c : UDual G → ℝ)
    (h : ∀ x, (f x : ℂ) = ∑ ρ ∈ s, c ρ * ρ.char x)
    {ρ} (hρ : ρ ∈ s) : cf ρ f = c ρ := by
  classical
  rw [cf_eq]
  simp_rw [h, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp [integral_const_mul, UDual.char_orthonormal, hρ]
  · intro σ _
    exact ci (continuous_const.mul (σ.urep.continuous_char.mul
      (continuous_conj.comp ρ.urep.continuous_char)))

lemma expansion_of (c : UDual G → ℝ)
    (h : ∀ x, (f x : ℂ) = ∑ ρ ∈ s, c ρ * ρ.char x) : Expansion s f := by
  intro x
  rw [h]
  exact Finset.sum_congr rfl fun _ hi => by rw [cf_of_expansion c h hi]

lemma expansion_const (h : 1 ∈ s) (a : ℝ) :
    Expansion s (ContinuousMap.const _ a) := by
  classical
  exact expansion_of (fun ρ => if ρ = 1 then a else 0) (by simp [apply_ite ofReal,h])

lemma Expansion.add (hf : Expansion s f) (hg : Expansion s g) : Expansion s (f + g) := by
  intro x
  rw [ContinuousMap.add_apply, ofReal_add,hf x,hg x]
  simp [add_mul,Finset.sum_add_distrib]

lemma Expansion.sub (hf : Expansion s f) (hg : Expansion s g) : Expansion s (f - g) := by
  intro x
  rw [ContinuousMap.sub_apply, ofReal_sub,hf x,hg x]
  simp [sub_mul,Finset.sum_sub_distrib]

lemma Expansion.pairing (hf : Expansion s f) (g : C(G,ℝ)) :
    (∫ x, f x * g x ∂haarProb G) = ∑ ρ ∈ s, cf ρ f * cf ρ g := by
  have h x : f x = ∑ ρ ∈ s, cf ρ f * (ρ.char x).re := by
    simpa using congrArg re (hf x)
  simp_rw [h, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    rfl
  · exact fun ρ _ => ci (continuous_const.mul
      ((continuous_re.comp ρ.urep.continuous_char).mul g.continuous))

lemma form_parallelogram (D : UDual G → ℝ) (s) (f g) :
    form D s (f+g) + form D s (f-g) = 2*(form D s f + form D s g) := by
  unfold form
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_add,map_sub]; ring

private lemma cf_sq_le (v : C(G,ℝ)) :
    (cf 1 v)^2 ≤ ∫ x, v x ^ 2 ∂haarProb G := by
  let c := cf 1 v
  have h : (∫ x, 2*c*v x - c^2 ∂haarProb G) ≤ ∫ x, v x ^ 2 ∂haarProb G :=
    integral_mono (ci (by fun_prop)) (ci (by fun_prop))
      (fun x => by dsimp; linarith [sq_nonneg (v x - c)])
  rw [integral_sub (ci (by fun_prop)) (integrable_const _),
    integral_const_mul, ← cf_one, integral_const] at h
  rw [probReal_univ,one_smul] at h
  exact le_trans (by unfold c; exact le_of_eq (by ring)) h

private lemma form_coercive (h : 1 ∈ s) (hn : ∀ ρ, ρ ≠ 1 → 0 ≤ D ρ)
    (v : C(G,ℝ)) :
    -|D 1| * (∫ x, v x ^ 2 ∂haarProb G) ≤ form D s v := by
  classical
  rw [form, ← Finset.add_sum_erase _ _ h]
  apply le_add_of_le_of_nonneg
  · exact (mul_le_mul_of_nonpos_left (cf_sq_le v) (neg_nonpos.mpr (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (neg_abs_le _) (sq_nonneg _))
  · exact Finset.sum_nonneg fun ρ hρ =>
      mul_nonneg (hn _ (Finset.mem_erase.mp hρ).1) (sq_nonneg _)

variable {a b : ℝ}

private lemma stationary (hf : Expansion s f) (hg : Expansion s g)
    (h : ∀ ρ ∈ s, (a+D ρ)*cf ρ g = b * cf ρ f)
    (v : C(G,ℝ)) :
    form D s (g+v) = form D s g + form D s v +
      2 * (b * (∫ x, f x * v x ∂haarProb G) - a * ∫ x, g x * v x ∂haarProb G) := by
  rw [hf.pairing, hg.pairing, form, form, form,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ hρ => by
    rw [map_add,← mul_assoc b,← h ρ hρ]
    ring

lemma Contracts.positive (hc : Contracts D) (hn : ∀ ρ, ρ ≠ 1 → 0 ≤ D ρ)
    (ha : |D 1| < a) (hb : 0 ≤ b) (hs : 1 ∈ s)
    (hf : Expansion s f) (hp : 0 ≤ f) (hg : Expansion s g)
    (h : ∀ ρ ∈ s, (a+D ρ)*cf ρ g = b * cf ρ f) : 0 ≤ g := by
  let v := |g| - g
  have nv : 0 ≤ v := sub_nonneg.mpr (le_abs_self g)
  let t := ∫ x, v x ^ 2 ∂haarProb G
  have eq : -2 * (∫ x, g x * v x ∂haarProb G) = t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    change -2 * (g x * v x) = v x ^ 2
    simp only [v, ContinuousMap.sub_apply, ContinuousMap.abs_apply]
    linarith [sq_abs (g x)]
  intro x
  by_contra! hx
  have ne : v x ≠ 0 := (sub_pos.mpr (lt_of_lt_of_le hx (abs_nonneg _))).ne'
  have ht : 0 < t := integral_pos_of_integrable_nonneg_nonzero (by fun_prop)
    (ci (by fun_prop)) (fun x => sq_nonneg _) (pow_ne_zero _ ne)
  have c : -|D 1| * t ≤ form D s v := form_coercive hs hn v
  have m := mul_nonneg hb (show 0 ≤ ∫ x, f x * v x ∂haarProb G from
    integral_nonneg fun x => mul_nonneg (hp x) (nv x))
  have k : form D s (g+v) ≤ form D s g := by
    rw [show g+v = |g| by unfold v; abel]
    exact hc s hs g hg
  rw [stationary hf hg h] at k
  linarith only [k,m,c,mul_lt_mul_of_pos_right ha ht, congrArg (a * ·) eq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Resolve

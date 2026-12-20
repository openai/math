module

public import OAI.NumberTheory.BSD.C11.D.Surface.Core
public import OAI.NumberTheory.BSD.C11.D.Surface.Variation
public import OAI.NumberTheory.BSD.C11.D.Surface.Layer
public import OAI.NumberTheory.BSD.C11.D.Surface.Steps
public import OAI.NumberTheory.ShaFiniteness.Flags.Spread
public import OAI.NumberTheory.BSD.C11.D.Random.Sites

/-!
# Integrating the two estimates

This file defines bookkeeping terms and states conditions `PlateBound`
on the sweep step values expressing both surface estimates.
For one test, we give the final real inequality from these conditions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
namespace OAI.NumberTheory.BSD.C11.D.Surface

open MeasureTheory Filter
open scoped NNReal Topology

variable {ι X : Type} [Fintype ι] [AddCommGroup X]
variable {L : Type*} [RankLat L]

/-- Charges on directions `y + r i • x`. -/
structure Pack (ι : Type) (L : Type*) where
  w : ι → ℝ
  nonneg : ∀ i, 0 ≤ w i
  r : ι → ℤ
  U : ι → L

namespace Pack

variable (p : Pack ι L)

/-- Limiting total pair term. -/
def cross : ℝ :=
  (∑ i, ∑ j, p.w i * p.w j * ((p.r i : ℝ) - p.r j)^2 * len (p.U i ⊓ p.U j)) / 2

/-- Limiting total single term at width B. -/
def singles (d : X → Degree L) (x y : X) (B : ℕ) : ℝ :=
  ∑ i, p.w i * single d x y B (p.r i) (p.U i)

/-- Limiting total lower estimate. -/
def lower (d : X → Degree L) (e : X → X → ℝ) (x y : X) (B : ℕ) : ℝ :=
  base d e x y B + p.singles d x y B + p.cross

/-- Vertical cost in addition to residual. -/
def cost (Y : L) : ℝ :=
  ∑ i, p.w i * (p.r i : ℝ)^2 * len (Y ⊓ p.U i)

/-- Vertical cost layer integral. -/
def rebate (P : F L) : ℝ :=
  ∑ i, p.w i * (p.r i : ℝ)^2 * pair P (indic (p.U i))

/-- Limiting bound per vertical step, at optimizer cut. -/
def profile (score : L → ℝ) (B : ℕ) (Y : L) : ℝ :=
  score Y + B * len Y + p.cost Y

/-- Target lower bound on test spread. -/
def target (d : X → Degree L) (e : X → X → ℝ) (x y : X) (P : F L) : ℝ :=
  e x y + (∑ i, p.w i * (d (y + p.r i • x)).d (p.U i)) + p.cross - p.rebate P

private lemma layer_profile (P : F L) (B : ℕ) (score : L → ℝ)
    (h : Integrable (layer score P)) :
    Integrable (layer (p.profile score B) P) ∧
      (∫ t, layer (p.profile score B) P t) = spread score P + B * len P + p.rebate P := by
  let paid i t := p.w i * (p.r i : ℝ)^2 *
    layer (fun U => pair (indic U) (indic (p.U i))) P t
  have hi i : Integrable (paid i) := (integrable_layer_pair ..).const_mul _
  have hs := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hl : Integrable (layer len P) := by
    have e : len = fun U : L => pair (indic U) (indic ⊤) := funext fun U => by
      rw [indic, indic, pair_ind, inf_top_eq]
    rw [e]
    exact integrable_layer_pair ..
  have e : layer (p.profile score B) P = fun t =>
      layer score P t + B * layer len P t + ∑ i, paid i t := by
    funext t
    simp only [layer, profile, cost, paid, indic, pair_ind]
    split
    · simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    · simp
  rw [e]
  refine ⟨(h.add (hl.const_mul _)).add hs, ?_⟩
  rw [integral_add _ hs, integral_add h (hl.const_mul _),
    integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  · have len_eq : (∫ t, layer len P t) = len P := spread_len P
    simp only [len_eq, paid, integral_const_mul, indic, integral_layer_pair]
    rfl
  exact h.add (hl.const_mul _)

private lemma lower_eq (d : X → Degree L) (e : X → X → ℝ) (x y : X)
    (P : F L) (hlen : len P = (d x).d ⊤ + ∑ i, p.w i * len (p.U i))
    (score : L → ℝ) (ht : score ⊤ = (d y).d ⊤)
    (B : ℕ) :
    p.lower d e x y B =
      p.target d e x y P + B * len P + p.rebate P + B * p.profile score B ⊤ := by
  have h : p.singles d x y B =
      (∑ i, p.w i * (d (y + p.r i • x)).d (p.U i))
      + B * (∑ i, p.w i * len (p.U i)) + B * p.cost ⊤ := by
    simp only [singles, single, cost, top_inf_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [lower, base, h, target, hlen, profile, ht, len_top]
  ring

end Pack

def slice (B : ℕ) : Set ℝ := Set.Ico (-(B : ℝ)) B

def stops (B : ℕ) (m : ℕ+) : ℕ := 2 * B * N m

lemma N_pos (m : ℕ+) : 0 < N m := pow_pos m.2 _

lemma tendsto_N : Tendsto N deep atTop :=
  (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp deep.tendsto_nat

lemma tendsto_N_real : Tendsto (fun m => (N m : ℝ)) deep atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_N

/-- Estimates for surface sweep step values. -/
structure PlateBound (f : ℕ+ → ℕ → ℝ) (B : ℕ) (lower : ℝ) (P : F L)
    (profile : L → ℝ) : Prop where
  uniform : ∃ C, ∀ᶠ m in deep, ∀ k < stops B m, f m k ≤ C
  total : ∀ a < lower, ∀ᶠ m in deep, a ≤ (∑ k ∈ Finset.range (stops B m), f m k) / N m
  pointwise : ∀ᵐ t : ℝ, t ∈ slice B → ∀ a > profile (cut P t),
    ∀ᶠ m in deep, f m (idx B (N m) t) ≤ a

/-- The slice contains all the change of the flag. -/
def Taper (P : F L) (B : ℕ) : Prop :=
  ∀ᵐ t : ℝ, t ∉ slice B → cut P t = if t ≤ 0 then ⊤ else ⊥

/-- Variation bound with a test score, from plate estimates. -/
lemma Pack.target_le (p : Pack ι L)
    (d : X → Degree L) (e : X → X → ℝ) (x y : X)
    (P : F L) (hlen : len P = (d x).d ⊤ + ∑ i, p.w i * len (p.U i))
    (score : L → ℝ) (hb : score ⊥ = 0) (ht : score ⊤ = (d y).d ⊤)
    {K : ℝ≥0} (hlip : LipschitzWith K score)
    (B : ℕ) (htap : Taper P B)
    (f : ℕ+ → ℕ → ℝ) (hf : PlateBound f B (p.lower d e x y B) P (p.profile score B)) :
    p.target d e x y P ≤ spread score P := by
  obtain ⟨C, hC⟩ := hf.uniform
  obtain ⟨hint, he⟩ := p.layer_profile P B score (integrable_layer_lipschitz hlip hb P)
  apply add_le_add_iff_right ((B : ℝ) * len P) |>.mp
  apply add_le_add_iff_right (p.rebate P) |>.mp
  apply add_le_add_iff_right ((B : ℝ) * p.profile score B ⊤) |>.mp
  rw [← he, ← p.lower_eq d e x y P hlen score ht B]
  refine sum_limit_le_integral B N N_pos f C hC _ hf.total _ _ hint ?_ ?_
  · filter_upwards [htap] with t ht' ho
    rw [layer, ht' ho]
    split
    · exact sub_nonneg.mpr le_rfl
    · simp [Pack.profile, hb, Pack.cost]
  · filter_upwards [hf.pointwise] with t ht' hi a ha
    apply ht' hi
    rwa [layer, sub_add_cancel] at ha

end OAI.NumberTheory.BSD.C11.D.Surface

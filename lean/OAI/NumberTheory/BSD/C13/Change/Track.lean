module

public import OAI.NumberTheory.BSD.C13.Frame.Defs
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.AG.Widths.Sq
import OAI.NumberTheory.BSD.AG.Widths.Scale
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Module

/-!
# Width bookkeeping for change of center

A track describes the widths and centers held fixed while we move one marker.
This file is formal geometry and algebra; no Lex modules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C13

open Finset

variable {J : Scope}

/-- Data of a varying marker, all other widths and centers fixed.
Dummy data on that marker too, just for ease of construction. -/
structure Track (S : Split J) where
  i : Axis
  mem : i ∈ S.m
  coeff : Axis → ℚ
  centers : Axis → MarkRow
  hc : S.Positive coeff
  hp : S.Centers centers

namespace Track

variable {S : Split J} (T : Track S)

def coeffAt (a : ℚ) : Axis → ℚ :=
  Function.update T.coeff T.i a

def centersAt (p : MarkRow) : Axis → MarkRow :=
  Function.update T.centers T.i p

theorem positive {a : ℚ} (ha : 0 < a) : S.Positive (T.coeffAt a) := by
  intro i hi
  unfold coeffAt
  rcases eq_or_ne i T.i with rfl | h
  · rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact T.hc i hi

theorem valid {p : MarkRow} (hp : GoodRowIn S.u .E p) : S.Centers (T.centersAt p) := by
  intro i hi
  unfold centersAt
  rcases eq_or_ne i T.i with rfl | h
  · rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact T.hp i hi

def val (a : ℚ) (p : MarkRow) (R : Width) : Width :=
  S.center (T.coeffAt a) (T.centersAt p) + R

def step (a : ℚ) (p : MarkRow) : Width :=
  a • FMat.outer (T.i.row - p)

def base : Width :=
  ∑ j ∈ S.m.erase T.i, T.coeff j • FMat.outer (j.row - T.centers j)

def baseVol : ℝ :=
  ∏ j ∈ S.m.erase T.i, (T.coeff j : ℝ)

theorem val_eq (a p R) : T.val a p R = T.base + T.step a p + R := by
  unfold val Split.center
  rw [← Finset.sum_erase_add _ _ T.mem]
  unfold base step coeffAt centersAt
  rw [Function.update_self, Function.update_self]
  congr 2
  exact sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (ne_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hj)]

theorem vol (a) : S.vol (T.coeffAt a) = T.baseVol * a := by
  unfold Split.vol
  rw [← Finset.prod_erase_mul _ _ T.mem]
  unfold baseVol coeffAt
  rw [Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

theorem val_add (a b p R) : T.val (a + b) p R = T.val a p R + T.step b p := by
  rw [val_eq, val_eq]
  unfold step
  rw [add_smul]
  abel

theorem outer_smul (a : ℚ) (p : MarkRow) :
    FMat.outer (a • p) = a^2 • FMat.outer p := by
  ext i j : 1
  simp only [FMat.outer_apply, FMat.smul_apply, Finsupp.smul_apply, star_smul, star_trivial,
    smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]

theorem outer_neg (p : MarkRow) : FMat.outer (-p) = FMat.outer p := by
  simpa using outer_smul (-1) p

/-- The prev width in a frame. -/
theorem val_prev (n b : ℚ) (c δ : MarkRow) (R : Width) :
    T.val (n*b) (c+δ) R - T.step b (c + n • δ) =
      T.val ((n-1)*b) c (R - ((n-1) * (n*b)) • FMat.outer δ) := by
  rw [val_eq, val_eq]
  unfold step
  rw [← sub_sub _ c δ, ← sub_sub _ c (n • δ), outer_sub _ δ, outer_sub _ (n • δ),
    outer_smul, crossW_smul_right]
  module

/-- The complement width in a frame. -/
theorem val_small (n b : ℚ) (c δ : MarkRow) (R : Width) :
    T.val (n*b) (c+δ) R - (n-1) • T.step b (c + n • δ) =
      T.val b (c + (n*(2-n)) • δ) (R - ((n-1)^3 * (n*b)) • FMat.outer δ) := by
  rw [val_eq, val_eq]
  unfold step
  simp only [← sub_sub, outer_sub, outer_smul, crossW_smul_right]
  module

theorem center_eq_diag {a p} (hp : ∀ i ∈ S.m, p i = 0) :
    S.center a p = S.diag a :=
  sum_congr rfl fun i hi => by rw [hp i hi, sub_zero]

theorem pin (P : (Axis → ℚ) → (Axis → MarkRow) → Prop)
    (base : ∀ a p, S.Positive a → (∀ i ∈ S.m, p i = 0) → P a p)
    (step : ∀ T : Track S,
      (∀ a, 0 < a → P (T.coeffAt a) (T.centersAt 0)) →
      ∀ a p, 0 < a → GoodRowIn S.u .E p → P (T.coeffAt a) (T.centersAt p))
    {a p} (ha : S.Positive a) (hp : S.Centers p) : P a p := by
  suffices h : ∀ s ⊆ S.m, ∀ a p, S.Positive a → S.Centers p →
      (∀ i ∈ S.m, i ∉ s → p i = 0) → P a p from
    h S.m (Subset.refl _) a p ha hp fun _ hm hn => (hn hm).elim
  intro s
  induction s using Finset.induction with
  | empty =>
    exact fun _ a p ha _ hp => base a p ha fun i h => hp i h (notMem_empty i)
  | @insert i s _ ih =>
    intro hs a p ha hp hz
    obtain ⟨hi, hs⟩ := insert_subset_iff.mp hs
    let T : Track S := ⟨i, hi, a, p, ha, hp⟩
    have hv : ∀ u, 0 < u → P (T.coeffAt u) (T.centersAt 0) := fun u hu => by
      apply ih hs _ _ (T.positive hu) (T.valid .zero)
      intro j hm hj
      rcases eq_or_ne j i with rfl | h
      · exact Function.update_self ..
      · change Function.update p i 0 j = _
        rw [Function.update_of_ne h, hz j hm (by simpa [h])]
    simpa [T, coeffAt, centersAt] using step T hv (a i) (p i) (ha i hi) (hp i hi)

/-- Compose one-marker moves and accumulate their costs. -/
theorem sweep {M : Type*} [AddCommMonoid M] (P : Width → Width → M → Prop)
    (refl : ∀ w, P w w 0)
    (trans : ∀ {u v w m n}, P u v m → P v w n → P u w (m+n))
    (R : Width)
    (cost : ℚ → MarkRow → M) (z : ∀ a, cost a 0 = 0)
    (step : ∀ (T : Track S) a p, 0 < a → GoodRowIn S.u .E p →
      P (T.val a p R) (T.val a 0 R) (cost a p))
    {a p} (ha : S.Positive a) (hp : S.Centers p) :
    P (S.center a p + R) (S.diag a + R) (∑ i ∈ S.m, cost (a i) (p i)) := by
  refine pin (fun a p => P (S.center a p + R) (S.diag a + R) (∑ i ∈ S.m, cost (a i) (p i)))
    ?_ ?_ ha hp
  · intro a p _ hz
    rw [sum_eq_zero fun i hi => by rw [hz i hi, z], center_eq_diag hz]
    exact refl _
  · intro T ih a p ha hp
    have h := trans (step T a p ha hp) (ih a ha)
    have split (p : MarkRow) :
        ∑ j ∈ S.m, cost (T.coeffAt a j) (T.centersAt p j) =
          cost a p + ∑ j ∈ S.m.erase T.i, cost (T.coeff j) (T.centers j) := by
      rw [← Finset.add_sum_erase _ _ T.mem]
      unfold coeffAt centersAt
      rw [Function.update_self, Function.update_self]
      congr 1
      exact sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (ne_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hj)]
    rw [split 0, z, zero_add] at h
    rw [split p]
    exact h

open Filter
open scoped Topology

private theorem vanishing (g : ℚ → ℝ)
    (hg : ∀ a, 0 < a → g a = 3 * g (a/2) - 2 * g (a/4))
    (M : ℝ) (h : ∀ a : ℚ, 0 < a → |g a| ≤ M * (a : ℝ)^2)
    {a : ℚ} (ha : 0 < a) : g a = 0 := by
  have aux (n : ℕ) : |g a| ≤ (7/8)^n * (M * (a : ℝ)^2) := by
    induction n generalizing a with
    | zero => simpa using h a ha
    | succ n ih =>
      rw [hg a ha]
      refine (abs_sub ..).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      refine (add_le_add
        (mul_le_mul_of_nonneg_left (ih (a := a/2) (by positivity)) (by norm_num))
        (mul_le_mul_of_nonneg_left (ih (a := a/4) (by positivity)) (by norm_num))).trans ?_
      push_cast
      rw [pow_succ]
      exact le_of_eq (by ring)
  have hpow : Tendsto (fun n : ℕ => (7/8 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hm := hpow.mul_const (M * (a : ℝ)^2)
  rw [zero_mul] at hm
  exact abs_nonpos_iff.mp (ge_of_tendsto' hm aux)

/-- A function affine in positive rational width is determined if controlled to second order.
Used to compute mass. -/
theorem squeeze (f : ℚ → ℝ) (d c : ℝ)
    (low : ∀ a : ℚ, 0 < a → (d - c*a) * a ≤ f a)
    (high : ∀ a : ℚ, 0 < a → f a ≤ (d + 2*c*a) * a)
    (aff : ∀ a b, 0 < a → 0 < b → 2 * f (a+b) = f a + f (a+b+b))
    {a : ℚ} (ha : 0 < a) : f a = d * a := by
  refine sub_eq_zero.mp (vanishing (fun a => f a - d * a) ?_ (max c (2*c)) ?_ ha)
  · intro a ha
    have h₂ : 0 < a/2 := by positivity
    have h₄ : 0 < a/4 := by positivity
    have h := aff _ _ h₄ h₄
    have h' := aff _ _ h₂ h₄
    rw [show a/4 + a/4 = a/2 by ring] at h
    rw [show a/2 + a/4 + a/4 = a by ring] at h'
    push_cast
    linarith only [h, h']
  · intro a ha
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [low a ha, mul_le_mul_of_nonneg_right (le_max_left c (2*c)) (sq_nonneg (a : ℝ))]
    · linarith only [high a ha, mul_le_mul_of_nonneg_right (le_max_right c (2*c)) (sq_nonneg (a : ℝ))]

/-- Compute mass at centers given the frame inequality and pencil affinity. -/
theorem mass (m : Width → ℝ) (ℓ : Width →ₗ[ℝ] ℝ) (d k : ℝ)
    (diag : ∀ a R, S.Positive a → GoodWidthIn S.u R →
      m (S.diag a + R) = (d + k * ℓ R) * S.vol a)
    (frame : ∀ (T : Track S) a c δ R, 0 < a →
      GoodRowIn S.u .E c → GoodRowIn S.u .E δ → GoodWidthIn S.u R →
      2 * m (T.val (a/2) c (R - a • FMat.outer δ)) ≤ m (T.val a (c+δ) R))
    (aff : ∀ (T : Track S) a b p R, 0 < a → 0 < b →
      GoodRowIn S.u .E p → GoodWidthIn S.u R →
      2 * m (T.val (a+b) p R) = m (T.val a p R) + m (T.val (a+b+b) p R))
    {a p R} (ha : S.Positive a) (hp : S.Centers p) (hR : GoodWidthIn S.u R) :
    m (S.center a p + R) = (d + k * ℓ R) * S.vol a := by
  refine pin (fun a p => ∀ R, GoodWidthIn S.u R →
    m (S.center a p + R) = (d + k * ℓ R) * S.vol a) ?_ ?_ ha hp R hR
  · intro a p ha hp R hR
    rw [center_eq_diag hp, diag a R ha hR]
  intro T ih a p ha hp R hR
  simp only [← val.eq_def, vol, ← mul_assoc] at ih ⊢
  refine squeeze (fun a => m (T.val a p R)) _ (k * ℓ (FMat.outer p) * T.baseVol)
    ?_ ?_ (fun a b ha hb => aff T a b p R ha hb hp hR) ha
  · intro a ha
    have h := frame T a 0 p R ha .zero hp hR
    rw [zero_add, ih _ (by positivity) _ (hR.sub (hp.outer.qsmul S.allDiv_u a)), map_sub,
      map_rat_smul ℓ, Rat.smul_def, Rat.cast_div, Rat.cast_ofNat] at h
    exact le_trans (le_of_eq (by ring)) h
  · intro a ha
    have hS := hR.add (hp.outer.qsmul S.allDiv_u (2*a))
    have h := frame T (2*a) p (-p) _ (by positivity) hp hp.neg hS
    rw [outer_neg, add_sub_cancel_right, show 2*a/2 = a by ring, add_neg_cancel,
      ih _ (by positivity) _ hS, map_add, map_rat_smul ℓ, Rat.smul_def, Rat.cast_mul, Rat.cast_ofNat] at h
    linarith only [h]

/-- Sum of squared center shifts, weighted by marker widths. -/
def budget (S : Split J) (a : Axis → ℚ) (p : Axis → MarkRow) : Width :=
  ∑ i ∈ S.m, a i • FMat.outer (p i)

/-- With per-step cost quadratic in displacement, subdivide on each track. -/
theorem subdivide (P : Width → Width → Width → Prop)
    (refl : ∀ w, P w w 0)
    (trans : ∀ {u v w m n}, P u v m → P v w n → P u w (m+n))
    (R : Width)
    (step : ∀ (T : Track S) a c δ, 0 < a →
      GoodRowIn S.u .E c → GoodRowIn S.u .E δ →
      P (T.val a (c+δ) R) (T.val a (c + -δ) R) (a • FMat.outer δ))
    {a p} (ha : S.Positive a) (hp : S.Centers p)
    (N : ℕ) (hN : 0 < N) :
    P (S.center a p + R) (S.diag a + R) ((4 * (N : ℚ))⁻¹ • budget S a p) := by
  rw [budget, Finset.smul_sum]
  have hz : FMat.outer (0 : MarkRow) = 0 := by simpa using outer_smul 0 0
  refine sweep P refl trans R (fun a p => (4 * (N : ℚ))⁻¹ • a • FMat.outer p)
    (fun a => by rw [hz, smul_zero, smul_zero]) ?_ ha hp
  intro T a p ha hp
  let δ := (2 * (N : ℚ))⁻¹ • p
  have hδ : GoodRowIn S.u .E δ := hp.qsmul _
  have aux (n : ℕ) : P (T.val a ((2 * (n : ℚ)) • δ) R) (T.val a 0 R)
      ((n : ℚ) • a • FMat.outer δ) := by
    induction n with
    | zero => simpa using refl (T.val a 0 R)
    | succ n ih =>
      let c := (2 * (n : ℚ)) • δ + δ
      have h := step T a c δ ha ((hδ.qsmul _).add hδ) hδ
      rw [show c + -δ = _ from add_neg_cancel_right _ _] at h
      rw [Nat.cast_succ, show (2 * ((n : ℚ)+1)) • δ = c + δ by dsimp [c]; module]
      convert trans h ih using 1
      module
  have hN' : (N : ℚ) ≠ 0 := by positivity
  have h := aux N
  unfold δ at h
  rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, outer_smul] at h
  convert h using 1
  simp only [smul_smul]
  congr 1
  field_simp
  norm_num

/-- Width enlargement for bounding one packet's cost. -/
theorem enlarge (a : Axis → ℚ) (p : Axis → MarkRow) :
    S.center a p + S.center a (-p) =
      S.diag (fun i => 2 * a i) + (2:ℚ) • budget S a p := by
  unfold Split.center Split.diag budget
  rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, sub_neg_eq_add, outer_add, outer_sub]
  module

end Track
end OAI.NumberTheory.BSD.C13

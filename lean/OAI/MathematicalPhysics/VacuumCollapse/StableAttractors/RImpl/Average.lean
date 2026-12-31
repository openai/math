module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Data.Set.Finite.List
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Inward low passes in physical space

Shared by the CK and Sobolev extensions. We construct and estimate
the finite extrapolation operator, apply it to averaging at the
various dyadic scales in a truncated cone. In particular, differences
between low passes gain powers of the scale, even with only local
regularity on the open region sampled.

Key observation: the derivative in the scale variable of extrapolation
to m+1 moments is a bounded multiple of the difference of two
extrapolations of the derivative to m moments. This lets us estimate
cancellations directly, by induction.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RImpl

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Price VPrice

open Torus Set Filter MeasureTheory
open scoped Topology ContDiff

variable {E F G ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### Calculus helpers -/

section Calculus
variable [Axes E ι] {f : E → F} {x : E}

private theorem pds_smul_left (c : ℝ) (w : List ι) :
    pds w (fun x => c • f x) x = c • pds w f x :=
  congrFun (pds_const_real_smul w c f) x

private theorem pds_smul_right (c : F) (w : List ι) {f : E → ℝ} (hf : CAt w.length f x) :
    pds w (fun x => f x • c) x = pds w f x • c :=
  pds_clm ((ContinuousLinearMap.id ℝ ℝ).smulRight c) w hf

private theorem pds_centered (w : List ι) (f : E → F) (c : ℝ) (a : E) :
    pds w (fun y => f (c • (y-a))) x = c^w.length • pds w f (c • (x-a)) := by
  simpa only [sub_eq_add_neg, smul_add, smul_neg] using
    congrFun (pds_comp_affine w f c (-(c • a))) x

end Calculus

/-! ## Finite extrapolation -/

def frac (n : ℕ) : ℝ := (2^(n+1)-1)⁻¹

/-- Extrapolation using samples at t, 2t, ..., 2^n t. Preserves constants;
annihilates positive powers up to n. -/
def extr : ℕ → (ℝ → F) → ℝ → F
  | 0, f, t => f t
  | n+1, f, t => extr n f t + frac n • (extr n f t - extr n f (2*t))

variable {n : ℕ} {t : ℝ}

theorem frac_pos (n) : 0 < frac n := by
  unfold frac; rw [pow_succ]
  price! only [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 2 by norm_num)]

theorem frac_le (n) : frac n ≤ (2^n)⁻¹ := by
  unfold frac; rw [pow_succ]
  apply inv_anti₀ (by positivity)
  price! only [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 2 by norm_num)]

theorem frac_le_one (n) : frac n ≤ 1 :=
  (frac_le n).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

/-- Interval of times sampled in extrapolation. -/
def times (n : ℕ) (t : ℝ) := Icc t (2^n*t)

theorem times_self (ht : 0 ≤ t) : t ∈ times n t :=
  ⟨le_rfl, le_mul_of_one_le_left ht (one_le_pow₀ (by norm_num))⟩

theorem times_mono (ht : 0 ≤ t) : times n t ⊆ times (n+1) t :=
  Icc_subset_Icc le_rfl (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) ht)

private theorem twice (ht : 0 ≤ t) : 0 ≤ 2*t := mul_nonneg zero_le_two ht

theorem times_twice (ht : 0 ≤ t) : times n (2*t) ⊆ times (n+1) t :=
  Icc_subset_Icc (by price only [ht]) (by rw [pow_succ, mul_assoc])

theorem extr_congr (ht : 0 ≤ t) {f g : ℝ → F} (h : EqOn f g (times n t)) :
    extr n f t = extr n g t := by
  induction n generalizing t with
  | zero => exact h (times_self ht)
  | succ n ih =>
    rw [extr, extr, ih ht (h.mono (times_mono ht)), ih (twice ht) (h.mono (times_twice ht))]

theorem extr_const (n) (v : F) (t) : extr n (fun _ => v) t = v := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [extr, ih, ih, sub_self, smul_zero, add_zero]

theorem extr_zero (n) (f : ℝ → F) : extr n f 0 = f 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [extr, mul_zero, sub_self, smul_zero, add_zero, ih]

/-- Cancellation of monomials. -/
theorem extr_pow {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) (z : F) (t : ℝ) :
    extr n (fun s => s^k • z) t = 0 := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    rw [extr]
    by_cases l : k ≤ n
    · rw [ih l, ih l, sub_zero, smul_zero, add_zero]
    have scale (m) (s : ℝ) :
        extr m (fun s => s^k • z) (2*s) = (2 : ℝ)^k • extr m (fun s => s^k • z) s := by
      induction m generalizing s with
      | zero => rw [extr, extr, mul_pow, smul_smul]
      | succ m ih => rw [extr, extr, ih (2*s), ih s]; vprice only
    have : k = n+1 := by omega
    subst k
    have sub (x : F) (c : ℝ) : x - c • x = (1-c) • x := by rw [sub_smul, one_smul]
    rw [scale, sub, smul_smul, frac, ← neg_sub (2 ^ _),
      mul_neg, inv_mul_cancel₀ (inv_pos.mp (frac_pos n)).ne',
      neg_one_smul, add_neg_cancel]

theorem extr_add (n) (f g : ℝ → F) (t) :
    extr n (fun s => f s + g s) t = extr n f t + extr n g t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [extr, ih]
    vprice only

theorem extr_sub (n) (f g : ℝ → F) (t) :
    extr n (fun s => f s - g s) t = extr n f t - extr n g t := by
  rw [eq_sub_iff_add_eq, ← extr_add]
  simp only [sub_add_cancel]

theorem extr_clm (n) (L : F →L[ℝ] G) (f : ℝ → F) (t) :
    extr n (fun s => L (f s)) t = L (extr n f t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [extr, ih, map_add, map_sub, map_smul]

theorem extr_smul (n) (c : ℝ) (f : ℝ → F) (t) :
    extr n (fun s => c • f s) t = c • extr n f t :=
  extr_clm n (c • ContinuousLinearMap.id ℝ F) f t

theorem extr_sum (n) {α : Type} (S : Finset α) (f : α → ℝ → F) (t) :
    extr n (fun s => ∑ i ∈ S, f i s) t = ∑ i ∈ S, extr n (f i) t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [extr, ih, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib]

theorem extr_integral {α : Type} [MeasurableSpace α] {μ : Measure α} [CompleteSpace F]
    (ht : 0 ≤ t) {f : ℝ → α → F} (hf : ∀ s ∈ times n t, Integrable (f s) μ) :
    Integrable (fun y => extr n (fun s => f s y) t) μ ∧
      extr n (fun s => ∫ y, f s y ∂μ) t = ∫ y, extr n (fun s => f s y) t ∂μ := by
  induction n generalizing t with
  | zero => exact ⟨hf _ (times_self ht), rfl⟩
  | succ n ih =>
    obtain ⟨h₁, e₁⟩ := ih ht (fun _ hs => hf _ (times_mono ht hs))
    obtain ⟨h₂, e₂⟩ := ih (twice ht) (fun _ hs => hf _ (times_twice ht hs))
    have h := (h₁.sub h₂).smul (frac n)
    refine ⟨h₁.add h, ?_⟩
    simp only [extr, e₁, e₂]
    rw [← integral_sub h₁ h₂, ← integral_smul]
    exact (integral_add h₁ h).symm

theorem extr_reg (ht : 0 ≤ t) {f : ℝ → E → F} {k : ℕ∞} {x}
    (hf : ∀ s ∈ times n t, CAt k (f s) x) :
    CAt k (fun y => extr n (fun s => f s y) t) x := by
  induction n generalizing t with
  | zero => exact hf _ (times_self ht)
  | succ n ih =>
    have h₁ := ih ht (fun _ hs => hf _ (times_mono ht hs))
    have h₂ := ih (twice ht) (fun _ hs => hf _ (times_twice ht hs))
    exact h₁.add ((h₁.sub h₂).const_smul _)

theorem pds_extr [Axes E ι] (ht : 0 ≤ t) {f : ℝ → E → F} {x} (w : List ι)
    (hf : ∀ s ∈ times n t, CAt w.length (f s) x) :
    pds w (fun y => extr n (fun s => f s y) t) x = extr n (fun s => pds w (f s) x) t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have l s hs := hf s (times_mono ht hs)
    have r s hs := hf s (times_twice ht hs)
    have h₁ := extr_reg ht l
    have h₂ := extr_reg (twice ht) r
    simp only [extr]
    refine (pds_add w h₁ ((h₁.sub h₂).const_smul (frac n))).trans ?_
    rw [pds_smul_left, pds_sub w h₁ h₂, ih ht l, ih (twice ht) r]

/-! ### Growth estimate

Samples of size ≤ B t^k yield an extrapolation bound with the
same power of the smallest scale. -/

def mass (k : ℕ) : ℝ := Real.exp ((1+2^k)*2)

theorem mass_pos (k) : 0 < mass k := Real.exp_pos _

theorem mass_mono : Monotone mass :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by gcongr; norm_num) zero_le_two)

private def partialMass (k n : ℕ) := Real.exp ((1+2^k)*2 * (1-(2^n)⁻¹))

private theorem partial_le (k n) : partialMass k n ≤ mass k :=
  Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (by positivity)))

private theorem mass_step (k n) :
    partialMass k n * (1+frac n * (1+2^k)) ≤ partialMass k (n+1) := by
  have h : partialMass k (n+1) = partialMass k n * Real.exp ((2^n)⁻¹ * (1+2^k)) := by
    rw [partialMass, partialMass, ← Real.exp_add, pow_succ, mul_inv]
    congr 1
    ring
  rw [h]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [add_comm]
  exact (add_le_add_left (mul_le_mul_of_nonneg_right (frac_le n) (by positivity)) _).trans
    (Real.add_one_le_exp _)

theorem extr_growth {f : ℝ → F} {B : ℝ} (k : ℕ) (ht : 0 ≤ t)
    (hb : ∀ s ∈ times n t, ‖f s‖ ≤ B * s^k) :
    ‖extr n f t‖ ≤ mass k * (B * t^k) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (partial_le k n)
    ((norm_nonneg _).trans (hb _ (times_self ht))))
  induction n generalizing t with
  | zero =>
    simpa only [extr, partialMass, pow_zero, inv_one, sub_self, mul_zero, Real.exp_zero, one_mul]
      using hb _ (times_self ht)
  | succ n ih =>
    have h₁ := ih ht (fun _ hs => hb _ (times_mono ht hs))
    have h₂ := ih (twice ht) (fun _ hs => hb _ (times_twice ht hs))
    rw [extr]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (frac_pos n).le]
    refine (add_le_add h₁ (mul_le_mul_of_nonneg_left
      ((norm_sub_le ..).trans (add_le_add h₁ h₂)) (frac_pos n).le)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mass_step k n)
      ((norm_nonneg _).trans (hb _ (times_self ht))))
    rw [mul_pow]
    price! only

theorem extr_bound {f : ℝ → F} {B : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s ∈ times n t, ‖f s‖ ≤ B) : ‖extr n f t‖ ≤ mass 0 * B := by
  simpa only [pow_zero, mul_one] using
    extr_growth (B := B) (n := n) (f := f) 0 ht (by simpa only [pow_zero, mul_one])

theorem extr_close {f : ℝ → F} {B : ℝ} {v : F} (ht : 0 ≤ t)
    (hb : ∀ s ∈ times n t, dist (f s) v ≤ B) :
    dist (extr n f t) v ≤ mass 0 * B := by
  rw [dist_eq_norm, ← extr_const n v t, ← extr_sub]
  exact extr_bound ht fun s hs => by rw [← dist_eq_norm]; exact hb s hs

/-! ### Derivative identity and scale gains -/

private theorem frac_rec (n) : (2 + frac n)*frac (n+1) = frac n := by
  have h : (1 : ℝ) < 2^(n+1) := one_lt_pow₀ (by norm_num) (by omega)
  rw [frac, frac, pow_succ _ (n+1)]
  price! +ideal only [h]

private theorem dstep {f : ℝ → F} {A B : F}
    (h₁ : HasDerivAt (extr n f) A t) (h₂ : HasDerivAt (extr n f) B (2*t)) :
    HasDerivAt (extr (n+1) f) (A + frac n • (A - (2 : ℝ) • B)) t := by
  have h : HasDerivAt (fun s : ℝ => 2*s) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul 2
  rw [show extr (n+1) f = fun t =>
    extr n f t + frac n • (extr n f t - extr n f (2*t)) by funext t; rw [extr]]
  exact h₁.add ((h₁.sub (h₂.scomp t h)).const_smul _)

theorem extr_deriv {f g : ℝ → F} (ht : 0 ≤ t)
    (hd : ∀ s ∈ times (n+1) t, HasDerivAt f (g s) s) :
    HasDerivAt (extr (n+1) f)
      ((1+frac n) • (extr n g t - extr n g (2*t))) t := by
  induction n generalizing t with
  | zero =>
    refine (dstep (n := 0) (f := f) (hd _ (times_self ht))
      (hd _ (times_twice ht (times_self (twice ht))))).congr_deriv ?_
    rw [show frac 0 = 1 by norm_num [frac], extr, extr]
    vprice only
  | succ n ih =>
    refine (dstep (ih ht (fun _ hs => hd _ (times_mono ht hs)))
      (ih (twice ht) (fun _ hs => hd _ (times_twice ht hs)))).congr_deriv ?_
    simp only [extr]
    refine sub_eq_zero.mp (Eq.trans (b :=
      (frac n - (2+frac n)*frac (n+1)) •
        (extr n g (2*t) - extr n g (2*(2*t)))) ?_ ?_)
    · vprice! only
    · rw [frac_rec, sub_self, zero_smul]

variable {d k : ℕ}

/-- Cost for k orders of cancellation. -/
def fee (d : ℕ) : ℕ → ℝ
  | 0 => 2 * mass 0
  | k+1 => fee d k * (2*((d : ℝ)+1)*2^k)

theorem fee_pos (d k) : 0 < fee d k := by
  induction k with
  | zero => exact mul_pos two_pos (mass_pos _)
  | succ k ih => rw [fee]; positivity

theorem fee_mono (d) : Monotone (fee d) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [fee]
  exact le_mul_of_one_le_right (fee_pos d k).le
    (one_le_mul_of_one_le_of_one_le (by price only) (one_le_pow₀ (by norm_num)))

/-- Oscillation on [s,t]. -/
def Osc (s t : ℝ) (f : ℝ → F) (K : ℝ) := ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, dist (f a) (f b) ≤ K

private theorem times_sub {a s : ℝ} (ha : a ∈ Icc s t) : times n a ⊆ Icc s (2^n*t) :=
  Icc_subset_Icc ha.1 (mul_le_mul_of_nonneg_left ha.2 (by positivity))

/-- Extrapolation gain: oscillations for the derivative one level down
give oscillations for the function with a factor t. -/
theorem extr_gain {f g : ℝ → F} {s K : ℝ} (hs : 0 ≤ s)
    (hd : ∀ u ∈ Icc s (2^(n+1)*t), HasDerivAt f (g u) u)
    (h : Osc s (2*t) (extr n g) K) :
    Osc s t (extr (n+1) f) (2*K*t) := by
  intro a ha b hb
  rw [dist_eq_norm]
  refine ((convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (extr_deriv (hs.trans hu.1) (fun z hz =>
      hd z (times_sub hu hz))).hasDerivWithinAt) (C := 2*K) ?_ hb ha).trans ?_
  · intro u hu
    have close := h u (by price only [hs, hu]) (2*u) (by price only [hs, hu])
    rw [norm_smul, ← dist_eq_norm]
    exact mul_le_mul (by price only [frac_pos n, frac_le_one n]) close dist_nonneg zero_le_two
  · have ha' : a ∈ Icc s (2*t) := by price only [hs, ha]
    have hK := dist_nonneg.trans (h _ ha' _ ha')
    exact mul_le_mul_of_nonneg_left (by price only [hs, ha, hb]) (by positivity)

/-- On any ray, gain using k-th derivative anchors on the sampled interval. -/
theorem lane_gain {s R B : ℝ} {x v : X d} (hs : 0 ≤ s) (hst : s ≤ t) (hv : ‖v‖ ≤ R)
    (hb : 0 ≤ B) {f : X d → F}
    (hk : k ≤ n)
    (hc : ∀ u ∈ Icc s (2^n*t), CAt k f (x + u • v))
    (ho : ∀ w : List (Fin d), w.length = k →
      ∃ a, ∀ u ∈ Icc s (2^n*t), dist (pds w f (x + u • v)) a ≤ B) :
    Osc s t (extr n (fun u => f (x + u • v))) (fee d k * (t*R)^k * B) := by
  induction k generalizing f n t with
  | zero =>
    intro a ha b hb
    obtain ⟨z, hz⟩ := ho [] rfl
    rw [fee, pow_zero, mul_one, mul_assoc, two_mul]
    exact (dist_triangle_right _ _ z).trans (add_le_add
      (extr_close (hs.trans ha.1) fun u h => hz u (times_sub ha h))
      (extr_close (hs.trans hb.1) fun u h => hz u (times_sub hb h)))
  | succ k ih =>
    obtain _ | n := n
    · omega
    have ht := hs.trans hst
    have hR := (norm_nonneg _).trans hv
    let g (i : Fin d) (u : ℝ) := pd i f (x + u • v)
    let H (u : ℝ) := ∑ i, v i • g i u
    have hd (u) (hu : u ∈ Icc s (2^(n+1)*t)) :
        HasDerivAt (fun u => f (x + u • v)) (H u) u := by
      have h : HasDerivAt (fun u => x + u • v) v u := by
        simpa only [one_smul] using ((hasDerivAt_id' u).smul_const v).const_add x
      have h' := ((hc u hu).diff (by simp)).hasFDerivAt.comp_hasDerivAt u h
      rw [fderiv_eq_sum] at h'
      exact h'
    let K := fee d k * (2*t*R)^k * B
    have hK : 0 ≤ K := mul_nonneg (mul_nonneg (fee_pos d k).le (by positivity)) hb
    rw [show fee d (k+1) * (t*R)^(k+1) * B = 2*(((d : ℝ)+1)*(R*K))*t by
      rw [fee, pow_succ]
      dsimp only [K]
      rw [mul_assoc 2 t, mul_pow (2 : ℝ) (t*R)]
      price! only]
    refine extr_gain hs hd ?_
    -- Sum the inductive bounds on partial derivatives.
    rw [pow_succ, mul_assoc] at hc ho
    intro a ha b hB
    rw [dist_eq_norm]
    dsimp only [H]
    rw [extr_sum, extr_sum, ← Finset.sum_sub_distrib]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg hR hK))
    refine (norm_sum_le_of_le _ (n := fun _ => R*K) ?_).trans (by simp)
    intro i _
    rw [extr_smul, extr_smul, ← smul_sub, norm_smul, ← dist_eq_norm]
    refine mul_le_mul ((norm_le_pi_norm v i).trans hv)
      (ih (by price only [ht, hst]) (Nat.le_of_succ_le_succ hk)
        (fun u hu => (hc u hu).pd i (by simp)) ?_ a ha b hB) dist_nonneg hR
    intro w hw
    simpa only [pds_append] using! ho (w ++ [i]) (by simp [hw])

/-! ## Averaging kernel -/

/-- One positive bound for finitely many parameters. -/
theorem finite_bound {α : Type} {s : Set α} (h : s.Finite) (f : α → ℝ) :
    ∃ C > (0 : ℝ), ∀ a ∈ s, f a ≤ C := by
  obtain ⟨b, hb⟩ := (h.image f).bddAbove
  exact ⟨max 1 b, lt_max_of_lt_left zero_lt_one,
    fun _ ha => (hb (mem_image_of_mem _ ha)).trans (le_max_right ..)⟩

theorem rescale_integral (ht : 0 < t) (x : X d) (f : X d → F) :
    (∫ y, (t^d)⁻¹ • f (t⁻¹ • (y-x))) = ∫ y, f y := by
  rw [integral_smul]
  simp_rw [sub_eq_add_neg]
  rw [integral_add_right_eq_self (fun y => f (t⁻¹ • y)) (-x),
    volume.integral_comp_inv_smul_of_nonneg f ht.le,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, inv_smul_smul₀ (pow_ne_zero _ ht.ne')]

open Torus.Stub

theorem bump_spec (d : ℕ) :
    ContDiff ℝ ∞ (bump d) ∧
    tsupport (bump d) ⊆ Metric.closedBall 0 (1/2) ∧
    (∀ x, 0 ≤ bump d x) ∧ (∫ x, bump d x) = 1 := by
  apply Classical.epsilon_spec (p := fun g : X d → ℝ =>
    ContDiff ℝ ∞ g ∧ tsupport g ⊆ Metric.closedBall 0 (1/2) ∧
    (∀ x, 0 ≤ g x) ∧ (∫ x, g x) = 1)
  let f : ContDiffBump (0 : X d) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  exact ⟨_, f.contDiff_normed, f.tsupport_normed_eq.subset, f.nonneg_normed, f.integral_normed⟩

variable (a : Stub d)

theorem kernel_smooth : ContDiff ℝ ∞ a.kernel :=
  contDiff_const.mul ((bump_spec d).1.comp
    ((contDiff_const (c := a.r⁻¹)).smul (contDiff_id.sub contDiff_const)))

theorem kernel_nonneg (y) : 0 ≤ a.kernel y :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg a.pos.le _)) ((bump_spec _).2.2.1 _)

theorem kernel_mass : (∫ y, a.kernel y) = 1 :=
  (rescale_integral a.pos a.v (bump d)).trans (bump_spec _).2.2.2

def disk := Metric.closedBall a.v (a.r/2)

theorem disk_compact : IsCompact (disk a) := isCompact_closedBall ..

theorem disk_dist {y} (hy : y ∈ disk a) : dist y a.v < a.r :=
  lt_of_le_of_lt hy (half_lt_self a.pos)

theorem disk_bound {y} (hy : y ∈ disk a) : ‖y‖ ≤ a.size := by
  unfold size; vprice only [disk_dist a hy]

theorem kernel_support : Function.support a.kernel ⊆ disk a := by
  intro y hy
  have hb := (bump_spec d).2.1 (subset_tsupport _ (right_ne_zero_of_mul hy))
  unfold disk
  vprice only [hb, a.pos]

theorem kernel_compact : HasCompactSupport a.kernel :=
  .of_support_subset_isCompact (disk_compact a) (kernel_support a)

theorem kernel_pds_cont (w : List (Fin d)) : Continuous (pds w a.kernel) :=
  CBd.continuous_pds ((kernel_smooth a).of_le (WithTop.coe_le_coe.mpr le_top)) (k := w.length) le_rfl

theorem kernel_pds_integrable (w : List (Fin d)) :
    Integrable (pds w a.kernel) :=
  (kernel_pds_cont a _).integrable_of_hasCompactSupport (CBd.compact_pds (kernel_compact a) w)

theorem kernel_integrable : Integrable a.kernel := kernel_pds_integrable a []

theorem kernel_pds (w : List (Fin d)) (y) :
    pds w a.kernel y = (a.r^d)⁻¹ •
      (a.r⁻¹^w.length • pds w (bump d) (a.r⁻¹ • (y-a.v))) := by
  change pds w (fun y => (a.r^d)⁻¹ • bump d (a.r⁻¹ • (y-a.v))) y = _
  rw [pds_smul_left, pds_centered w (bump d)]

theorem kernel_pds_mass (d k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (w : List (Fin d)), w.length ≤ k →
      (∫ y, ‖pds w a.kernel y‖) ≤ C * a.r⁻¹^w.length := by
  obtain ⟨C, hC, h⟩ := finite_bound (List.finite_length_le (Fin d) k)
    (fun w => ∫ y, ‖pds w (bump d) y‖)
  refine ⟨C, hC, fun a w hw => ?_⟩
  have p : 0 ≤ a.r⁻¹ ^ w.length := pow_nonneg (inv_nonneg.mpr a.pos.le) _
  have q := (inv_nonneg.mpr (pow_nonneg a.pos.le d))
  simp_rw [kernel_pds, norm_smul, Real.norm_of_nonneg p, Real.norm_of_nonneg q]
  refine le_trans (rescale_integral a.pos a.v
    (fun y => a.r⁻¹^w.length * ‖pds w (bump d) y‖)).le ?_
  rw [integral_const_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (h w hw) p

theorem weighted_bound {f : X d → F} {B : ℝ} (h : ∀ y ∈ disk a, ‖f y‖ ≤ B) :
    ‖∫ y, a.kernel y • f y‖ ≤ B := by
  refine (norm_integral_le_of_norm_le ((kernel_integrable a).mul_const B)
    (Eventually.of_forall fun y => ?_)).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg (kernel_nonneg a y)]
    by_cases hy : a.kernel y = 0
    · simp [hy]
    exact mul_le_mul_of_nonneg_left (h y (kernel_support a hy)) (kernel_nonneg a y)
  · rw [integral_mul_const, kernel_mass, one_mul]

/-! ### Single-scale averaging -/

/-- Sample f at scale t and base point x. -/
def sample (t : ℝ) (f : X d → F) (x : X d) : F :=
  ∫ y, a.kernel y • f (x + t • y)

theorem weighted_integrable {f : X d → F} (h : ContinuousOn f (disk a)) :
    Integrable (fun y => a.kernel y • f y) := by
  apply (integrableOn_iff_integrable_of_support_subset
    (fun _ hy => kernel_support a (left_ne_zero_of_smul hy))).mp
  exact (((kernel_smooth a).continuous.continuousOn).smul h).integrableOn_compact (disk_compact a)

variable {f g : X d → F} {x : X d}

theorem sample_congr
    (h : ∀ y ∈ disk a, f (x+t • y) = g (x+t • y)) :
    sample a t f x = sample a t g x := by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : a.kernel y = 0
  · simp [hy]
  change a.kernel y • _ = _
  rw [h y (kernel_support a hy)]

theorem sample_clm [CompleteSpace F] [CompleteSpace G]
    (hf : ContinuousOn (fun y => f (x+t • y)) (disk a))
    (L : F →L[ℝ] G) : sample a t (L ∘ f) x = L (sample a t f x) := by
  simp only [sample, Function.comp_apply, ← L.map_smul_of_tower]
  exact L.integral_comp_comm (weighted_integrable a hf)

section
variable [CompleteSpace F]

theorem sample_zero : sample a 0 f x = f x := by
  simp only [sample, zero_smul, add_zero, integral_smul_const, kernel_mass, one_smul]

theorem sample_close (hf : ContinuousOn (fun y => f (x+t • y)) (disk a)) {B : ℝ} {v : F}
    (h : ∀ y ∈ disk a, dist (f (x+t • y)) v ≤ B) :
    dist (sample a t f x) v ≤ B := by
  have h' := weighted_bound a (f := fun y => f (x+t • y) - v)
    (fun y hy => (dist_eq_norm ..).symm.le.trans (h y hy))
  simp only [smul_sub] at h'
  rw [integral_sub (weighted_integrable a hf)
    (weighted_integrable a (f := fun _ => v) continuousOn_const),
    integral_smul_const, kernel_mass, one_smul] at h'
  exact (dist_eq_norm ..).le.trans h'

theorem sample_jet {l : ℕ∞}
    (hf : ∀ y ∈ disk a, CAt l f (x + t • y)) :
    CAt l (sample a t f) x ∧
      ∀ w : List (Fin d), w.length ≤ l →
        pds w (sample a t f) x = sample a t (pds w f) x := by
  let H (z y : X d) := a.kernel y • f (z+t • y)
  have hi : IntJet l volume H x := by
    apply intJet_compact_support (disk_compact a)
    · intro y hy
      exact (((kernel_smooth a).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp
        _ contDiffAt_snd).smul ((hf y hy).chain (f := fun p : X d × X d => p.1+t • p.2)
          (contDiffAt_fst.add (contDiffAt_snd.const_smul t)))
    · exact Eventually.of_forall fun _ _ hy => kernel_support a (left_ne_zero_of_smul hy)
  refine ⟨hi.reg, fun w hw => (hi.pds w hw).trans
    (integral_congr_ae (Eventually.of_forall fun y => ?_))⟩
  dsimp only [H]
  rw [pds_smul_left, CBd.pds_translate]

/-- The model smoothing after centering and scaling. -/
private def raw (g : X d → F) (z : X d) :=
  ∫ y, a.kernel (z+y) • g y

private theorem raw_jet (hg : Integrable g) :
    CAt ⊤ (raw a g) 0 ∧
    ∀ w, pds w (raw a g) 0 = ∫ y, pds w a.kernel y • g y := by
  let H (z y) := a.kernel (z+y) • g y
  have hc (y z) : CAt ⊤ (fun z => a.kernel (z+y)) z :=
    (kernel_smooth a).contDiffAt.comp z (contDiffAt_id.add contDiffAt_const)
  have hp (w) (z y) : pds w (fun z => H z y) z = pds w a.kernel (z+y) • g y :=
    (pds_smul_right _ w ((hc y z).lower le_top)).trans (by rw [CBd.pds_translate])
  have h : IntJet ⊤ volume H 0 := by
    apply intJet_dominated univ_mem
    · exact fun z _ =>
        ((kernel_smooth a).continuous.comp
          (continuous_const.add continuous_id)).aestronglyMeasurable.smul hg.aestronglyMeasurable
    · exact Eventually.of_forall fun y z _ => (hc y z).smul contDiffAt_const
    · intro w _
      obtain ⟨C, hC⟩ := (CBd.compact_pds (kernel_compact a) w).exists_bound_of_continuous
        (kernel_pds_cont a w)
      refine ⟨_, hg.norm.const_mul C, Eventually.of_forall fun y z _ => ?_⟩
      rw [hp, norm_smul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  refine ⟨h.reg, fun w => (h.pds w le_top).trans
    (integral_congr_ae (Eventually.of_forall fun y => ?_))⟩
  simp only [hp, zero_add]

/-- Smoothing: change variables so derivatives fall on the kernel. -/
theorem sample_smooth (ht : 0 < t)
    (hf : ∀ y, dist y a.v < a.r → ContinuousAt f (x+t • y)) :
    CAt ⊤ (sample a t f) x ∧ ∀ w : List (Fin d), ∀ B : ℝ,
      (∀ z, ‖f z‖ ≤ B) →
      ‖pds w (sample a t f) x‖ ≤
        t⁻¹^w.length * (∫ y, ‖pds w a.kernel y‖) * B := by
  let g (y) := f (x+t • y)
  let D (z) := -t⁻¹ • (z-x)
  let U := Metric.closedBall a.v (3*a.r/4)
  let G := U.indicator g
  have hu := isCompact_closedBall a.v (3*a.r/4)
  have hg : ContinuousOn g U := fun y hy =>
    ((hf y (lt_of_le_of_lt hy (by price only [a.pos]))).comp
      (f := fun y => x+t • y)
      (continuous_const.add (continuous_id.const_smul t)).continuousAt).continuousWithinAt
  have hD : CAt ⊤ D x := (contDiffAt_id.sub contDiffAt_const).const_smul _
  have hDx : D x = 0 := by simp [D]
  -- Translate integration variable; for small translation we can cut to U.
  have he : sample a t f =ᶠ[𝓝 x] fun z => raw a G (D z) := by
    have hsmall : ‖D x‖ < a.r/4 := by rw [hDx, norm_zero]; price only [a.pos]
    filter_upwards [hD.continuousAt.norm.eventually (gt_mem_nhds hsmall)] with z hz
    refine (integral_add_left_eq_self _ (D z)).symm.trans
      (integral_congr_ae (Eventually.of_forall fun y => ?_))
    dsimp only [G]
    by_cases hy : a.kernel (D z+y) = 0
    · rw [hy, zero_smul, zero_smul]
    have hd := kernel_support a hy
    change ‖D z‖ < _ at hz
    have hu : y ∈ U := by unfold U; unfold disk at hd; vprice only [hd, hz]
    rw [indicator_of_mem hu, show z + t • (D z + y) = x + t • y by
      rw [smul_add]; unfold D; rw [neg_smul, smul_neg, smul_inv_smul₀ ht.ne']; abel]
  have hG : Integrable G :=
    (integrable_indicator_iff hu.measurableSet).mpr (hg.integrableOn_compact hu)
  obtain ⟨hc, hp⟩ := raw_jet a hG
  rw [← hDx] at hc
  refine ⟨(hc.chain hD).congr he, fun w B hb => ?_⟩
  rw [pds_congr w he, pds_centered w (raw a G) (-t⁻¹) x,
    sub_self, smul_zero, hp, norm_smul, norm_pow, norm_neg,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((kernel_pds_integrable a w).norm.mul_const B)
    (Eventually.of_forall fun y => (norm_smul_le ..).trans
      (mul_le_mul_of_nonneg_left ((norm_indicator_le_norm_self g y).trans (hb _)) (norm_nonneg _)))

end

/-! ## Low passes -/

/-- Low-pass average starting at scale t, with n steps of extrapolation. -/
def avg (n : ℕ) (t : ℝ) (f : X d → F) (x) :=
  extr n (fun u => sample a u f x) t

def tube (x : X d) (I : Set ℝ) : Set (X d) :=
  {z | ∃ t ∈ I, ∃ y, dist y a.v < a.r ∧ z = x + t • y}

theorem mem_tube {I} (ht : t ∈ I) {y} (hy : y ∈ disk a) :
    x+t • y ∈ tube a x I :=
  ⟨t, ht, y, disk_dist _ hy, rfl⟩

theorem tube_mono {I J} (h : I ⊆ J) :
    tube a x I ⊆ tube a x J :=
  fun _ ⟨t, ht, hy⟩ => ⟨t, h ht, hy⟩

omit [NormedSpace ℝ F] in
theorem read_of {I} (hf : ∀ z ∈ tube a x I, ContinuousAt f z) (ht : t ∈ I) :
    ContinuousOn (fun y => f (x+t • y)) (disk a) :=
  fun _ hy => ((hf _ (mem_tube _ ht hy)).comp (f := fun y => x+t • y)
    (continuous_const.add (continuous_id.const_smul t)).continuousAt).continuousWithinAt

theorem avg_congr (ht : 0 ≤ t) (h : EqOn f g (tube a x (times n t))) :
    avg a n t f x = avg a n t g x :=
  extr_congr ht fun _ hu => sample_congr _ (fun _ hy => h (mem_tube _ hu hy))

theorem avg_translate (n t) (f : X d → F) (x z) :
    avg a n t f (x+z) = avg a n t (fun y => f (y+z)) x := by
  simp only [avg, sample, add_right_comm x z]

variable [CompleteSpace F]

theorem avg_clm [CompleteSpace G] (ht : 0 ≤ t)
    (hf : ∀ z ∈ tube a x (times n t), ContinuousAt f z) (L : F →L[ℝ] G) :
    avg a n t (L ∘ f) x = L (avg a n t f x) := by
  rw [avg, avg, ← extr_clm]
  exact extr_congr ht fun _ hu => sample_clm _ (read_of _ hf hu) L

theorem avg_zero : avg a n 0 f x = f x :=
  (extr_zero ..).trans (sample_zero _)

theorem avg_close (ht : 0 ≤ t)
    (hf : ∀ z ∈ tube a x (times n t), ContinuousAt f z) {B : ℝ} {v : F}
    (h : ∀ z ∈ tube a x (times n t), dist (f z) v ≤ B) :
    dist (avg a n t f x) v ≤ mass 0 * B :=
  extr_close ht fun _ hu => sample_close _ (read_of _ hf hu)
    (fun _ hy => h _ (mem_tube _ hu hy))

theorem avg_smooth (ht : 0 < t)
    (hf : ∀ z ∈ tube a x (times n t), ContinuousAt f z) :
    CAt ⊤ (avg a n t f) x :=
  extr_reg ht.le fun _ hu =>
    (sample_smooth _ (ht.trans_le hu.1) (fun y hy => hf _ ⟨_, hu, y, hy, rfl⟩)).1

theorem pds_avg (ht : 0 ≤ t) (w : List (Fin d))
    (hf : COn w.length f (tube a x (times n t))) :
    pds w (avg a n t f) x = avg a n t (pds w f) x := by
  have h := fun u hu => sample_jet a (t := u) (fun _ hy => hf _ (mem_tube _ hu hy))
  exact (pds_extr ht w (fun u hu => (h u hu).1)).trans
    (extr_congr ht fun u hu => (h u hu).2 w le_rfl)

/-- Difference gain using k-th derivative oscillations. -/
theorem avg_gain {s B : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hb : 0 ≤ B)
    (hk : k ≤ n) (hf : COn k f (tube a x (Icc s (2^n*t))))
    (ho : ∀ w : List (Fin d), w.length = k →
      ∃ b, ∀ z ∈ tube a x (Icc s (2^n*t)), dist (pds w f z) b ≤ B) :
    Osc s t (fun u => avg a n u f x) (fee d k * (t * a.size)^k * B) := by
  intro b hb' c hc'
  let H (u : ℝ) (y) := a.kernel y • f (x+u • y)
  have hI (u) (hu : u ∈ Icc s (2^n*t)) : Integrable (H u) :=
    weighted_integrable _ (read_of _ (fun _ hz => (hf _ hz).continuousAt) hu)
  obtain ⟨ib, eb⟩ := extr_integral (n := n) (hs.trans hb'.1) (fun u h => hI u (times_sub hb' h))
  obtain ⟨ic, ec⟩ := extr_integral (n := n) (hs.trans hc'.1) (fun u h => hI u (times_sub hc' h))
  change avg a n b f x = _ at eb
  change avg a n c f x = _ at ec
  dsimp only
  rw [dist_eq_norm, eb, ec, ← integral_sub ib ic]
  simp only [H, extr_smul, ← smul_sub]
  apply weighted_bound
  intro y hy
  rw [← dist_eq_norm]
  refine lane_gain hs hst (disk_bound _ hy) hb hk
    (fun _ hu => hf _ (mem_tube _ hu hy)) ?_ b hb' c hc'
  intro w hw
  obtain ⟨b, hb⟩ := ho w hw
  exact ⟨b, fun _ hu => hb _ (mem_tube _ hu hy)⟩

theorem avg_adjacent {s B : ℝ} (hs : 0 ≤ s) (hst : 2*s ≤ t) (hb : 0 ≤ B)
    (hk : k ≤ n) (hf : COn k f (tube a x (Icc s (2^n*t))))
    (ho : ∀ w : List (Fin d), w.length = k →
      ∃ b, ∀ z ∈ tube a x (Icc s (2^n*t)), dist (pds w f z) b ≤ B) :
    dist (avg a (n+1) s f x) (avg a n t f x) ≤
      3 * (fee d k * (t * a.size)^k * B) := by
  have h : s ≤ 2*s := by price only [hs]
  have st := h.trans hst
  have osc := avg_gain a hs st hb hk hf ho
  have h₁ := osc s ⟨le_rfl, st⟩ t ⟨st, le_rfl⟩
  have h₂ := osc (2*s) ⟨h, hst⟩ t ⟨st, le_rfl⟩
  rw [avg, extr]
  change dist (avg a n s f x +
    frac n • (avg a n s f x - avg a n (2*s) f x)) _ ≤ _
  generalize fee d k * (t * a.size)^k * B = R at *
  vprice only [h₁, h₂, frac_le_one n, frac_pos n]

/-! ### Global Cᵏ mapping -/

private theorem avg_kernel_bound (ht : 0 < t) {B} (hf : CBd 0 f B)
    (w : List (Fin d)) :
    ‖pds w (avg a n t f) x‖ ≤
      mass 0 * (t⁻¹^w.length * (∫ y, ‖pds w a.kernel y‖) * B) := by
  have h := fun u hu => sample_smooth a (t := u) hu
    (x := x) (fun _ _ => hf.continuous.continuousAt)
  unfold avg
  rw [pds_extr ht.le w (fun _ hu => (h _ (ht.trans_le hu.1)).1.lower le_top)]
  apply extr_bound ht.le
  intro u hu
  refine ((h _ (ht.trans_le hu.1)).2 w B hf.le).trans ?_
  have := hf.nonneg
  have := ht.trans_le hu.1
  gcongr
  exact hu.1

theorem avg_global {k : ℕ} (ht : 0 < t) (hf : Continuous f) :
    ContDiff ℝ k (avg a n t f) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (avg_smooth a ht (fun _ _ => hf.continuousAt)).lower le_top

theorem avg_cb (d r k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (n : ℕ) (g : X d → F) (B : ℝ),
      CBd r g B → CBd k (avg a n (2^n)⁻¹ g) (C * (2^n / a.r)^(k-r) * B) := by
  obtain ⟨C, hC, h⟩ := kernel_pds_mass d k
  refine ⟨mass 0 * C, mul_pos (mass_pos _) hC,
    fun a n g B hg => ⟨avg_global a (by positivity) hg.continuous, ?_⟩⟩
  intro w hw x
  obtain ⟨v, u, hv, hu, rfl⟩ :
      ∃ v u : List (Fin d), v.length ≤ k-r ∧ u.length ≤ r ∧ v ++ u = w :=
    ⟨_, _, by simp, by rw [List.length_drop]; omega, List.take_append_drop (k-r) w⟩
  have hp : 0 < ((2 : ℝ)^n)⁻¹ := by positivity
  rw [pds_append, show pds u (avg a n (2^n)⁻¹ g) = avg a n (2^n)⁻¹ (pds u g) from
    funext fun _ => pds_avg a hp.le u (fun _ _ => (hg.lower hu).cAt _)]
  refine (avg_kernel_bound a hp (hg.pds u (by omega)) v).trans ?_
  rw [inv_inv]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hg.nonneg
  rw [mul_assoc _ C]
  apply mul_le_mul_of_nonneg_left _ (mass_pos _).le
  refine (mul_le_mul_of_nonneg_left (h a v (by omega)) (by positivity)).trans ?_
  rw [mul_left_comm, ← mul_pow, ← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact pow_le_pow_right₀ ((le_div_iff₀ a.pos).mpr
    (by rw [one_mul]; exact a.r_le_size.trans (a.small.trans (one_le_pow₀ (by norm_num))))) hv

theorem avg_cb_error (d r k : ℕ) (hk : k ≤ r) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (n : ℕ) (g : X d → F) (B : ℝ),
      CBd r g B → CBd k (g - avg a n (2^n)⁻¹ g)
        (C * ((2^n)⁻¹)^(r-k) * B) := by
  let m := r-k
  refine ⟨fee d m * (2^m)^m, mul_pos (fee_pos ..) (by positivity),
    fun a n g B hg => ⟨(hg.lower hk).reg.sub
      (avg_global a (by positivity) hg.continuous), ?_⟩⟩
  intro w hw x
  have hp : 0 < ((2 : ℝ)^n)⁻¹ := by positivity
  change ‖pds w (fun x => g x - avg a n (2^n)⁻¹ g x) x‖ ≤ _
  rw [pds_sub w ((hg.lower (hw.trans hk)).cAt _)
      ((avg_smooth a hp (fun _ _ => hg.continuous.continuousAt)).lower le_top),
    pds_avg a hp.le w (fun _ _ => (hg.lower (hw.trans hk)).cAt _), ← dist_eq_norm,
    ← avg_zero (n := n) (a := a) (f := pds w g)]
  have h := hg.pds (l := min m n) w (by dsimp [m]; omega)
  refine (avg_gain a le_rfl hp.le hg.nonneg (min_le_right m n)
    (fun _ _ => h.cAt _) (fun v hv => ⟨0, fun _ _ =>
      by rw [dist_zero_right]; exact h.bound v hv.le _⟩)
    0 ⟨le_rfl, hp.le⟩ _ ⟨hp.le, le_rfl⟩).trans ?_
  apply mul_le_mul_of_nonneg_right _ hg.nonneg
  rw [mul_assoc]
  refine mul_le_mul (fee_mono d (min_le_left ..)) ?_
    (pow_nonneg (mul_nonneg hp.le a.size_pos.le) _) (fee_pos ..).le
  change ((2^n)⁻¹ * a.size)^(min m n) ≤ (2^m)^m * ((2^n)⁻¹)^m
  have hs : a.size ≤ 1 := a.small
  refine (pow_le_pow_left₀ (mul_nonneg hp.le a.size_pos.le)
    (mul_le_of_le_one_right hp.le hs) _).trans ?_
  rcases le_total m n with hm | hn
  · rw [min_eq_left hm]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  · rw [← mul_pow]
    refine (pow_le_one₀ hp.le (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))).trans
      (one_le_pow₀ ?_)
    rw [← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hn)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RImpl

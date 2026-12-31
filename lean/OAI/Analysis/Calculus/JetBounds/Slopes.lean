module

public import OAI.Analysis.NormEstimates.ScopedInstances
public import OAI.Analysis.Calculus.JetBounds.Derivative
import OAI.Analysis.Calculus.JetBounds.Pointwise
import OAI.Analysis.Calculus.JetBounds.Special
import OAI.Analysis.Calculus.JetBounds.CompositionDifference
import OAI.Tactic.Cost.PolynomialLoss
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # First variation via pairwise secant estimates

`Slopes k f S A` controls the variation of a C^k-valued family at parameter zero.
It bounds the secants and requires their difference at steps a, b to be
O(max(|a|,|b|)). In particular it suffices for first-order Taylor expansion;
see `Calculus.JetBounds.Slopes.deriv`, `Calculus.JetBounds.Slopes.error`. The formulation via pairs lets us delay taking limits.

Applications in Layer (standalone preparation) and Ascent of Paper I.
We include:
* elementary operations (for nonlinear ones, we transfer Slopes by
  linearization and a bound on the quadratic remainder);
* passage to the derivative;
* change of coordinates: compose with the inverse of `id + d`,
  with d satisfying Slopes.

Unless specified otherwise, the parameter is in [−1, 1] and a
difference quotient compares with parameter zero.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace JetBounds

open scoped FastNormed

section Secant

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Difference quotient from 0 to a. -/
def sec0 (f : ℝ → V) (a : ℝ) : V :=
  a⁻¹ • (f a - f 0)

lemma smul_sec0 (f : ℝ → V) (a : ℝ) : a • sec0 f a = f a - f 0 := by
  by_cases h : a = 0
  · simp [h]
  exact smul_inv_smul₀ h _

@[simp] lemma sec0_const (x : V) (a : ℝ) : sec0 (fun _ => x) a = 0 := by simp [sec0]

lemma sec0_add (f g : ℝ → V) (a : ℝ) :
    sec0 (fun s => f s + g s) a = sec0 f a + sec0 g a := by
  rw [sec0, add_sub_add_comm, smul_add]; rfl

lemma sec0_neg (f : ℝ → V) (a : ℝ) :
    sec0 (fun s => -f s) a = -sec0 f a := by
  rw [sec0, sec0, ← smul_neg, neg_sub_neg, neg_sub]

lemma sec0_apply {ι : Type*} (f : ℝ → ι → V) (a : ℝ) (i : ι) :
    sec0 f a i = sec0 (fun s => f s i) a := rfl

end Secant

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Parameter derivative at zero. -/
def var0 {ι : Type*} (f : ℝ → ι → F) (x : ι) : F := deriv (fun a => f a x) 0

/-- C^k bounds for a family on the parameter range [−1, 1], for its secants,
and for the difference of any two secants (giving a quadratic Taylor error). -/
structure Slopes (k : ℕ) (f : ℝ → E → F) (S : Set E) (A : ℝ) : Prop where
  slice {a : ℝ} : |a| ≤ 1 → JetBoundOn k 1 1 (f a) S A
  sec {a : ℝ} : a ≠ 0 → |a| ≤ 1 → JetBoundOn k 1 1 (sec0 f a) S A
  pair {a b : ℝ} : a ≠ 0 → |a| ≤ |b| → |b| ≤ 1 →
    JetBoundOn k 1 1 (fun x => sec0 f a x - sec0 f b x) S (A * |b|)

namespace Slopes

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {k k' : ℕ} {S S' : Set E} {f g : ℝ → E → F} {A B : ℝ}

lemma zero_slice (h : Slopes k f S A) : JetBoundOn k 1 1 (f 0) S A := h.slice (by simp)
lemma nonneg (h : Slopes k f S A) (hS : S.Nonempty) : 0 ≤ A := h.zero_slice.nonneg hS

lemma weaken (h : Slopes k f S A) (hAB : A ≤ B) : Slopes k f S B where
  slice ha := (h.slice ha).weaken hAB
  sec ha h1 := (h.sec ha h1).weaken hAB
  pair ha hab hb := (h.pair ha hab hb).weaken
    (mul_le_mul_of_nonneg_right hAB (abs_nonneg _))

lemma weaken' (h : Slopes k f S A) (hAB : S.Nonempty → A ≤ B) : Slopes k f S B := by
  rcases Set.eq_empty_or_nonempty S with rfl | hS
  · constructor <;> simp [JetBoundOn]
  exact h.weaken (hAB hS)

lemma subset (h : Slopes k f S A) (hS : S' ⊆ S) : Slopes k f S' A where
  slice ha := (h.slice ha).subset hS
  sec ha h1 := (h.sec ha h1).subset hS
  pair ha hab hb := (h.pair ha hab hb).subset hS

lemma order (h : Slopes k f S A) (hk : k' ≤ k) : Slopes k' f S A where
  slice ha := (h.slice ha).order hk
  sec ha h1 := (h.sec ha h1).order hk
  pair ha hab hb := (h.pair ha hab hb).order hk

lemma congr (h : Slopes k f S A) (hg : ∀ a, |a| ≤ 1 → ∀ x ∈ S, g a =ᶠ[𝓝 x] f a) :
    Slopes k g S A := by
  have hsec (a : ℝ) (ha : |a| ≤ 1) (x) (hx : x ∈ S) : sec0 g a =ᶠ[𝓝 x] sec0 f a := by
    filter_upwards [hg a ha x hx, hg 0 (by simp) x hx] with y h1 h0
    simp [sec0, h1, h0]
  exact {
    slice ha x hx := (h.slice ha x hx).congr (hg _ ha x hx)
    sec ha h1 x hx := (h.sec ha h1 x hx).congr (hsec _ h1 x hx)
    pair ha hab hb x hx := (h.pair ha hab hb x hx).congr
      ((hsec _ (hab.trans hb) x hx).sub (hsec _ hb x hx))
  }

lemma fixed {u : E → F} (hu : JetBoundOn k 1 1 u S A) : Slopes k (fun _ => u) S A where
  slice _ := hu
  sec _ _ x hx := by
    rw [sec0_const]
    exact JetBoundAt.zero.weaken (hu x hx).nonneg
  pair _ _ _ x hx := by
    simp only [sec0_const, sub_self]
    exact JetBoundAt.zero.weaken (mul_nonneg (hu x hx).nonneg (abs_nonneg _))

lemma const (c : F) : Slopes k (fun _ _ => c) S ‖c‖ := fixed (.const c)

lemma add (h : Slopes k f S A) (h' : Slopes k g S B) :
    Slopes k (fun a x => f a x + g a x) S (A + B) := by
  change Slopes k (fun a => f a + g a) S _
  exact {
    slice ha := (h.slice ha).add (h'.slice ha)
    sec ha h1 := by rw [sec0_add]; exact (h.sec ha h1).add (h'.sec ha h1)
    pair ha hab hb := by
      simp only [sec0_add, Pi.add_apply]
      simp_rw [add_sub_add_comm]
      rw [add_mul]
      exact (h.pair ha hab hb).add (h'.pair ha hab hb)
  }

lemma neg (h : Slopes k f S A) :
    Slopes k (fun a x => -f a x) S A := by
  change Slopes k (fun a => -f a) S _
  exact {
    slice ha := (h.slice ha).neg
    sec ha h1 := by rw [sec0_neg]; exact (h.sec ha h1).neg
    pair ha hab hb := by
      simpa only [sec0_neg, Pi.neg_apply, neg_sub_neg, neg_sub] using (h.pair ha hab hb).neg
  }

lemma sub (h : Slopes k f S A) (h' : Slopes k g S B) :
    Slopes k (fun a x => f a x - g a x) S (A + B) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma weight {w : E → F →L[ℝ] G} (h : Slopes k f S A)
    (hw : JetBoundOn k 1 1 w S B) :
    Slopes k (fun a x => w x (f a x)) S (B * A) := by
  have e a : sec0 (fun t x => w x (f t x)) a = fun x => w x (sec0 f a x) := by
    funext x
    simp [sec0]
  exact {
    slice ha := hw.clm_apply (h.slice ha)
    sec ha h1 := by rw [e]; exact hw.clm_apply (h.sec ha h1)
    pair ha hab hb := by
      rw [e, e]
      simp_rw [← map_sub, mul_assoc]
      exact hw.clm_apply (h.pair ha hab hb)
  }

lemma map (L : F →L[ℝ] G) (h : Slopes k f S A) :
    Slopes k (fun a x => L (f a x)) S (‖L‖ * A) :=
  h.weight (.const L)

lemma prodMk (h : Slopes k f S A) {g : ℝ → E → G} (h' : Slopes k g S B) :
    Slopes k (fun a x => (f a x, g a x)) S (A + B) where
  slice ha := (h.slice ha).prodMk (h'.slice ha)
  sec ha h1 := (h.sec ha h1).prodMk (h'.sec ha h1)
  pair ha hab hb := by rw [add_mul]; exact (h.pair ha hab hb).prodMk (h'.pair ha hab hb)

lemma head_diff (h : Slopes k f S A) {a : ℝ} (ha : a ≠ 0) (h1 : |a| ≤ 1) :
    JetBoundOn k 1 1 (fun x => f a x - f 0 x) S (A * |a|) := by
  change JetBoundOn _ _ _ (f a - f 0) _ _
  rw [← smul_sec0, mul_comm]
  exact (h.sec ha h1).const_smul a

lemma spatial
    (h : Slopes (k + 1) f S A) (hS : IsOpen S) :
    Slopes k (fun a => fderiv ℝ (f a)) S ((k + 1) * A) := by
  suffices Slopes k (fun a => fderiv ℝ (f a)) S (((k : ℝ) + 1) ^ max (1 : ℝ) 1 / 1 * A) by simpa
  have hd {g : E → F} {B} (hg : JetBoundOn (k + 1) 1 1 g S B) {x} (hx : x ∈ S) :
      DifferentiableAt ℝ g x := (hg x hx).smooth.differentiableAt (by simp)
  have he {a} (ha : |a| ≤ 1) {x} (hx : x ∈ S) :
      sec0 (fun a => fderiv ℝ (f a)) a x = fderiv ℝ (sec0 f a) x := by
    rw [sec0, sec0, fderiv_const_smul_field, Pi.smul_apply, Pi.smul_apply,
      fderiv_sub (hd (h.slice ha) hx) (hd h.zero_slice hx)]; rfl
  constructor
  · exact fun ha => (h.slice ha).fderiv zero_lt_one
  · intro a ha ha1 x hx
    apply ((h.sec ha ha1).fderiv zero_lt_one x hx).congr
    filter_upwards [hS.mem_nhds hx] with y hy using he ha1 hy
  · intro a b ha hab hb x hx
    have ha1 := hab.trans hb
    have hb0 := abs_pos.mp ((abs_pos.mpr ha).trans_le hab)
    rw [mul_assoc]
    apply ((h.pair ha hab hb).fderiv zero_lt_one x hx).congr
    filter_upwards [hS.mem_nhds hx] with y hy
    rw [he ha1 hy, he hb hy, fderiv_fun_sub (hd (h.sec ha ha1) hy) (hd (h.sec hb0 hb) hy)]

/-! ## Nonlinear estimates -/

/-- Use an approximate variation from a model family, with quadratic error. -/
lemma approx {C : ℝ} (h : Slopes k g S A)
    (slice : ∀ {a : ℝ}, |a| ≤ 1 → JetBoundOn k 1 1 (f a) S B)
    (err : ∀ {a : ℝ}, a ≠ 0 → |a| ≤ 1 →
      JetBoundOn k 1 1 (fun x => f a x - f 0 x - (g a x - g 0 x)) S (C * |a| ^ 2)) :
    Slopes k f S (max B (A + 2 * C)) := by
  have e {a} (ha : a ≠ 0) (ha1 : |a| ≤ 1) :
      JetBoundOn k 1 1 (fun x => sec0 f a x - sec0 g a x) S (C * |a|) := by
    have hj := (err ha ha1).const_smul a⁻¹
    rw [Real.norm_eq_abs, abs_inv, sq, mul_left_comm, inv_mul_cancel_left₀ (abs_ne_zero.mpr ha)] at hj
    simpa only [sec0, Pi.smul_apply, Pi.sub_apply, ← smul_sub] using hj
  have nn {x} (hx : x ∈ S) : 0 ≤ C := by simpa using (e one_ne_zero (by simp) x hx).nonneg
  rw [two_mul]
  refine ⟨fun h => (slice h).weaken (le_max_left ..), ?_, ?_⟩
  · intro a ha ha1 x hx
    have j := (h.sec ha ha1 x hx).add (e ha ha1 x hx)
    simp only [add_sub_cancel] at j
    exact j.weaken (le_max_of_le_right (add_le_add le_rfl
      ((mul_le_of_le_one_right (nn hx) ha1).trans (le_add_of_nonneg_right (nn hx)))))
  · intro a b ha hab hb1 x hx
    have hb := abs_pos.mp ((abs_pos.mpr ha).trans_le hab)
    have ja := (e ha (hab.trans hb1) x hx).weaken (mul_le_mul_of_nonneg_left hab (nn hx))
    have j := (h.pair ha hab hb1 x hx).add (ja.sub (e hb hb1 x hx))
    simp only [← add_mul, sub_add_sub_comm, add_sub_cancel] at j
    exact j.weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma bilin (L : F →L[ℝ] G →L[ℝ] H) (h : Slopes k f S A)
    {g : ℝ → E → G} (h' : Slopes k g S B) :
    Slopes k (fun a x => L (f a x) (g a x)) S (4 * (‖L‖ * (A * B))) := by
  have lin := (h.weight (h'.zero_slice.map L.flip)).add (h'.weight (h.zero_slice.map L))
  refine (lin.approx (fun ha => (h.slice ha).bilin L (h'.slice ha))
    (C := ‖L‖ * (A * B)) ?_).weaken' ?_
  · intro a ha ha1 x hx
    have err := (h.head_diff ha ha1 x hx).bilin L (h'.head_diff ha ha1 x hx)
    refine (err.weaken (le_of_eq (by ring))).congr (.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.flip_apply, map_sub, sub_apply]
    abel
  · intro hS
    rw [ContinuousLinearMap.opNorm_flip]
    exact max_le (le_mul_of_one_le_left
      (mul_nonneg (norm_nonneg L) (mul_nonneg (h.nonneg hS) (h'.nonneg hS))) (by norm_num))
      (le_of_eq (by ring))

lemma smul {r : ℝ → E → ℝ} (hr : Slopes k r S A) (hf : Slopes k f S B) :
    Slopes k (fun a x => r a x • f a x) S (4 * (A * B)) := by
  refine (hr.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf).weaken' fun hS => ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul_le_of_le_one_left (mul_nonneg (hr.nonneg hS) (hf.nonneg hS))
    ContinuousLinearMap.opNorm_lsmul_le

section Reciprocal

variable {f : ℝ → E → ℝ}

lemma inv_bound (h : Slopes k f S A)
    (hn : ∀ a : ℝ, |a| ≤ 1 → ∀ x ∈ S, f a x ≠ 0)
    (hg : ∀ a : ℝ, |a| ≤ 1 → JetBoundOn k 1 1 (fun x => (f a x)⁻¹) S B) :
    Slopes k (fun a x => (f a x)⁻¹) S (max B (B ^ 2 * A + 2 * (B ^ 3 * A ^ 2))) := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hne (a : ℝ) (ha : |a| ≤ 1) (x : E) (hx : x ∈ S) : ∀ᶠ y in 𝓝 x, f a y ≠ 0 :=
    (h.slice ha x hx).smooth.continuousAt.eventually_ne (hn a ha x hx)
  -- linearization −1/f(0)²
  have j0 := hg 0 h0
  have w := (j0.mul j0).neg.map (ContinuousLinearMap.mul ℝ ℝ)
  rw [ContinuousLinearMap.opNorm_mul, one_mul] at w
  rw [sq B]
  refine (h.weight w).approx (fun ha => hg _ ha) ?_
  intro a ha ha1 x hx
  have d := h.head_diff ha ha1 x hx
  have j := (((j0 x hx).mul (j0 x hx)).mul (hg a ha1 x hx)).mul (d.mul d)
  refine (j.weaken (le_of_eq (by ring))).congr ?_
  filter_upwards [hne a ha1 x hx, hne 0 h0 x hx] with y hya hy0
  simp only [ContinuousLinearMap.mul_apply']
  field_simp
  ring

lemma inv_half (h : Slopes k f S A) (hA : 1 ≤ A)
    (hn : ∀ a : ℝ, |a| ≤ 1 → ∀ x ∈ S, 1 / 2 ≤ ‖f a x‖)
    (hB : (4 * A) ^ k * 4 ≤ B) :
    Slopes k (fun a x => (f a x)⁻¹) S (max B (B ^ 2 * A + 2 * (B ^ 3 * A ^ 2))) := by
  have ho : (0 : ℝ) < 1 / 2 := by norm_num
  refine h.inv_bound (fun a ha x hx => norm_pos_iff.mp (ho.trans_le (hn a ha x hx))) ?_
  intro a ha x hx
  have hA' : 1 ≤ 4 * A := one_le_mul_of_one_le_of_one_le (by norm_num) hA
  have hj := ((h.slice ha x hx).inv_shrink ho (hn a ha x hx)).scale hA'
  have he : 4 * A * (1 / 2 / (2 * A) * 1) = 1 := by field_simp; norm_num
  rw [he, show (2 : ℝ) / (1 / 2) = 4 by norm_num] at hj
  exact hj.weaken hB

end Reciprocal

/-! ## Passage to the derivative -/

variable {x : E} [CompleteSpace F]

private lemma small {r : ℝ} (hr : 0 < r) : ∀ᶠ a : ℝ in 𝓝[≠] 0, a ≠ 0 ∧ |a| ≤ r := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds 0 hr)] with a ha hb
  exact ⟨ha, by simpa [Metric.mem_closedBall] using hb⟩

lemma deriv (h : Slopes k f S A) (hx : x ∈ S) :
    HasDerivAt (fun a => f a x) (var0 f x) 0 := by
  let q := fun a => sec0 f a x
  have hc : Cauchy (Filter.map q (𝓝[≠] 0)) := by
    rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero]
    have hl : Tendsto (fun a : ℝ => |a|) (𝓝[≠] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).abs
    have hm : Tendsto (fun p : ℝ × ℝ => A * max |p.1| |p.2|)
        (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 0) := by
      simpa using ((hl.comp tendsto_fst).max (hl.comp tendsto_snd)).const_mul A
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hm
    filter_upwards [tendsto_fst.eventually (small zero_lt_one),
      tendsto_snd.eventually (small zero_lt_one)] with ⟨a, b⟩ ⟨ha, ha1⟩ ⟨hb, hb1⟩
    change dist (q a) (q b) ≤ A * max |a| |b|
    rcases le_total |a| |b| with hab | hab
    · rw [dist_eq_norm, max_eq_right hab]
      exact (h.pair ha hab hb1 x hx).norm_le
    · rw [dist_comm, dist_eq_norm, max_eq_left hab]
      exact (h.pair hb hab ha1 x hx).norm_le
  have hd : HasDerivAt (fun a => f a x) (Filter.map q (𝓝[≠] 0)).lim 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add]
    exact hc.le_nhds_lim
  rw [var0, hd.deriv]
  exact hd

lemma tendsto_sec (h : Slopes k f S A) (hx : x ∈ S) :
    Tendsto (fun a => sec0 f a x) (𝓝[≠] 0) (𝓝 (var0 f x)) := by
  have ht := (h.deriv hx).tendsto_slope_zero
  simp only [zero_add] at ht
  exact ht

lemma variation [ProperSpace E] (h : Slopes (k + 1) f S A) (hS : IsOpen S) :
    JetBoundOn k 1 1 (var0 f) S A :=
  JetBoundOn.of_pointwise hS zero_lt_one
    ((small zero_lt_one).mono fun _ ha => h.sec ha.1 ha.2)
    (fun _ hx => h.tendsto_sec hx)

/-- Linear convergence rate of the secants in C^k. -/
lemma error [ProperSpace E] (h : Slopes (k + 1) f S A) (hS : IsOpen S)
    {a : ℝ} (ha : a ≠ 0) (ha1 : |a| ≤ 1) :
    JetBoundOn k 1 1 (fun x => sec0 f a x - var0 f x) S (A * |a|) := by
  have hj : ∀ᶠ b in 𝓝[≠] 0, JetBoundOn (k + 1) 1 1
    (fun x => sec0 f a x - sec0 f b x) S (A * |a|) := by
    filter_upwards [small (abs_pos.mpr ha)] with b hb
    simpa only [neg_sub] using (h.pair hb.1 hb.2 ha1).neg
  exact JetBoundOn.of_pointwise hS zero_lt_one hj
    (fun _ hx => tendsto_const_nhds.sub (h.tendsto_sec hx))

end Slopes

/-! ## Change of coordinates -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Crude homogeneous jet bound for a map. -/
structure JetMap (k : ℕ) (f : E → F) (S : Set E) (T : Set F) (A : ℝ) : Prop where
  maps : MapsTo f S T
  smooth : ∀ x ∈ S, ContDiffAt ℝ k f x
  bound : ∀ x ∈ S, jetSeminorm k 1 1 f x ≤ A

section JetMap

variable {k k' : ℕ} {S : Set E} {T : Set F} {f : E → F} {A B : ℝ}

lemma JetMap.order (h : JetMap k f S T A) (hk : k' ≤ k) : JetMap k' f S T A :=
  ⟨h.maps, fun x hx => (h.smooth x hx).of_le (Nat.cast_le.mpr hk), fun x hx =>
    (jetSeminorm_mono hk le_rfl le_rfl).trans (h.bound x hx)⟩

lemma JetBoundOn.viaMap {g : F → G} (hg : JetBoundOn k 1 1 g T B) (hf : JetMap k f S T A) :
    JetBoundOn k 1 1 (fun x => g (f x)) S (max 1 A ^ k * B) := by
  intro x hx
  refine (hg _ (hf.maps hx)).comp_scale (hf.smooth x hx) (le_max_left ..) ?_
  rw [mul_one]
  exact (hf.bound x hx).trans (le_max_right ..)

lemma Slopes.viaMap {g : ℝ → F → G} (hg : Slopes k g T B) (hf : JetMap k f S T A) :
    Slopes k (fun a x => g a (f x)) S (max 1 A ^ k * B) where
  slice ha := (hg.slice ha).viaMap hf
  sec ha h1 := (hg.sec ha h1).viaMap hf
  pair ha hab hb := by rw [mul_assoc]; exact (hg.pair ha hab hb).viaMap hf

lemma Slopes.pull {v : E → F} {f : ℝ → F → G}
    (h : Slopes k f T A) (hv : JetBoundOn k 1 1 v S B)
    (hS : MapsTo v S T) : Slopes k (fun a x => f a (v x)) S (max 1 B ^ k * A) :=
  h.viaMap ⟨hS, fun _ => hv.smooth, fun x hx => (hv x hx).hle⟩

lemma JetBoundOn.displace {d : E → E} {T : Set E} (hd : JetBoundOn k 1 1 d S A)
    (hm : MapsTo (fun x => x + d x) S T) :
    JetMap k (fun x => x + d x) S T (1 + A) where
  maps := hm
  smooth x hx := contDiffAt_id.add (hd x hx).smooth
  bound x hx := (jetSeminorm_add contDiffAt_id (hd x hx).smooth).trans <|
    add_le_add (jetSeminorm_id.trans (by simp)) (hd x hx).hle

end JetMap

/-- Pull a family `u` back by the inverse of `x ↦ x + d a x`. Assume slice bounds
on that inverse and slope bounds on `d` and `u`. Lose two spatial derivatives. -/
lemma Slopes.change (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    ∃ C : ℕ, ∀ {d i : ℝ → E → E} {u : ℝ → E → F} {S : Set E} {K : ℝ},
      let g a x := x + d a x
      IsOpen S → Convex ℝ S → 2 ≤ K →
      Slopes (k + 2) d S K →
      (∀ a, |a| ≤ 1 → MapsTo (g a) S S) →
      (∀ a, |a| ≤ 1 → JetMap (k + 2) (i a) S S K) →
      (∀ a, |a| ≤ 1 → InvOn (i a) (g a) S S) →
      Slopes (k + 2) u S K →
      Slopes k (fun a x => u a (i a x)) S (3 * K ^ C) := by
  costs C =>
    intro d i u S K g ho hc hK hd hm hi he hu
    let v a x := u a (i a x)
    let L x := fderiv ℝ (v 0) (g 0 x)
    -- first-order model: variation of u, minus velocity d applied to the
    -- derivative of v₀; pull back by the fixed chart
    let w a x := u a (i 0 x) - L (i 0 x) (d a (i 0 x))
    have hz : |(0 : ℝ)| ≤ 1 := by simp
    have chart {a} (ha : |a| ≤ 1) :=
      (hd.slice ha).displace (hm a ha)
    have slice {a} (ha : |a| ≤ 1) := (hu.slice ha).viaMap (hi a ha)
    have h₁ := Nat.le_succ (k + 1)
    have h₂ := (Nat.le_succ k).trans h₁
    have hL := ((slice hz).fderiv zero_lt_one).viaMap ((chart hz).order h₁)
    have model := ((hu.order h₁).sub ((hd.order h₁).weight hL)).viaMap ((hi 0 hz).order h₁)
    change Slopes _ w _ _ at model
    refine ((model.order (Nat.le_succ k)).approx
      (fun ha => (slice ha).order h₂) (C := K ^ C) ?_).weaken ?_
    · intro a ha ha1
      let dg x := g a x - g 0 x
      have diff : JetBoundOn k 1 1 dg S (K * |a|) := by
        simp only [dg, g, add_sub_add_left_eq_sub]
        exact (hd.order h₂).head_diff ha ha1
      let dw x := w a x - w 0 x
      let err x := v 0 (g a x) - v 0 (g 0 x) - L x (dg x)
      let err' x := dw (g a x) - dw (g 0 x)
      -- error under the a-chart is minus these two differences
      have hx : ∀ x ∈ S,
          v a x - v 0 x - dw x = -(err (i a x) + err' (i a x)) := by
        intro x hx
        have e := (he 0 hz).1 ((hi a ha1).maps hx)
        have edg z : dg z = d a z - d 0 z := add_sub_add_left_eq_sub ..
        unfold err err'
        rw [edg, (he a ha1).2 hx]
        simp only [v, dw, w, e, map_sub]
        abel
      intro x hs
      have hx' := (hi a ha1).maps hs
      have sub := hc.segment_subset (hm 0 hz hx') (hm a ha1 hx')
      have j₀ := (chart hz).order h₂
      have j := (chart ha1).order h₂
      have h2 : 2 ≤ 1 + K := by linarith only [hK]
      have hj := ((slice hz).subset sub).comp_rem_unit h2
        (j₀.smooth _ hx') (j.smooth _ hx') (j₀.bound _ hx') (j.bound _ hx') (diff _ hx').le
      have hj' := ((model.head_diff ha ha1).subset sub).comp_sub_unit h2
        (j₀.smooth _ hx') (j.smooth _ hx') (j₀.bound _ hx') (j.bound _ hx') (diff _ hx').le
      change JetBoundAt _ _ _ err _ _ at hj
      change JetBoundAt _ _ _ err' _ _ at hj'
      have ji := (hi a ha1).order h₂
      have hg := (hj.add hj').neg.comp_scale (r := 1) (ji.smooth x hs) (one_le_two.trans hK)
        (by simpa only [mul_one] using ji.bound x hs)
      refine (hg.weaken ?_).congr ((ho.eventually_mem hs).mono hx)
      rw [mul_pow K |a|, mul_assoc _ (_ * |a|), mul_mul_mul_comm _ |a|, ← sq]
      cost
    · apply max_le
      · exact le_trans (show _ ≤ K ^ C by cost)
          (le_mul_of_one_le_left (by positivity) (by norm_num))
      · rw [show 3 * K ^ C = K ^ C + 2 * K ^ C by ring]
        exact add_le_add (by cost) le_rfl

end JetBounds

end

end OAI.Analysis.Calculus

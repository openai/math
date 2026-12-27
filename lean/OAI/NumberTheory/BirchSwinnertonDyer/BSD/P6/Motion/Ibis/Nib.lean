module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Curve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Bin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Taylor
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.TaylorSeries
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum

/-!
# Quill: algebra and reparametrization
-/

@[expose] public noncomputable section

/-!
## Scalar plots and jets
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Motion.Ibis

open CategoryTheory P3.Vol P3.Jensen

open P4.Interp Filter
open scoped Topology

/-- Unit disk plot. -/
def Hol (φ : ℂ → ℂ) : Prop := ∀ ⦃w : ℂ⦄, ‖w‖ < 1 → AnalyticAt ℂ φ w

variable {φ ψ : ℂ → ℂ}

/-- Affine plot. -/
def affine (c r w : ℂ) := c + r*w

theorem hol_affine (c r) : Hol (affine c r) :=
  fun _ _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id)

theorem hol_traj (x bend) : Hol (traj x bend) := by
  cases bend
  · exact fun _ _ => analyticAt_const.add analyticAt_id
  · exact fun _ hw => analyticAt_const.add (Chart.analyticAt_g _ hw)

namespace Hol

variable (h : Hol φ)
include h

lemma zero : AnalyticAt ℂ φ 0 := h (by simp)

lemma pow (k : ℕ) : Hol (φ^k) := fun _ hw => (h hw).pow k

lemma sub (g : Hol ψ) : Hol (φ - ψ) := fun _ hw => (h hw).sub (g hw)

lemma closed {r : ℝ} (hr : r < 1) : AnalyticOnNhd ℂ φ (Metric.closedBall 0 r) :=
  fun w hw => h (lt_of_le_of_lt (by simpa using hw) hr)

lemma halfBound : ∃ B : ℝ, ∀ w : ℂ, ‖w‖ ≤ 1/2 → ‖φ w‖ ≤ B := by
  simpa using (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (h.closed (r := 1/2) (by norm_num)).continuousOn

end Hol


private lemma stamp_ps (φ n) : stamp φ n = (taylor 0 φ).coeff n := (coeff_taylor ..).symm

lemma stamp_sub (hf : AnalyticAt ℂ φ 0) (hg : AnalyticAt ℂ ψ 0) :
    stamp (φ-ψ) = stamp φ - stamp ψ := by
  funext n
  simp only [stamp, Pi.sub_apply, iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, sub_div]

lemma stamp_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) (n) :
    stamp (∑ i ∈ s, f i) n = ∑ i ∈ s, stamp (f i) n := by
  simp [stamp_ps, taylor_sum hf]

lemma stamp_scale (c : ℂ) (φ : ℂ → ℂ) (n) :
    stamp (fun w => c * φ w) n = c * stamp φ n := by
  rw [stamp, stamp, iteratedDeriv_const_mul_field, mul_div_assoc]

lemma Hol.half (hf : Hol φ) {B : ℝ} (h : ∀ w, ‖w‖ ≤ 1/2 → ‖φ w‖ ≤ B) (n) :
    ‖stamp φ n‖ ≤ B * 2^n := by
  simpa [stamp_ps] using norm_coeff_taylor (r := 1/2) (by norm_num)
    (hf.closed (by norm_num)) (by simpa using h) n

lemma Hol.unit (hf : Hol φ) {B : ℝ} (h : ∀ w, ‖w‖ < 1 → ‖φ w‖ ≤ B) (n) :
    ‖stamp φ n‖ ≤ B := by
  rw [stamp_ps]
  have c : ContinuousAt (fun r : ℝ => B / r^n) 1 := by fun_prop (disch := simp)
  rw [show B = B / 1^n by simp]
  refine ge_of_tendsto (c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr0
  exact norm_coeff_taylor hr0 (hf.closed hr) (fun w hw => h w (lt_of_le_of_lt (by simpa using hw) hr)) n

lemma stamp_affine (c r : ℂ) (k : ℕ) :
    stamp (affine c r ^ k) = Formal.bin c r k := by
  funext n
  have ea : affine c r ^ k = ∑ m ∈ Finset.range (k+1),
      fun w => Formal.bin c r k m * w^m := by
    ext1 w
    rw [Pi.pow_apply, Finset.sum_apply, affine, add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Formal.bin]
    ring
  rw [ea, stamp_sum]
  swap
  · exact fun _ _ => analyticAt_const.mul (analyticAt_id.pow _)
  have e (m : ℕ) : stamp (fun w => w^m) n = if m = n then 1 else 0 := by
    change stamp (id^m) n = _
    rw [stamp_ps, taylor_pow analyticAt_id, taylor_id]
    simp [PowerSeries.coeff_X_pow, eq_comm]
  simp_rw [stamp_scale, e]
  simp
  exact fun h => (Formal.bin_of_lt _ _ h).symm

variable {n : ℕ}

lemma rune_affine (c r : ℂ) (k) (i j : JetIx n) :
    rune (affine c r ^ k) i j = digit c r i j k := by rw [rune, stamp_affine]; rfl

lemma rune_one (i j : JetIx n) :
    rune 1 i j = if i = j then 1 else 0 := by
  rw [← pow_zero (affine 0 0), rune_affine, digit_zero]

lemma rune_mul (hf : AnalyticAt ℂ φ 0) (hg : AnalyticAt ℂ ψ 0) (i j : JetIx n) :
    rune (φ*ψ) i j = ∑ x, rune φ x j * rune ψ i x := by
  have e : stamp (φ*ψ) = fun k =>
      ∑ p ∈ Finset.antidiagonal k, stamp φ p.1 * stamp ψ p.2 := by
    funext k
    simp [stamp_ps, taylor_mul hf hg, PowerSeries.coeff_mul]
  rw [rune, e, toe_cauchy _ (by simp) (by simp), map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => digitPart_mul ..

lemma rune_le {B : ℝ} (hB : 0 ≤ B) (h : ∀ k < n, ‖stamp φ k‖ ≤ B)
    (i j : JetIx n) : ‖rune φ i j‖ ≤ B := by
  refine (digitPart_norm ..).trans ?_
  rw [toe]
  split
  · exact h _ (lt_of_le_of_lt (Nat.sub_le ..) i.1.isLt)
  · simpa

lemma Hol.rune_half (hf : Hol φ) {B : ℝ} (h : ∀ w, ‖w‖ ≤ 1/2 → ‖φ w‖ ≤ B)
    (i j : JetIx n) : ‖rune φ i j‖ ≤ B * 2^n := by
  have h0 : 0 ≤ B := (norm_nonneg _).trans (h 0 (by simp))
  exact rune_le (by positivity) (fun k hk => (hf.half h _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk.le) h0)) ..

lemma Hol.rune_unit (hf : Hol φ) {B : ℝ} (h : ∀ w, ‖w‖ < 1 → ‖φ w‖ ≤ B)
    (i j : JetIx n) : ‖rune φ i j‖ ≤ B :=
  rune_le ((norm_nonneg _).trans (h 0 (by simp))) (fun _ _ => hf.unit h _) ..

end BSD.P6.Motion.Ibis

/-!
## Recombining through a change of disk
-/

namespace BSD.P6.Motion.Ibis

open CategoryTheory P3.Vol P3.Jensen


variable {n m : ℕ} {f g : ℂ → ℂ}

lemma rune_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (i j : JetIx n) : rune (f-g) i j = rune f i j - rune g i j := by
  unfold rune
  rw [stamp_sub hf hg]
  by_cases h : j.1 ≤ i.1 <;> simp [toe, h]

lemma rune_sum {ι : Type*} {s : Finset ι} {φ : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (φ i) 0) (i j : JetIx n) :
    rune (∑ k ∈ s, φ k) i j = ∑ k ∈ s, rune (φ k) i j := by
  unfold rune toe
  split
  · rw [stamp_sum hf, map_sum]
  · simp

def prefixAt (f : ℂ → ℂ) (n : ℕ) (w : ℂ) :=
  ∑ k ∈ Finset.range n, stamp f k * w^k

lemma prefix_comp (f : ℂ → ℂ) (n : ℕ) (g : ℂ → ℂ) :
    prefixAt f n ∘ g = ∑ k : Fin n, fun w => stamp f k * g w ^ k.val := by
  ext1
  rw [Function.comp_apply, prefixAt, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]

lemma analyticAt_prefix (f : ℂ → ℂ) (n : ℕ) (w : ℂ) : AnalyticAt ℂ (prefixAt f n) w :=
  Finset.analyticAt_fun_sum _ (fun _ _ => analyticAt_const.mul (analyticAt_id.pow _))

/-- Rectangular recombination weights. -/
def feed (g : ℂ → ℂ) (i j : JetIx n) (k l : JetIx m) : ℝ :=
  if l = (⟨0, by have := k.1.isLt; omega⟩, j.2) then rune (g^k.1.val) i (j.1, k.2) else 0

lemma rune_prefix (hg : AnalyticAt ℂ g 0) (f : ℂ → ℂ) (m : ℕ) (i j : JetIx n) :
    rune (prefixAt f m ∘ g) i j =
      ∑ k : JetIx m, ∑ l : JetIx m, feed g i j k l * rune f k l := by
  rw [prefix_comp, rune_sum, Fintype.sum_prod_type]
  swap
  · exact fun _ _ => analyticAt_const.mul (hg.pow _)
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [feed, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, _root_.ite_true]
  by_cases h : j.1 ≤ i.1
  · simp only [rune, toe, h, stamp_scale]
    rw [_root_.ite_eq_left trivial, digitPart_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp
    rw [mul_comm, _root_.ite_eq_left]
    · rfl
    · exact Nat.zero_le _
  · simp [rune, toe, h]

lemma rune_replot (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (i j : JetIx n) :
    rune (f ∘ g) i j = ∑ k : JetIx n, ∑ l : JetIx n, feed g i j k l * rune f k l := by
  rw [← rune_prefix hg, ← sub_eq_zero,
    ← rune_sub (AnalyticAt.comp (by rwa [hg0]) hg) ((analyticAt_prefix ..).comp hg)]
  obtain ⟨B,hB,e⟩ := hf.exists_eq_sum_add_pow_mul n
  have hd : f ∘ g - prefixAt f n ∘ g = g^n * (B ∘ g) := by
    ext1 w
    simp only [Pi.sub_apply, Function.comp_apply, prefixAt, stamp, Pi.mul_apply, Pi.pow_apply]
    rw [e]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div]
    simp_rw [mul_comm (_^_) (iteratedDeriv _ _ _)]
    abel
  rw [hd, rune, toe]
  split
  · have hc := AnalyticAt.comp (g := B) (by rwa [hg0]) hg
    have h : n ≤ analyticOrderAt (g^n * (B ∘ g)) 0 := by
      rw [analyticOrderAt_mul (hg.pow _) hc, analyticOrderAt_pow hg, nsmul_eq_mul]
      exact le_self_add.trans' (le_mul_of_one_le_right' (Order.one_le_iff_ne_zero.mpr
        (analyticOrderAt_ne_zero.mpr ⟨hg,hg0⟩)))
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ((hg.pow n).mul hc)] at h
    simp [stamp, h _ (lt_of_le_of_lt (Nat.sub_le ..) i.1.isLt)]
  · simp

lemma feed_unit (hg : Hol g) (h : ∀ w, ‖w‖ < 1 → ‖g w‖ ≤ 1)
    (i j : JetIx n) (k l : JetIx m) : ‖feed g i j k l‖ ≤ 1 := by
  rw [feed]
  split
  · apply (hg.pow _).rune_unit
    exact fun w hw => by rw [Pi.pow_apply, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h w hw)
  · simp

lemma feed_half (hg : Hol g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n) (i j k l : JetIx n), ‖feed g i j k l‖ ≤ Real.exp (C*n) := by
  obtain ⟨B,h⟩ := hg.halfBound
  have h0 : 0 ≤ B := (norm_nonneg _).trans (h 0 (by simp))
  refine ⟨(B+1)*2, by positivity, fun n i j k l => ?_⟩
  rw [feed, mul_comm _ (n:ℝ), Real.exp_nat_mul]
  split
  · refine ((hg.pow _).rune_half (B := (B+1)^n) ?_ _ _).trans ?_
    · intro w hw
      rw [Pi.pow_apply, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) ((h w hw).trans (by linarith)) _).trans
        (pow_le_pow_right₀ (by linarith) k.1.isLt.le)
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((B+1)*2)]) _
  · rw [norm_zero]; positivity

lemma prefix_error (hf : Hol f) {B : ℝ} (h : ∀ w, ‖w‖ < 1 → ‖f w‖ ≤ B)
    {ρ : ℝ} (hρ : ρ < 1) {w : ℂ} (hw : ‖w‖ ≤ ρ) (n) :
    ‖f w - prefixAt f n w‖ ≤ B * ρ^n * (1-ρ)⁻¹ := by
  have hs : HasSum (fun k => stamp f (k+n) * w^(k+n)) (f w - prefixAt f n w) := by
    apply (hasSum_nat_add_iff (f := fun k => stamp f k * w^k) n).mpr
    rw [prefixAt, sub_add_cancel]
    refine (Complex.hasSum_taylorSeries_on_ball (c := 0) (r := 1)
      (f := f) (fun _ hz => (hf (by simpa using hz)).differentiableAt.differentiableWithinAt)
      (by simpa using hw.trans_lt hρ)).congr_fun fun _ => ?_
    simp [stamp, smul_eq_mul]
    ring
  have hb := (hasSum_geometric_of_lt_one ((norm_nonneg _).trans hw) hρ).mul_left (B * ρ^n)
  refine le_of_tendsto_of_tendsto' hs.norm hb fun s => (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, norm_pow, mul_assoc, ← pow_add, add_comm n]
  exact mul_le_mul (hf.unit h _) (pow_le_pow_left₀ (norm_nonneg _) hw _) (by positivity)
    ((norm_nonneg _).trans (hf.unit h 0))

lemma rune_error (hf : Hol f) {B : ℝ} (h : ∀ w, ‖w‖ < 1 → ‖f w‖ ≤ B)
    (hg : Hol g) {ρ : ℝ} (hρ : ρ < 1) (hsmall : ∀ w, ‖w‖ < 1 → ‖g w‖ ≤ ρ)
    {F : ℂ → ℂ} (hF : Hol F) (he : ∀ w, ‖w‖ < 1 → F w = f (g w))
    (m) (i j : JetIx n) :
    ‖rune F i j - ∑ k : JetIx m, ∑ l : JetIx m, feed g i j k l * rune f k l‖ ≤
      B * ρ^m * (1-ρ)⁻¹ := by
  have hc : Hol (prefixAt f m ∘ g) := fun _ hw => (analyticAt_prefix ..).comp (hg hw)
  rw [← rune_prefix hg.zero, ← rune_sub hF.zero hc.zero]
  apply (hF.sub hc).rune_unit
  intro w hw
  rw [Pi.sub_apply, he w hw]
  exact prefix_error hf h hρ (hsmall w hw) m

end BSD.P6.Motion.Ibis

/-!
## Algebra of jets on plots

Adapted from P3/Jensen/BigJet (including private `cauchy`).
-/

namespace BSD.P6.Motion.Ibis

open CategoryTheory P3.Vol P3.Jensen _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {φ : ℂ → ℂ}

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] {X Y Z W : C}

open Finset in
private lemma cauchy {a : ℕ → (X ⟶ Y)} {b : ℕ → (Y ⟶ Z)} {A : X ⟶ Y} {B : Y ⟶ Z}
    (ha : HasSum a A) (hb : HasSum b B)
    (hs : Summable (fun p : ℕ × ℕ ↦ a p.1 ≫ b p.2)) :
    HasSum (fun n ↦ ∑ p ∈ antidiagonal n, a p.1 ≫ b p.2) (A ≫ B) := by
  have h₁ (i : ℕ) : HasSum (fun j ↦ a i ≫ b j) (a i ≫ B) := by
    simp_rw [HasSum, ← Preadditive.comp_sum]
    exact tendsto_cost_comp tendsto_const_nhds hb
  have h₂ : HasSum (fun i ↦ a i ≫ B) (A ≫ B) := by
    simp_rw [HasSum, ← Preadditive.sum_comp]
    exact tendsto_cost_comp ha tendsto_const_nhds
  rw [← (hs.hasSum.prod_fiberwise h₁).unique h₂]
  apply (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hs.hasSum).sigma
  intro n
  rw [← Finset.sum_finset_coe]
  exact hasSum_fintype _

variable [Linear ℝ C] [CostLinear ℝ C] {n : ℕ} {f : Series W W}

private lemma w_digit (hp : Hol φ) (hf : IsEntire f) (i j : JetIx n)
    {ι : Type*} (u : ι → ℝ) (m : ι → ℕ) :
    Weight u (fun t => (n : ℝ) - m t) (fun t => rune (φ^(m t)) i j • f (m t)) := by
  obtain ⟨B,h⟩ := hp.halfBound
  have B0 : 0 ≤ B := (norm_nonneg _).trans (h 0 (by simp))
  have hr (t) : ‖rune (φ^(m t)) i j‖ ≤ Real.exp (m t * B + n) := by
    rw [Real.exp_add, Real.exp_nat_mul, ← mul_one (n:ℝ), Real.exp_nat_mul]
    refine ((hp.pow _).rune_half (B := B^(m t)) ?_ _ _).trans (mul_le_mul
      (pow_le_pow_left₀ B0 (by linarith [Real.add_one_le_exp B]) _)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _) (by positivity) (by positivity))
    exact fun w hw => by rw [Pi.pow_apply, norm_pow]; gcongr; exact h w hw
  refine (((hf.eWeight u).coeff (B+1) m).smul hr).of_le fun t => ?_
  exact le_of_eq (by ring)

lemma hasSum_quill (hp : Hol φ) (hf : IsEntire f) (i j : JetIx n) :
    HasSum (fun m => rune (φ^m) i j • (show End W from f m)) (quill φ n f i j) := by
  change HasSum (fun m => rune (φ^m) i j • f m) (∑' m, rune (φ^m) i j • f m)
  refine (Weight.summable (Grading.nat (fun _ : Unit => 0)) (C := fun _ => C) (X := fun _ => W) (Y := fun _ => W)
    (w := fun _ => n)
    (F := fun _ m => rune (φ^m) i j • f m) ?_ ()).hasSum
  exact w_digit hp hf i j ((Grading.nat (fun _ : Unit => 0)).param) Sigma.snd

private lemma hs_quill (hp : Hol φ) (hf : IsEntire f) (i j : JetIx n) :
    HasSum (fun m => rune (φ^m) i j • f m) (quill φ n f i j) :=
  hasSum_quill hp hf i j

variable {g : Series W W}

private lemma summable_pair (hp : Hol φ) (hf : IsEntire f) (hg : IsEntire g)
    (i j k : JetIx n) :
    Summable (fun p : ℕ × ℕ ↦
      (rune (φ^p.1) k j • f p.1) ≫ (rune (φ^p.2) i k • g p.2)) := by
  let G := Grading.nat (fun _ : Unit ↦ 0)
  refine Weight.summable (G.prod G) (C := fun _ ↦ C) (X := fun _ ↦ W) (Y := fun _ ↦ W)
    (w := fun _ ↦ n+n)
    (F := fun _ (p : ℕ × ℕ) => (rune (φ^p.1) k j • f p.1) ≫ (rune (φ^p.2) i k • g p.2)) ?_ ()
  refine ((w_digit hp hf k j (G.prod G).param (·.2.1)).comp
    (w_digit hp hg i k (G.prod G).param (·.2.2))).of_le ?_
  intro s
  change (n:ℝ) - s.2.1 + (n - s.2.2) ≤ n+n - ↑(s.2.1 + s.2.2 : ℕ)
  rw [Nat.cast_add]
  exact le_of_eq (by ring)

open Finset in
lemma quill_comp (hp : Hol φ) (hf : IsEntire f) (hg : IsEntire g) :
    quill φ n (f ≫ g) = quill φ n g * quill φ n f := by
  ext i j
  rw [Matrix.mul_apply]
  have hh k := cauchy (hs_quill hp hf ..) (hs_quill hp hg ..)
    (summable_pair hp hf hg i j k)
  apply (hs_quill hp (hf.comp hg) i j).unique
  refine (hasSum_sum fun k _ ↦ hh k).congr_fun fun m ↦ ?_
  rw [Formal.comp_apply, smul_sum, sum_comm (s := univ)]
  refine sum_congr rfl fun p h ↦ ?_
  rw [← mem_antidiagonal.mp h, pow_add, rune_mul (hp.zero.pow _) (hp.zero.pow _), sum_smul]
  exact sum_congr rfl fun _ _ ↦ by rw [mul_smul, Linear.smul_comp, Linear.comp_smul]

lemma quill_add (hp : Hol φ) (hf : IsEntire f) (hg : IsEntire g) :
    quill φ n (f + g) = quill φ n f + quill φ n g := by
  ext i j
  apply (hs_quill hp (hf.add hg) i j).unique
  simp_rw [Formal.add_apply, smul_add]
  exact (hs_quill hp hf ..).add (hs_quill hp hg ..)

omit [CostLinear ℝ C] in
lemma quill_const (φ) (f : End W) :
    quill φ n (Formal.const f) = Matrix.diagonal (fun _ => f) := by
  ext i j
  rw [Matrix.diagonal_apply, quill, Matrix.of_apply, tsum_eq_single 0, pow_zero, rune_one]
  · split <;> simp
  · intro m hm
    rw [Formal.const_apply, _root_.ite_eq_right hm]
    change _ • (0 : W ⟶ W) = 0
    exact smul_zero _

omit [CostLinear ℝ C] in
lemma quill_affine (c r : ℂ) (f : Series W W) :
    quill (affine c r) n f = bigJet f c r n := by
  unfold quill
  simp_rw [rune_affine]
  rfl

lemma quill_replot (hp : Hol φ) (hf : IsEntire f) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) (hc : Hol (φ ∘ g)) (i j : JetIx n) :
    quill (φ ∘ g) n f i j = ∑ k, ∑ l, feed g i j k l • quill φ n f k l := by
  apply (hasSum_quill hc hf i j).unique
  refine (hasSum_sum (fun k _ => hasSum_sum fun l _ =>
    (hasSum_quill hp hf k l).const_smul (feed g i j k l))).congr_fun fun m => ?_
  rw [show (φ ∘ g)^m = ((φ^m) ∘ g) from rfl, rune_replot (hp.zero.pow _) hg hg0]
  simp only [Finset.sum_smul, mul_smul]

end BSD.P6.Motion.Ibis

end OAI.NumberTheory.BirchSwinnertonDyer

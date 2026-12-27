module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Hankel.Hankel
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Tools
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Matrix.Normed

/-!
Count poles from noisy Hankel block at growing scale.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout

open Set Metric Filter
open scoped Topology

open Hankel FP Matrix

def minor (k : ℕ) (ν : ℕ → ℂ) := matN k (fun i j => ν (i+j))

def strong (b : ℕ) (ν : ℕ → ℂ) (k : ℕ) : Prop :=
  detN k (fun i j => ν (i+j)) ≠ 0 ∧
    (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
      Complex.normSq (invN k (fun i j => ν (i+j)) i j)) ≤ (b:ℝ)^2

open scoped Classical in
def readCount (b : ℕ) (ν : ℕ → ℂ) := Nat.findGreatest (strong b ν) b

@[fun_prop] lemma f_count {α : Type} [Code α] {b : α → ℕ} {ν : α → ℕ → ℂ}
    (hb : F b) (hν : FC (fun x : α × ℕ => ν x.1 x.2)) :
    F (fun x => readCount (b x) (ν x)) := by
  unfold readCount
  classical
  refine F.findGreatest (p := fun x => strong (b x) (ν x)) ?_ hb
  unfold strong
  with_reducible_and_instances fun_prop

variable {d : ℕ}

lemma minor_block (k : ℕ) (ν : ℕ → ℂ) : minor k ν = block ν 0 k := by
  ext
  simp [minor, block]

lemma minor_ne {m L : Fin d → ℂ} (hm : ∀ i, m i ≠ 0) (hL : Function.Injective L) :
    (minor d (seq m L)).det ≠ 0 := by
  rw [minor_block]
  exact det_ne m L hL _ (by simpa using hm)

open scoped Matrix.Norms.Frobenius

private lemma norm_sq (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖A‖^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [Matrix.frobenius_norm_def]
  norm_cast
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private lemma strong_iff (ν : ℕ → ℂ) (b : ℕ) :
    strong b ν d ↔ (minor d ν).det ≠ 0 ∧ ‖(minor d ν)⁻¹‖ ≤ b := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg b), norm_sq]
  simp only [strong, ← Fin.sum_univ_eq_sum_range, invN, entryN_fin, Complex.normSq_eq_norm_sq]
  rfl

private lemma norm_sub {ν σ : ℕ → ℂ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ n < 2*d, ‖ν n - σ n‖ ≤ e) :
    ‖minor d ν - minor d σ‖ ≤ d * e := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (d:ℝ)*e), norm_sq]
  calc
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, e^2 := by
      gcongr with i j
      exact h (i.val + j.val) (by omega)
    _ = _ := by simp; ring

private lemma stable {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.det ≠ 0) (h : ‖X⁻¹‖ * ‖X - Y‖ < 1) : Y.det ≠ 0 := by
  have hu : IsUnit (1-X⁻¹*(X-Y)) :=
    (Units.oneSub (X⁻¹*(X-Y)) ((norm_mul_le ..).trans_lt h)).isUnit
  rw [mul_sub,X.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hX), sub_sub_cancel,
    isUnit_iff_isUnit_det,det_mul,isUnit_iff_ne_zero] at hu
  exact (mul_ne_zero_iff.mp hu).2

lemma entry_bound (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ‖A i j‖ ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq]
  apply le_trans _ (Finset.single_le_sum (fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => ‖A i j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

private lemma stable_norm {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.det ≠ 0) (h : 2 * (‖X⁻¹‖ * ‖X - Y‖) < 1) :
    Y.det ≠ 0 ∧ ‖Y⁻¹‖ ≤ 2 * ‖X⁻¹‖ := by
  have hY := stable hX (by linarith : ‖X⁻¹‖ * ‖X - Y‖ < 1)
  refine ⟨hY,?_⟩
  have hEq : Y⁻¹ - X⁻¹ = X⁻¹ * (X-Y) * Y⁻¹ := by
    rw [mul_sub,sub_mul,mul_assoc X⁻¹ Y,
        X.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hX),one_mul,
        Y.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hY),mul_one]
  have tg := norm_le_norm_sub_add Y⁻¹ X⁻¹
  rw [hEq] at tg
  have hm : ‖X⁻¹ * (X-Y) * Y⁻¹‖ ≤ 1/2 * ‖Y⁻¹‖ := (norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right ((norm_mul_le ..).trans (by linarith)) (norm_nonneg _))
  linarith

structure Regular (m l : Fin d → ℂ) (B : ℝ) : Prop where
  big : 2 ≤ B
  width : (d:ℝ)+1 ≤ B
  inj : Function.Injective l
  condition : ‖(vandermonde l)⁻¹‖ ≤ B
  site : ∀ i, ‖l i‖ ^ d ≤ B
  nz : ∀ i, m i ≠ 0
  mass : ∀ i, ‖m i‖⁻¹ ≤ B

variable {m l : Fin d → ℂ} {B : ℝ}

lemma regular_basis (L : Fin d → ℂ) (hL : Function.Injective L) (C : ℝ) :
    ∃ B : ℝ, C ≤ B ∧ ∀ᶠ l in 𝓝 L, ∀ m : Fin d → ℂ, (∀ i, m i ≠ 0) →
      (∀ i, ‖m i‖⁻¹ ≤ C) → Regular m l B := by
  have hc : Continuous (vandermonde (R := ℂ) (n := d)) := by
    apply continuous_matrix
    intro i j
    simp
    fun_prop
  have hd : (vandermonde L).det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hL
  have hi : ContinuousAt Inv.inv (vandermonde L) := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hd
  obtain ⟨D,hD⟩ := (Set.finite_range (fun i => ‖L i‖^d)).bddAbove
  obtain ⟨B,hB⟩ := exists_gt (max (max (max (max C D) 2) (d+1:ℝ)) ‖(vandermonde L)⁻¹‖)
  simp only [max_lt_iff] at hB
  obtain ⟨⟨⟨⟨hCB,hDB⟩,h2⟩,hw⟩,hcB⟩ := hB
  refine ⟨B,hCB.le,?_⟩
  have hs : ∀ᶠ l in 𝓝 L, ∀ i, ‖l i‖^d ≤ B :=
    eventually_all.mpr fun i =>
      (((continuous_apply i).tendsto L).norm.pow d).eventually
        (ge_mem_nhds ((hD ⟨i,rfl⟩).trans_lt hDB))
  filter_upwards [hs, (hc.matrix_det.tendsto L).eventually_ne hd,
    (hi.tendsto.comp (hc.tendsto L)).norm.eventually (ge_mem_nhds hcB)] with l hs hd h m nz hm
  exact ⟨h2.le,hw.le,det_vandermonde_ne_zero_iff.mp hd,h,hs,nz,fun i => (hm i).trans hCB.le⟩

lemma Regular.degree (H : Regular m l B) : (d:ℝ) ≤ B := by linarith [H.width]

private lemma exact_norm (H : Regular m l B) :
    ‖(minor d (seq m l))⁻¹‖ ≤ B^4 := by
  have hB : 0 < B := by linarith [H.big]
  have hf : minor d (seq m l) =
      (vandermonde l)ᵀ * Matrix.diagonal m * vandermonde l := by
    ext i j
    rw [Matrix.mul_apply]
    unfold minor matN
    simp [Hankel.seq,pow_add]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hd : (Matrix.diagonal m)⁻¹ = Matrix.diagonal (fun i => (m i)⁻¹) := by
    apply inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    simp [H.nz]
  have hm : ‖(Matrix.diagonal m)⁻¹‖ ≤ B^2 := by
    rw [hd,← sq_le_sq₀ (norm_nonneg _) (sq_nonneg _),norm_sq]
    calc
      _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, B^2 := by
        gcongr with i j
        rw [diagonal_apply]
        split
        · rw [norm_inv]; exact H.mass _
        · rw [norm_zero]; exact hB.le
      _ = ((d:ℝ) * B)^2 := by simp; ring
      _ ≤ _ := by rw [sq B]; gcongr; exact H.degree
  rw [hf,Matrix.mul_inv_rev,Matrix.mul_inv_rev, ← transpose_nonsing_inv]
  apply (norm_mul_le ..).trans
  rw [show B^4 = B*(B^2*B) by ring]
  refine mul_le_mul H.condition ((norm_mul_le ..).trans ?_) (norm_nonneg _) hB.le
  rw [frobenius_norm_transpose]
  exact mul_le_mul hm H.condition (norm_nonneg _) (sq_nonneg _)

structure Sample (n : ℕ) (ν : ℕ → ℂ) (m l : Fin d → ℂ) (B e : ℝ) : Prop
    extends Regular m l B where
  ample : B^6 ≤ n
  nn : 0 ≤ e
  precise : (n:ℝ)^2 * e < 1
  approx : ∀ j < 2*n, ‖ν j - seq m l j‖ ≤ e

variable {n : ℕ} {ν : ℕ → ℂ} {e : ℝ}

namespace Sample

lemma plenty (H : Sample n ν m l B e) {k : ℕ} (hk : k ≤ 6) : B^k ≤ n :=
  (pow_le_pow_right₀ (by linarith [H.big] : 1 ≤ B) hk).trans H.ample

lemma room (H : Sample n ν m l B e) : d ≤ n := by
  have h : B ≤ n := by simpa using H.plenty (show 1 ≤ 6 from by decide)
  exact_mod_cast H.degree.trans h

lemma minor_bound (H : Sample n ν m l B e) :
    (minor d ν).det ≠ 0 ∧ ‖(minor d ν)⁻¹‖ ≤ B^5 := by
  have hx : 2 * ‖(minor d (seq m l))⁻¹‖ ≤ B^5 := by
    rw [pow_succ' B 4]
    exact mul_le_mul H.big (exact_norm H.toRegular) (norm_nonneg _) (by linarith [H.big])
  refine (stable_norm (minor_ne H.nz H.inj) ?_).imp_right (·.trans hx)
  rw [norm_sub_rev,← mul_assoc]
  refine lt_of_le_of_lt ?_ H.precise
  rw [sq,mul_assoc (n:ℝ)]
  refine mul_le_mul (hx.trans (H.plenty (by decide))) ?_ (norm_nonneg _) (Nat.cast_nonneg _)
  exact (norm_sub H.nn (fun j hj => H.approx j (by have := H.room; omega))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast H.room) H.nn)

lemma count (H : Sample n ν m l B e) :
    readCount n ν = d := by
  classical
  rw [readCount,Nat.findGreatest_eq_iff]
  refine ⟨H.room,fun _ => (strong_iff _ _).mpr
    ⟨H.minor_bound.1,H.minor_bound.2.trans (H.plenty (by decide))⟩,?_⟩
  rintro k hk hk' hh
  obtain ⟨hd,hn⟩ := (strong_iff _ _).mp hh
  have hs : ‖minor k ν - minor k (seq m l)‖ ≤ (n:ℝ)*e :=
    (norm_sub H.nn (fun j hj => H.approx j (by omega))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk') H.nn)
  have he := stable hd
    ((mul_le_mul hn hs (norm_nonneg _) (Nat.cast_nonneg _)).trans_lt
      (by rw [← mul_assoc,← sq]; exact H.precise))
  rw [minor_block] at he
  exact he (det_zero _ _ _ _ hk)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Sample

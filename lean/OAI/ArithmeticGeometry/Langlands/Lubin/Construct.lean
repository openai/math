module

public import OAI.ArithmeticGeometry.Langlands.Lubin.Raw
public import OAI.NumberTheory.Langlands.PeriodRealization
public import OAI.NumberTheory.Langlands.LubinTower
import OAI.ArithmeticGeometry.Langlands.Lubin.Project
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous
import OAI.NumberTheory.Langlands.PadicIndices
import Mathlib.RingTheory.Flat.Basic
import OAI.ArithmeticGeometry.Langlands.FF.B.Galois
import OAI.ArithmeticGeometry.Langlands.NATensor.TensorNorm
import OAI.NumberTheory.Langlands.Tilt.GaloisTilt
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial

/-!
# Construction of raw Lubin periods

First the estimates in nonarchimedean rings,
then the tensor auxiliary ring and the period therein; finally pass to
the crystalline period ring.
-/

set_option autoImplicit false
noncomputable section

open OAI.GroupTheory.Langlands OAI.NumberTheory.Langlands

/-!
## Iteration of the Lubin polynomial

Two limits on nonarchimedean algebras. Lift an approximate sequence
to exact division points. Also the product for the logarithm.
-/

namespace OAI.ArithmeticGeometry.Langlands.Lubin

open Function Filter Topology
open IsUltrametricDist

def step {A : Type*} [CommRing A] (q : ℕ) (t x : A) : A := x^q + t*x

theorem map_step {A B F : Type*} [CommRing A] [CommRing B]
    [FunLike F A B] [RingHomClass F A B] (f : F) (q : ℕ) (t x : A) :
    f (step q t x) = step q (f t) (f x) := by simp [step]

theorem map_iter {A B F : Type*} [CommRing A] [CommRing B]
    [FunLike F A B] [RingHomClass F A B] (f : F) (q : ℕ) (t x : A) (n : ℕ) :
    f ((step q t)^[n] x) = (step q (f t))^[n] (f x) :=
  Semiconj.iterate_right (map_step f q t) n x

theorem step_zero {A : Type*} [CommRing A] {q : ℕ} (hq : q ≠ 0) (t : A) :
    step q t 0 = 0 := by simp [step, hq]

theorem continuous_step {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (q : ℕ) (t : A) : Continuous (step q t) :=
  (continuous_id.pow q).add (continuous_const.mul continuous_id)

structure Scale (p : ℕ) [Fact p.Prime] (q : ℕ) (r : ℝ) : Prop where
  pow : ∃ f, q = p^(f+1)
  pinv : (p : ℝ)⁻¹ ≤ r
  lt : r < 1

namespace Scale

variable {p : ℕ} [Fact p.Prime] {q : ℕ} {r : ℝ} (h : Scale p q r)
include h

theorem pos : 0 < r := (PadicAlg.inv_pos_real p).trans_le h.pinv

theorem one_lt : 1 < q := by
  obtain ⟨_, rfl⟩ := h.pow
  exact one_lt_pow₀ (Fact.out : p.Prime).one_lt (by simp)

theorem qne : q ≠ 0 := (zero_lt_one.trans h.one_lt).ne'

variable {A : Type*} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]
  {t x y : A}

omit [NormOneClass A] in
theorem step_bound (ht : ‖t‖ ≤ r) (hx : ‖x‖ ≤ 1) :
    ‖step q t x‖ ≤ max r ‖x‖ * ‖x‖ := by
  refine (norm_add_le_max ..).trans (max_le ?_
    ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right (ht.trans (le_max_left ..)) (norm_nonneg _))))
  calc
    _ ≤ ‖x‖ ^ q := norm_pow_le' _ (Nat.pos_of_ne_zero h.qne)
    _ ≤ ‖x‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hx h.one_lt
    _ ≤ _ := (sq _).trans_le <| mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)

omit [NormOneClass A] in
theorem step_le (ht : ‖t‖ ≤ r) (hx : ‖x‖ ≤ 1) :
    ‖step q t x‖ ≤ ‖x‖ :=
  (h.step_bound ht hx).trans <| mul_le_of_le_one_left (norm_nonneg _) (max_le h.lt.le hx)

omit [NormOneClass A] in
theorem iter_bound (ht : ‖t‖ ≤ r) {s : ℝ} (hrs : r ≤ s) (hs : s ≤ 1)
    (hx : ‖x‖ ≤ s) (n : ℕ) : ‖(step q t)^[n] x‖ ≤ s ^ (n+1) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have hi := ih.trans (pow_le_of_le_one (h.pos.le.trans hrs) hs (by simp))
    rw [iterate_succ_apply', pow_succ']
    exact (h.step_bound ht (hi.trans hs)).trans
      (mul_le_mul (max_le hrs hi) ih (norm_nonneg _) (h.pos.le.trans hrs))

omit [NormOneClass A] in
theorem iter_tendsto (ht : ‖t‖ ≤ r) (hx : ‖x‖ < 1) :
    Tendsto (fun n => (step q t)^[n] x) atTop (𝓝 0) :=
  have hs := max_lt h.lt hx
  squeeze_zero_norm (h.iter_bound ht (le_max_left ..) hs.le (le_max_right ..))
    ((tendsto_pow_atTop_nhds_zero_of_lt_one
      ((norm_nonneg _).trans (le_max_right ..)) hs).comp (tendsto_add_atTop_nat 1))

variable [NormedAlgebra ℚ_[p] A]

theorem pow_contract {s : ℝ} (hs : s ≤ r) (hy : ‖y‖ ≤ 1)
    (hxy : ‖x - y‖ ≤ s) : ‖x^p - y^p‖ ≤ r * s := by
  have hs0 := (norm_nonneg _).trans hxy
  refine (PadicAlg.norm_pow_sub_le_max p hs0 (hs.trans h.lt.le) hy
    (hxy.trans_eq (mul_one _).symm)).trans ?_
  rw [one_pow, mul_one]
  refine max_le ?_ (mul_le_mul_of_nonneg_right h.pinv hs0)
  calc
    s^p ≤ s^2 := pow_le_pow_of_le_one hs0 (hs.trans h.lt.le) (Fact.out : p.Prime).two_le
    _ ≤ _ := (sq _).trans_le (mul_le_mul_of_nonneg_right hs hs0)

theorem step_contract (ht : ‖t‖ ≤ r) {s : ℝ} (hs : s ≤ r) (hy : ‖y‖ ≤ 1)
    (hxy : ‖x - y‖ ≤ s) : ‖step q t x - step q t y‖ ≤ r * s := by
  have hs0 := (norm_nonneg _).trans hxy
  simp only [step, add_sub_add_comm, ← mul_sub]
  refine (norm_add_le_max ..).trans (max_le ?_
    ((norm_mul_le ..).trans (mul_le_mul ht hxy (norm_nonneg _) h.pos.le)))
  obtain ⟨f, hf⟩ := h.pow
  rw [hf]
  clear hf
  induction f with
  | zero => simpa using h.pow_contract hs hy hxy
  | succ f ih =>
    rw [pow_succ, pow_mul, pow_mul]
    exact h.pow_contract hs ((_root_.norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) hy))
      (ih.trans (mul_le_of_le_one_left hs0 h.lt.le))

theorem iter_contract (ht : ‖t‖ ≤ r) (hy : ‖y‖ ≤ 1)
    (hxy : ‖x - y‖ ≤ r) (n : ℕ) :
    ‖(step q t)^[n] x - (step q t)^[n] y‖ ≤ r ^ (n+1) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ']
    exact h.step_contract ht (pow_le_of_le_one h.pos.le h.lt.le (by simp))
      ((h.iter_bound ht h.lt.le le_rfl hy n).trans_eq (one_pow _)) ih

variable {b : ℕ → A}

theorem lift_diff_bound (ht : ‖t‖ ≤ r) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hbb : ∀ n, ‖step q t (b (n+1)) - b n‖ ≤ r) (n : ℕ) :
    ‖(step q t)^[n+1] (b (n+1)) - (step q t)^[n] (b n)‖ ≤ r ^ (n+1) :=
  h.iter_contract ht (hb n) (hbb n) n

theorem lift_diff (ht : ‖t‖ ≤ r) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hbb : ∀ n, ‖step q t (b (n+1)) - b n‖ ≤ r) :
    Tendsto (fun n => (step q t)^[n+1] (b (n+1)) - (step q t)^[n] (b n)) atTop (𝓝 0) :=
  squeeze_zero_norm (h.lift_diff_bound ht hb hbb)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h.pos.le h.lt).comp (tendsto_add_atTop_nat 1))

theorem lift_close (ht : ‖t‖ ≤ r) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hbb : ∀ n, ‖step q t (b (n+1)) - b n‖ ≤ r)
    (hx : Tendsto (fun n => (step q t)^[n] (b n)) atTop (𝓝 x)) :
    ‖x - b 0‖ ≤ r := by
  refine le_of_tendsto' (hx.sub_const _).norm (fun n => ?_)
  induction n with
  | zero => simpa using h.pos.le
  | succ n ih =>
    rw [← sub_add_sub_cancel _ ((step q t)^[n] (b n))]
    exact (norm_add_le_max ..).trans (max_le
      ((h.lift_diff_bound ht hb hbb _).trans (pow_le_of_le_one h.pos.le h.lt.le (by simp))) ih)

theorem lift_of_exact (ht : ‖t‖ ≤ r) {c : ℕ → A} (hc : ∀ n, ‖c n‖ ≤ 1)
    (hcc : ∀ n, step q t (c (n+1)) = c n) (hb : ∀ n, ‖b n - c n‖ ≤ r) :
    Tendsto (fun n => (step q t)^[n] (b n)) atTop (𝓝 (c 0)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun n => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h.pos.le h.lt).comp (tendsto_add_atTop_nat 1))
  have e : (step q t)^[n] (c n) = c 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply, hcc, ih]
  rw [← e]
  exact h.iter_contract ht (hc n) (hb n) n

omit h [Fact p.Prime] [NormOneClass A] [NormedAlgebra ℚ_[p] A] [IsUltrametricDist A] in
theorem lift_exact_defect (ht : ‖t‖ ≤ r) (hx : ‖x‖ ≤ 1) (hxy : x ^ q = y) :
    ‖step q t x - y‖ ≤ r := by
  rw [step, hxy, add_sub_cancel_left]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ht)

omit h [Fact p.Prime] [NormOneClass A] [NormedAlgebra ℚ_[p] A] [IsUltrametricDist A] in
theorem unlift_defect (ht : ‖t‖ ≤ r) (hx : ‖x‖ ≤ 1) (hxy : step q t x = y) :
    ‖step q 0 x - y‖ ≤ r := by
  rw [step, zero_mul, add_zero, ← hxy, step, sub_add_cancel_left, norm_neg]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ht)

end Scale

/-- Partial product factor of the logarithm. `s` will be the reciprocal of `t`. -/
def factor {A : Type*} [CommRing A] (q : ℕ) (t s x : A) (n : ℕ) : A :=
  ∏ i ∈ Finset.range n, (1 + s * ((step q t)^[i] x) ^ (q-1))

theorem map_factor {A B F : Type*} [CommRing A] [CommRing B]
    [FunLike F A B] [RingHomClass F A B] (f : F) (q : ℕ) (t s x : A) (n : ℕ) :
    f (factor q t s x n) = factor q (f t) (f s) (f x) n := by
  simp [factor, map_iter]

theorem step_factor {A : Type*} [CommRing A] {q : ℕ} {t s : A}
    (hq : q ≠ 0) (ht : t * s = 1) (x : A) (n : ℕ) :
    step q t x * factor q t s (step q t x) n = t * (x * factor q t s x (n+1)) := by
  have e : step q t x = t * x * (1 + s * x ^ (q-1)) := by
    rw [step, add_comm, mul_add, mul_one]
    congr 1
    calc
      x^q = (t*s) * (x^(q-1) * x) := by rw [ht, one_mul, ← pow_succ, Nat.sub_add_cancel]; omega
      _ = _ := by ring
  rw [factor, factor, Finset.prod_range_succ', iterate_zero_apply]
  simp only [iterate_succ_apply]
  nth_rw 1 [e]
  ring

namespace Scale

variable {p : ℕ} [Fact p.Prime] {q : ℕ} {r : ℝ} (h : Scale p q r)
  {A : Type*} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]
  {t s x : A}
include h

theorem factor_diff (ht : ‖t‖ ≤ r) (hx : ‖x‖ < 1) (s : A) :
    Tendsto (fun n => factor q t s x (n+1) - factor q t s x n) atTop (𝓝 0) := by
  let c n := s * ((step q t)^[n] x) ^ (q-1)
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa only [zero_pow (Nat.sub_pos_of_lt h.one_lt).ne', mul_zero] using
      ((h.iter_tendsto ht hx).pow (q-1)).const_mul s

  let u := factor q t s x
  have hu (n) : u (n+1) = u n * (1 + c n) := Finset.prod_range_succ _ _
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hc.norm.eventually (ge_mem_nhds (show ‖(0:A)‖ < 1 by simp)))
  have bound (n) (hn : N ≤ n) : ‖u n‖ ≤ ‖u N‖ := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      rw [hu]
      exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
        ((norm_add_le_max ..).trans (max_le (norm_one ..).le (hN n hn)))).trans ih)
  refine squeeze_zero_norm' (a := fun n => ‖u N‖ * ‖c n‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop N] with n hn
    change ‖u _ - u n‖ ≤ _
    rw [hu, mul_add, mul_one, add_sub_cancel_left]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (bound n hn) (norm_nonneg _))
  · simpa only [norm_zero, mul_zero] using hc.norm.const_mul ‖u N‖

theorem factor_ne_zero [NormMulClass A] (ht : ‖t‖ ≤ r) (hs : ‖s‖ = r⁻¹)
    (hx : ‖x‖ < r) {y : A} (hy : Tendsto (factor q t s x) atTop (𝓝 y)) :
    y ≠ 0 := by
  have hnorm (n) : ‖(step q t)^[n] x‖ < r := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [iterate_succ_apply']
      exact (h.step_le ht (ih.trans h.lt).le).trans_lt ih
  have he (n) : ‖factor q t s x n‖ = 1 := by
    induction n with
    | zero => simp [factor]
    | succ n ih =>
      rw [factor, Finset.prod_range_succ, norm_mul, ← factor, ih, one_mul]
      have hlt : ‖s * ((step q t)^[n] x) ^ (q-1)‖ < 1 := by
        rw [norm_mul, norm_pow, hs, inv_mul_lt_iff₀ h.pos, mul_one]
        exact (pow_le_of_le_one (norm_nonneg _) ((hnorm n).trans h.lt).le
          (Nat.sub_pos_of_lt h.one_lt).ne').trans_lt (hnorm _)
      rw [norm_add_eq_max_of_norm_ne_norm, norm_one, max_eq_left hlt.le]
      simpa only [norm_one] using hlt.ne'
  have : ‖y‖ = 1 := tendsto_nhds_unique hy.norm (tendsto_const_nhds.congr fun n => (he n).symm)
  exact norm_ne_zero_iff.mp (this.symm ▸ one_ne_zero)

end Scale

end OAI.ArithmeticGeometry.Langlands.Lubin

/-!
## Tilting a Lubin tower
-/

namespace OAI.ArithmeticGeometry.Langlands.Lubin

open Function Filter Topology

variable {p : ℕ} [Fact p.Prime] {q : ℕ} {r : ℝ}

theorem Scale.flat' {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
    [NormPowClass A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
    (h : Scale p q r) {t : A} (ht : ‖t‖ ≤ r)
    {x : ℕ → A} (hx : ∀ n, ‖x n‖ < 1) (hxx : ∀ n, step q t (x (n+1)) = x n)
    {g : A →+* A} (hgc : Continuous g) (hg : ∀ n, g (x n) = x n) :
    ∃ z : ℕ → Tilt p A, (∀ n, z (n+1) ^ q = z n) ∧ (∀ n, ‖z n‖ < 1) ∧
      (∀ n, ‖(z n).sharp - x n‖ ≤ r) ∧ (∀ n j, g ((z n).val j) = (z n).val j) := by
  have hzero : ‖(0 : A)‖ ≤ r := by rw [norm_zero]; exact h.pos.le
  have hb (n m : ℕ) : ‖x (n + m)‖ ≤ 1 := (hx _).le
  have hc (n m : ℕ) : ‖step q 0 (x (n + (m+1))) - x (n+m)‖ ≤ r :=
    Scale.unlift_defect ht (hb n _) (hxx _)
  have ex (n) : ∃ y : A, Tendsto (fun m => (step q 0)^[m] (x (n+m))) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete
      (NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
        (h.lift_diff (b := fun m => x (n+m)) hzero (hb n) (hc n)))
  choose y hy using ex
  have hclose (n) : ‖y n - x n‖ ≤ r := h.lift_close (b := fun m => x (n+m)) hzero (hb n) (hc n) (hy n)
  have hyy (n) : y (n+1) ^ q = y n := by
    rw [show y (n+1) ^ q = step q 0 (y (n+1)) by simp [step]]
    refine tendsto_nhds_unique (((continuous_step q 0).tendsto _).comp (hy (n+1)))
      (((hy n).comp (tendsto_add_atTop_nat 1)).congr fun m => ?_)
    simp only [comp_apply, iterate_succ_apply']
    rw [show n + (m + 1) = n + 1 + m by omega]
  have hgy (n) : g (y n) = y n := by
    refine tendsto_nhds_unique ((hgc.tendsto _).comp (hy n)) ((hy n).congr fun m => ?_)
    rw [comp_apply, map_iter, hg, map_zero]

  obtain ⟨f, hf⟩ := h.pow
  let z (n) : Tilt p A := ⟨fun j => y (n+j) ^ (p ^ (f*j)), fun j => by
    rw [← pow_mul, ← pow_succ, show f * (j+1) + 1 = (f+1) + f*j by ring,
      pow_add, ← hf, pow_mul, ← add_assoc, hyy]⟩
  have hz n : (z n).sharp = y n := by
    change y (n+0) ^ (p ^ (f*0)) = _
    simp
  refine ⟨z, fun n => Tilt.ext fun j => ?_, fun n => ?_, fun n => ?_, fun n j => ?_⟩
  · rw [Tilt.val_pow]
    change (y (n+1+j) ^ (p ^ (f*j))) ^ q = y (n+j) ^ (p ^ (f*j))
    rw [← pow_mul, mul_comm, pow_mul, add_right_comm, hyy]
  · rw [← Tilt.norm_sharp, hz, ← sub_add_cancel (y n) (x n)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
      (max_lt ((hclose n).trans_lt h.lt) (hx n))
  · rw [hz]
    exact hclose n
  · change g (y (n+j) ^ (p ^ (f*j))) = y (n+j) ^ (p ^ (f*j))
    rw [map_pow, hgy]

theorem Scale.flat (h : Scale p q r) {t : Cp p} (ht : ‖t‖ ≤ r)
    {x : ℕ → Cp p} (hx : ∀ n, ‖x n‖ < 1) (hxx : ∀ n, step q t (x (n+1)) = x n)
    {g : Gp p} (hg : ∀ n, g • x n = x n) :
    ∃ z : ℕ → Tilt p (Cp p), (∀ n, z (n+1) ^ q = z n) ∧ (∀ n, ‖z n‖ < 1) ∧
      (∀ n, ‖(z n).sharp - x n‖ ≤ r) ∧ (∀ n, g • z n = z n) := by
  let a := MulSemiringAction.toRingHom (Gp p) (Cp p) g
  have hc : Continuous a := continuous_const.smul continuous_id
  obtain ⟨z, h1, h2, h3, h4⟩ := h.flat' ht hx hxx hc hg
  exact ⟨z, h1, h2, h3, fun n => Tilt.ext (h4 n)⟩

end OAI.ArithmeticGeometry.Langlands.Lubin

/-!
## Lubin period auxiliary ring

The tensor product K ⊗ FF⁺, where K/ℚp finite. Limits via Gauss circles.
-/

namespace OAI.ArithmeticGeometry.Langlands.Lubin

open Filter Topology TensorProduct FF
open scoped NATensor

variable [Theory] (p : ℕ) [Fact p.Prime]
variable (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K]

abbrev Plus := Bt p (Cp p) .allPlus

abbrev PP := K ⊗[ℚ_[p]] Plus p

variable {p} {K}

namespace PP

local notation "T" => PP p K

def left : K →ₐ[ℚ_[p]] T := Algebra.TensorProduct.includeLeft
def right : Plus p →ₐ[ℚ_[p]] T := Algebra.TensorProduct.includeRight

abbrev Circle (p : ℕ) [Fact p.Prime] (s : ℝ) (hs : 0 < s) :=
  Bt p (Cp p) (.circle s hs)

def res {s : ℝ} (hs : 0 < s) : Plus p →ₐ[ℚ_[p]] Circle p s hs :=
  B.res p _ (Region.le_allPlus _)

def test {s : ℝ} (hs : 0 < s) : T →ₐ[ℚ_[p]] K ⊗[ℚ_[p]] Circle p s hs :=
  Algebra.TensorProduct.map (AlgHom.id _ _) (res hs)

/-- Converges under every homomorphism continuous on the right factor. -/
def Conv (u : ℕ → T) (x : T) : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℚ_[p] A] [TopologicalSpace A] [IsTopologicalRing A]
    (i : T →ₐ[ℚ_[p]] A), Continuous (i.comp right) →
      Tendsto (fun n => i (u n)) atTop (𝓝 (i x))

theorem Conv.shift {u : ℕ → T} {x} (h : Conv u x) :
    Conv (fun n => u (n+1)) x :=
  fun i hi => (h i hi).comp (tendsto_add_atTop_nat 1)

theorem Conv.mul {u v : ℕ → T} {x y} (h : Conv u x) (h' : Conv v y) :
    Conv (fun n => u n * v n) (x*y) := by
  intro A _ _ _ _ i hi
  simp only [_root_.map_mul]
  exact (h i hi).mul (h' i hi)

theorem Conv.const (x : T) : Conv (fun _ => x) x :=
  fun _ _ => tendsto_const_nhds

def over (f : Plus p →ₐ[ℚ_[p]] Plus p) : T →ₐ[ℚ_[p]] T :=
  Algebra.TensorProduct.map (AlgHom.id _ _) f

theorem over_left (f : Plus p →ₐ[ℚ_[p]] Plus p) (a : K) : over f (left a) = left a := by
  change Algebra.TensorProduct.map _ _ (a ⊗ₜ 1) = _
  rw [Algebra.TensorProduct.map_tmul, _root_.map_one]; rfl

theorem over_right (f : Plus p →ₐ[ℚ_[p]] Plus p) (x : Plus p) :
    over (K := K) f (right x) = right (f x) := rfl

theorem Conv.over {u : ℕ → T} {x} (h : Conv u x) (f : Plus p →ₐ[ℚ_[p]] Plus p)
    (hf : Continuous f) : Conv (fun n => over f (u n)) (over f x) :=
  fun i hi => h (i.comp (PP.over f)) (hi.comp hf)

variable {s : ℝ}

theorem norm_res (hs : 0 < s) (x : Plus p) :
    ‖res hs x‖ = B.gauss s x :=
  (B.norm_circle _).trans (B.gauss_res (show s ∈ Region.circle s hs from ⟨le_rfl, le_rfl⟩) _)

theorem test_right (hs : 0 < s) (x : Plus p) :
    test (K := K) hs (right x) = 1 ⊗ₜ res hs x := rfl

theorem test_slice (hs : 0 < s) (f : K →ₗ[ℚ_[p]] ℚ_[p]) (x : T) :
    NATensor.slice f (test hs x) = res hs (NATensor.slice f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => simp [test, NATensor.slice_tmul]
  | add _ _ h h' => simp [h, h']

theorem norm_test_left (hs : 0 < s) (a : K) :
    ‖test (p := p) hs (left a)‖ ≤ ‖a‖ := by
  have e : test hs (left (p := p) a) = a ⊗ₜ 1 := by
    change a ⊗ₜ res hs 1 = _
    rw [_root_.map_one]
  rw [e]
  exact (NATensor.norm_tmul_le ..).trans_eq (by rw [norm_one, mul_one])

variable [FiniteDimensional ℚ_[p] K]

theorem Conv.test {u : ℕ → T} {x} (h : Conv u x) (hs : 0 < s) :
    Tendsto (fun n => test hs (u n)) atTop (𝓝 (test hs x)) :=
  h _ ((NATensor.continuous_tmul (k := ℚ_[p]) (1 : K)).comp B.continuous_res)

theorem Conv.unique {u v : ℕ → T} {x y} (h : Conv u x) (h' : Conv v y)
    (e : ∀ n, u n = v n) : x = y := by
  have he : PP.test zero_lt_one x = PP.test zero_lt_one y :=
    tendsto_nhds_unique (h.test _) ((h'.test _).congr fun n => by rw [e])
  let b := Module.finBasis ℚ_[p] K
  rw [← NATensor.slice_sum b x, ← NATensor.slice_sum b y]
  refine Finset.sum_congr rfl (fun i _ => congrArg _ ?_)
  have hr : Function.Injective (res (p := p) zero_lt_one) := B.res_injective _
  apply hr
  rw [← test_slice, ← test_slice, he]

open NATensor in
theorem exists_conv {u : ℕ → T}
    (h : ∀ s (hs : 0 < s), Tendsto (fun n => test hs (u (n+1)) - test hs (u n)) atTop (𝓝 0)) :
    ∃ x, Conv u x := by
  have aux (f : K →ₗ[ℚ_[p]] ℚ_[p]) :
      ∃ y, Tendsto (fun n => slice f (u n)) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    refine B.tendsto_zero_iff.mpr fun s (hs : 0 < s) => ?_
    have he := ((uniformContinuous_slice f).continuous.norm.tendsto _).comp (h s hs)
    simpa only [Function.comp_def, map_zero, norm_zero, map_sub, test_slice, ← norm_res hs] using he
  let b := Module.finBasis ℚ_[p] K
  choose y hy using fun j => aux (b.coord j)
  refine ⟨∑ j, b j ⊗ₜ[ℚ_[p]] y j, ?_⟩
  intro A _ _ _ _ i hi
  have hc j : Continuous fun z => i (b j ⊗ₜ z) := by
    refine (continuous_const (y := i (left (b j))) |>.mul hi).congr fun z => ?_
    rw [Pi.mul_apply, AlgHom.comp_apply, ← _root_.map_mul]
    congr 1
    change (b j ⊗ₜ 1) * (1 ⊗ₜ z) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [map_sum]
  refine (tendsto_finsetSum _ (fun j _ => ((hc j).tendsto _).comp (hy j))).congr fun n => ?_
  simp only [Function.comp_apply, ← map_sum, slice_sum]

end PP

end OAI.ArithmeticGeometry.Langlands.Lubin

/-!
## Lifting the Lubin tower
-/

namespace OAI.ArithmeticGeometry.Langlands.Lubin.PP

open Function Filter Topology TensorProduct FF
open scoped NATensor

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K]

local notation "T" => PP p K
local notation "R" => Tilt p (Cp p)

def fro : T →ₐ[ℚ_[p]] T := over (B.frob p _).toAlgHom
def gal (g : Gp p) : T →ₐ[ℚ_[p]] T := over (B.galois _ g)

theorem fro_left (a : K) (n : ℕ) : (fro (p := p) ^ n) (left a) = left a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', AlgHom.mul_apply, ih]
    exact over_left _ _

theorem gal_left (a : K) (g : Gp p) : gal g (left a) = left a := over_left _ _

theorem Conv.frob {u : ℕ → T} {x} (h : Conv u x) (n : ℕ) :
    Conv (fun m => (fro ^ n) (u m)) ((fro ^ n) x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [pow_succ']
    exact ih.over _ B.continuous_frob

theorem Conv.galois {u : ℕ → T} {x} (h : Conv u x) (g : Gp p) :
    Conv (fun m => gal g (u m)) (gal g x) :=
  h.over _ (show Continuous (fun x : Plus p => g • x) from continuous_const_smul g)

theorem Conv.step' {u : ℕ → T} {x} (h : Conv u x) (q : ℕ) (t : T) :
    Conv (fun m => step q t (u m)) (step q t x) := by
  intro _ _ _ _ _ i hi
  simp only [map_step]
  exact ((continuous_step ..).tendsto _).comp (h i hi)

def bracket (z : R) : T := right (B.teich p _ z)

variable {z : Tilt p (Cp p)}

theorem bracket_pow (hz : ‖z‖ ≤ 1) (n : ℕ) :
    bracket (K := K) z ^ n = bracket (z ^ n) := by
  rw [bracket, ← map_pow, ← B.teich_pow z (fun _ => hz)]
  rfl

theorem fro_bracket (hz : ‖z‖ ≤ 1) (n : ℕ) :
    (fro (K := K) ^ n) (bracket z) = bracket z ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, map_pow, pow_succ', pow_mul]
    congr 1
    rw [bracket_pow hz, bracket, fro, over_right,
      AlgEquiv.coe_toAlgHom, B.frob_apply, B.phi_teich z (fun _ => hz), zpow_one, frobeniusEquiv_def]
    rfl

theorem gal_bracket (hz : ‖z‖ ≤ 1) (g : Gp p) :
    gal (K := K) g (bracket z) = bracket (g • z) := by
  rw [gal, bracket, over_right, B.galois_apply, B.smul_teich g z (fun _ => hz)]
  rfl

theorem test_bracket {s : ℝ} (hs : 0 < s) (hz : ‖z‖ < 1) :
    ‖test (K := K) hs (bracket z)‖ < 1 := by
  rw [bracket, test_right]
  refine (NATensor.norm_tmul_le ..).trans_lt ?_
  rw [norm_one, one_mul, norm_res, B.gauss_teich hs z (fun _ => hz.le)]
  exact Real.rpow_lt_one (norm_nonneg _) hz hs

variable [Theta]

def point (i : K →ₐ[ℚ_[p]] Cp p) : T →ₐ[ℚ_[p]] Cp p :=
  Algebra.TensorProduct.lift i ((theta p _).comp (res zero_lt_one)) (fun _ _ => Commute.all ..)

variable (i : K →ₐ[ℚ_[p]] Cp p)

theorem point_left (a : K) : point i (left a) = i a := by
  simp [point, left]

theorem point_right (b : Plus p) :
    point i (right b) = theta p _ (res zero_lt_one b) := by
  simp [point, right]

theorem point_bracket (hz : ‖z‖ ≤ 1) : point i (bracket z) = z.sharp := by
  rw [bracket, point_right, res, B.res_teich z (fun _ => hz), theta_teich]

theorem Conv.atPoint {u : ℕ → T} {x} (h : Conv u x) :
    Tendsto (fun n => point i (u n)) atTop (𝓝 (point i x)) := by
  apply h
  simp only [AlgHom.coe_comp, Function.comp_def, point_right]
  exact continuous_theta.comp B.continuous_res

variable [FiniteDimensional ℚ_[p] K] {t : K} {q f : ℕ}

omit [Theory] [Theta] in
theorem norm_embedding (a : K) : ‖i a‖ = ‖a‖ :=
  (isometry_of_isAlgebraic i).norm_map_of_map_zero (map_zero i) _

omit [Theta] [FiniteDimensional ℚ_[p] K] in
theorem tensor_nontrivial {s : ℝ} {hs : 0 < s} : Nontrivial (K ⊗[ℚ_[p]] Circle p s hs) :=
  Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left _ _ _
    (algebraMap ℚ_[p] (Circle p s hs)).injective

attribute [local instance] tensor_nontrivial

omit [Theta] in
theorem exists_lift (h : Scale p q ‖t‖)
    {b : ℕ → T} (hbb : ∀ n, b (n+1)^q = b n)
    (hb : ∀ n s (hs : 0 < s), ‖test hs (b n)‖ < 1) :
    ∃ y, Conv (fun n => (step q (left t))^[n] (b n)) y ∧
      ∀ s (hs : 0 < s), ‖test hs y‖ < 1 := by
  have hc {s} (hs : 0 < s) (n) :
      ‖step q (test hs (left t)) (test hs (b (n+1))) - test hs (b n)‖ ≤ ‖t‖ :=
    Scale.lift_exact_defect (norm_test_left hs t) (hb _ _ hs).le (by rw [← map_pow, hbb])
  obtain ⟨y, hy⟩ : ∃ y, Conv (fun n => (step q (left t))^[n] (b n)) y := by
    refine exists_conv fun s hs => ?_
    simp only [map_iter]
    exact h.lift_diff (norm_test_left hs t) (fun n => (hb n _ hs).le) (hc hs)
  refine ⟨y, hy, fun s hs => ?_⟩
  have hlim := hy.test hs
  simp only [map_iter] at hlim
  have hclose := h.lift_close (norm_test_left hs t) (fun n => (hb n _ hs).le) (hc hs) hlim
  rw [← sub_add_cancel (test hs y) (test hs (b 0))]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (hclose.trans_lt h.lt) (hb _ _ hs))

theorem exists_y (h : Scale p q ‖t‖) (hf : q = p^f)
    {x : ℕ → Cp p} (hx : ∀ n, ‖x n‖ < 1) (hxx : ∀ n, step q (i t) (x (n+1)) = x n)
    (hx0 : ‖t‖ < ‖x 0‖) {g : Gp p} (hg : ∀ n, g • x n = x n) :
    ∃ y : T, (fro ^ f) y = step q (left t) y ∧ gal g y = y ∧
      (∀ s (hs : 0 < s), ‖test hs y‖ < 1) ∧
      point i y = x 0 ∧ (∀ j, ‖point j y‖ = ‖x 0‖) := by
  obtain ⟨z, hzz, hz, hzx, hgz⟩ := h.flat (norm_embedding i t).le hx hxx hg
  let b (n) : T := bracket (z n)
  have hbb (n) : b (n+1)^q = b n := by
    simp only [b, bracket_pow (hz _).le q, hzz]
  obtain ⟨y, hy, hylt⟩ := exists_lift h hbb (fun n _ hs => test_bracket hs (hz n))
  have lim (j : K →ₐ[ℚ_[p]] Cp p) : Tendsto (fun n => (step q (j t))^[n] (z n).sharp) atTop (𝓝 (point j y)) := by
    refine (hy.atPoint j).congr fun n => ?_
    rw [map_iter, point_left, show b n = bracket (z n) from rfl, point_bracket _ (hz n).le]
  refine ⟨y, ?_, ?_, hylt, ?_, fun j => ?_⟩

  · refine Conv.unique (Conv.frob hy.shift f) (hy.step' q (left t)) (fun n => ?_)
    have he : (fro ^ f) (b (n+1)) = b n := by
      rw [show b (n+1) = bracket (z (n+1)) from rfl, fro_bracket (hz _).le, ← hf]
      exact hbb n
    rw [map_iter, fro_left, he, iterate_succ_apply']
  · refine Conv.unique (hy.galois g) hy (fun n => ?_)
    rw [map_iter, gal_left, show b n = bracket (z n) from rfl, gal_bracket (hz n).le, hgz]
  · exact tendsto_nhds_unique (lim i)
      (h.lift_of_exact (norm_embedding i t).le (fun n => (hx n).le) hxx hzx)
  · have hn (n) : ‖(z n).sharp‖ ≤ 1 := by rw [Tilt.norm_sharp]; exact (hz n).le
    have ht := (norm_embedding j t).le
    have hc := h.lift_close ht hn (fun n => Scale.lift_exact_defect ht (hn _)
      (by rw [← map_pow, hzz])) (lim j)
    have hlt : ‖point j y - x 0‖ < ‖x 0‖ := by
      rw [← sub_add_sub_cancel _ (z 0).sharp]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt ((max_le hc (hzx 0)).trans_lt hx0)
    rw [← sub_add_cancel (point j y) (x 0),
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]

end OAI.ArithmeticGeometry.Langlands.Lubin.PP

/-!
## The logarithmic Lubin period
-/

namespace OAI.ArithmeticGeometry.Langlands.Lubin.PP

open Function Filter Topology FF
open scoped NATensor

variable [Theory] [Theta] {p : ℕ} [Fact p.Prime]
variable {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K]

local notation "T" => PP p K

/-- Manifestly a non-zero-divisor in the period ring. -/
def Manifest (a : T) : Prop :=
  ∃ y z : T, (∀ j, point j y ≠ 0) ∧ (∀ j, point j z ≠ 0) ∧ ∃ n : ℕ, a = (fro ^ n) y * z

attribute [local instance] tensor_nontrivial

variable {t : K} {q f : ℕ} {g : Gp p}

theorem exists_factor (h : Scale p q ‖t‖)
    (v : T) (hvf : (fro ^ f) v = step q (left t) v) (hvg : gal g v = v)
    (hvs : ∀ s (hs : 0 < s), ‖test hs v‖ < 1)
    (hvp : ∀ j, ‖point j v‖ < ‖t‖) :
    ∃ z : T, (fro ^ f) (v*z) = left t * (v*z) ∧ gal g z = z ∧ ∀ j, point j z ≠ 0 := by
  obtain ⟨z, hz⟩ : ∃ z, Conv (factor q (left t) (left t⁻¹) v) z := by
    refine exists_conv (fun s hs => ?_)
    simp only [map_factor]
    exact h.factor_diff (norm_test_left ..) (hvs s hs) _

  refine ⟨z, ?_, ?_, fun j => ?_⟩
  · refine Conv.unique (Conv.frob (Conv.mul (Conv.const v) hz) f)
      (Conv.mul (Conv.const (left t)) (Conv.mul (Conv.const v) hz.shift)) (fun n => ?_)
    rw [map_mul, map_factor, fro_left, fro_left, hvf]
    exact step_factor h.qne (by rw [← map_mul, mul_inv_cancel₀ (norm_pos_iff.mp h.pos), map_one]) v n
  · refine Conv.unique (hz.galois g) hz (fun n => ?_)
    rw [map_factor, gal_left, gal_left, hvg]
  · have lim := hz.atPoint j
    simp only [map_factor, point_left] at lim
    exact h.factor_ne_zero (norm_embedding j t).le (by rw [norm_embedding, norm_inv]) (hvp j) lim

variable (i : K →ₐ[ℚ_[p]] Cp p)

theorem exists_period (h : Scale p q ‖t‖) (hf : q = p^f)
    {x : ℕ → Cp p} (hx : ∀ n, ‖x n‖ < 1) (hxx : ∀ n, step q (i t) (x (n+1)) = x n)
    (hx0 : ‖t‖ < ‖x 0‖) {m : ℕ} (hm : (step q (i t))^[m] (x 0) = 0)
    (hg : ∀ n, g • x n = x n) :
    ∃ a : T, (fro ^ f) a = left t * a ∧ Manifest a ∧ point i a = 0 ∧ gal g a = a := by
  obtain ⟨y, hyf, hyg, hys, hyi, hyp⟩ := exists_y i h hf hx hxx hx0 hg

  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (hx 0)
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop m).and
    ((hp.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds h.pos))).exists
  let v := (step q (left t))^[n] y
  have hvf : (fro ^ f) v = step q (left t) v := by
    rw [map_iter, fro_left, hyf, ← iterate_succ_apply, iterate_succ_apply']
  have hvg : gal g v = v := by rw [map_iter, gal_left, hyg]
  have hvs (s) (hs : 0 < s) : ‖test hs v‖ < 1 := by
    rw [map_iter]
    have hlt := max_lt h.lt (hys s hs)
    exact (h.iter_bound (norm_test_left ..) (le_max_left ..) hlt.le
      (le_max_right ..) n).trans_lt (pow_lt_one₀ ((norm_nonneg _).trans (le_max_left ..)) hlt
        (by simp))
  have hvp (j) : ‖point j v‖ < ‖t‖ := by
    rw [map_iter, point_left]
    exact (h.iter_bound (norm_embedding j t).le hx0.le (hx 0).le (hyp j).le n).trans_lt hn'
  have hvi : point i v = 0 := by
    rw [map_iter, point_left, hyi, ← Nat.sub_add_cancel hn, iterate_add_apply, hm]
    exact iterate_fixed (step_zero h.qne _) _

  have hyfn (k : ℕ) : (fro ^ (f*k)) y = (step q (left t))^[k] y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, AlgHom.mul_apply, hyf, map_step, fro_left, ih, iterate_succ_apply']
  obtain ⟨z, hzf, hzg, hzp⟩ := exists_factor h v hvf hvg hvs hvp
  refine ⟨v*z, hzf, ⟨y, z, fun j => ?_, hzp, f*n, by rw [hyfn]⟩, ?_, ?_⟩
  · exact norm_pos_iff.mp ((h.pos.trans hx0).trans_eq (hyp j).symm)
  · rw [map_mul, hvi, zero_mul]
  · rw [map_mul, hvg, hzg]

end OAI.ArithmeticGeometry.Langlands.Lubin.PP

/-!
## Raw period in the auxiliary ring
-/

namespace OAI.ArithmeticGeometry.Langlands.Lubin

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] (h : (resChar K).val = p)

local notation "k" => QpBar p
local notation "c" => pClosure K p h
local notation "q" => resCard K
local notation "f" => resDegree ℚ_[p] K

def toCp : AlgClosure K →+* Cp p :=
  (algebraMap k _).comp ((c).barEquiv (finite_pClosure K p h)).symm.toRingHom

theorem norm_toCp (x : AlgClosure K) : ‖toCp h x‖ = ‖x‖ := by
  change ‖algebraMap k (Cp p) (((c).barEquiv _).symm x)‖ = _
  rw [norm_algebraMap', ← ((c).isometry_bar (isometry_pClosure K p h).continuous).norm_map_of_map_zero
    (map_zero (c).bar), ClosureHom.bar_barEquiv_symm]

theorem smul_toCp (g : AbsGal K) (x : AlgClosure K) :
    pGal K p h g • toCp h x = toCp h (g x) := by
  change pGal K p h g • algebraMap k (Cp p) (((c).barEquiv _).symm x) =
    algebraMap k (Cp p) (((c).barEquiv _).symm (g x))
  rw [Cp.smul_algebraMap]
  congr 1
  apply (c).bar.injective
  change (c).bar ((c).galMap g _) = _
  rw [ClosureHom.bar_galMap, ClosureHom.bar_barEquiv_symm, ClosureHom.bar_barEquiv_symm]

private theorem second_large {π : Kˣ} {x : ℕ → AlgClosure K} (hx : LubinTower π x) :
    ‖(π : K)‖ < ‖x 2‖ := by
  have e : ‖x 2‖ ^ ((q - 1) * q) = ‖(π : K)‖ := by simpa using hx.norm_level 1
  have hq : 1 < (q - 1) * q := by
    have := one_lt_resCard K
    exact this.trans_le (Nat.le_mul_of_pos_left q (by omega))
  have hn : 0 < ‖x 2‖ := by
    refine (norm_nonneg _).lt_of_ne ?_
    intro he
    rw [← he, zero_pow (by omega)] at e
    exact norm_ne_zero_iff.mpr π.ne_zero e.symm
  rw [← e]
  exact (pow_lt_pow_right_of_lt_one₀ hn (hx.norm_lt_one _) hq).trans_eq (pow_one _)

variable [NormedAlgebra ℚ_[p] K]

def embPoint : K →ₐ[ℚ_[p]] Cp p :=
  (IsScalarTower.toAlgHom _ k _).comp (PEmbedding.algHomEquiv ⟨emb h, isometry_emb h⟩)

theorem toCp_base (a : K) :
    toCp h (algebraMap K _ a) = embPoint h a := rfl

open PP in
theorem exists_raw_pp [FF.Theory] [FF.Theta] [LubinLaw]
    (π : Kˣ) (hπ : IsUnif (π : K)) (g : AbsGal K)
    (hg : artLocal K π = TopAb.mk _ g) :
    ∃ a : PP p K, (fro ^ f) a = left (π : K) * a ∧ Manifest a ∧
      point (embPoint h) a = 0 ∧ gal (pGal K p h g) a = a := by
  obtain ⟨x, hx⟩ := LubinTower.exists_tower hπ
  have hs (n) : step q (embPoint h (π : K)) (toCp h (x (n+1))) = toCp h (x n) := by
    rw [← toCp_base, ← map_step, step, hx.step]
  have hf : q = p ^ f := by rw [resCard_eq_pow ℚ_[p] K, resCard_padic]
  have := LocalFld.finiteDimensional ℚ_[p] K
  refine exists_period (embPoint h) ?_ hf (x := fun n => toCp h (x (n+2))) (m := 2)
    (fun n => by rw [norm_toCp]; exact hx.norm_lt_one _) (fun _ => hs _) ?_ ?_ ?_
  · refine ⟨⟨f - 1, by rw [Nat.sub_add_cancel (resDegree_pos ℚ_[p] K), ← hf]⟩, ?_, hπ.norm_lt_one⟩
    rw [← norm_uniformizer_padic, norm_uniformizer_eq ℚ_[p] K, ← hπ.norm_eq]
    exact pow_le_of_le_one (norm_nonneg _) hπ.norm_lt_one.le (ramIndex_pos _ _).ne'
  · rw [norm_toCp]
    exact second_large hx
  · rw [Function.iterate_succ_apply, hs 1, Function.iterate_one, hs 0, hx.zero, map_zero]
  · intro n
    rw [smul_toCp, hx.fix hg]

end OAI.ArithmeticGeometry.Langlands.Lubin

/-!
## Construction of raw Lubin periods
-/

namespace OAI.ArithmeticGeometry.Langlands.Lubin

open TensorProduct

variable [PeriodRings] [PeriodRingFacts] [FF.Theory] [FF.Theta] [PeriodRealization]
variable {K : Type} [NontriviallyNormedField K]
  {p : ℕ} [Fact p.Prime]

local notation "k" => QpBar p
local notation "T" => PP p K
local notation "S" => Cris p

namespace PP

variable [NormedAlgebra ℚ_[p] K] (τ : K →ₐ[ℚ_[p]] QpBar p)

def embed : T →ₐ[ℚ_[p]] S :=
  Algebra.TensorProduct.map τ (BCris.ofPlus p)

theorem embed_tmul (a : K) (b : Plus p) :
    embed τ (a ⊗ₜ b) = τ a ⊗ₜ BCris.ofPlus p b := rfl

theorem embed_left (a : K) :
    embed τ (left a) = algebraMap k S (τ a) := by
  change embed τ (a ⊗ₜ 1) = _
  rw [embed_tmul, map_one]
  rfl

theorem act_embed (g : Gp p) (x : T) :
    act g (embed τ x) = embed τ (gal g x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [hx, hy]
  | tmul =>
    rw [embed_tmul, act_tmul, BCris.smul_ofPlus]
    rfl

theorem phi_embed (x : T) :
    phi p (embed τ x) = embed τ (fro x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [hx, hy]
  | tmul =>
    rw [embed_tmul, phi_tmul, BCris.phi_ofPlus]
    rfl

theorem phi_pow_embed (x : T) (n : ℕ) :
    (phi p ^ n) (embed τ x) = embed τ ((fro ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, phi_embed, pow_succ', AlgHom.mul_apply]

theorem eval_fil (σ : Gp p) (x : T) : eval σ (embed τ x) ∈ BdR.fil p 0 := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy
  | tmul =>
    rw [embed_tmul, eval_tmul, BCris.map_ofPlus]
    exact BdR.mul_mem_fil (m := 0) (n := 0) (BdR.bar_mem_fil _) (BdR.plus_mem_fil _)

def atEval (σ : Gp p) : K →ₐ[ℚ_[p]] Cp p :=
  (IsScalarTower.toAlgHom _ k _).comp (σ.toAlgHom.comp τ)

theorem eval_coeff (σ : Gp p) (x : T) :
    BdR.coeff p 0 (eval σ (embed τ x)) = point (atEval τ σ) x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [hx, hy]

  | tmul =>
    rw [embed_tmul, eval_tmul, BCris.map_ofPlus, ← zero_add (0 : ℤ),
      BdR.coeff_mul (BdR.bar_mem_fil _) (BdR.plus_mem_fil _),
      BdR.coeff_bar, BdR.coeff_plus, BdRPlus.theta_ofCircle]
    rfl

theorem regular_point {x : T} (h : ∀ j, point j x ≠ 0) : IsRegular (embed τ x) := by
  refine regular_eval (fun σ hσ => h (atEval τ σ) ?_)
  rw [← eval_coeff, hσ, map_zero]

theorem regular_manifest {x : T} (h : Manifest x) : IsRegular (embed τ x) := by
  obtain ⟨y, z, hy, hz, n, rfl⟩ := h
  rw [map_mul, ← phi_pow_embed]
  exact (regular_equiv _ (regular_point τ hy)).mul (regular_point τ hz)

end PP

open PP
variable [LocalFld K] [IsUltrametricDist K]

omit [PeriodRings] [PeriodRingFacts] [FF.Theory] [FF.Theta] [PeriodRealization] in
private theorem atEval_target [NormedAlgebra ℚ_[p] K] (τ : PEmbedding p K) (σ : Gp p)
    (h : target τ.resChar_eq σ = τ) :
    atEval (PEmbedding.algHomEquiv τ) σ = embPoint τ.resChar_eq := by
  ext x
  change algebraMap k (Cp p) (σ (τ.1 x)) = algebraMap k (Cp p) (emb _ x)
  rw [← h, target_apply, AlgEquiv.apply_symm_apply]

private theorem exists_raw [LubinLaw] (π : Kˣ) (hπ : IsUnif (π : K)) (g : AbsGal K)
    (hg : artLocal K π = TopAb.mk _ g) (τ : PEmbedding p K) : RawStatement π g τ := by
  let := padicAlgebra p K (τ.resChar_eq ▸ norm_resChar K)
  obtain ⟨x, hf, hm, hp, hg'⟩ := exists_raw_pp τ.resChar_eq π hπ g hg
  let j := PEmbedding.algHomEquiv τ
  refine ⟨embed j x, ?_, regular_manifest j hm, ?_, ?_, ?_⟩
  · rw [phi_pow_embed, hf, map_mul, embed_left]
    rfl
  · intro σ n
    rw [phi_pow_embed]
    exact eval_fil ..
  · intro σ
    rw [delta]
    split
    · rename_i h
      exact (BdR.coeff_eq_zero (eval_fil j σ x)).mp (by rw [eval_coeff, atEval_target τ σ h, hp])
    · exact eval_fil ..
  · rw [act_embed, hg']

public theorem rawPeriods [LubinLaw] : RawPeriods where
  exists_raw := exists_raw

end OAI.ArithmeticGeometry.Langlands.Lubin

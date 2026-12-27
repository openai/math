module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Log

/-!
# Integral p-adic logarithms

On a p-adically complete p-torsionfree ring R,
`iLog p x` takes values in R itself,
requiring `NearOne p x` (the p-th power is 1 mod p).
It is a homomorphism and satisfies estimates on congruence subgroups.
In particular it takes 1+pⁿR surjectively onto pⁿR for n≥2.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable (p : Nat.Primes) {R S : Type*} [CommRing R] [CommRing S]

/-- Argument for the integral logarithm. -/
@[expose] def NearOne (x : R) : Prop := (p : R) ∣ x^(p : ℕ) - 1

variable {p} {x y : R}

lemma NearOne.of_dvd (h : (p : R) ∣ x-1) : NearOne p x :=
  h.trans (sub_one_dvd_pow_sub_one x _)

lemma NearOne.of_dvd_pow (h : (p : R) ∣ (x-1)^(p : ℕ)) : NearOne p x := by
  unfold NearOne
  rw [← sub_add_cancel x 1, add_pow_prime_eq p.2, one_pow, add_right_comm, add_sub_cancel_right]
  exact dvd_add h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _)

lemma NearOne.of_dvd_pow_succ {n : ℕ} (h : (p : R)^(n+1) ∣ x-1) : NearOne p x :=
  of_dvd ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans h)

lemma NearOne.one : NearOne p (1:R) := of_dvd (by simp)

lemma NearOne.mul (hx : NearOne p x) (hy : NearOne p y) : NearOne p (x*y) := by
  unfold NearOne
  rw [mul_pow, ← sub_add_sub_cancel _ (x^(p : ℕ)), ← mul_sub_one]
  exact dvd_add (dvd_mul_of_dvd_right hy _) hx

lemma NearOne.pow (hx : NearOne p x) (n : ℕ) : NearOne p (x^n) := by
  unfold NearOne
  rw [pow_right_comm]
  exact hx.trans (sub_one_dvd_pow_sub_one _ _)

lemma NearOne.map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (hx : NearOne p x) (f : F) : NearOne p (f x) := by
  have := map_dvd f hx
  rwa [map_sub, map_pow, map_one, map_natCast] at this

lemma NearOne.init (hx : NearOne p x) : (p : R) ∣ x ^ ((p : ℕ)^1) - 1 := by
  rwa [pow_one]

variable (p) [IsAdicComplete (Ideal.span {(p : R)}) R]

private lemma exists_log (x : R) :
    ∃ y : R, NearOne p x → IsLog p x (algebraMap _ _ y) := by
  by_cases hx : NearOne p x
  · obtain ⟨_,h⟩ := IsLog.exists_log p hx.init
    obtain ⟨y,rfl⟩ := h.integral hx
    exact ⟨y, fun _ => h⟩
  · exact ⟨0, fun h => (hx h).elim⟩

/-- Integral log; unspecified if x isn't near one. -/
def iLog (x : R) : R := (exists_log p x).choose

variable {p}

lemma NearOne.isUnit (hx : NearOne p x) : IsUnit x := by
  have hu := Ideal.mem_jacobson_bot.mp (IsAdicComplete.le_jacobson_bot _
    (Ideal.mem_span_singleton.mpr hx)) 1
  rwa [mul_one, sub_add_cancel, isUnit_pow_iff p.2.ne_zero] at hu

lemma NearOne.isLog (hx : NearOne p x) :
    IsLog p x (algebraMap _ _ (iLog p x)) :=
  (exists_log p x).choose_spec hx

lemma iLog_eq (hp : IsRegular (p : R)) (hx : NearOne p x)
    (h : IsLog p x (algebraMap _ _ y)) : iLog p x = y :=
  InvertP.injective p hp (hx.isLog.unique h hp)

lemma iLog_one (hp : IsRegular (p : R)) : iLog p (1:R) = 0 :=
  iLog_eq hp .one (by rw [map_zero]; exact IsLog.one p R)

lemma iLog_mul (hp : IsRegular (p : R)) (hx : NearOne p x) (hy : NearOne p y) :
    iLog p (x*y) = iLog p x + iLog p y :=
  iLog_eq hp (hx.mul hy) (by rw [map_add]; exact hx.isLog.mul hy.isLog)

lemma iLog_pow (hp : IsRegular (p : R)) (hx : NearOne p x) (n : ℕ) :
    iLog p (x^n) = n * iLog p x :=
  iLog_eq hp (hx.pow n) (by rw [map_mul, map_natCast]; exact hx.isLog.pow n)

lemma map_iLog [IsAdicComplete (Ideal.span {(p : S)}) S]
    {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (hp : IsRegular (p : S)) (hx : NearOne p x) (f : F) :
    f (iLog p x) = iLog p (f x) := by
  symm
  apply iLog_eq hp (hx.map f)
  simpa using hx.isLog.map (f : R →+* S)

variable (hp : IsRegular (p : R))
include hp

lemma NearOne.dvd_error (hx : NearOne p x) (n : ℕ) :
    (p : R)^(2*n-1) ∣ x ^ ((p : ℕ)^n) - 1 - (p : R)^n * iLog p x := by
  cases n with
  | zero => simp
  | succ n =>
    rw [show 2*(n+1)-1 = 2*n+1 by omega, Nat.add_comm n]
    exact hx.isLog.dvd_error hx.init hp n

open InvertP Filter

lemma dvd_iLog_sub {n : ℕ} (hx : (p : R)^(n+1) ∣ x-1) :
    (p : R)^(2*n+1) ∣ iLog p x - (x-1) := by
  rw [← norm_algebraMap_le_rad_iff p hp, map_sub]
  apply le_of_tendsto ((Filter.Tendsto.sub_const
    (NearOne.of_dvd_pow_succ hx).isLog _).norm)
  refine Eventually.of_forall fun k => ?_
  rw [← IsLog.slope_mul, ← map_one (algebraMap R _), ← map_sub,
    ← sub_one_mul, show (↑(2*n+1) : ℤ) = n + ↑(n+1) by omega, rad_add]
  exact (norm_mul_le ..).trans (mul_le_mul (IsLog.slope_norm_sub p hx k)
    (norm_algebraMap_le_rad p hx) (norm_nonneg _) (rad_pos ..).le)

lemma dvd_iLog {n : ℕ} (hx : (p : R)^n ∣ x-1) :
    (p : R)^n ∣ iLog p x := by
  cases n with
  | zero => simp
  | succ n =>
    exact (dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ (by omega)).trans (dvd_iLog_sub hp hx))).mpr hx

lemma dvd_iLog_sub_iLog (hx : NearOne p x) {n : ℕ} (h : (p : R)^n ∣ x-y) :
    (p : R)^n ∣ iLog p x - iLog p y := by
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨z,rfl⟩ := (hx.isUnit.dvd : x ∣ y)
    have h' := dvd_sub_comm.mp h
    rw [← mul_sub_one, hx.isUnit.dvd_mul_left] at h'
    rw [iLog_mul hp hx (.of_dvd_pow_succ h'), ← sub_sub, sub_self, zero_sub, dvd_neg]
    exact dvd_iLog hp h'

variable (p)

/-- Surjectivity on small neighborhoods. -/
theorem exists_iLog {n : ℕ} (hn : 2 ≤ n) {z : R} (hz : (p : R)^n ∣ z) :
    ∃ x, (p : R)^n ∣ x-1 ∧ iLog p x = z := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  let f : ℕ → R := Nat.rec 1 (fun _ y => y * (z-iLog p y+1))
  have he (m : ℕ) : f (m+1) = f m * (z-iLog p (f m)+1) := rfl
  have hf (m : ℕ) : (p : R)^(k+1) ∣ f m-1 ∧
      (p : R)^(m+k+1) ∣ z - iLog p (f m) := by
    induction m with
    | zero => simpa [f, iLog_one hp]
    | succ m ih =>
      have hd : (p : R)^(m+k+1) ∣ z-iLog p (f m)+1 - 1 := by
        rw [add_sub_cancel_right]
        exact ih.2
      rw [he]
      constructor
      · rw [← sub_add_sub_cancel _ (f m), ← mul_sub_one]
        exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans hd) _) ih.1
      rw [iLog_mul hp (.of_dvd_pow_succ ih.1) (.of_dvd_pow_succ hd), ← sub_sub, dvd_sub_comm]
      have := dvd_iLog_sub hp hd
      rw [add_sub_cancel_right] at this
      exact (pow_dvd_pow _ (by omega)).trans this
  obtain ⟨x,hx⟩ := adic_limit (p : R) f fun m => by
    rw [he, ← mul_sub_one, add_sub_cancel_right]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (hf m).2) _
  have hd : (p : R)^(k+1) ∣ x-1 := by
    rw [← sub_add_sub_cancel _ (f (k+1))]
    exact dvd_add (hx _) (hf (k+1)).1
  refine ⟨x,hd,adic_eq (p : R) fun m => ?_⟩
  rw [← sub_sub_sub_cancel_right _ _ (iLog p (f m))]
  exact dvd_sub (dvd_iLog_sub_iLog hp (.of_dvd_pow_succ hd) (hx m))
    ((pow_dvd_pow _ (by omega)).trans (hf m).2)

variable {p}

lemma iLog_eq_zero {n : ℕ} (hn : 2 ≤ n) (hx : (p : R)^n ∣ x-1) (hz : iLog p x = 0) : x = 1 := by
  apply adic_eq (p : R)
  intro m
  rcases le_total m n with hm|hm
  · exact (pow_dvd_pow _ hm).trans hx
  induction m, hm using Nat.le_induction with
  | base => exact hx
  | succ m hm ih =>
    cases m with
    | zero => omega
    | succ m =>
      have := dvd_iLog_sub hp ih
      rw [hz, zero_sub, dvd_neg] at this
      exact (pow_dvd_pow _ (by omega)).trans this

lemma iLog_inj (hx : NearOne p x) {n : ℕ} (hn : 2 ≤ n) (h : (p : R)^n ∣ x-y)
    (he : iLog p x = iLog p y) : x = y := by
  obtain ⟨z,rfl⟩ := (hx.isUnit.dvd : x ∣ y)
  have h' := dvd_sub_comm.mp h
  rw [← mul_sub_one, hx.isUnit.dvd_mul_left] at h'
  have hz := NearOne.of_dvd ((dvd_pow_self _ (by omega)).trans h')
  rw [iLog_mul hp hx hz, left_eq_add] at he
  rw [iLog_eq_zero hp hn h' he, mul_one]

/-! ## Computation by limits -/

variable {A : Type*} [SeminormedCommRing A] [NormedAlgebra ℚ_[p] A]

lemma NearOne.bound (hx : NearOne p x) (f : R →+* A) {C : ℝ} (hf : ∀ z, ‖f z‖ ≤ C)
    {n : ℕ} (hn : 1 ≤ n) :
    dist (((p : ℚ_[p]) ^ n)⁻¹ • (f x ^ ((p : ℕ)^n) - 1)) (f (iLog p x)) ≤
      ‖(p : ℚ_[p])‖ ^ (n-1) * C := by
  obtain ⟨z,hz⟩ := hx.dvd_error hp n
  have := congrArg f hz
  rw [map_sub, map_sub, map_pow, map_one, map_mul, map_pow, map_natCast, map_mul, map_pow,
    map_natCast, show 2*n-1 = n+(n-1) by omega, pow_add, mul_assoc,
    ← map_natCast (algebraMap ℚ_[p] A), ← map_pow (algebraMap _ _), ← map_pow (algebraMap _ _),
    ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def] at this
  rw [dist_eq_norm, sub_eq_iff_eq_add.mp this, ← smul_add,
    inv_smul_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)),
    add_sub_cancel_right, norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_left (hf z) (by positivity)

open Topology

lemma tendstoUniformlyOn_iLog (f : R →+* A) {C : ℝ} (hf : ∀ z, ‖f z‖ ≤ C)
    {α : Type*} {g : α → R} {s : Set α} (hg : ∀ a ∈ s, NearOne p (g a)) :
    TendstoUniformlyOn
      (fun n a => ((p : ℚ_[p]) ^ n)⁻¹ • (f (g a) ^ ((p : ℕ)^n) - 1))
      (fun a => f (iLog p (g a))) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  have ht : Tendsto (fun n => ‖(p : ℚ_[p])‖ ^ (n-1) * C) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (Padic.norm_p_lt_one (p := p))).comp (tendsto_sub_atTop_nat 1)).mul_const C
  intro ε he
  filter_upwards [eventually_ge_atTop 1, ht.eventually_lt_const he] with n hn he a ha
  rw [dist_comm]
  exact ((hg a ha).bound hp f hf hn).trans_lt he

lemma NearOne.tendsto (hx : NearOne p x) (f : R →+* A) {C : ℝ} (hf : ∀ z, ‖f z‖ ≤ C) :
    Tendsto (fun n => ((p : ℚ_[p]) ^ n)⁻¹ • (f x ^ ((p : ℕ)^n) - 1))
      atTop (𝓝 (f (iLog p x))) :=
  (tendstoUniformlyOn_iLog hp f hf (g := id) (s := {x|NearOne p x}) (fun _ => id)).tendsto_at hx

lemma continuousOn_iLog (f : R →+* A) {C : ℝ} (hf : ∀ z, ‖f z‖ ≤ C)
    {α : Type*} [TopologicalSpace α] {g : α → R} {s : Set α}
    (hg : ∀ a ∈ s, NearOne p (g a)) (hc : ContinuousOn (fun a => f (g a)) s) :
    ContinuousOn (fun a => f (iLog p (g a))) s :=
  (tendstoUniformlyOn_iLog hp f hf hg).continuousOn
    ((Eventually.of_forall (fun _ => continuousOn_const.smul
      ((hc.pow _).sub continuousOn_const))).frequently)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

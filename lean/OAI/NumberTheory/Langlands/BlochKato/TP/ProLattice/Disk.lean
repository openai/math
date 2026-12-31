module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Fiber
public import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Copy
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Norm balls and lattice embedding -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ProLattice

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]

variable (A : ProLattice E X) (B : ProLattice E Y) (T : TanShift E)

lemma proj_mem_disk {x : T.copy X} {r} : A.proj T x ∈ A.disk T r ↔ x ∈ A.tight T r := by
  constructor
  · rintro ⟨y,hy,h⟩
    have h' : x-y ∈ A.tight T 0 := A.proj_zero T |>.mp (by rw [map_sub,h,sub_self])
    simpa using A.tight_add T h' hy
  · exact mem_image_of_mem _

lemma disk_mono {r s} (h : r ≤ s) : A.disk T r ⊆ A.disk T s :=
  image_mono (show A.tight T r ⊆ _ from fun _ hx t ht => hx t (h.trans_lt ht))

lemma disk_eq_zero : A.disk T 0 = {0} :=
  Subset.antisymm (by
    rintro _ ⟨x,hx,rfl⟩
    exact (A.proj_zero T).mpr hx)
    (singleton_subset_iff.mpr ⟨0,A.tight_zero T le_rfl,map_zero _⟩)

lemma disk_zero {r} (hr : 0 ≤ r) : 0 ∈ A.disk T r :=
  ⟨0,A.tight_zero T hr,map_zero _⟩

lemma disk_add {r s} {x y} (hx : x ∈ A.disk T r) (hy : y ∈ A.disk T s) :
    x+y ∈ A.disk T (r+s) := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  exact ⟨_,A.tight_add T hx hy,map_add _ x y⟩

lemma disk_neg {r} {x} (hx : x ∈ A.disk T r) : -x ∈ A.disk T r := by
  obtain ⟨x,hx,rfl⟩ := hx
  exact ⟨_,A.tight_neg T hx,map_neg _ x⟩

lemma disk_tight {r} {x} (hx : ∀ t : ℝ, r < t → x ∈ A.disk T t) : x ∈ A.disk T r := by
  obtain ⟨x,rfl⟩ := A.proj_surjective T x
  rw [proj_mem_disk]
  intro t ht
  obtain ⟨s, hs, h⟩ := exists_between ht
  exact (A.proj_mem_disk T).mp (hx s hs) t h

lemma rep_copy_nsmul (x : T.copy X) (n : ℕ) :
    ∀ᶠ ω in T.env, T.rep (n • x) ω = n • T.rep x ω := by
  induction n with
  | zero => simpa using T.rep_zero (X := fun _ => X)
  | succ n ih =>
    filter_upwards [ih,T.rep_add (n • x) x] with _ h e
    rw [succ_nsmul,e,h,succ_nsmul]

lemma disk_div {n : ℕ} (hn : 0 < n) {r x} (hx : n • x ∈ A.disk T (n*r)) :
    x ∈ A.disk T r := by
  obtain ⟨x,rfl⟩ := A.proj_surjective T x
  rw [← map_nsmul,proj_mem_disk] at hx
  rw [proj_mem_disk]
  intro t ht
  have h := hx (n*t) (by gcongr)
  rw [T.mem_set] at h ⊢
  filter_upwards [h,rep_copy_nsmul T x n] with ω h e
  rw [e,micro,mul_assoc] at h
  exact A.cv_div _ hn h

/-! ### Coarse transferred radius predicates -/

abbrev raw (r : ℝ) : Set (T.copy X) :=
  T.set (fun i => A.ball (r * scale i))

lemma C_one : (1 : ℝ) ≤ A.C := by linarith [A.C_ge]

lemma scale_pos (i : ℕ) : 0 < scale i := by unfold scale; positivity

lemma scale_atTop :
    Tendsto (fun i => (scale i : ℝ)) (hyperfilter ℕ) atTop :=
  (tendsto_atTop_mono (fun _ => Nat.cast_le.mpr Nat.lt_two_pow_self.le)
    tendsto_natCast_atTop_atTop).mono_left
      (by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)

lemma eventually_scale {r : ℝ} (hr : 0 < r) (B : ℝ) :
    ∀ᶠ i in hyperfilter ℕ, B ≤ r * scale i :=
  (scale_atTop.const_mul_atTop hr).eventually (eventually_ge_atTop B)

lemma raw_stable₀ {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in hyperfilter ℕ, E.Stable (A.ball (r * scale i)) :=
  (eventually_scale hr 1).mono fun _ => A.stable

lemma raw_stable {r : ℝ} (hr : 0 < r) : T.target.Stable (A.raw T r) :=
  T.stable_set (A.raw_stable₀ hr)

lemma raw_mono {r s : ℝ} (hr : 0 < r) (h : r ≤ s) : A.raw T r ⊆ A.raw T s :=
  T.set_mono ((eventually_scale hr 1).mono fun _ hi => A.mono hi (by gcongr))

lemma tight_subset_raw {r s : ℝ} (hs : 0 < s) (h : r < A.C*s) :
    A.tight T r ⊆ A.raw T ((A.C:ℝ)^4*s) := by
  have hp := A.C_one
  intro x hx
  refine T.set_mono ?_ (hx _ h)
  filter_upwards [eventually_scale (show 0 < A.C*s from by positivity) 1] with i hi
  rw [pow_succ,mul_assoc ((A.C:ℝ)^3),mul_assoc ((A.C:ℝ)^3)]
  exact A.cv_subset _ (scale_square_one i) hi

lemma tight_raw {r : ℝ} (hr : 0 < r) :
    A.tight T r ⊆ A.raw T ((A.C:ℝ)^4*r) :=
  A.tight_subset_raw T hr (lt_mul_of_one_lt_left hr (by linarith [A.C_ge]))

lemma raw_tight {r : ℝ} (hr : 0 < r) :
    A.raw T r ⊆ A.tight T ((A.C:ℝ)^2*r) := by
  intro x hx t ht
  refine T.set_mono ?_ hx
  filter_upwards [eventually_scale hr 1, scale_atTop.eventually (eventually_ge_atTop (A.C*r))]
    with i hi h
  have h' : A.C * (r * scale i) ≤ (scale i:ℝ)^2 := by
    rw [sq,← mul_assoc]
    gcongr
  refine (A.subset_cv _ hi h').trans (A.cv_mono _ ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht.le (by positivity)

lemma tiny_raw_iff {x : T.copy X} :
    x ∈ A.tiny T ↔ ∀ r : ℝ, 0 < r → x ∈ A.raw T r := by
  have hp := A.C_one
  constructor
  · intro h r hr
    have := A.tight_subset_raw T (s := r/(A.C:ℝ)^4) (by positivity) (r := 0) (by positivity) h
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  intro h t ht
  have hr : 0 < t/(A.C:ℝ)^2/2 := by positivity
  exact A.raw_tight T hr (h _ hr) t (by rw [← mul_div_assoc,mul_div_cancel₀ _ (by positivity)]; linarith)

/-! ### Lattice estimates -/

theorem lat_forward {r : ℝ} (hr : 1 ≤ r) {x} (hx : x ∈ T.cset (A.ball r)) :
    A.lat T x ∈ A.disk T ((A.C:ℝ)^3 * r) := by
  have hp := A.C_one
  rw [lat,LinearMap.comp_apply, proj_mem_disk, pow_succ,mul_assoc]
  apply A.raw_tight T (by positivity)
  rw [raw,T.mem_set]
  filter_upwards [rep_weight T x,T.mem_cset.mp hx] with ω e h
  rw [e,mul_assoc,mul_comm r]
  exact A.nsmul hr (scale_pos _) h

theorem lat_backward {r : ℝ} (hr : 1 ≤ r) {x} (hx : A.lat T x ∈ A.disk T r) :
    x ∈ T.cset (A.ball ((A.C:ℝ)^5 * r)) := by
  rw [lat,LinearMap.comp_apply,proj_mem_disk] at hx
  rw [pow_succ',mul_assoc,T.mem_cset]
  filter_upwards [rep_weight T x, T.mem_set.mp (A.tight_raw T (by linarith) hx)] with ω e h
  rw [e,mul_comm] at h
  exact A.div (one_le_mul_of_one_le_of_one_le (one_le_pow₀ A.C_one) hr)
    (scale_pos _) h

def step : ℝ := ((A.C:ℝ)^6)⁻¹

lemma step_pos : 0 < A.step := by
  have := A.C_one
  unfold step
  positivity

lemma step_le : A.step ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ A.C_one)

theorem lat_small {x} (hx : A.lat T x ∈ A.disk T A.step) : x = 0 := by
  rw [lat,LinearMap.comp_apply,proj_mem_disk] at hx
  apply T.ext
  have hp := A.C_one
  have hs := A.step_pos
  have hr : 0 < (A.C:ℝ)^4*A.step := by positivity
  have hc : A.C*((A.C:ℝ)^4*A.step) < 1 := by
    rw [← mul_assoc, ← pow_succ', step, ← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (pow_lt_pow_right₀ (by linarith [A.C_ge]) (by decide))
  filter_upwards [rep_weight T x, T.mem_set.mp (A.tight_raw T hs hx),
    T.rep_zero (X := fun _ => X), T.eventually (eventually_scale hr 1)] with ω e h z hi
  rw [z]
  rw [e] at h
  refine A.detect hi ?_ h
  rw [← mul_assoc]
  exact mul_lt_of_lt_one_left (by linarith [scale_one (T.idx ω)]) hc

theorem lat_injective : Function.Injective (A.lat T) :=
  (injective_iff_map_eq_zero _).2 fun _ hx =>
    A.lat_small T (hx.symm ▸ A.disk_zero T A.step_pos.le)

end ProLattice
end OAI.NumberTheory.Langlands.BlochKato.TP

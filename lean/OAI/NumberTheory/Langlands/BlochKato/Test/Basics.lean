module

public import Mathlib.MeasureTheory.Measure.Real
public import OAI.NumberTheory.Langlands.BlochKato.Test.Cert

/-!
# Shared elementary bounds on numerical scales
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Test

open Filter MeasureTheory
open scoped Topology

variable {P R A : Type} {i : Input P}

theorem Input.Good.len_pos (h : i.Good) (p) : 0 < i.len p := by
  linarith only [h.len_bound p]

theorem Input.Good.C_pos (h : i.Good) : 0 < i.C := lt_of_lt_of_le one_pos h.c_ge

theorem Input.Good.rank_pos (h : i.Good) : 0 < i.rank := by
  linarith only [h.two_lt]

theorem Input.Good.stretch_pos (h : i.Good) (x) : 0 < i.stretch x :=
  one_pos.trans_le (h.stretch_ge x)

theorem Input.Good.kernel_pos (h : i.Good) (x y) : 0 < i.kernel x y :=
  one_pos.trans_le (h.kernel_ge x y)

instance : Fintype Side := ⟨{.low, .high}, fun x => by cases x <;> simp⟩

theorem Side.sum {B : Type*} [AddCommMonoid B] (f : Side → B) :
    ∑ x, f x = f .low + f .high := by
  change ∑ x ∈ (insert low {high}), f x = _
  simp

@[simp] theorem Side.swap_swap (e : Side) : e.swap.swap = e := by cases e <;> rfl

theorem Side.swap_ne (e : Side) : e.swap ≠ e := by cases e <;> decide

namespace Scale

variable (s : Scale)

@[simp] theorem S_pos (x) : 0 < s.S x := Real.exp_pos _
@[simp] theorem B_pos (x) : 0 < s.B x := Real.exp_pos _
@[simp] theorem S_zero : s.S 0 = 1 := by simp [S]
@[simp] theorem B_zero : s.B 0 = 1 := by simp [B]
theorem B_eq (x) : s.B x = (s.S x)⁻¹ := Real.exp_neg _

@[simp] theorem S_add (x y) : s.S (x+y) = s.S x * s.S y := by simp [S, add_mul, Real.exp_add]
@[simp] theorem B_add (x y) : s.B (x+y) = s.B x * s.B y := by
  rw [B_eq, B_eq, B_eq, S_add, mul_inv]
@[simp] theorem S_sub (x y) : s.S (x-y) = s.S x * s.B y := by
  simp [S, B, sub_mul, Real.exp_sub, div_eq_mul_inv, Real.exp_neg]
@[simp] theorem B_sub (x y) : s.B (x-y) = s.B x * s.S y := by
  rw [B_eq, B_eq, S_sub, B_eq, mul_inv, inv_inv]

@[simp] theorem BS (x) : s.B x * s.S x = 1 := by rw [B_eq]; exact inv_mul_cancel₀ (s.S_pos _).ne'
@[simp] theorem SB (x) : s.S x * s.B x = 1 := by rw [mul_comm, BS]

@[fun_prop] theorem continuous_S : Continuous s.S := by unfold S; fun_prop
@[fun_prop] theorem continuous_B : Continuous s.B := by unfold B; fun_prop

theorem align_nat (n : ℕ) : s.align n := ⟨n * s.N, by push_cast; rfl⟩

@[simp] theorem align_one : s.align 1 := by simpa using s.align_nat 1

theorem measurableSet_core : MeasurableSet s.core := by
  unfold core
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  exact measurableSet_Ico.preimage (measurable_id.mul_const _)

namespace Good

variable {s} {J x y : ℝ}

theorem t_pos (h : s.Good J) : 0 < s.t := div_pos h.T_pos h.L_pos
theorem N_cast_pos (h : s.Good J) : (0 : ℝ) < s.N := by exact_mod_cast h.N_pos

theorem S_mono (h : s.Good J) : StrictMono s.S :=
  fun _ _ e => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right e h.X_pos)

theorem B_anti (h : s.Good J) : StrictAnti s.B :=
  fun _ _ e => Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right e h.X_pos))

theorem one_le_S (h : s.Good J) (hx : 0 ≤ x) : 1 ≤ s.S x :=
  s.S_zero ▸ h.S_mono.monotone hx

theorem B_le_one (h : s.Good J) (hx : 0 ≤ x) : s.B x ≤ 1 :=
  s.B_zero ▸ h.B_anti.antitone hx

end Good

def seq (J T Δ φ : ℝ) (n : ℕ) : Scale := ⟨Δ*n, Δ*n/J, T, n, Δ, φ⟩

theorem good_seq {J T Δ φ} (hj : 0 < J) (ht : 0 < T) (hd : Δ ∈ Set.Ioo 0 (1/10))
    (hf : φ ∈ Set.Ioo 0 (1/4)) {n : ℕ} (hn : 0 < n) : (seq J T Δ φ n).Good J := by
  have hxn : 0 < Δ*n := mul_pos hd.1 (by exact_mod_cast hn)
  exact ⟨hxn, div_pos hxn hj, ht, (mul_div_cancel₀ _ hj.ne').symm, rfl, hn, hd, hf⟩

/-- Common large-scale margin/seed requirements. -/
structure Ready (i : Input P) (s : Scale) (ω c k : ℝ) : Prop where
  small : i.C * s.t < 1
  seed : i.C < s.Δ / 2 * (s.t * s.S 1)
  margin : ω ≤ k - ω * (i.kernel s.Δ s.φ * s.t)
  charge : c + ω * (i.C * s.t) <
    (k - ω * (i.kernel s.Δ s.φ * s.t)) * (i.rank - i.C * s.t)

theorem ready_eventually (hi : i.Good) {T Δ φ ω c k : ℝ} (ht : 0 < T) (hd : 0 < Δ)
    (hω : ω < k) (hc : c < k * i.rank) :
    ∀ᶠ n : ℕ in atTop, (seq i.J T Δ φ n).Ready i ω c k := by
  let s := seq i.J T Δ φ
  have x : Tendsto (fun n => (s n).X) atTop atTop :=
    (tendsto_natCast_atTop_atTop).const_mul_atTop hd
  have t : Tendsto (fun n => (s n).t) atTop (𝓝 0) :=
    (x.atTop_div_const hi.J_pos).const_div_atTop T
  have mask : Tendsto (fun n => Δ / 2 * ((s n).t * (s n).S 1)) atTop atTop := by
    have h := ((Real.tendsto_exp_div_pow_atTop 1).comp x).const_mul_atTop
      (mul_pos (mul_pos (half_pos hd) ht) hi.J_pos)
    refine h.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [Function.comp_apply, Scale.t, S, s, seq]
    rw [one_mul, pow_one, div_div_eq_mul_div]
    ring
  have cat : Tendsto (fun n => i.C * (s n).t) atTop (𝓝 0) := by simpa using t.const_mul i.C
  have w : Tendsto (fun n => k - ω * (i.kernel Δ φ * (s n).t)) atTop (𝓝 k) := by
    simpa using ((t.const_mul (i.kernel Δ φ)).const_mul ω).const_sub k
  have charge := (cat.const_mul ω).const_add c
  have prod := w.mul (cat.const_sub i.rank)
  simp only [mul_zero, add_zero, sub_zero] at charge prod
  filter_upwards [cat.eventually (gt_mem_nhds one_pos), mask.eventually (eventually_gt_atTop i.C),
    w.eventually (lt_mem_nhds hω), charge.eventually_lt prod hc]
    with n sm se ma ch
  exact ⟨sm,se,ma.le,ch⟩

end Scale

theorem relay_pos (a b : Temp) (ha : 0 < a.W) (hb : 0 < b.W) : 0 < relay a b :=
  inv_pos.mpr (add_pos (inv_pos.mpr ha) (inv_pos.mpr hb))

theorem relay_le (a b : Temp) (ha : 0 < a.W) (hb : 0 < b.W) : relay a b ≤ b.W := by
  simpa [relay] using inv_anti₀ (inv_pos.mpr hb) (le_add_of_nonneg_left (inv_pos.mpr ha).le)

theorem le_relay (a b : Temp) {x : ℝ} (hx : 0 < x) (ha : x ≤ a.W) (hb : x ≤ b.W) :
    x/2 ≤ relay a b := by
  rw [← inv_inv (x/2), relay]
  apply inv_anti₀ (add_pos (inv_pos.mpr (hx.trans_le ha)) (inv_pos.mpr (hx.trans_le hb)))
  rw [inv_div, div_eq_mul_inv, two_mul]
  exact add_le_add (inv_anti₀ hx ha) (inv_anti₀ hx hb)

@[simp] theorem Clip.same_self {B : Type} (a : B) (r : ℝ) : Clip.same a a r = r := by
  simp [Clip.same]
@[simp] theorem Clip.same_ne {B : Type} {a b : B} (h : a ≠ b) (r : ℝ) : Clip.same a b r = 0 := by
  simp [Clip.same,h]

namespace Scale

def rim (s : Scale) := Set.Icc (1 : ℝ) 20 \ s.core

def smear (s : Scale) (k : ℕ) := {x : ℝ | |x * s.N - k| ≤ s.φ}

variable {s : Scale} {J : ℝ}

theorem smear_cover (h : s.Good J) {x : ℝ} (hx : x ∈ s.rim) :
    ∃ k ∈ Finset.range (21*s.N+1), x ∈ s.smear k := by
  rcases hx with ⟨⟨xp,xl⟩,nx⟩
  let k := ⌊x*s.N⌋₊
  have lo : (k : ℝ) ≤ x*s.N := Nat.floor_le (mul_nonneg (by linarith) h.N_cast_pos.le)
  have hi : x*s.N < k+1 := Nat.lt_floor_add_one _
  have hk : k ≤ 20*s.N := by
    exact_mod_cast lo.trans (mul_le_mul_of_nonneg_right xl h.N_cast_pos.le)
  have np := h.N_pos
  by_cases e : x*s.N < k+s.φ
  · exact ⟨k, Finset.mem_range.mpr (by omega), by rw [smear,Set.mem_ofPred, abs_le]; constructor <;> linarith⟩
  have e' : ↑k + 1 - s.φ ≤ x*s.N := le_of_not_gt fun hlt => nx ⟨k, not_lt.mp e,hlt⟩
  exact ⟨k+1, Finset.mem_range.mpr (by omega),
    by rw [smear,Set.mem_ofPred, abs_le]; push_cast; constructor <;> linarith⟩

def Expands (f : ℝ → ℝ) : Prop := ∀ x y, |x-y| ≤ |f x - f y|

theorem rim_cover (h : s.Good J) {f : ℝ → ℝ} (hf : Expands f) :
    ∃ a : ℕ → ℝ, ∀ x, f x ∈ s.rim → ∃ k ∈ Finset.range (21*s.N+1),
      x ∈ Set.Icc (a k) (a k+4*s.φ/s.N) := by
  have this (k) : ∃ a, ∀ x, f x ∈ s.smear k → x ∈ Set.Icc a (a+4*s.φ/s.N) := by
    by_cases hne : ∃ y, f y ∈ s.smear k
    · obtain ⟨y, hy⟩ := hne
      refine ⟨y-2*s.φ/s.N, fun x hx => ?_⟩
      have d : |x-y| ≤ 2*s.φ/s.N := by
        apply (hf ..).trans
        rw [le_div_iff₀ h.N_cast_pos]
        nth_rw 1 [← abs_of_pos h.N_cast_pos]
        rw [← abs_mul]
        rw [smear,Set.mem_ofPred] at hx hy
        exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hx, abs_le.mp hy])
      rw [div_eq_mul_inv] at d
      rw [div_eq_mul_inv, div_eq_mul_inv]
      constructor <;> linarith [abs_le.mp d]
    · exact ⟨0, fun x hx => False.elim <| hne ⟨x,hx⟩⟩
  choose a ha using this
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨k,hk,g⟩ := smear_cover h hx
  exact ⟨k,hk,ha k x g⟩

theorem volume_le (h : s.Good J) {f : ℝ → ℝ} (hf : Expands f) {U : Set ℝ}
    (hh : ∀ x ∈ U, f x ∈ s.rim) :
    volume.real U ≤ 88*s.φ := by
  obtain ⟨a,ha⟩ := rim_cover h hf
  have cover : U ⊆ ⋃ k ∈ Finset.range (21*s.N+1), Set.Icc (a k) (a k + 4*s.φ/s.N) :=
    fun x hx => by
      obtain ⟨i,hi,hx⟩ := ha x (hh x hx)
      exact Set.mem_iUnion₂.mpr ⟨i,hi,hx⟩
  refine (measureReal_mono cover <| ne_of_lt <|
      (measure_biUnion_finset_le ..).trans_lt <| ENNReal.sum_lt_top.mpr
        (fun _ _ => isCompact_Icc.measure_lt_top)).trans <| (measureReal_biUnion_finset_le ..).trans ?_
  have np : (1:ℝ) ≤ s.N := by exact_mod_cast h.N_pos
  have fp := h.fraction.1
  simp [Real.volume_real_Icc, show (0:ℝ) ≤ 4*s.φ/s.N by positivity]
  rw [←mul_div_assoc, div_le_iff₀ h.N_cast_pos]
  nlinarith

end Scale

end OAI.NumberTheory.Langlands.BlochKato.Test

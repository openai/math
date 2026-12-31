module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Step.Delta
public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Binomial
import OAI.ArithmeticGeometry.Langlands.Sen.Tate.TateCocycle

/-!
# Interpolating an action

For an action through the cyclotomic character which is operator-close
to the identity at one small generator.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands RingTheory.Langlands

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "χ" => cycloQ ℚ_[p] p

lemma Step.param_bound {g : Gp p} {k : ℕ} (h : Step g k) :
    0 < ‖χ g - 1‖ ∧ ‖χ g - 1‖ < pExpRadius p := by
  rw [h.value, add_sub_cancel_left, norm_pow]
  have hp := Padic.norm_p_lt_one (p := p)
  have h0 : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.mpr
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  refine ⟨pow_pos h0 _, ?_⟩
  have : ‖(p : ℚ_[p])‖ ≤ pExpRadius p := by
    rw [Padic.norm_p]; exact inv_le_pExpRadius ..
  refine (pow_le_pow_of_le_one h0.le hp.le h.large).trans_lt ?_
  rw [sq]
  exact (mul_lt_of_lt_one_right h0 hp).trans_le this

/-- Near zero, z can be realized by a Galois element near 1. -/
lemma near_param {s : Set (Gp p)} (hs : s ∈ 𝓝 1) :
    ∀ᶠ z : ℚ_[p] in 𝓝 0, ∃ g ∈ s, param g = z := by
  have ht : Tendsto (fun z : ℚ_[p] ↦ z + 1) (𝓝 0) (𝓝 (χ 1)) := by
    simpa using (tendsto_id (α := ℚ_[p]) (x := 𝓝 0)).add_const 1
  filter_upwards [ht.eventually ((isOpenMap_cycloQ p).image_mem_nhds hs)] with z hz
  obtain ⟨g, hg, e⟩ := hz
  exact ⟨g, hg, sub_eq_iff_eq_add.mpr e⟩

lemma near_realize : ∀ᶠ z : ℚ_[p] in 𝓝 0, ∃ g, param g = z := by
  simpa using near_param (p := p) Filter.univ_mem

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]

def infinitesimal (g : Gp p) (T : A) : A :=
  (pLog (χ g))⁻¹ • pLog T

/-- Interpolate high powers. -/
lemma powers [IsUltrametricDist A] [CompleteSpace A]
    {g : Gp p} {k : ℕ} (hg : Step g k) {T : A} (hT : ‖T - 1‖ < 1) :
    ∃ N : ℕ, (0 < ‖χ g ^ N - 1‖ ∧ ‖χ g ^ N - 1‖ < pExpRadius p) ∧
      ∀ m : ℕ, ev (bin p (infinitesimal g T)) (χ g ^ (N*m) - 1) = T ^ (N*m) := by
  obtain ⟨hu, hx⟩ := hg.param_bound
  have hx1 := hx.trans (pExpRadius_lt_one p)
  have hne : pLog (χ g) ≠ 0 := norm_pos_iff.mp (by rwa [norm_pLog p hx])
  obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp (Bin.formula p (infinitesimal g T))
  obtain ⟨i, hi, ht⟩ := (((tendsto_pow_p_pow p hx1).eventually (Metric.ball_mem_nhds _ hd)).and
    ((tendsto_pow_p_pow p hT).eventually (Metric.ball_mem_nhds _ (pExpRadius_pos p)))).exists
  rw [dist_eq_norm] at hi ht
  let N := p ^ i
  have hxN := (norm_pow_sub_one_le hx1.le N).trans_lt hx
  refine ⟨N, ⟨?_, hxN⟩, fun m ↦ ?_⟩
  · rw [← norm_pLog p hxN, pLog_pow p hx1, nsmul_eq_mul]
    exact norm_pos_iff.mpr (mul_ne_zero
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) hne)
  · rw [hδ, add_sub_cancel, pLog_pow p hx1, infinitesimal,
      smul_smul, nsmul_eq_mul, mul_inv_cancel_right₀ hne,
      Nat.cast_smul_eq_nsmul, ← pLog_pow p hT]
    · apply exp_pLog p
      rw [pow_mul]
      exact (norm_pow_sub_one_le (ht.trans (pExpRadius_lt_one p)).le m).trans_lt ht
    · rw [dist_zero_right, pow_mul]
      exact (norm_pow_sub_one_le (hxN.trans (pExpRadius_lt_one p)).le m).trans_lt hi

lemma frequent_powers {u : ℚ_[p]} (h0 : 0 < ‖u - 1‖) (hu : ‖u - 1‖ < pExpRadius p)
    {g : Gp p} (hg : ‖param g‖ ≤ ‖u - 1‖) :
    ∃ᶠ a in 𝓝 g, χ a ∈ Set.range fun m : ℕ ↦ u ^ m := by
  have h := mem_closure_iff_frequently.mp (Tate.closure_powers h0 hu (y := χ g) hg)
  intro hn
  obtain ⟨_, he, a, ha, rfl⟩ :=
    (h.and_eventually ((isOpenMap_cycloQ p).image_mem_nhds hn)).exists
  exact ha he

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℚ_[p] M]

local notation "EndM" => M →L[ℚ_[p]] M

local instance [IsUltrametricDist M] : IsUltrametricDist EndM := by
  refine ⟨fun x y z ↦ ?_⟩
  simp only [dist_eq_norm]
  rw [← sub_add_sub_cancel x y z]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦
    (IsUltrametricDist.norm_add_le_max ((x-y) w) ((y-z) w)).trans (max_le ?_ ?_)
  · exact ((x-y).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  · exact ((y-z).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

variable (p M) in
/-- An operator and its binomial series on a Banach space. -/
structure Taylor where
  D : EndM

namespace Taylor

variable (u : Taylor p M)

def coeff : ℕ → EndM := bin p u.D
def rad : ℝ := Bin.rad p u.D
def val (z : ℚ_[p]) : EndM := ev u.coeff z

lemma pos : 0 < u.rad := Bin.rad_pos ..

lemma zero (x : M) : u.coeff 0 x = x := rfl

lemma succ (n : ℕ) (x : M) :
    u.coeff (n+1) x = (↑(n+1 : ℕ) : ℚ_[p])⁻¹ • u.coeff n (u.D x - n • x) := by
  unfold coeff
  rw [bin]
  have h : (n : EndM) x = n • x := by rw [← nsmul_one]; simp
  rw [← h]; rfl

lemma bound [IsUltrametricDist M] : ∃ C : ℝ, 0 < C ∧ ∀ n x, ‖u.coeff n x‖ * u.rad ^ n ≤ C * ‖x‖ := by
  obtain ⟨hr, C, hc, h⟩ := Bin.control p u.D
  refine ⟨C, hc, fun n x ↦ le_trans (mul_le_mul_of_nonneg_right
    ((u.coeff n).le_opNorm x) (pow_nonneg u.pos.le _)) ?_⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h n) (norm_nonneg _)

def ofStep (g : Gp p) (T : EndM) : Taylor p M :=
  ⟨infinitesimal g T⟩

variable [CompleteSpace M] [IsUltrametricDist M]

theorem flow {V : Type*} [TopologicalSpace V] [T2Space V]
    (i : M → V) (act : Gp p → V → V) {g : Gp p} {k : ℕ} (hg : Step g k)
    {T : EndM} (hT : ‖T - 1‖ < 1)
    (powersT : ∀ n : ℕ, ∀ x, i ((T ^ n) x) = act (g ^ n) (i x))
    (same : ∀ a b : Gp p, χ a = χ b → ∀ x, act a (i x) = act b (i x))
    (cont : ∀ x, Continuous (fun a ↦ act a (i x)))
    (hi : Continuous i) :
    ∀ᶠ z : ℚ_[p] in 𝓝 0, ∀ a, param a = z → ∀ x,
      i ((ofStep g T).val z x) = act a (i x) := by
  obtain ⟨N, ⟨h0,hu⟩, he⟩ := powers hg hT
  let D := infinitesimal g T
  filter_upwards [(continuous_norm.tendsto (0 : ℚ_[p])).eventually
    (gt_mem_nhds (by rw [norm_zero]; exact lt_min h0 (Bin.rad_pos p D)))] with z hz
  rintro a rfl x
  obtain ⟨ha,hr⟩ := lt_min_iff.mp hz
  have ht := ((Bin.control p D).continuousAt hr).tendsto.comp
    (show Tendsto param (𝓝 a) (𝓝 (param a)) from
      ((χ).continuous.sub continuous_const).tendsto _)
  have hc : Continuous (fun L : EndM ↦ L x) := by fun_prop
  refine tendsto_nhds_unique_of_frequently_eq
    ((hi.tendsto _).comp ((hc.tendsto _).comp ht)) ((cont x).tendsto a)
    ((frequent_powers h0 hu ha.le).mono ?_)
  rintro b ⟨m, hm⟩
  change i (ev (bin p D) (χ b - 1) x) = _
  dsimp only [D]
  beta_reduce at hm
  rw [← hm, ← pow_mul, he, powersT]
  exact same _ _ (by rw [map_pow, pow_mul, hm]) x

lemma hasSum {z : ℚ_[p]} (hz : ‖z‖ < u.rad) (x : M) :
    HasSum (fun n ↦ z ^ n • u.coeff n x) (u.val z x) := by
  let f : EndM →+ M := ⟨⟨fun L ↦ L x, rfl⟩, fun _ _ ↦ rfl⟩
  exact ((Bin.control p u.D).hasSum hz).map f
    (show Continuous (fun L : EndM ↦ L x) by fun_prop)

lemma derivative (x : M) :
    Tendsto (fun z : ℚ_[p] ↦ z⁻¹ • (u.val z x - x))
      (𝓝[≠] 0) (𝓝 (u.D x)) := by
  let D := u.D
  have hr : ‖(0 : ℚ_[p])‖ < Bin.rad p D := by simpa using Bin.rad_pos p D
  have hc := Bin.control p D
  have ht := ((hc.shift 1).continuousAt hr).tendsto
  rw [Controlled.ev_zero, zero_add, bin_one] at ht
  have cf : Continuous (fun L : EndM ↦ L x) := by fun_prop
  refine (((cf.tendsto _).comp ht).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((continuous_norm.tendsto 0).eventually (gt_mem_nhds hr))] with z hn hz
  have e := hc.remainder hz 1
  rw [Finset.sum_range_one, pow_zero, one_smul, bin, pow_one] at e
  rw [eq_inv_smul_iff₀ (show z ≠ 0 from hn)]
  exact congrArg (fun L : EndM ↦ L x) e.symm

end Taylor

end OAI.ArithmeticGeometry.Langlands.Sen.CC

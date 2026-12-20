module
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split.Exchange

open Filter Finset
open scoped Topology

def block (n : ℕ) : Finset ℕ := Ico (4 ^ n) (2 * 4 ^ n)

theorem card_block (n : ℕ) : #(block n) = 4 ^ n := by
  rw [block, Nat.card_Ico]
  omega

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def blockAvg (f : ℕ → E) (n : ℕ) : E := ((4 : ℝ) ^ n)⁻¹ • ∑ i ∈ block n, f i

theorem eventually_block {p : ℕ → Prop} (h : ∀ᶠ i in atTop, p i) :
    ∀ᶠ n in atTop, ∀ i ∈ block n, p i := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 4)).eventually
    (eventually_ge_atTop k)] with n hn i hi
  exact hk _ (le_trans hn (mem_Ico.mp hi).1)

theorem blockAvg_congr {f g : ℕ → E} {n : ℕ} (h : ∀ i ∈ block n, f i = g i) :
    blockAvg f n = blockAvg g n := by
  rw [blockAvg, blockAvg, sum_congr rfl h]

theorem blockAvg_const (x : E) (n : ℕ) : blockAvg (fun _ => x) n = x := by
  rw [blockAvg, sum_const, card_block, ← Nat.cast_smul_eq_nsmul ℝ,
    Nat.cast_pow, Nat.cast_ofNat, inv_smul_smul₀ (by positivity)]

theorem blockAvg_le {f g : ℕ → ℝ} {n : ℕ} (h : ∀ i ∈ block n, f i ≤ g i) :
    blockAvg f n ≤ blockAvg g n :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

theorem norm_blockAvg (f : ℕ → E) (n : ℕ) :
    ‖blockAvg f n‖ ≤ blockAvg (fun i => ‖f i‖) n := by
  rw [blockAvg, blockAvg, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem norm_blockAvg_le {f : ℕ → E} {r : ℝ} {n : ℕ}
    (h : ∀ i ∈ block n, ‖f i‖ ≤ r) : ‖blockAvg f n‖ ≤ r :=
  (norm_blockAvg ..).trans ((blockAvg_le h).trans_eq (blockAvg_const _ _))

theorem blockAvg_sub (f g : ℕ → E) (n : ℕ) :
    blockAvg (fun i => f i - g i) n = blockAvg f n - blockAvg g n := by
  simp [blockAvg, sum_sub_distrib, smul_sub]

def avg (f : ℕ → E) : E := limUnder (hyperfilter ℕ) (blockAvg f)

theorem hyper_le : (hyperfilter ℕ : Filter ℕ) ≤ atTop :=
  Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite

theorem avg_congr {f g : ℕ → E} (h : f =ᶠ[atTop] g) : avg f = avg g := by
  have he : blockAvg f =ᶠ[(hyperfilter ℕ : Filter ℕ)] blockAvg g :=
    ((eventually_block h).mono (fun _ h' => blockAvg_congr h')).filter_mono hyper_le
  unfold avg limUnder
  rw [map_congr he]

theorem avg_eq {f : ℕ → E} {x : E} (h : Tendsto (blockAvg f) atTop (𝓝 x)) :
    avg f = x :=
  (h.mono_left hyper_le).limUnder_eq

theorem avg_const (x : E) : avg (fun _ => x) = x :=
  avg_eq (by simp [funext (blockAvg_const x)])

theorem tendsto_avg [FiniteDimensional ℝ E] {f : ℕ → E} {r : ℝ}
    (h : ∀ i, ‖f i‖ ≤ r) :
    Tendsto (blockAvg f) (hyperfilter ℕ) (𝓝 (avg f)) := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : E) r).ultrafilter_le_nhds'
    ((hyperfilter ℕ).map (blockAvg f)) (by
      change ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), _
      filter_upwards with n
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_blockAvg_le (fun i _ => h i))
  change Tendsto (blockAvg f) (hyperfilter ℕ) (𝓝 x) at hx
  rw [avg, hx.limUnder_eq]
  exact hx

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem bit_mem (b : Bool) : bit b ∈ Set.Icc (0:ℝ) 1 := by
  cases b <;> simp [bit]

theorem norm_bit (b : Bool) : ‖bit b‖ ≤ 1 := by
  cases b <;> simp [bit]

def density (g : ℕ → Bool) : ℝ := avg fun i => bit (g i)

theorem density_true : density (fun _ => true) = 1 := avg_const 1

def avgOn (g : ℕ → Bool) (f : ℕ → E) : E :=
  (density g)⁻¹ • avg (fun i => bit (g i) • f i)

def HasAvgOn (g : ℕ → Bool) (f : ℕ → E) (x : E) : Prop :=
  Tendsto (blockAvg (fun i => bit (g i) • f i)) (hyperfilter ℕ) (𝓝 (density g • x))

abbrev HasAvg (f : ℕ → E) (x : E) := HasAvgOn (fun _ => true) f x

theorem hasAvg [FiniteDimensional ℝ E] {f : ℕ → E} {r : ℝ}
    (h : ∀ i, ‖f i‖ ≤ r) : HasAvg f (avg f) := by
  simpa [HasAvg, HasAvgOn, bit, density_true] using tendsto_avg h

namespace HasAvgOn
variable {g : ℕ → Bool} {f h : ℕ → E} {x y : E}

theorem of_bound [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 ≤ r)
    (hg : 0 < density g) (h : ∀ i, g i → ‖f i‖ ≤ r) :
    HasAvgOn g f (avgOn g f) := by
  rw [HasAvgOn, avgOn, smul_inv_smul₀ hg.ne']
  apply tendsto_avg (r := r)
  intro i
  by_cases hi : g i
  · simpa [hi, bit] using h i hi
  · simpa [hi, bit] using hr

theorem uniq (hx : HasAvgOn g f x) (hy : HasAvgOn g f y)
    (hg : 0 < density g) : x = y :=
  smul_right_injective E hg.ne' (tendsto_nhds_unique hx hy)

theorem congr (hx : HasAvgOn g f x) (he : ∀ i, g i → f i = h i) :
    HasAvgOn g h x := by
  have : (fun i => bit (g i) • h i) = fun i => bit (g i) • f i := by
    funext i
    by_cases hi : g i
    · rw [he i hi]
    · simp [bit, hi]
  rw [HasAvgOn, this]
  exact hx

theorem const (x : E) : HasAvgOn g (fun _ => x) x := by
  apply Tendsto.congr (f₁ := fun n => blockAvg (fun i => bit (g i)) n • x)
  · intro n
    rw [blockAvg, blockAvg, smul_eq_mul, mul_smul, sum_smul]
  · exact (tendsto_avg (fun _ => norm_bit _)).smul_const _

theorem add (hx : HasAvgOn g f x) (hy : HasAvgOn g h y) :
    HasAvgOn g (fun i => f i + h i) (x + y) := by
  rw [HasAvgOn, smul_add]
  apply Tendsto.congr _ (Tendsto.add hx hy)
  intro n
  simp [blockAvg, smul_add, sum_add_distrib]

theorem sub (hx : HasAvgOn g f x) (hy : HasAvgOn g h y) :
    HasAvgOn g (fun i => f i - h i) (x - y) := by
  rw [HasAvgOn, smul_sub]
  apply Tendsto.congr _ (Tendsto.sub hx hy)
  intro n
  simp [smul_sub, blockAvg_sub]

theorem map (L : E →L[ℝ] F) (hx : HasAvgOn g f x) :
    HasAvgOn g (fun i => L (f i)) (L x) := by
  rw [HasAvgOn, ← map_smul]
  apply Tendsto.congr _ ((L.continuous.tendsto _).comp hx)
  simp [Function.comp, blockAvg]

theorem le_on {f h : ℕ → ℝ} {x y : ℝ}
    (hx : HasAvgOn g f x) (hy : HasAvgOn g h y)
    (hg : 0 < density g) (he : ∀ i, g i → f i ≤ h i) :
    x ≤ y := by
  apply le_of_mul_le_mul_left _ hg
  apply le_of_tendsto_of_tendsto' hx hy
  intro n
  apply blockAvg_le
  intro i _
  by_cases hi : g i
  · simpa [hi, bit] using he i hi
  · simp [hi, bit]

theorem norm_le_on {h : ℕ → ℝ} {y : ℝ}
    (hx : HasAvgOn g f x) (hy : HasAvgOn g h y)
    (hg : 0 < density g) (he : ∀ i, g i → ‖f i‖ ≤ h i) :
    ‖x‖ ≤ y := by
  apply le_of_mul_le_mul_left _ hg
  rw [← Real.norm_of_nonneg hg.le, ← norm_smul, Real.norm_of_nonneg hg.le]
  apply le_of_tendsto_of_tendsto' (Tendsto.norm hx) hy
  intro n
  refine (norm_blockAvg ..).trans (blockAvg_le ?_)
  intro i _
  by_cases hi : g i
  · simpa [hi, bit] using he i hi
  · simp [hi, bit]

theorem le {f h : ℕ → ℝ} {x y : ℝ}
    (hx : HasAvg f x) (hy : HasAvg h y) (he : ∀ i, f i ≤ h i) :
    x ≤ y :=
  hx.le_on hy (by rw [density_true]; exact one_pos) (fun i _ => he i)

theorem norm_le {h : ℕ → ℝ} {y : ℝ}
    (hx : HasAvg f x) (hy : HasAvg h y) (he : ∀ i, ‖f i‖ ≤ h i) :
    ‖x‖ ≤ y :=
  hx.norm_le_on hy (by rw [density_true]; exact one_pos) (fun i _ => he i)

theorem unique (hx : HasAvg f x) (hy : HasAvg f y) : x = y :=
  hx.uniq hy (by rw [density_true]; exact one_pos)

end HasAvgOn

theorem hasAvg_const (x : E) : HasAvg (fun _ => x) x := HasAvgOn.const x

theorem norm_avg_le [FiniteDimensional ℝ E] {f : ℕ → E} {r : ℝ}
    (h : ∀ i, ‖f i‖ ≤ r) : ‖avg f‖ ≤ r :=
  (hasAvg h).norm_le (hasAvg_const r) h

theorem avg_map [FiniteDimensional ℝ E] {f : ℕ → E} {r : ℝ}
    (h : ∀ i, ‖f i‖ ≤ r) (L : E →L[ℝ] F) :
    L (avg f) = avg (fun i => L (f i)) := by
  have t := (hasAvg h).map L
  simp [HasAvgOn, bit, density_true] at t
  exact t.limUnder_eq.symm

end OAI.NumberTheory.BSD.RADCOM.Split.Exchange

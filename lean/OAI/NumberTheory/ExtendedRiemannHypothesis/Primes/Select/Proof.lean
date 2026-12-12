module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Statement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Dominance

/-!
# Weighted excess via a dominant pole

We apply the dominance lemma from `Primes.Select.Dominance` to the finite
Gaussian explicit formula. The quantitative parameters are tailored to the
integer scales of `Primes.Scale` and to the subsequent rounding step.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Selection

noncomputable section

open Filter Real Set Topology

/-! ### The exponents

Take `δ = 50 / (2 J + 100)`, so at log scale `T = log(m^2 b^100)`,

* `δ T = 50 log b`,
* `log m = (1/2 - δ) T`.

This allows log dilations in `[0, log b]` and a cutoff radius of
`(log b)/2` in the finite explicit formula. With this choice the
dominant contribution from the pole set can exceed both the error
term and the excess margin `2 b / m`.
-/

def delta (J : ℕ) : ℝ := 50 / (2 * J + 100)

lemma delta_pos (J : ℕ) : 0 < delta J := by
  unfold delta
  positivity

lemma delta_limit : Tendsto delta atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_add_const_right _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))

lemma error_margin {b m T δ : ℝ} (hb : 4 ≤ b) (hm : 0 < m)
    (hb' : δ * T = 50 * log b) (hm' : log m = (1 / 2 - δ) * T) :
    2 * (b / m) + exp ((-1 / 2 + 5 * δ) * T) ≤ exp ((-1 / 2 + 6 * δ) * T) := by
  have hb₀ : 0 < b := by linarith
  have hb₁ : 0 < log b := log_pos (by linarith)
  have hsurplus : 4 ≤ exp (δ * T) :=
    le_trans hb ((log_le_iff_le_exp hb₀).mp (by linarith))
  have hbase : b / m ≤ exp ((-1 / 2 + 5 * δ) * T) := by
    rw [← log_le_iff_le_exp (by positivity), log_div hb₀.ne' hm.ne']
    linarith
  rw [show (-1 / 2 + 6 * δ) * T = δ * T + (-1 / 2 + 5 * δ) * T by ring, exp_add]
  exact le_trans (by linarith [exp_pos ((-1 / 2 + 5 * δ) * T)])
    (mul_le_mul_of_nonneg_right hsurplus (exp_pos _).le)

lemma scale_logs (J : ℕ) (b : ℕ) :
    let m := b ^ J
    let T := log (Xval b m)
    delta J * T = 50 * log b ∧ log m = (1 / 2 - delta J) * T := by
  simp only [delta, Xval, Nat.cast_pow, ← pow_mul, ← pow_add, log_pow]
  constructor <;> push_cast <;> field_simp
  ring

lemma scale_limit (J : ℕ) :
    Tendsto (fun b : ℕ => log (Xval b (b ^ J))) atTop atTop := by
  refine tendsto_log_atTop.comp ?_
  simpa only [Function.comp_def, Xval, Nat.cast_pow, ← pow_mul, ← pow_add] using
    (tendsto_pow_atTop (α := ℝ) (show J * 2 + 100 ≠ 0 by omega)).comp
      tendsto_natCast_atTop_atTop

/-! ### Producing a band -/

/-- Fill a dilation band with interior-disjoint windows from consecutive blocks on log scale. -/
lemma pack {lo hi L ℓ : ℝ} (hlo : 0 < lo) (hwidth : lo < hi) (hL : 0 < L) (hℓ : 0 < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (b m : ℕ) (T : ℝ) (P : ℝ → Prop), 1 ≤ b →
      1 / c ≤ log m → log m ≤ T → hi * T ≤ log b →
      (∀ t, lo * T ≤ t → t + L ≤ hi * T →
        ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ), P u) →
      ∃ H, RegularH b m c H ∧
        ∀ s ∈ H.carrier, log s ∈ Icc 0 (log b) ∧ P (log s) := by
  classical
  obtain ⟨c, hc, hc₁, hcℓ, hcL⟩ :
      ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ c ≤ ℓ ∧ c ≤ (hi - lo) / (2 * L) :=
    ⟨min _ (min _ _), by positivity, min_le_left ..,
      (min_le_right ..).trans (min_le_left ..), (min_le_right ..).trans (min_le_right ..)⟩
  refine ⟨c, hc, ?_⟩
  intro b m T P hb hm hmT hTb hblock
  have hlogm : 0 < log m := lt_of_lt_of_le (by positivity) hm
  have hT := hlogm.trans_le hmT
  -- How many blocks fit?
  let n := ⌈c * log m⌉₊
  have hn : (n : ℝ) ≤ 2 * c * log m := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ c * log m by positivity),
      (div_le_iff₀ hc).mp hm]
  have hfit : lo * T + n * L ≤ hi * T := by
    calc
      _ ≤ lo * T + 2 * c * T * L := by gcongr; exact hn.trans (by gcongr)
      _ ≤ lo * T + (hi - lo) * T := by
        rw [show 2 * c * T * L = (c * (2 * L)) * T by ring]
        gcongr
        exact (le_div_iff₀ (by positivity)).mp hcL
      _ = _ := by ring
  -- Place the windows.
  let t (i : Fin n) := lo * T + (i.val : ℝ) * L
  have htlo (i : Fin n) : lo * T ≤ t i := le_add_of_nonneg_right (by positivity)
  have hthi (i : Fin n) : t i + L ≤ hi * T := by
    have hin : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    unfold t
    linarith [mul_le_mul_of_nonneg_right hin hL.le]
  choose x hlo' hhi' hP using fun i => hblock (t i) (htlo i) (hthi i)
  let p (i : Fin n) := (exp (x i), exp (x i + ℓ))
  have hlt (i) : (p i).1 < (p i).2 := exp_lt_exp.mpr (lt_add_of_pos_right _ hℓ)
  have hsep {i j} (h : i < j) : (p i).2 ≤ (p j).1 := by
    apply exp_le_exp.mpr
    refine (hhi' i).trans (le_trans ?_ (hlo' j))
    have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    unfold t
    linarith [mul_le_mul_of_nonneg_right this hL.le]
  have hmono : StrictMono (fun i => (p i).1) := fun _ _ h => (hlt _).trans_le (hsep h)
  let emb : Fin n ↪ ℝ × ℝ :=
    ⟨p, fun _ _ e => hmono.injective (congrArg Prod.fst e)⟩
  let H : Band :=
    { intervals := Finset.univ.map emb
      pos := by
        intro z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        exact exp_pos _
      lt := by
        intro z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        exact hlt _
      separated := by
        intro z hz z' hz' h
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hz'
        exact (lt_or_gt_of_ne (ne_of_apply_ne _ h)).imp hsep hsep }
  have hcard : H.card = n := by simp [Band.card, H]
  -- Verify excess predicate and band requirements.
  have hgood : ∀ s ∈ H.carrier, log s ∈ Icc 0 (log b) ∧ P (log s) := by
    intro s hs
    have hpos := H.pos_of_mem hs
    obtain ⟨z, hz, hs₁, hs₂⟩ := H.mem_carrier.mp hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
    have hinter : log s ∈ Icc (x i) (x i + ℓ) :=
      ⟨(le_log_iff_exp_le hpos).mpr hs₁, (log_le_iff_le_exp hpos).mpr hs₂⟩
    exact ⟨⟨le_trans (by positivity) (((htlo i).trans (hlo' i)).trans hinter.1),
      ((hinter.2.trans (hhi' i)).trans (hthi i)).trans hTb⟩, hP _ _ hinter⟩
  refine ⟨H, ⟨?_, ?_, ?_, ?_⟩, hgood⟩
  · intro s hs
    have hb₁ : 1 ≤ (b : ℝ) := by exact_mod_cast hb
    have hpos := H.pos_of_mem hs
    obtain ⟨⟨hs₁, hs₂⟩, -⟩ := hgood s hs
    exact ⟨(div_le_one_of_le₀ hb₁ (by linarith)).trans ((log_nonneg_iff hpos).mp hs₁),
      (log_le_log_iff hpos (by linarith)).mp hs₂⟩
  · rw [hcard]
    exact Nat.le_ceil _
  · rw [hcard]
    refine hn.trans (mul_le_mul_of_nonneg_right ?_ hlogm.le)
    exact le_trans (by linarith) ((one_le_inv₀ hc).mpr (by linarith))
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
    change c ≤ log (exp (x i + ℓ)) - log (exp (x i))
    simpa

end
end Selection

open Selection Filter Real Set Topology

/-- Weighted excess by selection of the dominant pole contribution. -/
public theorem selects : Selects := by
  intro G _ w r d hexp hmain hconj hreal hpole
  obtain ⟨g₀, ρ, hρ₀, hρ₁, hρ⟩ := hpole
  -- For all sufficiently large J we can use ρ as the witness.
  have hsmall := delta_limit.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))
  have hsmall' := delta_limit.eventually
    (gt_mem_nhds (div_pos (sub_pos.mpr hρ₀) (show (0 : ℝ) < 10 by norm_num)))
  filter_upwards [eventually_gt_atTop 0, hsmall, hsmall'] with J hJ hδ₁ hδ₂ q hq
  let δ := delta J
  have hδ := delta_pos J
  have hρδ : 1 / 2 + 10 * δ < ρ.re := by
    change δ < _ at hδ₂
    linarith
  -- Get the explicit formula at period log q for one sufficiently small
  -- c > 0 so that ρ's score is high.
  let B := -1 / 2 + 6 * δ
  have hnear : ∀ᶠ c in 𝓝[>] (0 : ℝ), B < score c ρ 0 := by
    have hc : Continuous (fun c => score c ρ 0) := by unfold score; fun_prop
    have : B < score 0 ρ 0 := by unfold score B; linarith
    exact (hc.continuousAt.eventually (lt_mem_nhds this)).filter_mono nhdsWithin_le_nhds
  specialize hexp δ hδ hδ₁ ρ hρδ hρ₁ ⟨g₀, hρ⟩
  obtain ⟨c, hc, hscore, S, hρS, _, hS, hnz, hexp⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hnear.and hexp)).exists
  obtain ⟨A, hA, hAc, _, hexp⟩ := hexp (log q) (log_pos (by exact_mod_cast hq))
  -- Apply dominance lemma. No sign choice outside this lemma.
  let C (g : G) (z : ℂ) := r g z * A z
  have hd := dominant_windows hc (div_pos hδ (show (0 : ℝ) < 50 by norm_num)) hρS hscore C
    (fun z hz => (hnz z hz).imp fun g hg => mul_ne_zero hg (hA _ hz))
    (by
      intro z hz g
      unfold C
      rw [map_mul, hconj _ _ (hS _ hz).1, hAc _ hz])
    (by
      intro z hz him
      have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
      have h := hreal z.re (hS z hz).1 (hS z hz).2
      simp only [he] at h
      simp only [C, ← Finset.sum_mul, h, zero_mul])
  obtain ⟨g, lo, hi, L, ℓ, hlo, hwidth, hhi, hL, hℓ, hd⟩ := hd
  -- Pack the good windows into regular bands.
  obtain ⟨k, hk, hpack⟩ := pack hlo hwidth hL hℓ
  refine ⟨g, k, hk, ?_⟩
  have hm : Tendsto (fun b : ℕ => log ((b ^ J : ℕ) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop hJ.ne'))
  filter_upwards [eventually_ge_atTop 4, hm.eventually (eventually_ge_atTop (1 / k)),
    (scale_limit J).eventually hd, (scale_limit J).eventually hexp] with b hb hm₁ hd hexp
  let m := b ^ J
  let T := log (Xval b m)
  obtain ⟨hscale, hm₂⟩ := scale_logs J b
  have hb' : 1 < (b : ℝ) := by exact_mod_cast show 1 < b from by omega
  have hlog := log_pos hb'
  have hT : 0 < T := pos_of_mul_pos_right (by rw [hscale]; positivity) hδ.le
  have hmT : log m ≤ T := by
    rw [hm₂]
    exact mul_le_of_le_one_left hT.le (by linarith)
  have hhiT : hi * T ≤ log b := by
    linarith [mul_le_mul_of_nonneg_right hhi.le hT.le]
  obtain ⟨H, hH, hgood⟩ := hpack b m T _ (by omega) hm₁ hmT hhiT hd
  obtain ⟨W, hW, hlip, hper, hbound⟩ := hexp
  refine ⟨H, hH, W, hW, hlip, hper, ?_⟩
  -- The dominant signal more than absorbs the error.
  intro s hs
  obtain ⟨⟨hs₀, hslog⟩, hsum⟩ := hgood s hs
  refine le_trans ?_ (hbound g (log s) _ (by rw [abs_of_nonneg hs₀]; linarith) (by linarith))
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast pow_pos (show 0 < b by omega) J
  have hmarg := error_margin (by exact_mod_cast hb) hm₀ hscale hm₂
  have hmain' : log q / d = log q * (r g 1).re := by
    rw [hmain, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re, mul_one_div]
  rw [hmain', add_sub_assoc]
  exact add_le_add le_rfl (le_sub_iff_add_le.mpr (hmarg.trans hsum))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

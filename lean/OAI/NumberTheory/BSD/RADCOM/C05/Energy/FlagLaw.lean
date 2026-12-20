module

public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Tail
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTopology

/-!
# Score law of a flag as a slope law

`flagLaw`. Its calls are variational pairings against indicators,
maximized at the corresponding cuts. Estimates and continuity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L : Type*} [RankLat L] (x y : F L) (t : ℝ)

def flagLaw : SLaw := .mk (displ 0 x) (displ_int ..)

namespace flagLaw

lemma μ : (flagLaw x).μ = displ 0 x := rfl

lemma mass : (flagLaw x).mass = total L := (displ_mass ..).trans (rate_F L)

lemma moment : (flagLaw x).moment = len x := by
  simpa [SLaw.moment, μ, len_zero] using displ_mean 0 x

lemma Ici : (flagLaw x).μ.real (Set.Ici t) = len (cut x t) := tail_displ x t

lemma square : (flagLaw x).Square := displ_sq ..

lemma ms : (flagLaw x).ms = size x ^ 2 :=
  tight_iff_second.mp (bt_tight x)

lemma call_eq : (flagLaw x).call t = call 0 x t := displ_call ..

lemma put_eq : (flagLaw x).put t = call x 0 (-t) := by
  have h := (flagLaw x).parity t
  rw [call_eq, moment, mass] at h
  have h' := call_sub_rev 0 x t
  rw [rate_F, len_zero] at h'
  linarith

lemma call_dist : |(flagLaw x).call t - (flagLaw y).call t| ≤ d1 x y := by
  simpa [call_eq] using call_distance 0 x 0 y t

lemma put_dist : |(flagLaw x).put t - (flagLaw y).put t| ≤ d1 x y := by
  simpa [put_eq] using call_distance x 0 y 0 (-t)

lemma continuous : Continuous (flagLaw (L := L)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply SLaw.tendsto_iff.mpr
  simp_rw [call_eq, put_eq]
  exact ⟨fun _ => tendsto_const_nhds.call tendsto_id tendsto_const_nhds,
    fun _ => tendsto_id.call tendsto_const_nhds tendsto_const_nhds⟩

variable {x y}
variable {S : Set (F L)} {m : Measure (F L → ℝ)}

lemma map (h : ScoreLaw S m) (hx : x ∈ S) : m.map (fun ω => ω x) = (flagLaw x).μ := by
  simpa [μ] using h.map_eval hx

lemma integral (h : ScoreLaw S m) (hx : x ∈ S) {f : ℝ → ℝ}
    (hi : Integrable f (flagLaw x).μ) :
    Integrable (fun ω => f (ω x)) m ∧
    ∫ ω, f (ω x) ∂m = ∫ t, f t ∂(flagLaw x).μ := by
  rw [← map h hx] at hi ⊢
  exact ⟨hi.comp_aemeasurable (measurable_pi_apply x).aemeasurable, (integral_map (measurable_pi_apply x).aemeasurable
    hi.aestronglyMeasurable).symm⟩

private lemma pair_integral (h : ScoreLaw S m) (hx : x ∈ S)
    {U : L} (hu : indic U ∈ S) :
    Integrable (fun ω => ω x * ω (indic U) - t * ω (indic U)) m ∧
    ∫ ω, ω x * ω (indic U) - t * ω (indic U) ∂m = pair x (indic U) - t * len U := by
  have := h.finite
  have hi : Integrable (fun ω => ω x * ω (indic U)) m := (h.lp hx).integrable_mul (h.lp hu)
  have hj := ((h.lp hu).integrable (by norm_num)).const_mul t
  refine ⟨hi.sub hj, ?_⟩
  rw [integral_sub hi hj, integral_const_mul, h.integral_mul hx hu, h.integral hu,
    len_ind, one_mul, one_mul]

variable (x y)

lemma le_call (U : L) : pair x (indic U) - t * len U ≤ (flagLaw x).call t := by
  obtain ⟨S, hS, hx, hu⟩ := exists_maxFlat_pair x (indic U)
  obtain ⟨m, h⟩ := hS.scores
  obtain ⟨hi, hi'⟩ := pair_integral t h hx hu
  obtain ⟨hj, hj'⟩ := integral h hx ((flagLaw x).call_int t)
  rw [SLaw.call, ← hj', ← hi']
  refine integral_mono_ae hi hj ?_
  filter_upwards [h.ae_ind hu] with ω hω
  rcases hω with hω|hω <;> simp [hω]

lemma call_cut : pair x (ind (cut x t)) - t * len (cut x t) = (flagLaw x).call t := by
  obtain ⟨S, hS, hx, hu⟩ := exists_maxFlat_pair x (ind (cut x t))
  obtain ⟨m, h⟩ := hS.scores
  obtain ⟨hi, hi'⟩ := pair_integral t h hx hu
  obtain ⟨hj, hj'⟩ := integral h hx ((flagLaw x).call_int t)
  rw [SLaw.call, ← hj', ← hi']
  refine integral_congr_ae ?_
  filter_upwards [h.seen_cut hx t, h.ae_ind hu] with ω hc hω
  have hc' : ω (ind (cut x t)) = 1 ↔ t ≤ ω x := Iff.of_eq hc
  rcases hω with hω|hω
  · have : ω x < t := lt_of_not_ge (mt hc'.mpr (by simp [hω]))
    simp [hω, this.le]
  · simp [hω, hc'.mp hω]

private lemma fee_sq_le (x y r : ℝ) :
    (max (|x|-r) 0)^2/2 ≤ 2 * ((max (|y|-r) 0)^2/2) + (x-y)^2 := by
  have h : max (|x|-r) 0 ≤ max (|y|-r) 0 + |x-y| :=
    max_le (by linarith [abs_sub_abs_le_abs_sub x y, le_max_left (|y|-r) 0]) (by positivity)
  nlinarith [sq_nonneg (max (|y|-r) 0 - |x-y|), sq_abs (x-y),
    pow_le_pow_left₀ (le_max_right _ _) h 2]

lemma tailReal_dist {r : ℝ} (hr : 0 ≤ r) :
    (flagLaw x).tailReal r ≤ 2 * (flagLaw y).tailReal r + dist x y ^ 2 := by
  obtain ⟨S, hS, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨m, h⟩ := hS.scores
  obtain ⟨hi, hi'⟩ := integral h hx ((square x).tailReal_int hr)
  obtain ⟨hj, hj'⟩ := integral h hy ((square y).tailReal_int hr)
  have hd : m.map (fun ω => ω x - ω y) = displ y x := by simpa using h.map_diff hy hx
  have hd' := displ_second (bt_tight y) (bt_tight x)
  rw [← hd, integral_map] at hd'
  · rw [dist_comm, ← hd', SLaw.tailReal_eq _ hr, SLaw.tailReal_eq _ hr,
      ← hi', ← hj', ← integral_const_mul]
    have hk : Integrable (fun ω => (ω x - ω y)^2) m := by
      have hfg := (h.lp hx).sub (h.lp hy)
      simp_rw [sq]
      exact hfg.integrable_mul hfg
    rw [← integral_add (hj.const_mul 2) hk]
    exact integral_mono hi ((hj.const_mul _).add hk) (fun _ => fee_sq_le ..)
  · exact ((measurable_pi_apply x).sub (measurable_pi_apply y)).aemeasurable
  · fun_prop

lemma shift_eq : flagLaw (shift x t) = (flagLaw x).shift t := by
  apply SLaw.ext
  rw [SLaw.μ_shift]
  exact displ_shift_right ..

lemma dil_eq {t : ℝ} (ht : 0 ≤ t) : flagLaw (dil t x) = (flagLaw x).dilate t := by
  obtain ⟨S, hS, hx, hd⟩ := exists_maxFlat_pair x (dil t x)
  obtain ⟨m, h⟩ := hS.scores
  apply SLaw.ext
  rw [SLaw.μ_dilate, ← map h hx, ← map h hd, Measure.map_map
    (by fun_prop) (by exact measurable_pi_apply x)]
  exact Measure.map_congr (h.ae_dil hx ht)

end flagLaw

end OAI.NumberTheory.BSD.RADCOM

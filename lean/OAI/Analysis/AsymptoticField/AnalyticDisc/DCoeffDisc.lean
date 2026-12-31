module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffBasic
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Family

/-!
# Coefficients of analytic discs

Unlike the error estimates in `DCoeffBasic`, these don't require a bound
on the open disc; simply work on smaller discs.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section
namespace AnalyticDisc
open Filter Set Metric
open scoped Topology FastCol FastNormed

variable [Scale]

/-! ## Disc calculus without uniform bounds -/

namespace Disc

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  {f g : 𝓡 → E}

private lemma small : ∃ r : 𝓡, ‖r‖ < 1 ∧ r ≠ 0 :=
  (NormedField.exists_norm_lt 𝓡 one_pos).imp fun _ h => ⟨h.2, norm_pos_iff.mp h.1⟩

variable [IsUltrametricDist E] [CompleteSpace E]

lemma dcoeff_map (hf : Disc f) (L : E →L[𝓡] F) (n : ℕ) :
    dcoeff (fun z => L (f z)) n = L (dcoeff f n) := by
  obtain ⟨r, hr, ne⟩ := small
  obtain ⟨_, h⟩ := hf.local_bound hr
  rw [← smul_right_inj (pow_ne_zero n ne), ← map_smul, ← dcoeff_scale_any,
    ← dcoeff_scale_any]
  exact h.dcoeff_map _ _

lemma dcoeff_add (hf : Disc f) (hg : Disc g) (n : ℕ) :
    dcoeff (fun z => f z + g z) n = dcoeff f n + dcoeff g n := by
  obtain ⟨r, hr, ne⟩ := small
  obtain ⟨_, h⟩ := hf.local_bound hr
  obtain ⟨_, k⟩ := hg.local_bound hr
  rw [← smul_right_inj (pow_ne_zero n ne), smul_add]
  simp only [← dcoeff_scale_any]
  exact h.dcoeff_add k _

/-- Taylor expansion converges throughout the disc. -/
lemma tendsto_trunc (hf : Disc f) {z : 𝓡} (hz : ‖z‖ < 1) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, z ^ i • dcoeff f i) atTop (𝓝 (f z)) := by
  obtain ⟨r, hr, ne, small⟩ := BDisc.exists_larger hz
  obtain ⟨_, h⟩ := hf.local_bound hr
  simpa only [dcoeff_scale_any, smul_smul, ← mul_pow, mul_div_cancel₀ _ ne,
    div_mul_cancel₀ _ ne] using h.tendsto_trunc small

lemma eq_of_germ (hf : Disc f) (hg : Disc g) (e : f =ᶠ[𝓝 0] g)
    {z : 𝓡} (hz : ‖z‖ < 1) : f z = g z :=
  tendsto_nhds_unique (hf.tendsto_trunc hz) (by
    simp_rw [dcoeff_eq_of_eventuallyEq e]
    exact hg.tendsto_trunc hz)

/-- Coefficients converge under mere pointwise convergence of a sequence of discs. -/
lemma tendsto_dcoeff {p : ℕ → 𝓡 → E} (hp : ∀ n, Disc (p n))
    (h : ∀ z, ‖z‖ < 1 → Tendsto (fun n => p n z) atTop (𝓝 (f z))) (i : ℕ) :
    Tendsto (fun n => dcoeff (p n) i) atTop (𝓝 (dcoeff f i)) := by
  obtain ⟨r, hr, ne⟩ := small
  have u := IsTate.uniform_of_pointwise unitNodes_fixed (fun n => hp n r hr)
    (fun z hz => h (r * z) (BDisc.norm_rescale hr hz))
  obtain ⟨_, hf⟩ := (Disc.of_tendsto hp h).local_bound hr
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have pos : 0 < ‖r ^ i‖ := norm_pos_iff.mpr (pow_ne_zero _ ne)
  obtain ⟨δ, d₀, de⟩ := exists_between (mul_pos pos he)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp u δ d₀] with n hn
  obtain ⟨_, hₙ⟩ := (hp n).local_bound hr
  have b : BDisc (fun z => f (r * z) - p n (r * z)) δ :=
    ⟨(hf.sub hₙ).tate, fun hz => by rw [← dist_eq_norm]; exact (hn _ hz.le).le⟩
  have est := b.norm_dcoeff_le i
  rw [hf.dcoeff_sub hₙ, dcoeff_scale_any, dcoeff_scale_any, ← smul_sub, norm_smul] at est
  rw [dist_comm, dist_eq_norm]
  exact (mul_lt_mul_iff_right₀ pos).mp (est.trans_lt de)

/-! ## Bounded linear graphs and closed linear conditions -/

variable [IsUltrametricDist F] [CompleteSpace F]

private lemma reflect (D : Submodule 𝓡 E) (hD : IsClosed (D : Set E))
    (hmem : ∀ z, ‖z‖ < 1 → f z ∈ D)
    (L : E →L[𝓡] F) {C : ℝ} (hc : 0 < C)
    (bound : ∀ x ∈ D, ‖x‖ ≤ ‖L x‖ * C)
    (hf : Disc (fun z => L (f z))) :
    Disc f ∧ ∀ n, dcoeff f n ∈ D := by
  have : CompleteSpace D := hD.completeSpace_coe
  obtain ⟨p, h, cast⟩ := Disc.lift_of_detect D hmem L hc bound hf
  refine ⟨(h.map D.subtypeL).congr cast, fun n => ?_⟩
  rw [← dcoeff_congr cast, h.dcoeff_map]
  exact (dcoeff p n).property

/-- Closed linear conditions on disc values pass to the Taylor coefficients. -/
lemma dcoeff_mem (hf : Disc f) (D : Submodule 𝓡 E) (hD : IsClosed (D : Set E))
    (hmem : ∀ z, ‖z‖ < 1 → f z ∈ D) (n : ℕ) : dcoeff f n ∈ D :=
  (reflect D hD hmem (ContinuousLinearMap.id 𝓡 E) one_pos (by simp) hf).2 n

/-- A bounded linear graph sends discs to discs on its domain of definition,
with the same norm bound on coefficients. No completeness of that
domain required. -/
lemma graph (hf : Disc f) {g : 𝓡 → F}
    (D : Submodule 𝓡 (E × F)) {C : ℝ}
    (bound : ∀ x ∈ D, ‖x.2‖ ≤ C * ‖x.1‖)
    (hmem : ∀ z, ‖z‖ < 1 → (f z, g z) ∈ D) :
    Disc g ∧ ∀ n, ‖dcoeff g n‖ ≤ C * ‖dcoeff f n‖ := by
  have b : ∀ x ∈ D.topologicalClosure, ‖x.2‖ ≤ C * ‖x.1‖ :=
    fun x hx => closure_minimal
      (show (D : Set _) ⊆ {x | ‖x.2‖ ≤ C * ‖x.1‖} from fun y => bound y)
      (isClosed_le (by fun_prop) (by fun_prop)) hx
  let l := ContinuousLinearMap.fst 𝓡 E F
  let r := ContinuousLinearMap.snd 𝓡 E F
  have le (x) (hx : x ∈ D.topologicalClosure) : ‖x‖ ≤ ‖l x‖ * max 1 C := by
    rw [mul_comm]
    exact max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..)) ((b x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))
  let p z := (f z, g z)
  obtain ⟨hp, coeff⟩ := reflect (f := p) _ D.isClosed_topologicalClosure
    (fun z hz => D.le_topologicalClosure (hmem z hz)) l (by positivity) le hf
  refine ⟨hp.map r, fun n => ?_⟩
  change ‖dcoeff (fun z => r (p z)) n‖ ≤ C * ‖dcoeff (fun z => l (p z)) n‖
  rw [hp.dcoeff_map, hp.dcoeff_map]
  exact b _ (coeff n)

end Disc

/-! ## Unique continuation -/

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [IsUltrametricDist X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y] [CompleteSpace Y]
  {r : ℝ}

/-- Identity principle on the ball. -/
theorem RigOn.extend {f g : X → Y} {o x : X}
    (hf : RigOn f (ball o r)) (hg : RigOn g (ball o r))
    (hx : x ∈ ball o r) (e : f =ᶠ[𝓝 x] g) :
    EqOn f g (ball o r) := by
  rw [IsUltrametricDist.ball_eq_of_mem hx] at hf hg ⊢
  intro y hy
  rw [mem_ball_iff_norm] at hy
  have hr := (norm_nonneg _).trans_lt hy
  obtain ⟨z, v, eq, hz, hv⟩ := NormSurj.normalize 𝓡 hr (y - x)
  have hz : ‖z‖ < 1 := hz.trans_lt ((div_lt_one hr).mpr hy)
  have m t (ht : ‖t‖ < 1) : x + (t : 𝓡) • v ∈ ball x r := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
      (mul_lt_of_lt_one_left hr ht)
  have c : Tendsto (fun t : 𝓡 => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : 𝓡))).smul_const v).const_add x
  rw [← add_sub_cancel x y, eq]
  exact (hf (Disc.line x v) m).eq_of_germ (hg (Disc.line x v) m) (e.comp_tendsto c) hz

/-- A disc-rigid function constant on one side of a point remains constant. -/
theorem RigOn.flat {f : 𝓡 → Y} {x : 𝓡} (h : RigOn f (ball x r)) {c : Y}
    (e : (∀ t, t ≤ x → f t = c) ∨ (∀ t, x ≤ t → f t = c)) {y}
    (hy : ‖y - x‖ < r) : f y = c := by
  have hr := (norm_nonneg _).trans_lt hy
  have k {s} (hs : x ∈ closure s) (o : IsOpen s) (d : ∀ t ∈ s, f t = c) : f y = c := by
    obtain ⟨z, hz, m⟩ := mem_closure_iff.mp hs _ isOpen_ball (mem_ball_self hr)
    exact h.extend (.const c) hz ((o.eventually_mem m).mono d) (mem_ball_iff_norm.mpr hy)
  rcases e with e | e
  · exact k (by rw [closure_Iio]; exact self_mem_Iic) isOpen_Iio (fun t ht => e t ht.le)
  · exact k (by rw [closure_Ioi]; exact self_mem_Ici) isOpen_Ioi (fun t ht => e t ht.le)

end AnalyticDisc

end

end OAI.Analysis.AsymptoticField

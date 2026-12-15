module

public import OAI.NumberTheory.Beal.Sensor.Bracket

import OAI.NumberTheory.Beal.ProbeCalculus.Partition
import OAI.NumberTheory.Beal.Sensor.Depth
import OAI.NumberTheory.Beal.Sensor.Measure
import OAI.NumberTheory.Beal.Sensor.Reduction

/-!
# Taking the large-spacing limit

 We finish the sensor formula, given the
bracket estimate.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone Sensor OAI.NumberTheory.Transcendence.Arith MeasureTheory Profile Asymptotic Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}

namespace Schedule

variable {v : FinPlace K} {κ : ℝ} (S : Schedule P v κ)

def path (i : D) (a : P.Piece i) : Trajectory N where
  B := P.base i
  h := S.h
  pos := S.pos
  off := if a.val = (P.win i).cut.J then P.start i else N
  large := by split; exact (P.start_gt i).le; exact le_rfl
  top j := if a.val = (P.win i).cut.J then Fin.lastCases 0 (P.top i) j else 0
  last := by simp

omit [NumberField K] in
theorem path_curve (T : ℝ) (g : Fin (N+1) → ℝ) (i : D) (a : P.Piece i) :
    P.curve S.h T g i a = (S.path i a).curve g T := by
  unfold Mux.curve Trajectory.curve
  congr 1
  funext j
  dsimp only [level, path]
  split; rfl; rw [add_zero]

omit [NumberField K] in
theorem off_core (i : D) : (S.path i (P.core i)).off = P.start i := by
  simp [path, core]

theorem sent_core (T : ℝ) (lower : Bool) (i : D) (j : Fin N) :
    S.depth T lower i j =
      (S.path i (P.core i)).sent (S.γ i) (S.η i) lower j T := by
  rw [Trajectory.sent, off_core, depth, curve, path_curve]
  rfl

theorem target_core (i : D) (j : Fin N) :
    S.target i j =
      (S.path i (P.core i)).target (S.γ i) (S.η i) j := by
  have he : S.γ i j.castSucc - S.η i j = S.δ i + (P.win i).slope v κ := by
    unfold γ η
    ring
  rw [Trajectory.target, he, target]
  simp [path, band, core]

theorem eventually_ok [Finite D] : ∀ᶠ T in atTop, S.OK T := by
  have hcurve (f : D → Fin (N+1) → ℝ) :
      ∀ᶠ T in atTop, ∀ i a, (P.curve S.h T (f i) i a).Valid := by
    simp_rw [S.path_curve]
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ => Trajectory.eventually_curve ..
  have hport : ∀ᶠ T in atTop, ∀ i, (S.port T i).Valid :=
    eventually_all.mpr fun i =>
      Trajectory.eventually_port _ (S.off_core i).le (S.η i)
  have hw : ∀ᶠ T in atTop, ∀ l i j, Window 0 (S.depth T l i j) := by
    simp_rw [sent_core]
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => Trajectory.eventually_window ..
  have he : ∀ᶠ T in atTop, ∀ i j a, a ≠ P.core i → ∀ r, 0 < r →
      (S.curve T i a).cap r ≤ (S.port T i).line j r := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun a => eventually_all.mpr fun ha => ?_
    have ho : (S.path i a).off < P.start i := by
      have hne : a.val ≠ (P.win i).cut.J := fun h => ha (Subtype.ext h)
      simpa [path, hne] using P.start_gt i
    simp_rw [curve, S.path_curve]
    exact Trajectory.eventually_exterior _ (S.γ i) (S.η i) j ho
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt S.pos S.δ S.β,
    hcurve S.γ, hcurve 0, hport, hw, he]
    with T ht hs hc hn hp hw he
  exact ⟨ht, hs, hc, hn, hp, hw, fun i j _ => he i j _⟩

theorem tends_slotErr (lower : Bool) (i : D) (j : Fin N) :
    Tendsto (fun T => S.slotErr T lower i j) atTop (𝓝 0) := by
  unfold slotErr
  simp_rw [sent_core, target_core]
  simpa only [mul_zero] using
    (Trajectory.tends_sent ..).const_mul (P.win i).cut.J.mass

private theorem tends_sum_zero {ι : Type} [Fintype ι] (f : ℝ → ι → ℝ)
    (h : ∀ j, Tendsto (fun T => f T j) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ j, f T j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ (fun j _ => h j)

theorem tends_error [Fintype D] [Fintype J] (lower : Bool) :
    Tendsto (fun T => S.error T lower) atTop (𝓝 0) :=
  tends_sum_zero _ fun _ => tends_sum_zero _ fun _ => tends_sum_zero _ (S.tends_slotErr lower _)

variable [Fintype D]

/-- Exact residual reduction, across sensors and pieces. -/
def adjustment (T : ℝ) : ℝ :=
  ∑ i, ∑ a : P.Piece i, a.val.mass *
    ∫ r, (S.path i a).reduction (S.γ i) T r ∂logHaar

theorem tends_adjustment :
    Tendsto S.adjustment atTop (𝓝 (P.correction v κ S.β)) := by
  unfold adjustment correction
  refine tendsto_finsetSum _ fun i _ => ?_
  have hg : (∑ j, prob (P.base i) j * S.β i j) + (P.win i).slope v κ =
      ∑ j, prob (P.base i) j * S.γ i j := by
    simp only [γ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob, one_mul]
  have hm : (P.win i).cut.I.mass = ∑ a : P.Piece i, a.val.mass := by
    rw [(P.win i).cut.partition_parts.mass]
    exact (Finset.sum_attach _ _).symm
  rw [weight, div_mul_eq_mul_div, mul_div_assoc, hm, hg, Finset.sum_mul]
  exact tendsto_finsetSum _ fun a _ =>
    ((S.path i a).tends_reduction (S.γ i)).const_mul a.val.mass

variable {S} [Bose] {T : ℝ} {L : ScaledModel v κ}

omit [Fintype D] in
theorem OK.zoom_reduction (ho : S.OK T) (L : ScaledModel v κ) (i : D) (a : P.Piece i) :
    Tendsto (fun k =>
      (∫ r, (P.curve S.h T 0 i a).resid r ∂((L.lab k).μ a.val (L.b k))) -
      (∫ r, (S.curve T i a).resid r ∂((L.lab k).μ a.val (L.b k))))
      L.u (𝓝 (a.val.mass * ∫ r, (S.path i a).reduction (S.γ i) T r ∂logHaar)) := by
  have hi : Integrable ((S.path i a).reduction (S.γ i) T) logHaar := by
    apply Trajectory.integrable_reduction
    · rw [← path_curve]
      exact ho.nominal i a
    · rw [← path_curve]
      exact ho.curve i a
  refine (Bose.tends_μ L.lab a.val L.tendsto_b hi).congr (fun k => ?_)
  rw [← integral_sub (integral_ready _ _ _ (ho.nominal i a).radial_resid)
    (integral_ready _ _ _ (ho.curve i a).radial_resid)]
  simp_rw [Schedule.curve, S.path_curve]
  rfl

variable [Fintype J]

theorem Run.adjustment_eq (R : S.Run T L) :
    P.baseline S.h T L R.b - R.backing = const L.u (S.adjustment T) := by
  unfold baseline backing baseCost
  rw [← mk_sub, mk_eq_const]
  simp only [raiseBy, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact tendsto_finsetSum _ (fun _ _ =>
    tendsto_finsetSum _ (fun _ _ => R.ok.zoom_reduction ..))

theorem Run.final_bound [Finite X] [Nonempty X]
    (R : S.Run T L) (h : R.Bracket) {ε : ℝ}
    (he : ∀ lower, S.error T lower ≤ ε / 2)
    (ha : |S.adjustment T - P.correction v κ S.β| ≤ ε / 2) :
    |R.raw - P.baseline S.h T L R.b - const L.u (R.protocol - P.correction v κ S.β)| ≤
      const L.u ε := by
  rw [sub_eq_iff_eq_add.mp R.adjustment_eq]
  calc
    _ = |(R.raw - R.backing - const L.u R.protocol) +
          -const L.u (S.adjustment T - P.correction v κ S.β)| := by
        simp only [map_sub]
        congr 1
        abel
    _ ≤ const L.u (ε / 2) + const L.u (ε / 2) := by
      apply (abs_add_le ..).trans
      apply add_le_add
      · exact abs_le.mpr
          ⟨(neg_le_neg (const_le.mpr (he _))).trans h.1, h.2.trans (const_le.mpr (he _))⟩
      · rwa [abs_neg, ← const_abs, const_le]
    _ = _ := by rw [← map_add, add_halves]

end Schedule

public theorem formula_limit [Bose]
    [Fintype D] [Fintype J] [Finite X] [Nonempty X]
    (H : ∀ {v κ} {S : Schedule P v κ} {T L} (R : S.Run T L), R.Bracket) :
    P.Formula := by
  intro v κ h hh δ β ε hε
  let S : Schedule P v κ := ⟨h,hh,δ,β⟩
  have he : ∀ᶠ T in atTop, ∀ lower, S.error T lower ≤ ε / 2 :=
    eventually_all.mpr fun l => (S.tends_error l).eventually (ge_mem_nhds (half_pos hε))
  filter_upwards [S.eventually_ok, he,
    Metric.tendsto_nhds.mp S.tends_adjustment _ (half_pos hε)]
    with T hok he ha live L b hb F _ _ _ e σ heσ z hz
  rw [Real.dist_eq] at ha
  let R : S.Run T L :=
    { ok := hok, live, b, scale := hb, F, e, σ, emb := heσ, z, av := hz }
  exact R.final_bound (H R) he ha.le

end OAI.NumberTheory.Beal.WindowPrice.Mux

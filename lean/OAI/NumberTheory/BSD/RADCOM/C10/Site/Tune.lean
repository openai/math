module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Comparison
import OAI.NumberTheory.BSD.RADCOM.HMat.Cone

/-!
# Parameter selection

Choose noise first, so model derivative averages approximate
the model center derivatives. Then the reverse comparison is
used, accurately enough to absorb errors even with score weights.
Obtain tuning guarantees for the pair.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Isle
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

local notation "base₀" => base Bool

/-- Guarantees at chosen parameters. -/
public structure Tuned (s : Kit) (ε : ℝ) (n : Noise) (d : Dial) (δ : ℝ)
    (m : Mat → ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ ε
  range (ω : n.Ω.power Bool) : base₀ + n.chord ω ∈ cube
  err (S) (h : S ∈ cube) (x) (hx : ‖x‖ = 1) : volErr s d.n S x ≤ δ * m S
  avg_pos : 0 < n.avg m base₀
  control (q : Mat) (hq : q ≤ proj s.a + δ • 1)
    (he : ∀ i, n.tone m (n.first i) base₀ = n.avg m base₀ * q.diagonal i) :
    proj s.a ≤ q + ε • 1 ∧ (s.a : ℝ) / 55 ≤ ‖q false true‖ ∧ ∀ i j,
      |n.tone m (n.second i j) base₀ / n.avg m base₀ - corr s.a i j q| ≤ ε

/-- Moments at value, first derivatives, second derivatives. -/
abbrev Index := Option (Bool ⊕ Bool × Bool)

def wt (n : Noise) : Index → n.Ω.power Bool → ℝ
  | none => 1
  | some (.inl i) => n.first i
  | some (.inr (i,j)) => n.second i j

def moment (n : Noise) (m : Mat → ℝ) (s : Index) :=
  n.tone m (wt n s) base₀

def model (a : ℕ) : Index → Mat → ℝ
  | none => goal a
  | some (.inl i) => firstGoal a i
  | some (.inr (i,j)) => secondGoal a i j

lemma wt_int (n : Noise) : ∀ s, Integrable (wt n s) (n.Ω.power Bool).μ
  | none => integrable_const _
  | some (.inl i) => n.int_first i
  | some (.inr (i,j)) => n.int_second i j

lemma model_cont (a : ℕ) : ∀ s, ContinuousOn (model a s) (region Bool)
  | none => (goal_cont a).continuousOn
  | some (.inl i) => firstGoal_cont a i
  | some (.inr (i,j)) => secondGoal_cont a i j

lemma moment_goal (n : Noise) (a : ℕ) :
    ∀ s, moment n (goal a) s = n.avg (model a s) base₀
  | none => congrFun (n.tone_one _) _
  | some (.inl i) => n.moment_first a (mem_region le_rfl) i
  | some (.inr (i,j)) => n.moment_second a (mem_region le_rfl) i j

def Good (a : ℕ) (ε : ℝ) (v : Index → ℝ) (q : Mat) : Prop :=
  proj a ≤ q + ε • 1 ∧ (a : ℝ) / 55 ≤ ‖q false true‖ ∧ ∀ i j,
    |v (some (.inr (i,j))) / v none - corr a i j q| ≤ ε

lemma tolerance {a : ℕ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ ∀ v : Index → ℝ,
      (∀ s, |v s - model a s base₀| ≤ w) → ∀ q : Mat, q ≤ proj a + w • 1 →
        (∀ i, v (some (.inl i)) = v none * q.diagonal i) →
        Good a ε v q := by
  by_contra! hf
  obtain ⟨w, _, hw, hw'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose v hv q hq he hb using fun k => hf (w k) (hw k)
  have vm (s : Index) : Tendsto (fun k => v k s) atTop (𝓝 (model a s base₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => hv k s) hw'
  have hp : 0 < model a none base₀ := goal_pos (region_pd (mem_region le_rfl)) _
  have vp : ∀ᶠ k in atTop, 0 < v k none := (vm _).eventually (eventually_gt_nhds hp)
  have dt (i : Bool) :
      Tendsto (fun k => (q k).diagonal i) atTop (𝓝 ((proj a).diagonal i)) := by
    have ht := (vm (some (.inl i))).div (vm none) hp.ne'
    have z : model a (some (.inl i)) base₀ = model a none base₀ * (proj a).diagonal i := by
      simp [model, firstGoal, dot_axis, proj]
    rw [z, mul_div_cancel_left₀ _ hp.ne'] at ht
    exact ht.congr' (vp.mono fun k hk => by simp only [Pi.div_apply, he, mul_div_cancel_left₀ _ hk.ne'])
  have tr : Tendsto (fun k => (q k).tr) atTop (𝓝 (proj a).tr) := by
    simp only [HMat.tr_fintype]
    exact tendsto_finsetSum _ (fun i _ => dt i)
  have tq : Tendsto q atTop (𝓝 (proj a)) := by
    let bound k := proj a + w k • 1
    have t : Tendsto bound atTop (𝓝 (proj a)) := by
      simpa using (hw'.smul (tendsto_const_nhds (x := (1 : Mat)))).const_add (proj a)
    have th : Tendsto (fun k => bound k - q k) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (Eventually.of_forall
        (fun k => HMat.norm_le_tr (show 0 ≤ bound k - q k from sub_nonneg.mpr (hq k)))) ?_
      simpa only [Function.comp_def, sub_self, HMat.tr_sub] using
        (((HMat.continuous_tr.tendsto _).comp t).sub tr)
    simpa using t.sub th
  have off : ∀ᶠ k in atTop, (a : ℝ) / 55 < ‖q k false true‖ := by
    have h : Continuous (fun q : Mat => ‖q false true‖) :=
      ((QMat.continuous_entry ..).comp HMat.continuous_mat).norm
    refine ((h.tendsto _).comp tq).eventually (eventually_gt_nhds ?_)
    change _ < ‖proj a false true‖
    rw [proj_off]
    linarith [show (0 : ℝ) < a by positivity]
  have close : ∀ᶠ k in atTop, ∀ i j,
      |v k (some (.inr (i,j))) / v k none - corr a i j (q k)| ≤ ε := by
    refine eventually_all.mpr (fun i => eventually_all.mpr fun j => ?_)
    have ht := (vm (some (.inr (i,j)))).div (vm none) hp.ne'
    rw [show model a (some (.inr (i,j))) base₀ = model a none base₀ * corr a i j (proj a)
      from rfl, mul_div_cancel_left₀ _ hp.ne'] at ht
    exact (((ht.sub (((corr_cont a i j).tendsto _).comp tq)).abs).eventually
      (eventually_le_nhds (by simpa)))
  obtain ⟨k, ho, hc, he⟩ := (off.and (close.and (tq.eventually (Metric.ball_mem_nhds _ hε)))).exists
  rw [dist_comm, dist_eq_norm] at he
  refine hb k ⟨?_, ho.le, hc⟩
  rw [add_comm, ← sub_le_iff_le_add]
  exact (HMat.le_norm_smul_one _).trans (smul_le_smul_of_nonneg_right he.le zero_le_one)

variable (n : Noise)

def readout (f : Mat → ℝ) (ω : n.Ω.power Bool) := f (base₀ + n.chord ω)

lemma readout_int {f} (hf : ContinuousOn f (region Bool)) {w}
    (hw : Integrable w (n.Ω.power Bool).μ) :
    Integrable (fun ω => readout n f ω * w ω) (n.Ω.power Bool).μ := by
  have hc : Continuous (readout n f) :=
    hf.comp_continuous (continuous_const.add n.chord_cont)
      (n.plus_mem (mem_region le_rfl))
  obtain ⟨_, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact hw.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall (fun ω => hb ω trivial))

lemma exists_noise (a : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ n : Noise, (∀ ω, base₀ + n.chord ω ∈ cube) ∧ ∀ i,
      |moment n (goal a) i - model a i base₀| ≤ w := by
  have e : ∀ᶠ S in 𝓝 base₀, ∀ i, dist (model a i S) (model a i base₀) < w := by
    refine eventually_all.mpr fun i => ?_
    exact ((model_cont a i).continuousAt (isOpen_region.mem_nhds
      (mem_region le_rfl))).eventually (Metric.ball_mem_nhds _ hw)
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp e
  obtain ⟨n, hn⟩ := Noise.exists_small (show 0 < (min 1 r) / 3 by positivity)
  have small (ω : n.Ω.power Bool) : ‖n.chord ω‖ < min 1 r := by
    apply lt_of_le_of_lt (HMat.norm_le_tr (n.chord_nonneg ω))
    rw [HMat.tr_fintype, Fintype.sum_bool, Air.chord, HMat.diagonal_diag,
      HMat.diagonal_diag]
    simp only [Function.comp_apply]
    linarith [hn (ω true), hn (ω false), show 0 < min 1 r by positivity]
  refine ⟨n, fun ω => ⟨le_add_of_nonneg_right (n.chord_nonneg _), ?_⟩, fun i => ?_⟩
  · rw [show (4 : ℝ) • (1 : Mat) = base₀ + (1 : ℝ) • 1 by
      rw [base, ← add_smul]; norm_num]
    exact add_le_add le_rfl ((HMat.le_norm_smul_one _).trans
      (smul_le_smul_of_nonneg_right (lt_min_iff.mp (small ω)).1.le zero_le_one))
  · have hi : Integrable (readout n (model a i)) (n.Ω.power Bool).μ := by
      simpa using readout_int n (model_cont a i) (integrable_const (1 : ℝ))
    have h (ω) : ‖readout n (model a i) ω - model a i base₀‖ ≤ w :=
      le_of_lt (by
        rw [← dist_eq_norm]
        exact he (by simpa [dist_eq_norm] using (lt_min_iff.mp (small ω)).2) i)
    have t := norm_integral_le_of_norm_le_const (μ := (n.Ω.power Bool).μ)
      (Eventually.of_forall h)
    rw [integral_sub hi (integrable_const _)] at t
    rw [moment_goal, Air.avg]
    simpa [readout] using t

lemma error (s : Kit) {m} (hm : ContinuousOn m (region Bool))
    {δ : ℝ} (hp : Dial.Accurate s δ m)
    (hr : ∀ ω, base₀ + n.chord ω ∈ cube)
    (i : Index) :
    |moment n m i - moment n (goal s.a) i| ≤
      δ * ∫ ω, readout n (goal s.a) ω * |wt n i ω| ∂(n.Ω.power Bool).μ := by
  have he (ω) :
      ‖readout n m ω * wt n i ω - readout n (goal s.a) ω * wt n i ω‖ ≤
        δ * (readout n (goal s.a) ω * |wt n i ω|) := by
    rw [← sub_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp _ (hr ω)) (norm_nonneg _)
  have hg := (goal_cont s.a).continuousOn (s := region Bool)
  have t := norm_integral_le_of_norm_le
    ((readout_int n hg (wt_int n i).abs).const_mul δ)
    (Eventually.of_forall he)
  rw [integral_sub (readout_int n hm (wt_int n i)) (readout_int n hg (wt_int n i)),
    integral_const_mul] at t
  exact t

public theorem tune (s : Kit) [s.OfSky] {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : Noise) (d : Dial) (δ : ℝ), ∀ m, d.Track s m → Tuned s ε n d δ m := by
  obtain ⟨w, hw, ht⟩ := tolerance s.pos hε
  let b := min (w/2) (goal s.a base₀ / 4)
  have hg := goal_pos (region_pd (mem_region le_rfl)) s.a
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨n, hr, hmodel⟩ := exists_noise s.a hb
  have h : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i,
      δ * (∫ ω, readout n (goal s.a) ω * |wt n i ω| ∂(n.Ω.power Bool).μ) ≤ b := by
    refine eventually_all.mpr fun i => ?_
    exact (tendsto_id.mul_const _).eventually (eventually_le_nhds (by simpa))
  obtain ⟨δ, ⟨⟨small, hδε⟩, hδw⟩, pos, le⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds
      ((h.and (eventually_le_nhds hε)).and (eventually_le_nhds hw))).and
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)))).exists
  obtain ⟨d, hd⟩ := Dial.exists_dial s pos le
  refine ⟨n, d, δ, fun m mh => ?_⟩
  obtain ⟨acc, err⟩ := hd m mh
  have he i : |moment n m i - model s.a i base₀| ≤ b + b :=
    (abs_sub_le _ _ _).trans (add_le_add
      ((error n s mh.regular.continuousOn acc hr i).trans (small i))
      (hmodel i))
  have eq : n.avg m base₀ = moment n m none := (congrFun (n.tone_one _) _).symm
  refine ⟨pos, hδε, hr, err, ?_, ?_⟩
  · rw [eq]
    have low := (abs_le.mp (he none)).1
    rw [model] at low
    linarith only [low, hg, show b ≤ goal s.a base₀ / 4 from min_le_right ..]
  · rw [eq]
    intro q hq hem
    have qle : q ≤ proj s.a + w • 1 := hq.trans (add_le_add le_rfl
      (smul_le_smul_of_nonneg_right hδw zero_le_one))
    have hw' : b+b ≤ w := by linarith only [show b ≤ w/2 from min_le_left ..]
    exact ht _ (fun i => (he i).trans hw') q qle hem

end OAI.NumberTheory.BSD.RADCOM.C10.Isle

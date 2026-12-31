module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Graph
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Rig
import OAI.MathematicalPhysics.NewtonianGravity.Nonlinear

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Mid

open scoped FastCore
open Filter Asymptotics Topology CE Two Final

section Aux

variable {ι B F G : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Bound (l : Filter ι) (x : B) (w : ι → ℝ) (f : ι → B → F) :=
  AEst l (fun _ => x) 1 f w

abbrev tube (l : Filter ι) (x : B) := near l (fun _ => x) 1

variable {l : Filter ι} {x : B} {y : F} {f : ι → B → F} {w : ι → ℝ}

theorem pos_one : ∀ᶠ i in l, 0 < (1 : ι → ℝ) i :=
  .of_forall fun _ => zero_lt_one

theorem bound_const (c : F) : Bound l x 1 (fun _ _ => c) :=
  .const pos_one (isBigO_const_one ℝ c _)

theorem bound_id (l : Filter ι) (x : B) : Bound l x 1 (fun _ z => z) :=
  AEst.id pos_one (isBigO_const_one ℝ x _)

theorem bound_half {f : ι → B → ℝ} (h : Bound l x w f) :
    Bound l x w (fun i z => f i z / 2) := by
  simpa only [div_eq_mul_inv, Pi.one_apply, mul_one] using h.mul (bound_const ((2 : ℝ)⁻¹))

theorem bound_post (hf : Bound l x 1 f) (ht : Tendsto (f · x) l (𝓝 y))
    {g : ι → F → G} (hg : Bound l y w g) :
    Bound l x w (fun i z => g i (f i z)) :=
  hf.post (hg.move ((isLittleO_one_iff ℝ).mpr (sub_self y ▸ ht.sub_const y)))

theorem center_small (hf : Bound l x w f) (h : w =o[l] (1 : ι → ℝ)) :
    Tendsto (f · x) l (𝓝 0) :=
  (isLittleO_one_iff ℝ).mp (hf.isBigO.trans_isLittleO h)

theorem tube_small (hf : Bound l x w f) (h : w =o[l] (1 : ι → ℝ)) :
    Tendsto (fun p => f p.1 p.2) (tube l x) (𝓝 0) :=
  (isLittleO_one_iff ℝ).mp (hf.near.isBigO.trans_isLittleO (h.comp_tendsto tendsto_fst_near))

private theorem unit_post (hf : Bound l x 1 f) (he : ∀ᶠ i in l, ‖f i x‖ ≤ 1)
    {g : ι → F → G} {v : ι → ℝ} (hg : ∀ᶠ i in l, ABound 2 (g i) 0 (v i)) (hv : v =O[l] w) :
    Bound l x w (fun i z => g i (f i z)) := by
  refine hf.post (.of_bound pos_one zero_lt_one hv ?_)
  filter_upwards [he, hg] with i hi gi
  exact gi.move (by rw [dist_zero_right, Pi.one_apply, mul_one]; linarith)

private theorem unit_tube (hf : Bound l x 1 f) (he : ∀ᶠ i in l, ‖f i x‖ ≤ 1) :
    ∀ᶠ p in tube l x, ‖f p.1 p.2‖ < 2 := by
  have h := (isLittleO_one_iff ℝ).mp hf.littleO
  filter_upwards [tendsto_fst_near.eventually he,
    h.norm.eventually (gt_mem_nhds (show ‖(0 : F)‖ < 1 by simp))] with p hp hd
  exact lt_of_le_of_lt (norm_le_norm_sub_add _ (f p.1 x)) (by linarith)

theorem tube_post (hf : Bound l x 1 f) (ht : Tendsto (f · x) l (𝓝 y)) :
    Tendsto (fun p => (p.1, f p.1 p.2)) (tube l x) (tube l y) := by
  have e := near_move ((isLittleO_one_iff ℝ).mpr (sub_self y ▸ ht.sub_const y))
  exact (hf.tendsto pos_one).mono_right (le_of_eq e)

end Aux

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}
  (I : Rig E k)

/-! ## Drive for the comparison -/

def reel (j : Tick.Row D) (m : ℝ) : Tape D.d :=
  Tape.arrow (I.nb j) (I.prim j) ((τ I.M j)⁻¹) ((I.book j).cmp.map m)

def digit (i : Call D) := (I.ticks i.1).value i.2

def tape (i : Call D) := reel I i.1 (digit I i)

def drive : Drive D (Call D) where
  h i := (tape I i).ambient (I.nb i.1)

theorem matches_tape (i : Call D) : (tape I i).Matches (I.nb i.1) := ⟨rfl, rfl⟩

theorem gain (i : Call D) : (tape I i).gain * τ I.Mc i = 1 :=
  inv_mul_cancel₀ (Real.rpow_pos_of_pos (I.Mc.pos i) _).ne'

/-! ## Testing at bounded or enlarged offsets -/

theorem rows : Tendsto (fun i => i.1) I.calls I.l := Mask.calls_fst

theorem large : Tendsto (fun i => scaleL i.1.1) I.calls atTop :=
  I.large.comp (rows I)

theorem value_le : ∀ᶠ i in I.calls, ‖digit I i‖ ≤ 1 :=
  ((rows I).eventually I.sound).mono fun i hi => hi.value_le i.2

theorem short_time : I.Mc.omega =O[I.calls] I.Mc.w 0.00001 := by
  have := I.strong
  refine IsBigO.trans (g := fun i => scaleL i.1.1 ^ k.tiny)
    (big_of_le ?_) (by rates (large I))
  filter_upwards [(rows I).eventually I.omega_sandwich] with i hi
  exact ⟨(Real.rpow_pos_of_pos (scaleL.pos _) _).le.trans hi.1, hi.2⟩

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem bound_digit (x : B) : Bound I.calls x 1 (fun i _ => digit I i) :=
  .const pos_one (big_of_bound (value_le I))

/-- Parameterized test, including possible variations of the radix scalar.
Here `r` is the offset enlargement exponent. -/
structure Test (x : B) (r : ℝ) (m : Call D → B → ℝ) (q : Call D → B → Q D.d) : Prop where
  lo : 0 ≤ r
  hi : r ≤ 0.04
  digit : Bound I.calls x 1 m
  size : ∀ᶠ i in I.calls, ‖m i x‖ ≤ 1
  slow : Bound I.calls x 1 (fun i z => (q i z).1)
  alpha : Bound I.calls x 1 (fun i z => (q i z).2.1)
  limit : ∃ a, Tendsto (fun i => (q i x).2.1) I.calls (𝓝 a)
  offset : Bound I.calls x (I.Mc.w r) (fun i z => (q i z).2.2)

theorem standard (x : Q D.d) : Test I x 0 (fun i _ => digit I i) (fun _ z => z) :=
  let h := bound_id I.calls x
  ⟨le_rfl, by norm_num, bound_digit I x, value_le I, h.fst, h.snd.fst, ⟨_, tendsto_const_nhds⟩,
    h.snd.snd.mono (by rates I.Mc.tends)⟩

/-! ## The comparison chart

Our spin and mass widths are a little smaller than the comparison width.
For offset use a chart a bit larger than our desired enlargement. -/

private def markWidth (r : ℝ) := r + 0.0001

private def coords (r : ℝ) (i : Call D) (y : R D.d) : Loc D.d :=
  ((scaleL i.1.1 ^ (-k.A))⁻¹ • Rig.width (I.nb i.1) y.1,
    (scaleL i.1.1 ^ (markWidth r * k.A))⁻¹ • pairsPC _ y.2)

private theorem chart_coords (r : ℝ) (i : Call D) (y : R D.d) :
    Comparison.chart k (scaleL i.1.1) (I.nb i.1).center (markWidth r) (coords I r i y) =
      Tape.toLoc (I.nb i.1) y := by
  dsimp only [Comparison.chart, coords]
  simp only [smul_inv_smul₀ (Real.rpow_pos_of_pos (scaleL.pos _) _).ne']
  rfl

private def query (r : ℝ) (m : Call D → B → ℝ) (q : Call D → B → Q D.d)
    (i : Call D) (z : B) := (m i z, coords I r i (q i z).2)

namespace Test
variable {I} {x : B} {r : ℝ} {m : Call D → B → ℝ} {q : Call D → B → Q D.d}
  (h : Test I x r m q)
include h

private theorem chart : Bound I.calls x (I.Mc.w (-0.0001))
    (fun i z => coords I r i (q i z).2) := by
  have := I.strong
  obtain ⟨a, ha⟩ := h.limit
  have hw := bound_post h.alpha ha ((I.width_est a).reindex (rows I))
  have hz := h.offset.clm (pairsPC _).toContinuousLinearEquiv.toContinuousLinearMap
  dsimp only [coords]
  refine AEst.prodMk ?_ ?_
  · exact ((est_index _).smul hw).mono (by rates (large I))
  · exact ((est_index _).smul hz).mono (by unfold markWidth; rates (large I))

private theorem read_test : Bound I.calls x 1 (query I r m q) :=
  h.digit.prodMk (h.chart.mono (by rates I.Mc.tends))

private theorem read_size : ∀ᶠ i in I.calls, ‖query I r m q i x‖ ≤ 1 := by
  have hz := center_small h.chart (by rates I.Mc.tends)
  filter_upwards [h.size, hz.eventually (Metric.closedBall_mem_nhds _ zero_lt_one)] with i hi hz
  rw [query, Prod.norm_mk]
  exact max_le hi (by simpa using hz)

private theorem width_range : markWidth r ∈ Set.Icc 0 0.04325 := by
  unfold markWidth
  constructor <;> linarith [h.lo, h.hi]

theorem domain : ∀ᶠ p in tube I.calls x,
    Tape.toLoc (I.nb p.1.1) (q p.1 p.2).2 ∈
      Tick.cmpDom k p.1.1.1 (I.nb p.1.1).center := by
  have hz := tube_small h.chart (by rates I.Mc.tends)
  filter_upwards [hz.eventually (Metric.closedBall_mem_nhds _ zero_lt_one)] with p hp
  rw [dist_zero_right, Prod.norm_def, max_le_iff] at hp
  rw [← chart_coords I r]
  have hpw := Real.rpow_pos_of_pos (scaleL.pos p.1.1.1)
  constructor
  · dsimp only [Comparison.chart]
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hpw _).le]
    exact mul_le_of_le_one_right (hpw _).le hp.1
  · dsimp only [Comparison.chart]
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (hpw _).le]
    exact (mul_le_of_le_one_right (hpw _).le hp.2).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
        (mul_le_mul_of_nonneg_right h.width_range.2 (k.lo_pos _).le))

private theorem bounds : ∀ᶠ i in I.calls,
    (I.book i.1).cmp.Bounds k (scaleL i.1.1) (I.nb i.1).center (k.h i.1.1)
      (I.prim i.1) (markWidth r) :=
  ((rows I).eventually I.sound).mono fun _ hi =>
    hi.book.cmp_good.bounds _ h.width_range

theorem regular : ∀ᶠ p in tube I.calls x,
    ((I.book p.1.1).cmp.map (m p.1 p.2)).Reg (I.prim p.1.1) (I.prim p.1.1)
      (Tape.toLoc (I.nb p.1.1) (q p.1 p.2).2) := by
  filter_upwards [unit_tube h.read_test h.read_size, tendsto_fst_near.eventually h.bounds]
    with p hp hb
  rw [← chart_coords I r]
  exact hb.regular _ hp

theorem lifted : ∀ᶠ p in tube I.calls x,
    (reel I p.1.1 (m p.1 p.2)).Lifted (q p.1 p.2).2 :=
  h.regular.mono fun _ hp => Tape.lifted_arrow _ rfl hp

theorem reduced_error : Bound I.calls x (I.Mc.w (-0.5))
    (fun i z => (reel I i.1 (m i z)).D (q i z).2 - I.Mc.V i (q i z).2.1) := by
  have := I.strong
  have hb := unit_post (w := I.Mc.w (-0.5)) h.read_test h.read_size
    (h.bounds.mono fun _ hi => hi.reduced) (by rates (large I))
  simp only [query, chart_coords] at hb
  let s := (pairsPC D.d).symm
  refine (hb.clm s.toContinuousLinearEquiv.toContinuousLinearMap).congr (.of_forall fun p => ?_)
  change _ = s (_ - (pairsPC _ (q p.1 p.2).2.2) -
    (I.book _).cmp.transl _ _ ((I.nb _).raw (q p.1 p.2).2.1))
  rw [map_sub, map_sub, Comparison.transl, I.raw_eq, add_sub_cancel_left,
    show ∀ u, s (pairsPC _ u) = u from (pairsPC D.d).symm_apply_apply]
  rfl

theorem V_bound : Bound I.calls x (I.Mc.w (-0.001)) (fun i z => I.Mc.V i (q i z).2.1) :=
  ((AEst.const pos_one I.Mc.V_upper).clm_apply h.alpha).mono (by rates I.Mc.tends)

theorem reduced : Bound I.calls x (I.Mc.w (-0.001))
    (fun i z => (reel I i.1 (m i z)).D (q i z).2) :=
  h.V_bound.sub_in (h.reduced_error.mono (by rates I.Mc.tends))

theorem angle_error : Bound I.calls x (I.Mc.w (r - 0.999))
    (fun i z => (reel I i.1 (m i z)).Y (q i z).2 - I.Mc.sigma i) := by
  have := I.strong
  have hb := unit_post (w := I.Mc.w (r - 0.999)) h.read_test h.read_size
    (h.bounds.mono fun _ hi => hi.angle) (by unfold markWidth; rates (large I))
  have e (i : Call D) : scaleL i.1.1 ^ (-0.99 * k.A) = I.Mc.sigma i := by
    rw [mul_comm, Real.rpow_mul (scaleL.pos _).le]
    rfl
  simp only [query, chart_coords, e] at hb
  exact hb

theorem clock_error : Bound I.calls x (I.Mc.w (r - 0.999))
    (fun i z => (reel I i.1 (m i z)).T (q i z).2 - I.Mc.omega i) := by
  have := I.strong
  have hb := unit_post (w := I.Mc.w (r - 0.999)) h.read_test h.read_size
    (h.bounds.mono fun _ hi => hi.clock) (by unfold markWidth; rates (large I))
  simp only [query, chart_coords] at hb
  exact hb

theorem angle : Bound I.calls x (I.Mc.w (-0.9))
    (fun i z => (reel I i.1 (m i z)).Y (q i z).2) :=
  ((est_index _).mono (by rates I.Mc.tends)).sub_in
    (h.angle_error.mono (by rates I.Mc.tends [h.hi]))

theorem clock : Bound I.calls x (I.Mc.w 0.00001)
    (fun i z => (reel I i.1 (m i z)).T (q i z).2) :=
  (AEst.const pos_one (short_time I)).sub_in (h.clock_error.mono (by rates I.Mc.tends [h.hi]))

/-! ## Small-map solution -/

theorem time : Bound I.calls x (I.Mc.w 0.0005)
    (fun i z => (reel I i.1 (m i z)).t (q i z)) :=
  ((est_index (fun i => (τ I.Mc i)⁻¹)).mul h.slow).mono (by rates I.Mc.tends)

private theorem with_arg : Test I (x, (0 : D.Z)) r
    (fun i z => m i z.1) (fun i z => ((q i z.1).1, (q i z.1).2.1, (q i z.1).2.2 + z.2)) := by
  have hb := bound_id I.calls (x, (0 : D.Z))
  exact ⟨h.lo, h.hi, hb.fst.post h.digit, h.size, hb.fst.post h.slow, hb.fst.post h.alpha,
    h.limit, (hb.fst.post h.offset).add (hb.snd.mono (by rates I.Mc.tends [h.lo]))⟩

theorem step : Bound I.calls (x, (0 : D.Z)) (I.Mc.w (-0.0005))
    (fun i z => (reel I i.1 (m i z.1)).step (q i z.1) z.2) := by
  have h₁ : Bound I.calls (x, (0 : D.Z)) (I.Mc.w 0.0005) (fun _ _ => (1 : ℝ)) :=
    (bound_const _).mono (by rates I.Mc.tends)
  have h₂ := bound_half (h₁.add h.with_arg.time)
  exact (h₂.neg.smul h.with_arg.reduced).mono (by rates I.Mc.tends)

theorem correction : Bound I.calls x (I.Mc.w (-0.0005))
    (fun i z => (reel I i.1 (m i z)).correction (q i z)) :=
  (h.step.fix_small (by rates I.Mc.tends)).1

theorem fixed : ∀ᶠ p in tube I.calls x,
    let c := reel I p.1.1 (m p.1 p.2)
    let y := q p.1 p.2
    c.correction y = c.step y (c.correction y) :=
  (h.step.fix_small (by rates I.Mc.tends)).2.1

theorem unique : ∃ d > 0, ∀ᶠ p in tube I.calls x,
    let c := reel I p.1.1 (m p.1 p.2)
    let y := q p.1 p.2
    ∀ b, ‖b‖ < d → b = c.step y b → b = c.correction y := by
  obtain ⟨d, hd, hun⟩ := (h.step.fix_small (by rates I.Mc.tends)).2.2
  simp only [Pi.one_apply, mul_one] at hun
  exact ⟨d, hd, hun⟩

theorem seed : Test I x r m
    (fun i z => ((q i z).1, (reel I i.1 (m i z)).seed (q i z))) :=
  ⟨h.lo, h.hi, h.digit, h.size, h.slow, h.alpha, h.limit,
    h.offset.add (h.correction.mono (by rates I.Mc.tends [h.lo]))⟩

theorem spin : Bound I.calls x 1
    (fun i z => (reel I i.1 (m i z)).j (q i z).2.1) := by
  obtain ⟨a, ha⟩ := h.limit
  exact bound_post h.alpha ha ((I.raw_est a).reindex (rows I)).fst

theorem action : Bound I.calls x (I.Mc.w (-1))
    (fun i z => (reel I i.1 (m i z)).act (q i z).2.1) := by
  have := I.strong
  obtain ⟨a, ha⟩ := h.limit
  exact (bound_post h.alpha ha ((I.action_est a).reindex (rows I))).mono
    (by rates (large I) [I.rad_wt.comp (rows I)])

theorem energy : Bound I.calls x (I.Mc.w 0.00001)
    (fun i z => (reel I i.1 (m i z)).energy (q i z)) := by
  have ha := h.spin.mul h.seed.angle
  have hb := h.action.mul (bound_half (AEst.bilin omega h.seed.reduced h.offset))
  exact ((ha.mono (by rates I.Mc.tends)).sub h.seed.clock).add
    (hb.mono (by rates I.Mc.tends [h.hi]))

end Test

/-! ## Consistent midpoint reconstruction on ordinary domains -/

private def drift (i : Call D) (q : Q D.d) :=
  (tape I i).t q • (tape I i).D ((tape I i).seed q)

variable (q : Q D.d)

private theorem drift_est : Bound I.calls q (I.Mc.w (-0.0005)) (drift I) :=
  ((standard I q).time.smul (standard I q).seed.reduced).mono (by rates I.Mc.tends)

private theorem flip_est : Bound I.calls q 1 (fun i => (tape I i).flip) :=
  let h := bound_id I.calls q
  h.fst.neg.prodMk (h.snd.fst.prodMk (h.snd.snd.sub
    ((drift_est I q).mono (by rates I.Mc.tends))))

private theorem flip_tends :
    Tendsto (fun i => (tape I i).flip q) I.calls (𝓝 (-q.1, q.2)) := by
  have hd := center_small (drift_est I q) (by rates I.Mc.tends)
  exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
    (sub_zero q.2.2 ▸ hd.const_sub q.2.2))

private theorem flip_tube : Tendsto (fun p => (p.1, (tape I p.1).flip p.2))
    (tube I.calls q) (tube I.calls (-q.1, q.2)) :=
  (tube_post (flip_est I q) (flip_tends I q) :)

private theorem paired {d : ℕ} (c : Tape d) (z : Q d)
    (hf : c.correction z = c.step z (c.correction z)) {a : ℝ}
    (hs : ‖c.correction z + c.t z • c.D (c.seed z)‖ < a)
    (hu : ∀ b, ‖b‖ < a → b = c.step (c.flip z) b → b = c.correction (c.flip z)) :
    c.seed (c.flip z) = c.seed z := by
  let b := c.correction z + c.t z • c.D (c.seed z)
  have e : ((c.flip z).2.1, (c.flip z).2.2 + b) = c.seed z := by
    refine Prod.ext rfl ?_
    dsimp only [Tape.seed, Tape.flip, Tape.n, b]
    abel
  have hbb : b = c.step (c.flip z) b := by
    change _ = (-((1 + c.t (c.flip z)) / 2)) • _
    unfold b
    rw [e, show c.t (c.flip z) = -c.t z from mul_neg _ _, hf]
    change (-((1 + c.t z) / 2)) • c.D (c.seed z) + _ = _
    rw [← add_smul]
    congr 1
    ring
  rw [hu b hs hbb] at e
  exact e

theorem solved : ∀ᶠ p in tube I.calls q, (tape I p.1).Solved p.2 := by
  obtain ⟨a, ha, hu⟩ := (standard I (-q.1, q.2)).unique
  have h := standard I q
  have hs : Bound I.calls q 1 (fun i => (tape I i).seed) :=
    h.seed.alpha.prodMk (h.seed.offset.mono (by rates I.Mc.tends))
  have hb := tube_small (h.correction.add (drift_est I q)) (by rates I.Mc.tends)
  filter_upwards [h.seed.lifted, hs.analyticAt, h.fixed,
    hb.eventually (Metric.ball_mem_nhds _ ha), (flip_tube I q).eventually hu]
    with p hl hs hf hb hu
  rw [dist_zero_right] at hb
  exact ⟨hl, hs, hf, paired _ _ hf hb hu⟩

theorem good : ∀ᶠ p in tube I.calls q, (tape I p.1).Good p.2 :=
  (eventually_near_nhds (solved I q)).and
    ((flip_tube I q).eventually (eventually_near_nhds (solved I _)))

/-! ## Velocity estimates

Our main comparisons (translation response, yaw, propagation) don't
depend on time. Thus the Euler differentiation error is just the Euler
derivative of the corresponding comparison error. -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem euler_bound {f : Call D → Q D.d → F} {w}
    (h : Bound I.calls q w f) : Bound I.calls q w (fun i => euler (f i)) := by
  have hd := h.fderiv.clm_apply ((bound_id I.calls q).fst.prodMk
    (bound_const (0 : R D.d)))
  simp only [Pi.one_apply, div_one, mul_one] at hd
  exact h.add hd

private theorem euler_flip {f : Call D → Q D.d → F} {w}
    (h : ∀ p, Bound I.calls p w f) : Bound I.calls q w
      (fun i z => euler (f i) ((tape I i).flip z)) :=
  bound_post (flip_est I q) (flip_tends I q) (euler_bound I _ (h _))

private theorem euler_error {f : Call D → Q D.d → F} {w}
    (target : Call D → Alpha → F)
    (ht : ∀ i a, DifferentiableAt ℝ (target i) a)
    (h : ∀ p, Bound I.calls p w (fun i z => f i z - target i z.2.1)) :
    Bound I.calls q w (fun i z => euler (f i) ((tape I i).flip z) - target i z.2.1) := by
  refine (euler_flip I q h).congr ?_
  filter_upwards [(flip_tube I q).eventually (h _).analyticAt] with p hp
  let i := p.1
  let x := (tape I i).flip p.2
  let α : Q D.d →L[ℝ] Alpha :=
    (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)
  let err : Q D.d → F := fun z => f i z - target i (α z)
  have hd : DifferentiableAt ℝ err x := hp.differentiableAt
  have hsum := hd.hasFDerivAt.add
    ((ht i _).hasFDerivAt.comp x α.hasFDerivAt)
  rw [show err + (target i) ∘ α = f i from funext fun _ => sub_add_cancel ..] at hsum
  change f i x + fderiv ℝ (f i) x (x.1, 0) - target i (α x) =
    f i x - target i (α x) + fderiv ℝ err x (x.1, 0)
  rw [hsum.fderiv, add_apply, ContinuousLinearMap.comp_apply,
    show α (x.1, 0) = 0 from rfl, map_zero]
  abel

theorem speed_error : Bound I.calls q (I.Mc.w (-0.5))
    (fun i z => (tape I i).speed z - I.Mc.V i z.2.1) :=
  euler_error I q (fun i => ⇑(I.Mc.V i)) (fun i _ => (I.Mc.V i).differentiableAt)
    (fun p => (standard I p).seed.reduced_error)

theorem yaw_error : Bound I.calls q (I.Mc.w (-0.999))
    (fun i z => (tape I i).yaw z - I.Mc.sigma i) :=
  euler_error I q (fun i _ => I.Mc.sigma i) (fun _ _ => differentiableAt_const _)
    (fun p => (zero_sub (0.999 : ℝ)) ▸ (standard I p).seed.angle_error)

theorem clock_error : Bound I.calls q (I.Mc.w (-0.999))
    (fun i z => (tape I i).clock z - I.Mc.omega i) :=
  euler_error I q (fun i _ => I.Mc.omega i) (fun _ _ => differentiableAt_const _)
    (fun p => (zero_sub (0.999 : ℝ)) ▸ (standard I p).seed.clock_error)

theorem speed_est : Bound I.calls q (I.Mc.w (-0.001)) (fun i => (tape I i).speed) :=
  euler_flip I q (fun p => (standard I p).seed.reduced)

theorem yaw_est : Bound I.calls q (I.Mc.w (-0.99)) (fun i => (tape I i).yaw) :=
  (est_index _).sub_in ((yaw_error I q).mono (by rates I.Mc.tends))

theorem clock_est : Bound I.calls q (I.Mc.w 0.00001) (fun i => (tape I i).clock) :=
  euler_flip I q (fun p => (standard I p).seed.clock)

theorem energy_est : Bound I.calls q (I.Mc.w 0.00001) (fun i => (tape I i).energy) :=
  (standard I q).energy

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Mid

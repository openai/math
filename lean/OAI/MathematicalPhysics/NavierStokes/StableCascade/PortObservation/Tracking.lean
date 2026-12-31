module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Film


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

set_option autoImplicit false

namespace StableCascade.PortObservation
open Analysis.AsymptoticField Set StableCascade RegularStages FrameRegistration
open scoped FastCol FastVector FastVJet FilmFast

variable [Scale] [p : Params]

/-! ## Pointwise price of geometry at reference angles -/

section
omit [Scale] [Params]
open Filter Topology

private theorem derivative_bound {𝕜 X Y : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {f : X → Y} {D : X →L[𝕜] Y} {x v : X} {w : Y} {C r : ℝ}
    (hf : HasFDerivAt f D x) (hr : 0 < r)
    (h : ∀ t : 𝕜, ‖t • v‖ ≤ r → ‖f (x + t • v) - f x - t • w‖ ≤ ‖t‖ * C) :
    ‖D v - w‖ ≤ C := by
  apply le_of_tendsto (((hf.hasLineDerivAt v).tendsto_slope_zero).sub_const w).norm
  have e : ∀ᶠ t in 𝓝[≠] (0 : 𝕜), ‖t • v‖ ≤ r :=
    ((show Continuous (fun t : 𝕜 => ‖t • v‖) by fun_prop).continuousAt.mono_left
      nhdsWithin_le_nhds).eventually (ge_mem_nhds (by simpa))
  filter_upwards [e, self_mem_nhdsWithin] with t ht (nt : t ≠ 0)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr nt)
  rw [← norm_smul, smul_sub, smul_inv_smul₀ nt]
  exact h t ht

end

/-- Isolate the variation in bearings. -/
def pivot (q : Negative) (v : Bearings) := dshot q (v, 0)

/-- Qualified instantaneous shot input at reference angles. -/
structure Level (q : Negative) : Prop where
  aimed : Aimed q
  face : q.1.1 = front

namespace Sensor

def scope : Sensor → AsymptoticVector3 → Set AsymptoticVector3
  | .ball => eye
  | .shell => fun _ => shell

private theorem front_pos (s : Sensor) (c) {x} (hx : x ∈ s.field) :
    s.pos (front, c) x ∈ s.scope c := by
  cases s
  · simpa [pos, panel, front, scope, eye, field] using hx
  · simpa [pos, panel, front, scope]

variable [FarApart]

private theorem stable (s : Sensor) {c x y} (hx : x ∈ s.scope c)
    (h : ‖y - x‖ ≤ ‖rq‖ * price⁻¹) :
    y ∈ s.scope c := by
  cases s
  · change ‖x - c‖ ≤ _ at hx
    change ‖y - c‖ ≤ _
    rw [← sub_add_sub_cancel y x c]
    trop [hx, h]
  · change ‖x‖ = ‖rq‖ at hx
    change ‖y‖ = ‖rq‖
    trop [hx, h]

variable {q : Negative} [HarmCol] [HarmColShift] [HarmFrame] [Reads]

private theorem derivative (s : Sensor) (hq : Level q)
    {v : Negative} {w : PortJet} {C : ℝ}
    (h : ∀ t : 𝓡, ‖t • v‖ ≤ price⁻¹ →
      ‖s.pick (shot (q + t • v)) - s.pick (shot q) - t • w‖ ≤ ‖t‖ * C) :
    ‖s.pick (dshot q v) - w‖ ≤ C := by
  have hd : HasFDerivAt shot (dshot q) q := (expose_reg.hasFDerivAt hq.aimed : _)
  exact (derivative_bound (s.pick.hasFDerivAt.comp q hd) (inv_pos.mpr expose_reg.pos) h : _)

private theorem derivative_eq (s : Sensor) (hq : Level q)
    {v : Negative} {w : PortJet}
    (h : ∀ t : 𝓡, ‖t • v‖ ≤ price⁻¹ →
      s.pick (shot (q + t • v)) = s.pick (shot q) + t • w) :
    s.pick (dshot q v) = w := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  exact s.derivative hq (fun t ht => by simp [h t ht])

/-- Charge geometry via chord estimates, using only the local aperture bound. -/
private theorem small_rotate (s : Sensor) (hq : Level q) {L : ℝ}
    (ha : Aperture q.2.2 (s.scope q.1.2) L) (hj : ‖s.pick q.2.1‖ ≤ L)
    {r : Negative} (hd : ‖r - q‖ ≤ price⁻¹) (he : r.2 = q.2) :
    ‖s.pick (shot r) - s.pick (shot q)‖ ≤ (‖rq‖ * L) * ‖r - q‖ := by
  by_cases hh : r = q
  · simp [hh]
  refine (s.mark_shot hq.aimed.aligned (hq.aimed.safe hd).aligned
    ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hh), by trop [hd]⟩
    (norm_zero.trans_le zero_le_one) (norm_fst_le (r - q)) (by trop [hj]) ?_ ?_).gap
  · rw [he, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hj)) (norm_nonneg _)
  intro x hx y z m
  have hp : s.pos q.1 x ∈ s.scope q.1.2 := by
    rw [show q.1 = (front, q.1.2) from Prod.ext hq.face rfl]
    exact s.front_pos _ hx
  have hy := s.stable hp (m.gap.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
  rw [he, chord_zero]
  constructor
  · exact (ha.sup _ hp).trans (by trop [hj])
  · exact (ha.lip _ hp _ hy).trans (by trop [hj, m.gap])
  · have hz : z = s.pos q.1 x := by simpa [sub_eq_zero] using m.error
    simp [hz]

private theorem pivot_bound (s : Sensor) (hq : Level q) {L : ℝ}
    (ha : Aperture q.2.2 (s.scope q.1.2) L) (hj : ‖s.pick q.2.1‖ ≤ L) (v) :
    ‖s.pick (pivot q v)‖ ≤ stepFee 500 * L * ‖v‖ := by
  rw [← sub_zero (s.pick _)]
  refine s.derivative hq ?_
  intro t ht
  rw [smul_zero, sub_zero]
  refine (s.small_rotate hq ha hj (by rwa [add_sub_cancel_left]) (by simp)).trans ?_
  rw [add_sub_cancel_left, norm_smul, Prod.norm_def]
  simp only [norm_zero, max_eq_left (norm_nonneg _)]
  trop [hj]

end Sensor

namespace Level

variable [Reads] {q : Negative}

def transmit (c : AsymptoticVector3) (s : Signal) :=
  (plunge c s.1.1 + interior c s.2, rise c s.1.2 + exterior s.2)

private theorem linear (c) : IsLinearMap 𝓡 (transmit c) := by
  have hi : IsLinearMap 𝓡 (interior c) := (Reads.inward c).linear
  have he : IsLinearMap 𝓡 exterior := Reads.outward.linear
  constructor
  · intro x y
    simp only [transmit, Prod.fst_add, Prod.snd_add, map_add, hi.map_add, he.map_add]
    exact Prod.ext (add_add_add_comm ..) (add_add_add_comm ..)
  · intro a x
    simp only [transmit, Prod.smul_fst, Prod.smul_snd, map_smul, hi.map_smul, he.map_smul,
      ← smul_add]
    rfl

private theorem send (hq : Level q) : shot q = transmit q.1.2 q.2 := by
  obtain ⟨⟨a, c⟩, ⟨k, j⟩, b⟩ := q
  have : a = front := hq.face
  subst a
  rw [shot_front hq.aimed.placement]
  exact Prod.ext (add_comm ..) (add_comm ..)

variable [FarApart] [HarmCol] [HarmColShift] [HarmFrame]

theorem signal (hq : Level q) (w) :
    dshot q (0, w) = transmit q.1.2 w := by
  have h (s : Sensor) : s.pick (dshot q (0, w)) = s.pick (transmit q.1.2 w) := by
    apply s.derivative_eq hq
    intro t ht
    have he : (q + t • ((0, w) : Negative)).1 = q.1 := by simp
    have hl : Level (q + t • ((0, w) : Negative)) :=
      ⟨hq.aimed.safe (by rwa [add_sub_cancel_left]), by rw [he, hq.face]⟩
    rw [hl.send, hq.send, he, ← map_smul, ← map_add,
      ← (linear _).map_smul, ← (linear _).map_add]
    rfl
  exact Prod.ext (h .ball) (h .shell)

theorem split (hq : Level q) (w : Negative) :
    dshot q w = transmit q.1.2 w.2 + pivot q w.1 := by
  simpa [pivot, hq.signal] using map_add (dshot q) (0, w.2) (w.1, 0)

private theorem pivot_eq (hq : Level q) (s : Sensor) {u v : Bearings}
    (h : ∀ t : 𝓡, ‖t • ((u - v, 0) : Negative)‖ ≤ price⁻¹ →
      s.pick (shot (q + t • ((u - v, 0) : Negative))) = s.pick (shot q)) :
    s.pick (pivot q u) = s.pick (pivot q v) := by
  apply sub_eq_zero.mp
  unfold pivot
  rw [← map_sub, ← map_sub,
    show ((u, 0) : Negative) - (v, 0) = (u - v, 0) from Prod.ext rfl (sub_self _)]
  exact s.derivative_eq hq (fun t ht => by rw [h t ht, smul_zero, add_zero])

variable {L : ℝ}

theorem k (hq : Level q) (ha : Aperture q.2.2 (eye q.1.2) L) (hk : ‖q.2.1.1‖ ≤ L)
    (v : Bearings) :
    ‖(pivot q v).1‖ ≤ stepFee 500 * L * max ‖v.1.2‖ ‖v.2‖ := by
  let u : Bearings := ((0, v.1.2), v.2)
  have he : (pivot q v).1 = (pivot q u).1 := hq.pivot_eq .ball (fun t _ => by
    simp only [Sensor.pick, ContinuousLinearMap.coe_fst']
    simp [shot, u])
  rw [he]
  have : ‖u‖ = max ‖v.1.2‖ ‖v.2‖ := by simp [u, Prod.norm_def]
  rw [← this]
  exact Sensor.pivot_bound .ball hq ha hk _

theorem j (hq : Level q) (ha : Aperture q.2.2 shell L) (hj : ‖q.2.1.2‖ ≤ L)
    (v : Bearings) :
    ‖(pivot q v).2‖ ≤ stepFee 500 * L * ‖v‖ :=
  Sensor.pivot_bound .shell hq ha hj _

theorem pre (hq : Level q) (ha : Aperture q.2.2 shell L) (hj : q.2.1.2 = 0)
    (v : Bearings) :
    ‖(pivot q v).2‖ ≤ stepFee 500 * L * ‖v.1‖ := by
  let u : Bearings := (v.1, 0)
  have he : (pivot q v).2 = (pivot q u).2 := hq.pivot_eq .shell (fun t ht => by
    have hl : Level (q + t • ((v - u, 0) : Negative)) :=
      ⟨hq.aimed.safe (by rwa [add_sub_cancel_left]), by simp [u, hq.face]⟩
    rw [hl.send, hq.send]
    simp only [Sensor.pick, ContinuousLinearMap.coe_snd']
    simp [transmit, hj])
  rw [he, ← show ‖u‖ = ‖v.1‖ by simp [u, Prod.norm_def]]
  apply hq.j ha
  rw [hj, norm_zero]
  obtain ⟨x, hx⟩ := Sensor.field_nonempty .shell
  exact (norm_nonneg _).trans (ha.sup _ hx)

end Level

/-! ## Direct, angular and clock pieces -/

section

variable [Score]

/-- One instance of the sharp residual hypotheses. -/
structure Take where
  x : Dot Payload.X
  y : Dot (Ribbon × Ribbon)
  b' : Tape
  r : Hyper ℝ → 𝓡
  h : Ribbon
  Y : Tape
  read : Readout x y
  base : Straight x.val
  exp : Exposure (mainTape x.val) b'
  split : Splits x.vel b' r h Y

namespace Take

variable (a : Take) {t : Hyper ℝ}

def k := a.y.vel.1 - directK a.h a.Y
def j := a.y.vel.2 - directJ a.x.vel a.Y
abbrev angle := angles (note a.x.vel)
abbrev warp := childWarp a.x.vel
abbrev nom := focus a.x.val

def rate : MCad Negative :=
  MCad.prod (MCad.const (0, -Slot.boost)) ((MCad.prod (Score.H' : Ribbon) 0).prod a.b')

theorem rate_at (t) :
    a.rate t = ((0, -Slot.boost), (Score.H' t, 0), a.b' t) := by
  simp [rate]

/-- Clock-induced variation of nominal shots; no beacon change. -/
def drift : Movie :=
  (AmbientField.Channel.record plates stereo exposeArrow).push (feed a.x.val) a.rate

/-- Angle-induced variation. -/
def tilt (t) :=
  pivot (a.nom t) (a.angle t, 0)

private theorem level (ht : t ∈ Age.life) : Level (a.nom t) :=
  ⟨focus_aimed a.read.ready ht, a.base.fixed _ ht⟩

theorem place (ht : t ∈ cavity) : (a.nom t).1.2 = pole t := a.base.pole _ ht

omit [Params] [Score] in
theorem prelude : Ico 0 1 ⊆ Age.life := Ico_subset_Ico_right Age.good.one_lt_last.le

private def column (t : Hyper ℝ) : Signal := ((a.h t, beacon a.x.vel t), a.Y t)

private theorem split_at (ht : t ∈ cavity) :
    focus a.x.vel t = ((a.angle t, 0), a.column t) + a.r t • a.rate t := by
  rw [focus, a.split.placement _ ht, a.split.regular _ ht, a.split.report _ ht, a.rate_at]
  simp [angle, column]

variable [FarApart] [Reads] [HarmCol] [HarmColShift] [HarmFrame]

theorem drift_at (ht : t ∈ Age.life) :
    a.drift t = dshot (a.nom t) (a.rate t) := by
  unfold nom
  rw [← feed_at _ ht]
  exact AmbientField.Channel.record_push (A := plates) (B := stereo) expose_reg (x := feed a.x.val)
    ((exhibit_ok _).mpr a.read.ready).1.2 a.rate t

private theorem dshot_at (ht : t ∈ cavity) :
    dshot (a.nom t) (focus a.x.vel t) =
      Level.transmit (pole t) (a.column t) + (a.tilt t + a.r t • a.drift t) := by
  rw [a.split_at ht, map_add, map_smul, (a.level (cavity_subset ht)).split,
    a.drift_at (cavity_subset ht), ← a.place ht, add_assoc]
  rfl

theorem k_at (ht : t ∈ Age.life) :
    a.k t = (a.tilt (Age.dn t)).1 + a.r (Age.dn t) • (a.drift (Age.dn t)).1 -
      a.warp t • Score.H' t := by
  have hd := dn_mem ht
  rw [k, MCad.sub_apply, a.read.dk ht, directK, child_apply, MCad.add_apply,
    Reads.down_at _ hd, Reads.inside_at _ hd]
  rw [a.dshot_at hd, Prod.fst_add, sub_right_comm]
  simp [Level.transmit, column, warp]

omit [FarApart] [HarmCol] [HarmColShift] [HarmFrame] in
private theorem j_eq (ht : t ∈ Age.life) :
    a.j t = (dshot (a.nom t) (focus a.x.vel t)).2 -
      (up (beacon a.x.vel) t + exterior (a.Y t)) := by
  rw [j, MCad.sub_apply, a.read.dj ht, directJ, MCad.add_apply, MCad.add_apply,
    Reads.outside_at, Reads.outside_at, add_sub_add_right_eq_sub]

private theorem j_at (ht : t ∈ cavity) :
    a.j t = (a.tilt t).2 + a.r t • (a.drift t).2 := by
  rw [a.j_eq (cavity_subset ht), Reads.up_at _ ht, a.dshot_at ht]
  simp [Level.transmit, column]

theorem early (ht : t ∈ Ico 0 1) {L : ℝ} (ha : Aperture (mainTape a.x.val t) shell L) :
    ‖a.j t‖ ≤ stepFee 500 * L * ‖a.angle t‖ := by
  have hl := a.level (prelude ht)
  rw [a.j_eq (prelude ht), Reads.up_zero _ (fun h => ht.2.not_ge h.1), hl.split, Prod.snd_add]
  have he : (Level.transmit (a.nom t).1.2 (focus a.x.vel t).2).2 = 0 + exterior (a.Y t) := by
    simp [Level.transmit, focus, (a.split.pre _ ht).1, (a.split.pre _ ht).2]
  rw [he, add_sub_cancel_left]
  exact (hl.pre ha (a.base.pre _ ht) (focus a.x.vel t).1 : _)

variable [Score.Valid]

private abbrev toll := stepFee 500 * stepFee 540

private theorem pivot_bound (ht : t ∈ cavity) (v : Bearings) :
    ‖(pivot (a.nom t) v).1‖ ≤ toll * max ‖v.1.2‖ ‖v.2‖ ∧
    ‖(pivot (a.nom t) v).2‖ ≤ toll * ‖v‖ := by
  have hl := a.level (cavity_subset ht)
  refine ⟨hl.k ?_ ?_ _, hl.j (a.exp.outer _ (cavity_subset ht)) ?_ _⟩
  · rw [a.place ht]
    exact a.exp.inner _ ht
  · change ‖regular a.x.val t‖ ≤ _
    rw [a.base.regular _ ht]
    exact ((MCad.norm_apply_le Score.H t).trans Score.Valid.H_norm : _)
  · change ‖beacon a.x.val t‖ ≤ _
    rw [a.base.beacon _ ht]
    exact ((MCad.norm_apply_le Score.J _).trans Score.Valid.J_norm : _)

theorem tilt_bound (ht : t ∈ cavity) :
    ‖(a.tilt t).1‖ ≤ stepFee 550 * ‖(a.angle t).2‖ ∧
    ‖(a.tilt t).2‖ ≤ stepFee 550 * ‖a.angle t‖ := by
  have ⟨k, j⟩ := a.pivot_bound ht (a.angle t, 0)
  rw [Prod.norm_def] at j
  exact ⟨k.trans (by trop []), j.trans (by trop [])⟩

omit [Reads] [HarmCol] [HarmColShift] [HarmFrame] [Score.Valid] [Score] in
theorem boost_le : ‖Slot.boost‖ ≤ stepFee 500 := by
  rw [Slot.norm_boost]
  trop []

omit [FarApart] [Reads] [HarmCol] [HarmColShift] [HarmFrame] in
theorem heat (t) : ‖Score.H' t‖ ≤ stepFee 540 :=
  (MCad.norm_apply_le Score.H' _).trans Score.Valid.H'_norm

omit [HarmCol] [HarmColShift] [HarmFrame] in
private theorem send_bound (ht : t ∈ cavity) :
    ‖Level.transmit (pole t) (a.rate t).2‖ ≤ stepFee 550 := by
  have hi : ‖interior (pole t) (a.b' t)‖ ≤ stepFee 550 :=
    ((Reads.inward _).norm_le (ni_packet _) (fun x hx => a.exp.rate _ ht x (.inr hx))).trans
      (by trop [])
  have he : ‖exterior (a.b' t)‖ ≤ stepFee 550 :=
    (Reads.outward.norm_le (ni_packet _) (fun x hx => a.exp.rate _ ht x (.inl hx))).trans
      (by trop [])
  simp only [a.rate_at, Level.transmit, map_zero, zero_add]
  rw [Prod.norm_def]
  refine max_le ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ hi)) he
  exact ((plunge _).le_of_opNorm_le (Reads.plunge_le (Reads.pole_le ht)) _).trans
    (by trop [heat t])

private theorem drift_bound (ht : t ∈ cavity) :
    ‖a.drift t‖ ≤ stepFee 550 := by
  rw [a.drift_at (cavity_subset ht), (a.level (cavity_subset ht)).split, a.place ht]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (a.send_bound ht) ?_)
  rw [a.rate_at, Prod.norm_def]
  have ⟨k, j⟩ := a.pivot_bound ht (0, -Slot.boost)
  rw [Prod.norm_def] at j
  exact max_le (k.trans (by trop [boost_le])) (j.trans (by trop [boost_le]))

theorem inward (ht : t ∈ Age.life) :
    ‖a.k t‖ ≤ stepFee 550 * max ‖(a.angle (Age.dn t)).2‖
      (max ‖a.r (Age.dn t)‖ ‖a.warp t‖) := by
  rw [a.k_at ht]
  trop [(a.tilt_bound (dn_mem ht)).1, a.drift_bound (dn_mem ht), heat t]

theorem cavity_out (ht : t ∈ cavity) :
    ‖a.j t‖ ≤ stepFee 550 * max ‖a.angle t‖ ‖a.r t‖ := by
  rw [a.j_at ht]
  trop [(a.tilt_bound ht).2, a.drift_bound ht]

end Take
end

/-! ## Warp price from nominal mismatch -/

section

namespace Take
variable [Score] (a : Take)

/- Hold the singular port fixed to use Taylor on the inward shot:
we don't need time regularity for that port. -/
private def hold (t u : Hyper ℝ) : Negative :=
  ((a.nom u).1, ((a.nom u).2.1.1, (a.nom t).2.1.2), (a.nom u).2.2)

private theorem holds {t u} (ht : t ∈ Age.life) (hu : u ∈ Age.life) :
    Aimed (a.hold t u) := by
  have h : Aimed (a.nom u) := focus_aimed a.read.ready hu
  have h' : Aimed (a.nom t) := focus_aimed a.read.ready ht
  refine ⟨?_, h.pose, h.placement⟩
  simp only [hold, Prod.norm_def]
  trop [h.size, h'.size]

variable [Score.Valid]

private theorem sweep : ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ cavity, ∀ u ∈ cavity,
    ‖a.hold t u - a.nom t - (u.col - t.col) • a.rate t‖ ≤ L * ‖u.col - t.col‖ ^ 2 := by
  obtain ⟨L, hL⟩ := Score.Valid.H_time
  obtain ⟨M, hM⟩ := a.exp.smooth
  let C := max 0 (max L M)
  have hC : 0 ≤ C := le_max_left ..
  refine ⟨C, hC, fun t ht u hu => ?_⟩
  have ht' := cavity_subset ht
  have hu' := cavity_subset hu
  have e : pole u - pole t = (u.col - t.col) • -Slot.boost := by
    rw [pole, pole, Slot.center_sub_center, smul_neg, ← neg_smul, neg_sub]
  simp [Prod.norm_def, hold, a.rate_at, nom, focus, a.base.pole _ ht, a.base.pole _ hu,
    a.base.regular _ ht, a.base.regular _ hu, a.base.fixed _ ht', a.base.fixed _ hu', e]
  exact ⟨(hL t ht' u hu').trans (mul_le_mul_of_nonneg_right
    ((le_max_left L M).trans (le_max_right ..)) (sq_nonneg _)),
    (hM t ht u hu).trans (mul_le_mul_of_nonneg_right
    ((le_max_right L M).trans (le_max_right ..)) (sq_nonneg _))⟩

omit [Params] [Score] [Score.Valid] in
private theorem curve {A B : VS} {f : A ⇝ B} {P L : ℝ} (hf : f.Reg P)
    (hl : 1 ≤ L) {x y v : A.X} (hx : f.Ok x)
    (hy : ‖f.out y - f.out x‖ ≤ P) {d : 𝓡} (hd : ‖d‖ ≤ 1)
    (hv : ‖v‖ ≤ L) (h : ‖y - x - d • v‖ ≤ L * ‖d‖ ^ 2) :
    ‖f.out y - f.out x - d • f.d x v‖ ≤ (P * L) ^ 3 * ‖d‖ ^ 2 := by
  have hp := hf.one
  have he : ‖y - x‖ ≤ L * ‖d‖ := by trop [hl, hd, hv, h]
  rcases le_total ‖y - x‖ P⁻¹ with small | big
  · rw [← sub_add_sub_cancel _ (f.d x (y - x)), ← map_smul, ← map_sub]
    trop [hp, hl, he, hf.taylor_d hx small, hf.norm_d_apply hx (y - x - d • v), h]
  · trop [big, hp, hl, he, hy, hf.norm_d_apply hx v, hv]

private def signal (t) := (shot (a.nom t)).1

private abbrev stretch := (Nscl ^ 2)⁻¹

private def trend : Ribbon :=
  stretch • child a.drift.fst - Score.H'

omit [Score.Valid] in
private theorem trend_at (t) :
    a.trend t = stretch • (a.drift (Age.dn t)).1 - Score.H' t := by
  rw [trend, MCad.sub_apply, MCad.smul_apply, child_apply, MCad.fst_apply]

variable [FarApart] [Reads] [HarmCol] [HarmColShift] [HarmFrame]

private theorem tracked : ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ cavity, ∀ u ∈ cavity,
    ‖a.signal u - a.signal t - (u.col - t.col) • (a.drift t).1‖ ≤ L * ‖u.col - t.col‖ ^ 2 := by
  obtain ⟨L, _, h⟩ := a.sweep
  let M := max (max 1 L) ‖a.rate‖
  refine ⟨(price * M) ^ 3, by trop [show 1 ≤ M from le_max_of_le_left (le_max_left ..)],
    fun t ht u hu => ?_⟩
  have ht' := cavity_subset ht
  have hu' := cavity_subset hu
  have ha : Aimed (a.nom t) := focus_aimed a.read.ready ht'
  have hd : ‖u.col - t.col‖ ≤ 1 := by
    trop [(Age.slow_of_life ht').norm_col, (Age.slow_of_life hu').norm_col]
  have H : ‖shot (a.hold t u) - shot (a.nom t) - (u.col - t.col) • a.drift t‖ ≤
      (price * M) ^ 3 * ‖u.col - t.col‖ ^ 2 := by
    rw [a.drift_at ht']
    exact (curve expose_reg (x := a.nom t) (y := a.hold t u) (v := a.rate t)
      (L := M) (le_max_of_le_left (le_max_left ..)) ha
      ((um_sub (shot_size (a.holds ht' hu')) (shot_size ha)) : _) hd
      ((a.rate.norm_apply_le t).trans (le_max_right ..))
      ((h _ ht _ hu).trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_left (le_max_right ..)) (sq_nonneg _))) : _)
  exact ((norm_fst_le _).trans H : _)

section
omit [FarApart] [Reads] [HarmCol] [HarmColShift] [HarmFrame] [Score.Valid]

private theorem base_at {t} (ht : t ∈ Age.life) :
    a.y.val.1 t = a.signal (Age.dn t) + bonus - Score.H t := by
  rw [a.read.k ht, a.base.warp _ ht, zero_smul, sub_zero]
  rfl

omit [Params] [Score] in
private theorem gap {t u} (ht : t ∈ Age.life) (hu : u ∈ Age.life) :
    (Age.dn u).col - (Age.dn t).col = (u.col - t.col) * stretch := by
  rw [(Age.projectsTo_dn (Age.slow_of_life hu).moderate.represents).col,
    (Age.projectsTo_dn (Age.slow_of_life ht).moderate.represents).col,
    Age.C.dn, IV.Age.Clock.dn, IV.Age.Clock.dn, add_sub_add_left_eq_sub, ← sub_div, div_eq_mul_inv]

omit [Params] [Score] in
private theorem difference {X : Type} [AddCommGroup X] [Module 𝓡 X]
    (A B C D E w v : X) (t r : 𝓡) :
    A + E - B - (C + E - D) - t • (r • w - v) =
      A - C - (t * r) • w - (B - D - t • v) := by
  rw [smul_sub, mul_smul]
  abel

end

/-- Mismatch integrates the drift (after subtracting the nominal modeled
rate at child time). -/
private theorem follows : MCad.PrimOn a.y.val.1 a.trend Age.life := by
  obtain ⟨L, hL, h⟩ := a.tracked
  obtain ⟨M, hM⟩ := Score.Valid.H_time
  refine MCad.PrimOn.of_taylor ordConnected_Ico (fun _ ht => (Age.slow_of_life ht).moderate)
    (hL.trans (le_max_left L M)) (fun t ht u hu => ?_)
  rw [a.base_at hu, a.base_at ht, a.trend_at, difference]
  have ht₁ := h _ (dn_mem ht) _ (dn_mem hu)
  rw [gap ht hu] at ht₁
  trop [hL, ht₁, hM t ht u hu]

private theorem follows_bound {δ : ℝ} (h : ∀ t ∈ Ico 0 1, ‖a.y.val.1 t‖ ≤ δ) :
    MCad.IILe 0 1 a.trend δ := by
  have hz : (0 : Hyper ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  refine MCad.iico Hyper.slow_zero.moderate Hyper.slow_one.moderate zero_le_one
    ((norm_nonneg _).trans (h _ hz)) (fun t ht => ?_)
  rw [← a.follows _ (prelude hz) _ (prelude ht)]
  trop [h _ hz, h _ ht]

private theorem warp_error {t} (ht : t ∈ Age.life) (z : 𝓡)
    (ha : (a.angle (Age.dn t)).2 = 0) (hr : a.r (Age.dn t) = z / Nscl ^ 2) :
    a.k t - z • a.trend t = -((a.warp t - z) • Score.H' t) := by
  have h := (a.tilt_bound (dn_mem ht)).1
  rw [ha, norm_zero, mul_zero, norm_le_zero_iff] at h
  rw [a.k_at ht, h, zero_add, a.trend_at, hr, div_eq_mul_inv, mul_smul, smul_sub]
  rw [sub_sub_sub_cancel_left, sub_smul, neg_sub]

end Take

theorem transport {s t : Hyper ℝ} (hs : s.Slow) (ht : t.Slow) (hst : s ≤ t)
    {C L E : ℝ} (hL : 0 ≤ L) (hE : 0 ≤ E) {f g : Ribbon} (h : MCad.IILe s t f C)
    (A : Hyper ℝ → PortJet →L[𝓡] PortJet)
    (hn : NearlyInternalOn (fun p => A p.1 p.2) (Ico s t ×ˢ univ))
    (ha : ∀ u ∈ Ico s t, ‖A u‖ ≤ L)
    (hl : ∀ u ∈ Ico s t, ∀ v ∈ Ico s t, ‖A v - A u‖ ≤ L * ‖v.col - u.col‖)
    (he : ∀ u ∈ Ico s t, ‖g u - A u (f u)‖ ≤ E) :
    MCad.IILe s t g (max (L * C) E) := by
  refine (h.variation hs.moderate ht.moderate hst hL hL hE hn
    (fun _ _ => ILinear.clm _) ha hl he).mono ?_
  trop [hs.norm_col, ht.norm_col, hE]

variable [Score] [Score.Valid] [FarApart] [Reads] [HarmCol] [HarmColShift] [HarmFrame]

open Take in
theorem Take.residual (a : Take) : Residual a.x a.y.val.1 a.r a.k a.j where
  inward _ := a.inward
  cavity_out _ := a.cavity_out
  early_out _ ht _ := a.early ht
  warp δ ε h z hz hl hw ha hr := by
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hw 0 ⟨le_rfl, zero_lt_one⟩)
    let I := ContinuousLinearMap.id 𝓡 PortJet
    have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    rw [← one_mul δ]
    refine transport Hyper.slow_zero Hyper.slow_one zero_le_one zero_le_one
      (mul_nonneg (Real.exp_pos _).le hε) (a.follows_bound h)
      (fun t => z t • I) ?_ ?_ ?_ ?_
    · change NearlyInternalOn (fun p : Hyper ℝ × PortJet => z p.1 • p.2) _
      exact (NearlyInternalOn.atCad
        (NearlyInternalOn.const _) NearlyInternalOn.id.fst).smul NearlyInternalOn.id.snd
    · intro t ht
      trop [hz t ht, hI]
    · intro t ht u hu
      rw [← sub_smul]
      trop [hl u hu t ht, hI]
    · intro t ht
      change ‖a.k t - z t • a.trend t‖ ≤ _
      rw [a.warp_error (prelude ht) _ (ha t ht) (hr t ht)]
      have hzt : ‖a.warp t - z t‖ ≤ ε := hw t ht
      trop [hzt, heat t]

end

/-! ## Primitive transfer and sharp price theorem -/

section

variable [HarmColShift]

omit [Params] in
private theorem down_lip {d : ℕ} {n : 𝓡} (hn : 1 ≤ ‖n‖)
    {x y : AsymptoticVector3} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖VJet.cdown (d := d) n y - VJet.cdown n x‖ ≤ ‖y - x‖ := by
  apply copNorm_le_of_unit (norm_nonneg _)
  intro j hj
  refine (((VJet.regular_cdown d n).mono (subset_univ _)).lip_on_unit_ball ?_
    (x := (x, j)) (y := (y, j)) ?_ ?_).trans ?_
  · intro z hz
    rw [Prod.norm_def, max_le_iff] at hz
    rw [show {v : AsymptoticVector3 × Col (VJet d) | ‖v‖ ≤ 1} = {v | ‖v‖ ≤ 1} ×ˢ {v | ‖v‖ ≤ 1} by
      ext; simp [Prod.norm_def]]
    exact (VJet.cjet_cdown hn (max_le le_rfl hz.1) hz.2).mono (by
      simpa using inv_le_one_of_one_le₀ hn)
  · rw [Prod.norm_def]; exact max_le hx hj.le
  · rw [Prod.norm_def]; exact max_le hy hj.le
  · rw [Prod.norm_def]; simp

private theorem transfer [FarApart] [Reads] (h : Ribbon) {C} (hh : MCad.IILe 1 Age.last h C) :
    MCad.IILe 1 Age.last (down h) (stepFee 500 * C) := by
  have hL : 0 ≤ stepFee 500 := (Real.exp_pos _).le
  rw [← max_eq_left (mul_nonneg hL hh.nonneg)]
  refine transport Hyper.slow_one Age.slow_last Age.good.one_lt_last.le hL le_rfl hh
    (fun t => plunge (pole t)) ?_ ?_ ?_ ?_
  · refine (NearlyInternalOn.atCad (Reads.ni_down.after
      (MCad.ni_const.after NearlyInternalOn.id.snd)) NearlyInternalOn.id.fst).congr ?_
    intro x hx
    simp [Reads.down_at _ hx.1]
  · intro t ht
    exact (Reads.plunge_le (Reads.pole_le ht)).trans (by trop [])
  · intro t ht u hu
    refine (down_lip (by trop []) (by trop [Reads.pole_le ht])
      (by trop [Reads.pole_le hu])).trans ?_
    rw [← smul_sub, pole, pole, Slot.center_sub_center, norm_sub_rev u.col]
    trop [Take.boost_le]
  · intro t ht; simp [Reads.down_at _ ht]

end

end StableCascade.PortObservation

namespace StableCascade.PortObservation
open Analysis.AsymptoticField StableCascade

public theorem sharp [HarmFrame] [HarmCol] [HarmColShift] :
    WStep (FarApart Reads FrameRegistration.Score.Valid) (: Sharp) := by
  filter_upwards
  intros
  exact ⟨fun hxy hx _ _ _ _ he hs =>
    Take.residual ⟨_, _, _, _, _, _, hxy, hx, he, hs⟩, transfer⟩

end StableCascade.PortObservation

end

end OAI.MathematicalPhysics.NavierStokes

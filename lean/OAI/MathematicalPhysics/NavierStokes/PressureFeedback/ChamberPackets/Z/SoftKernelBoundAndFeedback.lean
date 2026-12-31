module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Z.CanonicalKernelsAndPacketPricing
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Z.Pose


open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Function Filter Metric

namespace PressureFeedback.ChamberPackets.Z

open FieldOps
open scoped FastNormed FastVector FastPacket ContDiff Topology

-- For uniformity the readiness hypothesis (and vector space assumptions
-- on outputs) may be in scope even on intermediate lemmas not needing them.

variable {p : CostBounds} [p.Ready] {c : Camera p}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Input-cut kernel -/

section Wrap

namespace Scene

variable [CompleteSpace E] {k l : ℕ} {A : ℝ} (s : Scene c)

variable {K : Op E} {f : Film R3}

/-- Shaded kernel; input cut. -/
def wrap (K : Op E) (f : Film R3) :=
  c.wall.shade • atPositions (answer K s.base (c.wall.lens • f)) s.base

omit [p.Ready] [CompleteSpace E] in
theorem through_wrap (K : Op E) (hs : c.wall.Here f) :
    s.wrap K f = c.wall.shade • atPositions (answer K s.base f) s.base := by
  rw [wrap, lens_here s.ok hs]

theorem answer_base (hK : Kernel p k l K) (hf : Strong p k f A)
    (hs : ∀ t, support (f t) ⊆ port c) :
    Strong p l (answer K s.base f) (p.a 880.42 * A) :=
  ⟨hK.good (hf.good.comp s.moves.good_inv) (isCompact_closedBall ..)
    (fun t => (s.port_gate t).export_reach (hs t)),
   fun t => (s.port_gate t).response hK (hf.good.smooth t) (hs t) (hf.sharp t)⟩

theorem strong_wrap (hK : Kernel p k l K) (hf : Strong p k f A) :
    Strong p l (s.wrap K f) (p.a 880.5 * A) :=
  (s.taste_base (hK.upper.trans (by decide))
    (s.answer_base hK ((strong_lens s.ok (hK.lower.trans (by decide))).smul hf)
      (lens_port s.ok f))).weaken (by spend [hf.nonneg])

omit [CompleteSpace E] in
theorem wrap_add (hK : Kernel p k l K) {g} (hf : Good f) (hg : Good g) :
    s.wrap K (f + g) = s.wrap K f + s.wrap K g := by
  unfold wrap
  rw [← smul_add, smul_add _ f]
  congr 1
  funext t
  exact (hK.toActs.seen s.moves t).add (lens_test s.ok hf t) (lens_test s.ok hg t)

end Scene

end Wrap

/-! ## The soft kernel bound -/

section SoftKernel

namespace Scene

variable [CompleteSpace E] {a b : Slot} {k l : ℕ} {A : ℝ} {K : Op E} {f : Film R3}
variable (s : Scene c)

private theorem wrap_ext (hK : Kernel p k l K) (h : Path p a b 1)
    (hf : Strong p k f A) (hz : ∀ x ∈ a.core c, ∀ t, f t (c.e x) = 0) :
    Ball c l b (s.wrap K f) (p.a 881.2 * A) := by
  let m := c.wall.lens • f
  have mh := (strong_lens s.ok (hK.lower.trans (by decide))).smul hf
  have sh : Strong p l (answer K s.base m) (p.a 880.86 * A) :=
    (s.answer_base hK mh (lens_port s.ok f)).weaken (by spend [hf.nonneg])
  refine (s.ball_observed h.dst (hK.upper.trans (by decide)) sh (fun t => ?_)).weaken
    (by spend [hf.nonneg])
  refine (s.exterior t (slot_window h.dst) hK (mh.good.smooth t) (lens_port s.ok f t) (mh.sharp t)
    (fun x hx => ?_)).weaken (by spend [hf.nonneg])
  have xa : x ∈ a.core c := s.ok.C.mono (by linarith only [h.hop, p.tick_pos]) hx
  simp [hz x xa]

variable {m : ℝ → World → R3}

private theorem ball_raw {r : Margin c}
    (hb : b.Ok) (hr : r.outerZone ⊆ b.wide c) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ p.S ^ 3)
    (g : KernelPacket s r k l K (100 - b.loss) (c.w b.tier) p.M m (b.discount d * A) (p.infl d * A)) :
    Ball c l b (fun t => c.push (slice (s.raw t K (100 - b.loss) (m t)) 0)) (p.a 881.1 * A) := by
  let u t := s.raw t K (100 - b.loss) (m t)
  have ha := g.input.cash
  have hi := p.infl_upper hd'
  have b1 : Ball c l b (fun t => c.push (slice (g.output t) 0)) (p.a 881.05 * A) :=
    .core d hd (g.packet.weaken (s.ok.weights.law _)
      (by spend [ha, hi, b.discount_low hd']) (by spend [ha]))
      (fun t => (g.lives t).mono (s.ok.C.mono (hb.past p)))
      (fun t => (g.zoned t).mono hr)
  have gu : Good u := good_diag (s.good_echo g.kernel g.win g.input.good g.seed)
  have sh : Strong p l (fun t => slice (g.output t) 0 - slice (u t) 0) (p.infl d * A / p.x 160) :=
    ⟨(g.packet.good.slice 0).sub (gu.slice 0), fun t => g.error t 0⟩
  have b2 : Ball c l b (fun t => c.push (slice (g.output t) 0 - slice (u t) 0)) A :=
    .bad ((sh.push s.ok.toChartOk (g.kernel.upper.trans (by decide))).weaken
      (by spend [ha, hi, hb.le_eps p]))
  exact ((b1.sub b2).weaken (by spend [ha])).congr (by simp [u, Camera.push, smul_sub])

include s in
omit [p.Ready] in
private theorem here_core (hl : ∀ t, Lives (m t) (c.C 200)) :
    c.wall.Here (fun t => c.push (slice (m t) 0)) := by
  intro t x hx
  by_contra ne
  obtain ⟨y, hy, rfl⟩ := s.ok.push_support _ ne
  exact hx.not_ge (s.ok.inside_of_le (s.ok.C.mono (by norm_num) ((hl t).support 0 hy)) (by norm_num))

private theorem wrap_core (hK : Kernel p k l K) (h : Path p a b 1)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ p.S ^ 3)
    (hm : Packet c k (c.w a.tier) p.M m (a.discount d * A) (p.infl d * A))
    (hl : ∀ t, Lives (m t) (c.C 200)) (hz : ∀ t, Zoned (m t) (a.wide c)) :
    Ball c l b (s.wrap K (fun t => c.push (slice (m t) 0))) (p.a 881.2 * A) := by
  let r : Margin c :=
    ⟨s.ok, c.W, s.ok.W, 100 + a.loss, ⟨h.src.wide_level.1, by linarith [h.src.2]⟩,
      s.active_wide h.src.wide_level.1, Subset.rfl⟩
  have g : KernelPacket s r k l K (100 - b.loss)
    (c.w b.tier) p.M m (b.discount d * A) (p.infl d * A) :=
    ⟨slot_window h.dst, hK, by omega, Or.inr ⟨_, rfl⟩,
      (hm.lower_rate (s.ok.weights.law _) (s.ok.weights.weaken h.le.1)).weaken (s.ok.weights.law _)
        (mul_le_mul_of_nonneg_right (Slot.discount_mono h.le hd) hm.cash) le_rfl,
      fun t => (hl t).mono (s.ok.C.mono (by norm_num)), hz⟩
  have hr : r.outerZone ⊆ b.wide c := by
    apply s.ok.W.mono
    change 100 + a.loss + p.tick + p.tick + p.tick ≤ _
    linarith only [h.hop, p.tick_pos]
  have sh := s.strong_wrap hK
    ((Ball.core d hd hm hl hz).strong s.ok h.src (hK.lower.trans (by decide)))
  refine ((s.ball_raw h.dst hr hd hd' g).patch sh s.ok h.dst (hK.upper.trans (by decide)) ?_).weaken
    (by spend [hm.cash])
  intro x hx
  filter_upwards [h.dst.buffer s.ok.toFlatOk hx, s.ok.C.one g.win.level hx] with y hy he t
  rw [s.through_wrap K (s.here_core hl), s.ok.push_e _ (s.ok.C.mono (by norm_num) hy), slice,
    s.raw_seen t g.win, Pi.smul_apply', Pi.smul_apply', shade_on s.ok hy, he]
  rfl

/-- Bound for wrapping the operator in the base configuration. Induct
over the additive soft ball; handle core, exterior, bad atoms separately.
The lens cut on input allows this splitting: the summands needn't have
support restrictions. -/
theorem ball_wrap (hK : Kernel p k l K) (h : Path p a b 1) (hf : Ball c k a f A) :
    Ball c l b (s.wrap K f) (p.a 881.2 * A) := by
  induction hf using Ball.casesSmall (E := R3) s.ok h.src (hK.lower.trans (by decide)) with
  | bad hf =>
    exact .bad ((s.strong_wrap hK hf).weaken
      (by spend [Slot.eps_mono (p := p) h.le, (Ball.bad (s := a) (c := c) hf).nonneg]))
  | ext hf hz => exact s.wrap_ext hK h hf (fun x hx => (hz x hx).self_of_nhds)
  | core _ hd hd' hm hl hz => exact s.wrap_core hK h hd hd' hm hl hz
  | add hf hg ih ih' =>
    rw [mul_add]
    exact (ih.add ih').congr (fun t x => congrFun (congrFun
      (s.wrap_add hK (hf.good s.ok) (hg.good s.ok)) t) x)

theorem ball_shaded (hK : Kernel p k l K) (h : Path p a b 1)
    (hf : Ball c k a f A) (hs : c.wall.Here f) :
    Ball c l b (c.wall.shade • atPositions (answer K s.base f) s.base) (p.a 881.2 * A) :=
  s.through_wrap K hs ▸ s.ball_wrap hK h hf

theorem ball_hear (hK : Kernel p k l K) (h : Path p a b 1)
    (hf : Ball c k a f A) (hs : c.wall.Here f) :
    Ball c l b (hear c K s.base f) (p.a 881.3 * A) := by
  have hl := hK.upper
  rw [hear, ← lens_shade s.ok]
  exact ((PlusBall.lens s.ok h.dst (by omega)).ball.smul
    (s.ball_shaded hK h hf hs) s.ok h.dst (by omega)).weaken (by spend [hf.nonneg])

end Scene

end SoftKernel

/-! ## One derivative gain for W in the base configuration -/

section Plus

namespace Stage

variable [CompleteSpace E] {a b : Slot} {k : ℕ} {A : ℝ} {f : Film R3}
variable (s : Stage c k)

variable [KernelTheory] [RatesCZ p]

theorem plus_W (h : Path p a b 1) (hf : Ball c k a f A) (hs : c.wall.Here f) :
    PlusBall c k b (hear c W s.base f) (p.a 881.4 * A) := by
  refine (s.base_plus h.dst
    (fun t => ((here_test hs (hf.good s.ok) t).push s.moves t).diff_W)
    (s.ball_shaded (kernel_W s.limit) h hf hs)
    (((s.ball_shaded (kernel_H s.limit) h hf hs).map_one (dotCLM ℝ) norm_dotCLM_le).congr ?_)).weaken
      (by spend [hf.nonneg])
  intro t x
  simp only [Pi.smul_apply', atPositions, answer, H_eq, comp_apply, map_smul]
  rw [dotCLM_sharpCLM]
  rfl

end Stage

end Plus

/-!
## Feedback under a change of configuration
-/

section Feedback

variable [CompleteSpace E] {k : ℕ} {s : Stage c k} {a b : Slot} {A B : ℝ}

variable {X Y : Film R3} {d : ℝ}

variable {f g : Film R3}

/-- New source for Y when going from X to Y via the feedback formula.
Only the lensed response in X is needed here: the Jacobian correction
has smaller support than the lens. -/
def hatField (c : Camera p) (X Y f : Film R3) : Film R3 :=
  (f + applyTo (corr (changeOf X Y)) f) + applyTo (tilt (changeOf X Y)) (hear c H X f)

def tax (c : Camera p) (X Y f : Film R3) : Film R3 :=
  applyTo (tp (changeOf X Y)) (hear c H X f)

section

omit [p.Ready] [CompleteSpace E]

theorem hear_apply (K : Op E) (X f : Film R3) (t x) :
    hear c K X f t x = c.wall.lens t x • seen K (X t) (f t) x := rfl

theorem Acts.hear_zero {K : Op E} (h : Acts K) (hx : Moves X) :
    hear c K X 0 = 0 := by
  funext t x
  simp [hear_apply, (h.seen hx t).zero]

theorem Acts.hear_sub {K : Op E} (h : Acts K) (hx : Moves X)
    (hf : ∀ t, Test (f t)) (hg : ∀ t, Test (g t)) :
    hear c K X (f - g) = hear c K X f - hear c K X g := by
  funext t x
  simp [hear_apply, (h.seen hx t).sub (hf t) (hg t), smul_sub]

end

namespace Duo

private theorem feed_hat (h : Duo s a X Y d) (f t x) :
    hatField c X Y f t x = feed (changeOf X Y t x) (f t x) (seen H (X t) (f t) x) := by
  simp only [hatField, applyTo, Pi.add_apply, tilt, tp, Pi.sub_apply, corr_cofac, hear_apply,
    sub_apply]
  rcases le_or_gt ‖x‖ (1.73 * c.wall.D) with hx | hx
  · rw [Wall.lens_one s.ok.wall_pos _ hx, one_smul, feed, map_add]
    abel
  · rw [(h.change.here.weaken s.ok.wall_pos (by norm_num)) t x hx]
    simp [cofac_zero, transp_zero, feed_zero]

section

variable [KernelTheory]

theorem transfer (h : Duo s a X Y d) (hf : ∀ t, Test (f t)) :
    hear c W X f = hear c W Y (hatField c X Y f) ∧
    hear c H X f = hear c H Y (hatField c X Y f) - tax c X Y f := by
  have e t := feedback_seen (hf t) h.left.moves h.right.moves
    (fun x => congrFun (congrFun (changeOf_eq h.right.moves X) t) x)
    (h.feed_hat f t)
  constructor
  · funext t x; rw [hear_apply, (e t).1]; rfl
  · funext t x
    simp only [hear_apply, tax, applyTo, tp, Pi.sub_apply, map_smul, ← smul_sub]
    exact congrArg _ ((e t).2 x)

theorem difference (h : Duo s a X Y d) (hf : ∀ t, Test (f t)) (hg : ∀ t, Test (g t))
    (hd : ∀ t, Test ((hatField c X Y f - g) t)) :
    hear c W X f - hear c W Y g = hear c W Y (hatField c X Y f - g) ∧
    hear c H X f - hear c H Y g = hear c H Y (hatField c X Y f - g) - tax c X Y f := by
  have hh t : Test (hatField c X Y f t) := by simpa using (hd t).add (hg t)
  rw [(h.transfer hf).1, (h.transfer hf).2, acts_W.hear_sub h.right.moves hh hg,
    acts_H.hear_sub h.right.moves hh hg]
  exact ⟨rfl, sub_right_comm ..⟩

end

theorem tilt_price (h : Duo s a X Y d) (hf : Ball c k a f A) :
    Parcel s a (applyTo (tilt (changeOf X Y)) f) (p.a 881.3 * A * d) :=
  ((h.change.tilted h.crude).act hf).weaken (by spend [h.nonneg, hf.nonneg])

theorem tax_price (h : Duo s a X Y d) (hh : Ball c k a (hear c H X f) B) :
    Ball c k a (tax c X Y f) (p.a 881.3 * B * d) :=
  (h.change.transp.act hh).ball.weaken (by spend [h.nonneg, hh.nonneg])

end Duo

namespace Pose

theorem hat_price (hx : Pose s a X) (hf : Parcel s a f A)
    (hh : Ball c k a (hear c H X f) B) :
    Parcel s a (hatField c X s.base f) (2 * A + B / p.a 883) := by
  have h := hx.around
  have h₁ := (h.change.correction h.crude).act hf.ball
  exact ((hf.add h₁).add (h.tilt_price hh)).weaken
    (add_le_add (by spend [hf.nonneg]) (by spend [hh.nonneg]))

variable [KernelTheory] [RatesCZ p]

private theorem iterate (hx : Pose s a X) (hop : Path p a b 1)
    (hf : Parcel s a f A) (hh : Ball c k a (hear c H X f) B) :
    Ball c k b (hear c H X f) (p.a 881.4 * A + B / 8) := by
  have h := hx.around
  rw [(h.transfer hf.test).2]
  have hp := hx.hat_price hf hh
  refine ((s.ball_hear (kernel_H s.limit) hop hp.ball hp.here).sub
    ((h.tax_price hh).slot s.ok hop.le)).weaken ?_
  rw [mul_add, add_assoc]
  exact add_le_add (by spend [hf.nonneg]) (by spend [hh.nonneg])

/-- Kernel bound for H at X, via absorbing the feedback over the gap. -/
theorem solve (hx : Pose s a X) (gap : Gap p a b 1) (hf : Parcel s a f A) :
    Ball c k b (hear c H X f) (p.a 881.5 * A) := by
  rcases hf.nonneg.eq_or_lt with he | ha
  · subst A
    have hz : f = 0 := by
      funext t x
      simpa using (hf.ball.strong s.ok hf.ok s.lo).norm_le t x
    rw [hz, acts_H.hear_zero hx.moves, mul_zero]
    exact .zero
  have g : Good (hear c H X f) :=
    (good_lens c).smul ((kernel_H (p := p) s.limit).good_seen hx.moves hf.good
      (isCompact_closedBall ..) hf.here.support)
  obtain ⟨_, hs⟩ := g.strong (isCompact_closedBall ..) (lens_port s.ok _) p k
  exact (s.absorb gap hs (show 0 < p.a 881.4 * A by spend [ha])
    (fun h hop _ => (hx.slot hop.src h).iterate hop (hf.slot hop.src h))).weaken
      (by spend [ha])

theorem gain (hx : Pose s a X) (gap : Gap p a b 2) (hf : Parcel s a f A) :
    PlusBall c k b (hear c W X f) (p.a 881.5 * A) := by
  rw [(hx.around.transfer hf.test).1]
  obtain ⟨d, l, r⟩ := gap.cut 1 1
  have hp := (hx.slot l.dst l.le).hat_price (hf.slot l.dst l.le) (hx.solve l hf)
  exact (s.plus_W r.step hp.ball hp.here).weaken (by spend [hf.nonneg])

end Pose

/-- Mismatch after Piola change of frame. -/
def brace (X Y f g : Film R3) := f + applyTo (corr (changeOf X Y)) f - g

omit [p.Ready] in
theorem brace_eq (X Y f g) :
    hatField c X Y f - g = brace X Y f g + applyTo (tilt (changeOf X Y)) (hear c H X f) :=
  add_sub_right_comm ..

variable [KernelTheory] [RatesCZ p]

theorem Duo.lip (h : Duo s a X Y d) (gap : Gap p a b 3) (hf : Parcel s a f A)
    (hg : ∀ t, Test (g t)) (hd : Parcel s a (brace X Y f g) (p.a 881.6 * A * d)) :
    PlusBall c k b (hear c W X f - hear c W Y g) (p.a 881.7 * A * d) ∧
    Ball c k b (hear c H X f - hear c H Y g) (p.a 881.7 * A * d) := by
  obtain ⟨e, l, r⟩ := gap.cut 1 2
  have hh := h.left.solve l hf
  have he := h.slot l.dst l.le
  have hp := (brace_eq (c := c) X Y f g).symm ▸ (hd.slot l.dst l.le).add (he.tilt_price hh)
  obtain ⟨w, j⟩ := h.difference hf.test hg hp.test
  rw [w, j]
  exact ⟨(he.right.gain r hp).weaken (by spend [h.nonneg, hf.nonneg]),
    ((he.right.solve (r.shorter (by decide)) hp).sub ((he.tax_price hh).slot s.ok r.le)).weaken
      (by spend [h.nonneg, hf.nonneg])⟩

omit [RatesCZ p] in
theorem Pose.project_eq (hx : Pose s a X) (hf : Parcel s a f A) :
    c.wall.lens • (fun t => project (X t) (f t)) = f + hear c H X f := by
  funext t x
  have e := congrFun (congrFun (lens_here s.ok hf.here) t) x
  simp only [Pi.smul_apply', Pi.add_apply, hear_apply] at *
  rw [project_seen (hf.test t) hx.moves, P_seen hx.moves, smul_add, e]

theorem Pose.projected (hx : Pose s a X) (gap : Gap p a b 1) (hf : Parcel s a f A) :
    Ball c k b (c.wall.lens • (fun t => project (X t) (f t))) (p.a 885 * A) := by
  rw [hx.project_eq hf]
  exact ((hf.ball.slot s.ok gap.le).add (hx.solve gap hf)).weaken (by spend [hf.nonneg])

theorem Duo.projected (h : Duo s a X Y d) (gap : Gap p a b 3) (hf : Parcel s a f A) :
    Ball c k b (c.wall.lens • ((fun t => project (X t) (f t)) - fun t => project (Y t) (f t)))
      (p.a 885 * A * d) := by
  rw [smul_sub, h.left.project_eq hf, h.right.project_eq hf, add_sub_add_left_eq_sub]
  refine (h.lip gap hf hf.test ?_).2.weaken (by spend [h.nonneg, hf.nonneg])
  rw [brace, add_sub_cancel_left]
  exact ((h.change.correction h.crude).act hf.ball).weaken (by spend [h.nonneg, hf.nonneg])

end Feedback

end PressureFeedback.ChamberPackets.Z

end

end OAI.MathematicalPhysics.NavierStokes

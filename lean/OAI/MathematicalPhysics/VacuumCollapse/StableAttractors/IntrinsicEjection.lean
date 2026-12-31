module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Results.GlobalStatements
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.IntrinsicGapMotion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalREchoes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Interval
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tip.Echo -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows

-- internal

/-!
# Ejection from the marked orbit

Lower bound on remaining affine time at singular rays going to the tip:
the sharp emitter rate, with strict improvement away from the terminal
null emitter. Export `LocalModel.ejection`; adapts the Generation file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

/-- Clock bound on singular rays going to the tip. We can even raise
the rate above the starred one unless the ray agrees terminally with
the null emitter. (Upper bound for the emitter separate, in `Echoes`.) -/
@[expose] public def CollapsePatch.Ejection {S : ST} (P : CollapsePatch S) (es : Emitters S)
    (c κstar : ℝ) : Prop :=
  ∀ {a b x v}, S.SingularRay a b x v → P.ToTip x (Ioo a b) →
    ∃ r ∈ Ico κstar 2, (r = κstar → S.SameEnd es.ray.life es.ray.x b x) ∧
      ∃ C > 0, ∀ T, ∀ᶠ s in 𝓝[<] b,
        ∃ τ ≥ T, P.Located (x s) τ ∧ C * Real.exp (-(2 - r) * (c * τ)) ≤ b - s

-- begin internal

namespace Tip

open scoped Accelerate
open Ray hiding tick

/-! ## Escape by backward contraction

Scene s, null flight f on the actual geometry, null emitter flight e
(asymptotic to the marking). Dichotomy: their distance d (in position
and momentum direction) stays bounded away from zero, or they agree
up to dilation on a tail.
-/

/-- A fixed-step decrease backwards at hypothetically tiny values
forces a uniform positive lower bound. Use the same record-value argument
as for frequency bounds in Windows, here on 1/d. -/
theorem escapes {d : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
    (pos : ∀ᶠ t in atTop, 0 < d t)
    (cont : ∀ᶠ t in atTop, ContinuousAt d t)
    (step : ∀ t : ℋ ℝ, Follows t atTop → Cv (d t) 0 → Ev (d (t-D) ≤ (1/2) * d t)) :
    ∃ ρ > 0, ∀ᶠ t in atTop, ρ ≤ d t := by
  obtain ⟨C, hc⟩ : ∃ C, ∀ᶠ t in atTop, (d t)⁻¹ ≤ C := by
    refine bound_of_step (f := fun t => (d t)⁻¹) hD ?_ ?_
    · filter_upwards [cont, pos] with t hc hp using hc.inv₀ hp.ne'
    intro t ht hd
    have h : Cv (d t) 0 := by
      simpa only [Pi.inv_def, inv_inv] using hd.inv_tendsto_atTop
    have ht' : Follows (t-D) atTop := ht.atTop_add cv_const
    evt [step t ht h, ht.ev pos, ht'.ev pos] with h hp hp'
    exact (inv_lt_inv₀ hp hp').mpr
      (h.trans_lt (mul_lt_of_lt_one_left hp (half_lt_self one_pos)))
  obtain ⟨t, ht, ht'⟩ := (pos.and hc).exists
  have hC := (inv_pos.mpr ht).trans_le ht'
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  filter_upwards [hc, pos] with t hb hp using (inv_le_comm₀ hC hp).mpr hb

namespace Scene

variable (s : Scene) (D : ℝ)

/-- Backward map in direction space over a step of duration D.
Parameters are window index and input time. -/
def back (p : ℕ∞ × ℝ) (z : State) : State :=
  dir (s.run p.1 ((step s.η s.L p.1, 0), p.2, p.2-D, z))

theorem back_limit (t : ℝ) : s.back D (⊤, t) = dflow s.g t (t-D) := by
  funext z
  rw [back, run_top, dflow]

variable {s}

theorem OK.back_joint (h : s.OK) (t : ℝ) :
    Joint 2 (s.back D) (⊤, t) (dir (s.orb.p t)) := by
  have arg : Joint 2 (fun p z => ((step s.η s.L p.1, (0 : ℝ)), p.2, p.2-D, z))
      (⊤, t) (dir (s.orb.p t)) := by
    refine (joint_const_space' ?_).prodMk ((joint_const_space' continuous_snd).prodMk
      ((joint_const_space' (continuous_snd.sub continuous_const)).prodMk joint_id))
    exact ((step_cont h.hη h.hL).comp continuous_fst).prodMk continuous_const
  have seg := (h.orb_segment t (t-D)).to_dir
  have run := h.run_joint seg
  refine ((run.param' (q := (⊤, t)) continuous_fst).comp arg).post (g := dir) ?_
  rw [run_top]
  exact (dir_reg (freq_pos.mp seg.flows.freq_pos)).of_le (by decide)

/-- For a long fixed step the backward map contracts near
any point on the marked orbit in the limit window. -/
theorem OK.contracts (h : s.OK) :
    ∃ D > (0 : ℝ), ∀ x : ℝ,
      ∀ᶠ z in 𝓝 (((⊤ : ℕ∞), x), dir (s.orb.p x), dir (s.orb.p x)),
        dist (s.back D z.1 z.2.1) (s.back D z.1 z.2.2) ≤ (1/2) * dist z.2.1 z.2.2 := by
  obtain ⟨u, hu, B, hb⟩ := h.rep.backward
  have ht : Tendsto (fun t => B * Real.exp (u*t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using!
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hu)).const_mul B
  obtain ⟨D, hD, hc⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (half_pos (one_pos : (0 : ℝ) < 1))))).exists
  refine ⟨D, hD, fun x => eventually_dist_image_le ?_⟩
  -- The derivative bound persists locally by joint regularity.
  have hd : ‖fderiv ℝ (s.back D (⊤, x)) (dir (s.orb.p x))‖ < 1/2 := by
    rw [back_limit]
    refine (hb _ _ (sub_le_self x hD.le)).trans_lt ?_
    rwa [sub_sub_cancel]
  have j := (h.back_joint D x).of_le (show 1 ≤ (2 : ℕ∞) by decide)
  filter_upwards [j.eventually (by decide),
    j.continuousAt_fderiv.norm.eventually (ge_mem_nhds hd)]
    with _ j h using ⟨j.differentiableAt, h⟩

end Scene

namespace Flight

variable {s : Scene} {T : ℝ}
variable (f : Flight s 0 T)

/-- Position and direction. -/
def bearing (t : ℝ) := dir (f.Z t)

theorem freq_positive {x : ℝ} (hx : T ≤ x) : 0 < freq (f.Z x) :=
  (f.stays.flows hx hx).freq_start

theorem bearing_cont : ∀ᶠ t in atTop, ContinuousAt f.bearing t := by
  filter_upwards [eventually_ge_atTop T, f.stays.cont] with t ht hc
  exact (dir_reg (freq_pos.mp (f.freq_positive ht))).continuousAt.comp hc

theorem bearing_back {D t : ℝ} {n : ℕ} (hD : 0 < D)
    (hd : T ≤ tick s.L n + t - D) :
    s.back D (n, t) (f.bearing (tick s.L n + t)) =
      f.bearing (tick s.L n + t - D) := by
  have ht := hd.trans (sub_le_self _ hD.le)
  have hp := f.freq_positive ht
  rw [add_sub_assoc] at hd ⊢
  have hr := f.ok.run_nat hp (f.stays.flows ht hd)
  simp only [eff, mul_zero] at hr
  rw [f.stays.flow_eq ht hd] at hr
  exact (congrArg dir hr).trans (dir_dil (inv_pos.mpr hp) _)

theorem bearing_limit {u r : ℋ ℝ} {z : State} (hc : Cv (dil (r⁻¹) (f.Z u)) z)
    (hr : Ev (0 < r)) (hz : 0 < freq z) : Cv (f.bearing u) (dir z) :=
  (hc.post (dir_reg (freq_pos.mp hz)).continuousAt).congr_ev
    (hr.mono fun h => dir_dil (inv_pos.mpr h) _)

variable {e : Flight s 0 0}

theorem Echo.bearing_cv (h : e.Echo) {n : ℋ ℕ} {t : ℋ ℝ} {x : ℝ}
    (hn : Follows n atTop) (ht : Cv t x) :
    Cv (e.bearing (tick s.L n + t)) (dir (s.orb.p x)) := by
  obtain ⟨a, h⟩ := h
  exact e.bearing_limit (h.close hn ht).left (Ev.all (s.tone_pos h.amp _)) (e.ok.orb_freq _)

/-- The backward contraction forces uniform clearance. -/
theorem separates (h : e.Echo) (hne : ∀ᶠ t in atTop, f.bearing t ≠ e.bearing t) :
    ∃ ρ > 0, ∀ᶠ t in atTop, ρ ≤ dist (f.bearing t) (e.bearing t) := by
  obtain ⟨D, hD, hc⟩ := f.ok.contracts
  refine escapes hD (hne.mono fun _ => dist_pos.mpr)
    ((f.bearing_cont.and e.bearing_cont).mono fun _ h => h.1.dist h.2) ?_
  -- Hypothetical close approach: center a window; both inputs to
  -- back converge to the marking, so we get the desired step in d.
  intro τ hτ hd
  obtain ⟨n, t, x, hn, ht, rfl⟩ := tick_split f.ok.hL hτ
  have hb := h.bearing_cv hn ht
  have hb' : Cv (f.bearing (tick s.L n + t)) (dir (s.orb.p x)) :=
    hb.congr_dist (by simpa only [dist_comm (e.bearing _)] using hd)
  have hp := ((cv_enat hn).prodMk_nhds ht).prodMk_nhds (hb'.prodMk_nhds hb)
  have hτ' : Follows (tick s.L n + t - D) atTop := hτ.atTop_add cv_const
  evt [hp.eventually (hc x), hτ'.ev (eventually_ge_atTop T), hτ'.ev (eventually_ge_atTop 0)]
    with hs hx hy
  rwa [f.bearing_back hD hx, e.bearing_back hD hy] at hs

/-- Same terminal state up to momentum dilation. -/
def Coincides (e : Flight s 0 0) : Prop :=
  ∃ a > 0, ∀ᶠ t in atTop, f.Z t = dil a (e.Z t)

/-- Marked or ejected. -/
theorem dichotomy (h : e.Echo) :
    f.Coincides e ∨ ∃ ρ > 0, ∀ᶠ t in atTop, ρ ≤ dist (f.bearing t) (e.bearing t) := by
  by_cases hne : ∀ᶠ t in atTop, f.bearing t ≠ e.bearing t
  · exact Or.inr (f.separates h hne)
  -- One meeting in bearing gives coincidence by flow uniqueness.
  have he : ∃ᶠ t in atTop, f.bearing t = e.bearing t := hne
  obtain ⟨t, he, ht, ht'⟩ := (he.and_eventually
    ((eventually_ge_atTop T).and (eventually_ge_atTop 0))).exists
  let a := freq (f.Z t) * (freq (e.Z t))⁻¹
  have ha : 0 < a := mul_pos (f.freq_positive ht) (inv_pos.mpr (e.freq_positive ht'))
  have hd : f.Z t = dil a (e.Z t) := by
    rw [dil_mul]
    exact (dil_dir _).symm.trans (congrArg (dil _) he)
  refine Or.inl ⟨a, ha, ?_⟩
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop 0] with u hu hu'
  rw [← f.stays.flow_eq ht hu, ← e.stays.flow_eq ht' hu', hd]
  exact (e.stays.flows ht' hu').flow_dil ha

/-! ## The coincident case: sharp decay and affine normalization -/

variable {f}

/-- Sharp decay by emitter convergence in window units (where
momentum is normalized using the tone). -/
theorem Coincides.decays (hd : f.Coincides e) (h : e.Echo) :
    Decays s.k (fun t => freq (f.Z t)) := by
  obtain ⟨a, ha, hd⟩ := hd
  obtain ⟨b, he⟩ := h
  apply decays_of_windows f.ok.hL
  intro n t x hn ht
  have hi := (he.close hn ht).left.post continuous_freq.continuousAt
  have tone : ordinary.Dom (s.tone b (tick s.L n)) (w s.k (tick s.L n)) :=
    Gauge.Dom.refl.const_mul b
  have bound := tone.mul_real hi.dom
  simp only [mul_one] at bound
  refine (bound.const_mul a).congr ?_
  evt [((tick_follows f.ok.hL hn).atTop_add ht).eventually hd] with hd
  have hp := s.tone_pos he.amp (tick s.L n)
  rw [hd, freq_dil ha.le, freq_dil (inv_pos.mpr hp).le, mul_inv_cancel_left₀ hp.ne']

theorem constant_tail {u : ℝ → ℝ} {b : ℝ} (hl : Tendsto u atTop (𝓝 b))
    (hd : ∀ᶠ t in atTop, HasDerivAt u 0 t) : ∀ᶠ t in atTop, u t = b := by
  obtain ⟨x, hx⟩ := eventually_atTop.mp hd
  filter_upwards [eventually_gt_atTop x] with y hy
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hl ?_
  filter_upwards [eventually_gt_atTop x] with z hz
  exact (isOpen_Ioi (a := x)).is_const_of_deriv_eq_zero
    (f := u) isPreconnected_Ioi
    (fun t ht => (hx t (le_of_lt ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (hx t (le_of_lt ht)).deriv) hy hz

/-- Constant dilation up to terminal time yields proportional
remaining affine clocks, by matching their speeds. -/
theorem clocks {a : ℝ} (ha : 0 < a) (hd : ∀ᶠ t in atTop, f.Z t = dil a (e.Z t)) :
    ∀ᶠ t in atTop, f.life - f.r t = a⁻¹ * (e.life - e.r t) := by
  have ht := f.tendsto.sub (e.tendsto.const_mul a⁻¹)
  refine (constant_tail ht ?_).mono fun t h => by
    rw [mul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mpr h.symm
  filter_upwards [hd, f.deriv_ev, e.deriv_ev] with t ht hf he
  have hp : pace s.G 0 t (f.Z t) = a⁻¹ * pace s.G 0 t (e.Z t) := by
    rw [ht]
    simpa only [mul_zero] using! clock_dil (s.G (event t (e.Z t))) 0 ha.le (e.Z t).2
  simpa only [hp, sub_self] using! hf.sub (he.const_mul a⁻¹)

end Flight

/-- Coincidence gives agreement of the rays at corresponding clocks. -/
theorem Anchor.Tail.same {s : Scene} {T : ℝ} {f : Flight s 0 T} {e : Flight s 0 0}
    {S : ST} {A : Anchor S s} {x : ℝ → S} {b : ℝ} (h : A.Tail x b f) (hd : f.Coincides e) :
    S.SameEnd (A.emitter e).life (A.emitter e).x b x := by
  obtain ⟨t, ht, hx⟩ := h
  obtain ⟨a, ha, hd⟩ := hd
  have ha' := inv_pos.mpr ha
  let u ρ := b - a⁻¹ * ρ
  have hu : Tendsto u (𝓝[>] 0) (𝓝[<] b) := by
    have hc : ContinuousWithinAt u (Ioi 0) 0 :=
      continuousWithinAt_const.sub (continuousWithinAt_const.mul continuousWithinAt_id)
    have hi : MapsTo u (Ioi 0) (Iio b) := fun _ hr => sub_lt_self b (mul_pos ha' hr)
    simpa only [u, mul_zero, sub_zero] using hc.tendsto_nhdsWithin hi
  have hv : Tendsto (fun ρ => t (u ρ)) (𝓝[>] 0) atTop := ht.comp hu
  refine ⟨a⁻¹, ha', ?_⟩
  filter_upwards [hu.eventually hx, hv.eventually hd, hv.eventually (Flight.clocks ha hd),
    hv.eventually (eventually_ge_atTop 0)] with ρ hx hd hc h0
  -- At this slice the remaining time on the emitter must be exactly ρ.
  have hr : ρ = e.life - e.r (t (u ρ)) :=
    mul_left_cancel₀ ha'.ne' ((sub_sub_cancel b _).symm.trans (hx.2.trans hc))
  change A.P.place (e.x (e.life - ρ)) = x (u ρ)
  conv_lhs => rw [hr, sub_sub_cancel]
  rw [hx.1, hd, Flight.x, e.τ_r h0]
  rfl

/-! ## The separated case: inherit the gap -/

/-- Clearance inherited in limit windows on the model. The snapshot
is based at `x`; here we evolve from `a` to `y` in its past. -/
theorem Scene.Snap.clear {s : Scene} {T : ℝ} {f : Flight s 0 T} {e : Flight s 0 0}
    {ρ : ℝ} {n : ℋ ℕ} {t : ℋ ℝ} {x : ℝ} {z : State} (q : s.Snap f.Z n t x z)
    (h : e.Echo) (hs : ∀ᶠ τ in atTop, ρ ≤ dist (f.bearing τ) (e.bearing τ))
    {a : ℝ} (y : ℝ) (hy : y ∈ Icc a x) :
    ρ ≤ dist (dflow s.g a y (flow s.g 0 x a z)) (dir (s.orb.p y)) := by
  rw [dflow, (q.segment (hy.1.trans hy.2)).flows.flow_change (q.segment hy.2).flows]
  have hf := f.bearing_limit (q.back hy.2 cv_const) q.pos (q.segment hy.2).flows.freq_pos
  refine ge_of_tendsto (hf.dist (h.bearing_cv q.late (cv_const (a := y)))) ?_
  exact ((tick_follows e.ok.hL q.late).atTop_add (cv_const (a := y))).eventually hs

namespace Run

variable {B : Basin} {S : ST} (r : Run B S)
variable (hg : Cyl.AwayGap (B.m.g .inner) B.p)
variable {T : ℝ} {e : Flight r.scene 0 0}

include hg

/-- Frequency exponent at least the marked one,
equal only for the coincident ray. -/
theorem sharp (h : e.Echo) (f : Flight r.scene 0 T) :
    ∃ b ∈ Ico r.scene.k r.scene.c, (b = r.scene.k → f.Coincides e) ∧
      Decays b (fun t => freq (f.Z t)) := by
  rcases f.dichotomy h with hd | ⟨ρ, hρ, hs⟩
  · exact ⟨_, ⟨le_rfl, r.ok.k_lt_c⟩, fun _ => hd, hd.decays h⟩
  -- Gain a strict rate from the gap.
  obtain ⟨u, hu, gap⟩ := hg
  obtain ⟨b, hkb, hb⟩ := exists_between (lt_min (a := r.scene.k) hu r.ok.k_lt_c)
  obtain ⟨hbu, hbc⟩ := lt_min_iff.mp hb
  refine ⟨b, ⟨hkb.le, hbc⟩, fun he => (hkb.ne' he).elim,
    r.ok.freq_upper f.stays ?_⟩
  -- Get strict decay over a fixed long step on all snapshots;
  -- that's all the record-value argument needs.
  obtain ⟨D, hD, gap⟩ := gap ρ hρ
  refine ⟨hbc, D, hD, ?_⟩
  intro n t x z q
  have ha := sub_le_self x hD.le
  have hg := gap _ _ _ (sub_sub_cancel x D).symm.le (B.segment (q.segment ha).symm)
  rw [← B.factor_eq, ← B.dflow_eq, sub_sub_cancel] at hg
  refine (mul_lt_mul_of_pos_right hbu hD).trans_le ?_
  apply neg_le_neg_iff.mp
  rw [← q.log_factor ha, ← neg_mul]
  exact hg (q.clear h hs)

/-! ## Test on singular rays -/

theorem ejection (h : e.Echo) {es : Emitters S} (heq : es.ray = r.anchor.emitter e) :
    r.P.Ejection es r.scene.c (r.scene.k / r.scene.c) := by
  intro a b x v ray ht
  obtain ⟨_, f, hf⟩ := r.anchor.tail ray.order ray.geodesic ray.lightlike ht
  obtain ⟨u, ⟨hku, huc⟩, hu, hd⟩ := r.sharp hg h f
  have hc := r.ok.hc
  refine ⟨u / r.scene.c,
    ⟨(div_le_div_iff_of_pos_right hc).mpr hku, ((div_lt_one hc).mpr huc).trans one_lt_two⟩,
    fun he => ?_, hf.lower ?_ ?_⟩
  · rw [heq]
    exact hf.same (hu ((div_left_inj' hc.ne').mp he))
  · rwa [div_mul_cancel₀ _ hc.ne']
  · rwa [div_mul_cancel₀ _ hc.ne']

end Run

end Tip

-- end internal

namespace Cyl

variable {m : Model} {p : Orbit} {M J : ℕ} {κ δ : ℝ}

/-- Like `LocalModel.generation`; the redshift gap on the model gives an
additional conclusion `Ejection` on each realization. -/
public theorem LocalModel.ejection (h : LocalModel m p M J κ δ)
    (hJ : 100 ≤ J) (hκ : κ ∈ Ioo 0 0.001) (hδ : δ ∈ Ioo 0 κ)
    (hg : AwayGap (m.g .inner) p) :
    ∃ R : Record, R.Good ∧ R.ν = Global.exponent (p.κ / m.c) ∧
      Function.Periodic R.F ((2 * m.c - p.κ) * m.L) ∧
      ∀ {Λ ε : ℝ} {l : Launch}, Tracks m l M J Λ ε →
      ∀ {s : ℝ}, 0 < s →
      ∀ {S : ST} {P : CollapsePatch S} {base : Set S},
      S.Regular 40 → P.early = EarlySlab.ofLaunch l s → P.early.Regular →
      P.Embedded base → P.Rooted base →
      ∃ es, P.Echoes base es m.c (κ - δ) (p.κ / m.c) ∧ R.Fits es ∧
        P.Ejection es m.c (p.κ / m.c) := /-impl-/ by
  let B : Tip.Basin := ⟨m, p, M, J, κ, δ, h, hJ, hκ, hδ⟩
  refine ⟨_, B.ok.pattern_good.recordGood, B.exponent, ?_, ?_⟩
  · simpa only [Tip.tick, Nat.cast_one, one_mul, neg_neg] using! (B.ok.pattern_good.recordEcho 1).neg
  intro Λ ε l hl s hs S P base hreg hpatch he hemb hr
  let r : Tip.Run B S := ⟨l, Λ, ε, hl, s, hs, hreg, P, base, hpatch, he, hemb, hr⟩
  obtain ⟨f, hf⟩ := r.anchor.ray
  obtain ⟨es, heq, he, hfit⟩ := r.generation hf
  exact ⟨es, he, hfit, r.ejection hg hf heq⟩

end Cyl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

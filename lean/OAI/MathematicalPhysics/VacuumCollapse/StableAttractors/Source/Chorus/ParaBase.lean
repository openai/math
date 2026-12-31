module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus.Scores
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageScale
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Ledger
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriodize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fld.SobPeriodicFldParam

/-!
# Field estimates for cusp para residuals

First implementation file.

* `Facet`: how we express the needed field bounds, on a neighborhood
  of the Fourier cube.
* `Heard` estimates (Bounds namespace): pointwise derivative bounds
  on the message, for shallow, deep or full schedules.
* `field_facet`: convert them into high spatial Sobolev estimates
  for `field`, by freeing slow variables first.
* Splitting schedules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology Cyl Wedge ER Torus Gauge

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {c : Config} {lab : Bool}

/-! ## Spatial Sobolev packaging -/

open scoped Real

variable [Axes P ι] {G : Gauge} {k : ℕ∞} {M : Mask ι} {s : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A symbol estimate with values in spatial Sobolev, identifying only
on a neighborhood of the Fourier cell. -/
def Facet (G : Gauge) (k : ℕ∞) (s : ℝ) (f : ℋ (P → X 3 → E)) (p : ℋ P) (cap : ℋ (ι → ℝ)) (a : ℋ ℝ)
    (M : Mask ι) : Prop :=
  ∃ u : ℋ (P → Fld 3 s E), G.Sym k u p cap a M ∧
    Ev (∀ᶠ q in 𝓝 p, ∀ x : X 3, ‖x‖ ≤ π + 1 → (u q).val x = f q x)

namespace Facet

variable {f : ℋ (P → X 3 → E)} {p : ℋ P} {cap : ℋ (ι → ℝ)} {a : ℋ ℝ}

omit [NormedSpace ℝ E] in
lemma roll_eq {f : X 3 → E} (h : ∀ y, 2 < ‖y‖ → f y = 0)
    {x : X 3} (hx : ‖x‖ ≤ π + 1) : roll f x = f x := by
  unfold roll; rw [tsum_eq_single 0]
  · simp
  intro k hk
  have hn := norm_sub_le (x + step k) x; rw [add_sub_cancel_left] at hn
  exact h _ (by linarith [norm_step_ge hk, Real.pi_gt_three])

/-- For periodic fields, even with agreement everywhere. -/
lemma of_periodic [Finite ι] [FiniteDimensional ℝ E] {l : ℕ}
    (hl : 1.5 < (l : ℝ)) (hs : s ≤ l)
    (hf : ∀ x : ℋ (X 3), G.Sym (k + l) (fun z => f z.1 z.2)
      (p, x) (Sum.elim cap 1) a M.left)
    (hp : Ev (∀ᶠ q in 𝓝 p, Per (f q))) :
    ∃ u : ℋ (P → Fld 3 s E), G.Sym k u p cap a M ∧ Ev (∀ᶠ q in 𝓝 p, (u q).val = f q) := by
  refine ⟨fun q => Fld.bundle s (f q), Fld.sym_bundle (by push_cast; linarith only [hl]) hs hf hp, ?_⟩
  have hr : Ev (∀ x, CAt l (fun z => f z.1 z.2) (p, x)) :=
    Ev.forall_iff.mpr fun x => (hf x).uc _ le_add_self
  -- Check regularity over one closed cell (or a ball) first, as in FldParam.
  evt [hr, hp] with h e
  have hc : ∀ᶠ q in 𝓝 p, ∀ x ∈ Metric.closedBall (0 : X 3) π, CAt l (fun z => f z.1 z.2) (q, x) :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun x _ => (h x).ev_nat
  filter_upwards [hc, e.eventually_nhds] with q hc e
  refine Fld.val_bundle (Fld.has_slice (f := fun z => f z.1 z.2) (p := q) hs ?_ e.self_of_nhds)
  intro y
  obtain ⟨j, hj⟩ := (existsUnique_cube y).exists
  refine ((hc _ (cube_subset_ball _ hj)).chain (f := fun z => (z.1, z.2 + step j))
    (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const))).congr ?_
  exact (continuousAt_fst.eventually e).mono fun z hz => (hz _ j).symm

/-- For supported fields, by rolling; support assumption ensures agreement
on our working neighborhood of the cube. -/
lemma of_support [Finite ι] [FiniteDimensional ℝ E] {l : ℕ}
    (hl : 1.5 < (l : ℝ)) (hs : s ≤ l)
    (hf : ∀ x : ℋ (X 3), Ev (‖x‖ ≤ π) → G.Sym (k + l) (fun z => f z.1 z.2)
      (p, x) (Sum.elim cap 1) a M.left)
    (hp : Ev (∀ᶠ q in 𝓝 p, ∀ x, 2 < ‖x‖ → f q x = 0)) :
    Facet G k s f p cap a M := by
  have ht (x : ℋ (X 3)) : G.Sym (k + l) (fun z => roll (f z.1) z.2)
      (p, x) (Sum.elim cap 1) a M.left := by
    obtain ⟨j, hj⟩ := Ev.exists_iff.mp (Ev.all (existsUnique_cube x).exists)
    have hn := hj.mono fun h => norm_le_of_mem_cube h
    have hh : G.Sym (k + l) (fun z => f z.1 z.2)
        ((p, x) + (0, step j)) (Sum.elim cap 1) a M.left := by
      simp only [Prod.mk_add_mk, add_zero]; exact hf _ hn
    refine hh.translate.congr ?_
    evt [hp, hn] with a b
    filter_upwards [continuousAt_fst.eventually a,
      (continuousAt_snd.add continuousAt_const).norm.eventually
        (ge_mem_nhds (lt_add_of_le_of_pos b zero_lt_one))]
      with z hz he
    simpa using (per_roll _ z.2 j).symm.trans (roll_eq hz he)
  obtain ⟨u, hu, e⟩ := of_periodic (f := fun q => roll (f q)) hl hs ht
    (Ev.all (Eventually.of_forall fun _ => per_roll _))
  refine ⟨u, hu, ?_⟩
  evt [e, hp] with e h
  filter_upwards [e, h] with q e h x hx using (congrFun e x).trans (roll_eq h hx)

end Facet

/-! ## Free slow variables -/

lemma drift_snd {κ : Type} [Axes E κ] [Fintype κ] {z : ℋ (P × E)} {cap : ℋ (ι → ℝ)} :
    G.Drift k Prod.snd z (Sum.elim cap 1) 1 M.left := by
  exact Drift.of_coord fun i => Drift.coord_self (Sum.inr i) (by simpa using Dom.refl)

/-- Message size at bounded positions through order `k`, for node words. -/
def Heard (G : Gauge) (k : ℕ∞) (L : ℋ ℝ) (b : ℋ (P → Chorus c))
    (p : ℋ P) (t : ℋ ℝ) (cap : ℋ (ι → ℝ)) (S : ℋ ℝ) (M : Mask ι) : Prop :=
  ∀ y : ℋ (X 3), G.Dom y 1 → ∀ n : Node c,
    G.Sym k (fun q => message c (b q.1.1).v L (b q.1.1).profiles n.word q.1.2 q.2)
      ((p, t), y) (Sum.elim (Sum.elim cap 1) 1) S M.left.left

/-- Only allow indices with depth at most `μ`. The depth used for
classification is frozen at the given parameter and time. -/
structure Deep (b : ℋ (P → Chorus c)) (L : ℋ ℝ) (p : ℋ P) (t μ : ℋ ℝ) : Prop where
  pos : Ev (0 < μ)
  small : Ev (μ ≤ 1)
  van : Ev (∀ q : P, ∀ n : ℤ, ¬ depth (b p).v (n * L) t ≤ μ → (b q).profiles n = 0)

/-- Complementary restriction. -/
structure Shallow (b : ℋ (P → Chorus c)) (L : ℋ ℝ) (p : ℋ P) (t μ : ℋ ℝ) : Prop where
  pos : Ev (0 < μ)
  van : Ev (∀ q : P, ∀ n : ℤ, ¬ μ < depth (b p).v (n * L) t → (b q).profiles n = 0)

omit [Axes P ι] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Can split into deep and shallow schedules. -/
lemma Bounds.separate {μ : ℋ ℝ} (b : ℋ (P → Chorus c)) (L : ℋ ℝ) (p : ℋ P) (t : ℋ ℝ)
    (hp : Ev (0 < μ)) (hs : Ev (μ ≤ 1)) :
    ∃ I : ℋ (Set ℤ), Deep (fun q => mute I (b q)) L p t μ ∧
      Shallow (fun q => mute Iᶜ (b q)) L p t μ := by
  let I : ℋ (Set ℤ) := {n | depth (b p).v (n * L) t ≤ μ}
  refine ⟨I, ⟨hp, hs, ?_⟩, hp, ?_⟩
  · evt []; intro q n h; exact indicator_of_notMem (show n ∉ I from h) _
  · evt []; intro q n h; exact indicator_of_notMem (show n ∉ Iᶜ from fun e => e (not_lt.mp h)) _

private lemma deep_power {μ d i j : ℋ ℝ} (hm : Ev (μ ≤ 1))
    (hd : Ev (0 < d)) (hle : Ev (d ≤ μ)) (hij : Ev (0 ≤ i ∧ j ≤ i)) :
    G.Dom (d ^ i) (μ ^ j) := by
  apply Dom.of_le
  evt [hd, hle, hm, hij] with hp h hm e
  have hμ := hp.trans_le h
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp _),
    abs_of_pos (Real.rpow_pos_of_pos hμ _)]
  exact (Real.rpow_le_rpow hp.le h e.1).trans (Real.rpow_le_rpow_of_exponent_ge hμ hm e.2)

namespace Bounds
open scoped Dominance

variable {b : ℋ (P → Chorus c)} {L : ℋ ℝ} {p : ℋ P} {t : ℋ ℝ}
  {B : ℋ (Set (X 3))} {cap : ℋ (ι → ℝ)} {a S S' : ℋ ℝ}
  (h : Bounds G lab L b p t B cap M a S)
include h

/-- Passing to spatial Sobolev spends `l` derivatives — but not of slots
or center metric, since we work on the space with those variables free. -/
lemma test_facet [Fintype ι] {l : ℕ}
    (hl : 1.5 < (l : ℝ)) (hs : s ≤ l)
    (hh : Heard G (k + l) L b p t cap S' M) :
    Facet G k s (fun q => test lab L (b q.1.1) q.1.2 q.2) ((p, t), knobs (b p) t)
      (Sum.elim (Sum.elim cap 1) 1) S' M.left.left := by
  refine Facet.of_support hl hs ?_ ?_
  · intro x hx
    have hz : G.Sym (k + l) Prod.snd ((p, t), knobs (b p) t)
        (Sum.elim (Sum.elim cap 1) 1) 1 M.left.left :=
      drift_snd.sym (h.metric.val.prodMk h.slots.val)
    have hv := hz.extra x 1
    have safe := h.pose.prod (Safe.of_compact (isCompact_closedBall 0 π)
      (show Ev (x ∈ Metric.closedBall 0 π) by simpa))
    have hy := (hv.snd.fst.fst.drift.prodMk drift_snd).smooth
      (g := Function.uncurry (seat lab)) (fun y h => seat_reg h.1 _) safe
    exact sym_mix_cut h.pose h.temporal hv.fst hv.snd hy.drift fun _ n =>
      (((hh _ hy.val n).insert (knobs (b p) t) 1).insert x 1).graph hy.drift.fits_one
  evt [h.pose.mem] with hp
  have e : ∀ᶠ q in 𝓝 ((p, t), knobs (b p) t), q.2.2.pose.Valid :=
    continuousAt_snd.snd.fst.fst.eventually hp.eventually
  exact e.mono fun q h x hx => test_support _ _ _ h hx

/-- Now we can substitute even very rough slow variables. -/
lemma field_facet [Fintype ι] {l : ℕ}
    (hl : 1.5 < (l : ℝ)) (hs : s ≤ l) (hk : k ≤ 5 * c.D)
    (hh : Heard G (k + l) L b p t cap S' M) :
    Facet G k s (fun q x => (b q.1).field lab L (X.cons q.2 x)) (p, t)
      (Sum.elim cap 1) (a * S') M.left := by
  obtain ⟨u, hu, e⟩ := h.test_facet hl hs hh
  have hz := (h.metric.prodMk h.slots).lower hk
  refine ⟨_, (h.amp.lower hk).smul (hu.graph hz.drift.fits_one), ?_⟩
  evt [e, hz.uc.continuous] with e z
  filter_upwards [(continuousAt_id.prodMk z).eventually e] with q hq x hx
  rw [field_test, Fld.smul_apply]; congr 1; exact hq x hx

/-! ## Getting the message estimates -/

lemma stage : StageLevel G c (b p).v L B := by
  refine ⟨⟨h.score.mono Score.good, h.rate.val, ?_⟩, h.score.mono Score.clock, ?_, h.tight, h.size, ?_⟩
  · have e : Ev (1 ≤ (b p).v.κ * (c.r + 3)) := h.score.mono fun g => by
      rw [← g.good.κs]
      exact mul_le_mul_of_nonneg_left (by linarith only [(abs_lt.mp g.close).2]) g.good.pos.le
    dominance only [e]
  · dominance only [h.score.mono Score.clock, h.clock]
  · intro x hx
    have ne : Ev (‖x‖ ≠ 0) := by
      evt [h.tight, hx] with g i
      intro h
      apply norm_eq_zero.mp at h
      exact g.offAxis _ i (by simp [h])
    dominance only [ne, h.off x hx]

lemma room : 10000000 ≤ c.D ∧ 900000 * c.D ≤ c.r ∧ 10 ^ 11 ≤ c.α * c.D :=
  Ev.const_iff.mp (h.score.mono Score.room)

lemma m_lo : Ev ((c.r : ℝ) - 3 ≤ m (b p).v) := by
  evt [h.score] with g
  linarith only [(abs_lt.mp g.close).1, g.good.m_bounds.1]

private lemma exp_limited (w : Word) (k : ℕ) :
    ordinary.Dom (m (b p).v + w.gain (b p).v - k) 1 :=
  (h.stage.m_limited.add (h.stage.gain_limited w)).sub (Dom.const _)

section
open scoped Price

variable [Fintype ι] {w : Word} {y : ℋ (X 3)} {k : ℕ}

/-- General criterion for size `S'`. Depth estimate needed on an
arbitrary band `C` outside of which profiles vanish. Also need a condition
`hf` at the center (word exponent above order, or past-only schedule). -/
lemma reception (hy : G.Dom y 1)
    (hk : k ≤ 2 * c.r + 10000) (hw : w.Small c)
    (hf : Ev ((k : ℝ) < m (b p).v + w.gain (b p).v) ∨
      Ev (∃ j, ∀ q : P, ∀ n : ℤ, j ≤ n → (b q).profiles n = 0))
    (C : ℋ (ℝ → Prop))
    (hc : Ev (∀ q : P, ∀ n : ℤ, ¬ C (depth (b p).v (n * L) t) → (b q).profiles n = 0))
    (hd : ∀ d : ℋ ℝ, Ev (0 < d) → G.Dom d 1 → Ev (C d) →
      G.Dom (S * d ^ (m (b p).v + w.gain (b p).v - k)) S') :
    G.Sym k (fun q => message c (b q.1.1).v L (b q.1.1).profiles w q.1.2 q.2)
      ((p, t), y) (Sum.elim (Sum.elim cap 1) 1) S' M.left.left := by
  have hl : (k : ℕ∞) + w.need c ≤ 3 * c.r := by
    unfold Word.need Config.moments; norm_cast; price only [hw.2, h.room, hk]
  refine sym_message_depth (S := S) (p := ((p, t), y)) (w := w) (t := fun q => q.1.2)
    (x := Prod.snd) (v := fun q => (b q.1.1).v) (φ := fun q => (b q.1.1).profiles)
    h.stage ?_ ?_ ?_ ?_ ?_ ?_ (drift_snd.sym hy) ?_
  · intro _
    refine hf.imp_right fun e => ?_
    evt [e] with he; obtain ⟨j, hj⟩ := he
    exact ⟨j, Eventually.of_forall fun _ => hj _⟩
  · intro n hn
    by_cases hC : Ev (C (depth (b p).v (n * L) t))
    · exact .inr (hd _ (Ev.all (Real.exp_pos _)) (h.stage.depth_dom hn (Ev.all rfl) hy) hC)
    left
    evt [hc, Ev.not_iff.mpr hC] with h e
    exact Eventually.of_forall fun _ => h _ _ e
  · evt [h.score] with g
    exact (g.cue.lower hl).comp (p' := ((p, t), y)) (f := fun q => q.1.1) contDiffAt_fst.fst
  · evt [h.support] with e
    exact (continuousAt_fst : ContinuousAt Prod.fst ((p, t), y)).fst.eventually e
  · exact ((h.rate.lower (le_self_add.trans hl)).extra t 1).extra y 1
  · exact (drift_snd (z := (p, t)) (cap := cap) (G := G) (k := k) (M := M)).extra y 1
  · intro i y'; exact (((h.profile i y').lower hl).insert t 1).insert y 1

open Radio

/-- Full schedule. -/
lemma heard (hk : k + 4 ≤ c.r) : Heard G k L b p t cap S M := by
  intro y hy n
  have hlo : Ev ((k : ℝ) < m (b p).v + n.word.gain (b p).v) := by
    evt [h.m_lo, h.score] with e g
    price only [e, hk, n.gain_nonneg g.good]
  refine h.reception hy (by omega) n.small (Or.inl hlo) (fun _ => True)
    (Ev.all (fun _ _ e => (e trivial).elim)) (fun d hd hd₁ _ => ?_)
  simpa only [mul_one] using
    (power_small hd hd₁ (h.exp_limited n.word k)
      (Or.inl (hlo.mono fun g => sub_nonneg.mpr g.le))).mul_left S

variable {μ : ℋ ℝ}

/-- Shallow schedules: get very high regularity. The center condition
holds because only pulses up to a finite index can be shallow. -/
lemma heard_shallow (hb : Shallow b L p t μ) (hk : k ≤ 2 * c.r + 2000) :
    Heard G k L b p t cap (S * μ ^ (-(c.r : ℝ) - 3000)) M := by
  intro y hy n
  refine h.reception hy (by omega) n.small (Or.inr ?_) (fun d => μ < d) hb.van
    fun d hd hd₁ hle => ?_
  · evt [h.score, hb.pos, hb.van] with g hμ hv
    obtain ⟨j, hj⟩ := exists_int_gt ((t - Real.log μ / (b p).v.κ) / L)
    refine ⟨j, fun q n hn => hv _ _ (not_lt.mpr ((Real.le_log_iff_exp_le hμ).mp ?_))⟩
    rw [mul_comm, ← le_div_iff₀ g.good.pos, sub_le_comm, ← div_le_iff₀ g.clock]
    exact hj.le.trans (by exact_mod_cast hn)
  refine Dom.mul_left ((power_anti hd hd₁ (h.exp_limited n.word k)
    (Dom.const (-(c.r : ℝ) - 3000)) ?_).trans ?_) _
  · evt [h.m_lo, h.score] with e g
    price only [hk, e, n.gain_nonneg g.good]
  dominance only [hb.pos, hd, hle]

variable (hb : Deep b L p t μ)
include hb

/-- Deep schedules. Also needed on its own, for all small words,
in the deep-case suppression argument of ParaQuiet. -/
lemma receive_deep (hy : G.Dom y 1)
    (hk : k ≤ 1000000) (hw : w.Small c) {r : ℝ}
    (hr : r ≤ c.r - (k : ℝ) - 3) :
    G.Sym k (fun q => message c (b q.1.1).v L (b q.1.1).profiles w q.1.2 q.2)
      ((p, t), y) (Sum.elim (Sum.elim cap 1) 1)
      (S * μ ^ r * μ ^ (w.gain (b p).v)) M.left.left := by
  have hf : Ev ((k : ℝ) < m (b p).v + w.gain (b p).v) := by
    evt [h.score, h.m_lo] with g e
    price only [hk, e, w.gain_lower g.good, hw.2, h.room]
  refine h.reception hy (by price only [h.room, hk]) hw (Or.inl hf)
    (fun d => d ≤ μ) hb.van fun d hd _ hle => ?_
  simp only [mul_assoc]
  refine Dom.mul_left ((deep_power (j := r + w.gain (b p).v)
    hb.small hd hle ?_).congr_right ?_) _
  · evt [hf, h.m_lo] with hf e
    exact ⟨sub_nonneg.mpr hf.le, by linarith only [hr, e]⟩
  · exact hb.pos.mono fun hp => Real.rpow_add hp _ _

/-- Size used later for para-minus-true estimates. -/
lemma heard_deep (hk : k ≤ 5000) :
    Heard G k L b p t cap (S * μ ^ ((c.r : ℝ) - 10000)) M := by
  intro y hy n
  refine (h.receive_deep hb hy (by omega) n.small
    (r := (c.r : ℝ) - 10000) (by price only [hk])).mono ?_
  have hμ : G.Dom μ 1 := by dominance only [hb.pos, hb.small]
  simpa only [mul_one] using (power_small hb.pos hμ (h.stage.gain_limited n.word)
    (.inl (h.score.mono fun g => n.gain_nonneg g.good))).mul_left (S * μ ^ ((c.r : ℝ) - 10000))

omit [Fintype ι] in
/-- In the deep case we can localize to within order `μ^(α/4)`
of the focus. Outside, deep indices are excluded from the audience, so
our wave vanishes; even in germ by upper semicontinuity of the audience. -/
lemma silence (hfar : ¬ G.Dom (y - focus) (μ ^ (c.α / 4))) :
    Ev ((fun q : P × X 4 => (b q.1).song L q.2) =ᶠ[𝓝 (p, X.cons t y)] (fun _ => 0)) := by
  have he : Ev (y ≠ focus) := Ev.not_iff.mpr fun e =>
    hfar (Dom.zero.congr (e.mono fun h => (sub_eq_zero.mpr h).symm))
  have hm : Ev (∀ n ∈ audience B (b p).v L t y, ¬ depth (b p).v (n * L) t ≤ μ) := by
    refine Ev.forall_iff.mpr fun n => Ev.imp_iff.mpr fun hn => Ev.not_iff.mpr fun hle => ?_
    refine hfar (Dom.pi fun i => (h.stage.displacement hn (Ev.all rfl) i).trans
      (deep_power hb.small (Ev.all (Real.exp_pos _)) hle ?_))
    evt [h.score] with g
    price only [c.α_pos, (g.good.wt_range i).1]

  evt [he, hm, hb.van, h.score, h.tight, h.support] with he hm van g ht hs
  have hc : Tendsto (fun q : P × X 4 => ((b q.1).v, L, q.2 0, X.tail q.2))
      (𝓝 (p, X.cons t y)) (𝓝 ((b p).v, L, t, y)) := by
    have hz : ContinuousAt Prod.fst (p, X.cons t y) := continuousAt_fst
    have hx : ContinuousAt (fun q : P × X 4 => (L, q.2 0, X.tail q.2)) (p, X.cons t y) := by
      fun_prop
    simpa [ContinuousAt] using (Tendsto.comp g.rate.continuousAt hz).prodMk_nhds hx
  filter_upwards [hc.eventually (ht.audience_upper g.good g.clock he),
    (continuousAt_fst : ContinuousAt Prod.fst (p, X.cons t y)).eventually hs] with q ha hs
  unfold song
  rw [cusp_eq_zero, smul_zero]
  intro n hn
  have ho := ha (hs n hn)
  rw [van _ n (hm n ho)] at hn
  simp at hn

end

end Bounds

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus

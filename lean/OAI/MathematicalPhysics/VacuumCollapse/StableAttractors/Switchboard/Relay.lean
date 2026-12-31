module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Design
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorBisector
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Calculus.ImplicitContDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCausal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSkyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCentralAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows

/-!
# Contact relays ([V] I6.3)

Build contact ladders and refine them so *only* their intended
contacts (and self-contacts) remain, including across period boundaries.
First add contact a→b with b occupying the intended sending event;
a small adjustment lets us ensure b doesn't have the intended
sending direction. Now install the final sender at c by solving for
the event: advance a short time from b, then shoot backward from an
unknown event, in *exactly* the intended direction. The hit-point
map over zero duration is identity, so the unknown event is an
implicit function of the short time (`two_leg`); and its tangent
is a sum of distinct null directions, hence b and c chronological.
Make this adjustment small enough for the endpoint design to persist.
This gives `addMiddle`. After tightening by tiling, perturb the
triples independently, avoiding unwanted contacts (`refineWires`).
Also `Base.coat`, to be used after transmission: perturb directions
for past-label distinction. Same countable avoidance lemma
(`independent`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard

set_option autoImplicit false
set_option synthInstance.maxSize 512

public section
noncomputable section

open Set Filter Topology
open scoped Accelerate FastAdditive

open Kernel Cyl

/-! ### Moving detectors and avoiding coincidences -/

variable {d e : X 3}

/-- Move a detector by bisector transport. -/
@[expose] def bend (f : Detector) (e : X 3) : Detector :=
  (e, (Mat.bisector f.d e).mv f.b, (Mat.bisector f.d e).mv f.c)

variable {f : Detector}

lemma bend_good (hf : f.Good) (he : e ∈ shell 3) : (bend f e).Good := by
  have len : len f.d = len e := (len_of_mem_shell hf.d).trans (len_of_mem_shell he).symm
  have h {v} (hv : f.d ⬝ᵥ v = 0) : e ⬝ᵥ (Mat.bisector f.d e).mv v = 0 := by
    simpa only [Mat.bisector_mv len] using (Mat.bisector_dot f.d e f.d v).trans hv
  have unit {v} (hv : v ∈ shell 3) : (Mat.bisector f.d e).mv v ∈ shell 3 := by
    rw [mem_shell_iff_dot, Mat.bisector_dot]
    exact dot_of_mem_shell hv
  exact ⟨he, unit hf.b, unit hf.c, h hf.db, h hf.dc, (Mat.bisector_dot _ _ _ _).trans hf.bc⟩

lemma cv_bend (hf : f.Good) {z : ℋ (X 3)} (hz : Cv z f.d) : Cv (bend f z) f := by
  have nd := ne_zero_of_mem_shell hf.d
  have nd' : f.d + f.d ≠ 0 := fun h => nd (neg_eq_self.mp (neg_eq_iff_add_eq_zero.mpr h))
  have h : Cv (Mat.bisector f.d z) (Mat.bisector f.d f.d) :=
    Cv.post (cv_const.prodMk_nhds hz) (Mat.bisector_smooth nd nd').continuousAt
  have v (x : X 3) : Cv ((Mat.bisector f.d z).mv x) x := by
    simpa only [Mat.bisector_self, Mat.one_mv] using!
      Cv.post (h.prodMk_nhds (cv_const (a := x))) Mat.smooth_mv.continuous.continuousAt
  exact hz.prodMk_nhds ((v _).prodMk_nhds (v _))

variable {p q : Tap}

@[expose] def Tap.aim (p : Tap) (e : X 3) : Tap := (p.1, bend p.2 e)

lemma cv_aim (hp : p.2.Good) {z : ℋ (X 3)} (hz : Cv z p.2.d) : Cv (p.aim z) p :=
  cv_const.prodMk_nhds (cv_bend hp hz)

lemma sky_avoid (hd : d ∈ shell 3) {A : Set (X 3)} (hA : A.Countable)
    {ε : ℝ} (hε : 0 < ε) : ∃ e ∈ shell 3, dist d e < ε ∧ e ∉ A := by
  by_contra! h
  have hn : d ≠ -d := Ne.symm (mt neg_eq_self.mp (ne_zero_of_mem_shell hd))
  have hp := lt_min hε (dist_pos.mpr hn)
  apply hp.not_ge
  rw [← Cardinal.Real.Ioo_countable_iff]
  apply (hA.image (dist d)).mono
  intro r hr
  obtain ⟨hrε, hrn⟩ := lt_min_iff.mp hr.2
  have hr' : r ∈ Icc (dist d d) (dist d (-d)) := ⟨by rw [dist_self]; exact hr.1.le, hrn.le⟩
  obtain ⟨e, he, rfl⟩ :=
    (isPathConnected_shell (by decide)).isConnected.isPreconnected.intermediate_value
      hd (neg_mem_shell.mpr hd) (f := dist d) (by fun_prop) hr'
  exact ⟨e, h e he hrε, rfl⟩

lemma cv_of_dist_lt {E : Type} [MetricSpace E] {x : E} {y z : ℋ E} {ε : ℋ ℝ}
    (hy : Cv y x) (h : Ev (dist y z < ε)) (hε : Cv ε 0) : Cv z x :=
  hy.congr_dist (squeeze_zero' (Ev.all dist_nonneg) (h.mono fun h => h.le) hε)

variable {I : Type}

section
variable [Countable I] {K : Type} [Countable K] (bad : I → I → K → X 3 → X 3 → Prop)
variable (uniq : ∀ i j k, i ≠ j →
  ∀ a ∈ shell 3, ∀ b ∈ shell 3, ∀ c ∈ shell 3, ∀ d ∈ shell 3,
    bad i j k a b → bad i j k c d → (a = c ↔ b = d))

include uniq

private lemma independent_aux {d : I → X 3} (hd : ∀ i, d i ∈ shell 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z : I → X 3, (∀ i, z i ∈ shell 3 ∧ dist (d i) (z i) < ε) ∧
      ∀ i j, i ≠ j → ∀ k, ¬ bad i j k (z i) (z j) := by
  let C i := {a // a ∈ shell 3 ∧ dist (d i) a < ε}
  let r : I → I → Prop := WellOrderingRel
  have step (i) (z : ∀ j, r j i → C j) :
      ∃ a : C i, ∀ j (h : r j i) k, ¬ bad i j k a (z j h) ∧ ¬ bad j i k (z j h) a := by
    have count : (⋃ (j : I) (h : r j i) (k : K),
        {a ∈ shell 3 | bad i j k a (z j h)} ∪ {a ∈ shell 3 | bad j i k (z j h) a}).Countable := by
      refine countable_iUnion fun j => countable_iUnion fun h => countable_iUnion fun k => ?_
      have ne : j ≠ i := ne_of_irrefl h
      have m := (z j h).2.1
      apply Set.Countable.union <;> apply Set.Subsingleton.countable <;> intro a ha b hb
      · exact (uniq _ _ _ ne.symm _ ha.1 _ m _ hb.1 _ m ha.2 hb.2).mpr rfl
      · exact (uniq _ _ _ ne _ m _ ha.1 _ m _ hb.1 ha.2 hb.2).mp rfl
    obtain ⟨a, ha, hda, h⟩ := sky_avoid (hd i) count hε
    refine ⟨⟨a, ha, hda⟩, ?_⟩
    simpa only [mem_iUnion, mem_union, mem_ofPred_eq, ha, true_and, not_exists, not_or] using h
  choose next ok using step
  have wf : WellFounded r := inferInstance
  let z := wf.fix next
  have link i j (h : r j i) k : ¬ bad i j k (z i) (z j) ∧ ¬ bad j i k (z j) (z i) := by
    rw [show z i = _ from wf.fix_eq next i]
    exact ok i _ j h k
  refine ⟨_, fun i => (z i).2, ?_⟩
  intro i j ne k
  rcases trichotomous (r := r) i j with lt | eq | lt
  · exact (link _ _ lt k).2
  · exact (ne eq).elim
  · exact (link _ _ lt k).1

/-- Perturb each sky parameter independently, avoiding all pairwise
coincidences prescribed by countably many partial bijections. -/
lemma independent {d : I → X 3} (hd : ∀ i, d i ∈ shell 3) :
    ∃ z : ℋ (I → X 3), (∀ i, Cv (z i) (d i)) ∧
      Ev (∀ i, z i ∈ shell 3) ∧ Ev (∀ i j, i ≠ j → ∀ k, ¬ bad i j k (z i) (z j)) := by
  obtain ⟨ε, hε, pos⟩ := exists_pos_cv_zero
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp
    (pos.mono fun h => independent_aux bad uniq hd h)
  exact ⟨z, fun i => cv_of_dist_lt cv_const (hz.mono fun h => (h.1 i).2) hε,
    hz.mono (fun h i => (h.1 i).1),
    hz.mono And.right⟩

end

variable {c : Source.Config} [c.Ready] {s : Station c} {R : ℝ}
variable {x y : X 4}

/-! ### Sky contact maps -/

@[expose] def bounce (s : Station c) (x y : X 4) := Cone.contact s.G x y

namespace Base
variable (hs : Base s R)
include hs

lemma ping (hx : x ∈ tube R) (hy : y ∈ tube R) (h : Before s x y)
    (hd : d ∈ shell 3) (he : e ∈ shell 3) :
    s.Contact (x, d) (y, e) ↔ bounce s x y d = e := by
  simpa only [ang_of_mem hd, ang_of_mem he] using!
    hs.lobby.contact_ch (p := (x, d)) (q := (y, e)) hs.good hx
      (ne_zero_of_mem_shell hd) hy (ne_zero_of_mem_shell he) h

omit [c.Ready] in
lemma bij (hx : x ∈ tube R) (hy : y ∈ tube R) (h : Before s x y) :
    BijOn (bounce s x y) (shell 3) (shell 3) :=
  hs.lobby.cone.bijOn_contact hx hy h

omit [c.Ready] in
lemma cont_bounce (hx : x ∈ tube R) (hy : y ∈ tube R) (h : Before s x y)
    (hd : d ∈ shell 3) : ContinuousAt (bounce s x y) d :=
  ((hs.lobby.cone.reg_meeting hx hy h hd).continuousAt.comp
    (f := fun z => (x, y, z))
    (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))).snd

omit [c.Ready] in
lemma reply (hx : x ∈ tube R) (hy : y ∈ tube R) (h : Before s x y)
    (hd : d ∈ shell 3) {w : ℋ (X 3)}
    (hw : Cv w (bounce s x y d)) (mw : Ev (w ∈ shell 3)) :
    ∃ z : ℋ (X 3), Cv z d ∧ Ev (z ∈ shell 3 ∧ bounce s x y z = w) := by
  have b := hs.bij hx hy h
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp (mw.mono fun h => b.surjOn h)
  obtain ⟨a, ha, cv⟩ := exists_cv_mem (isCompact_shell 3) (hz.mono And.left)
  have cf : Cv (bounce s x y z) (bounce s x y a) :=
    (hs.cont_bounce hx hy h ha).tendsto.comp cv
  have eq := b.injOn ha hd (tendsto_nhds_unique
    (cf.congr' (hz.mono And.right)) hw)
  exact ⟨z, eq ▸ cv, hz⟩

/-- Insert b at the sending event as a contact partner for p, but b
doesn't have the desired sending direction. -/
private def Bridge (s : Station c) (R : ℝ) (p q b : Tap) : Prop :=
  Placed s R b ∧ b.1 = q.1 ∧ b.2.d ≠ q.2.d ∧
    s.Contact p.port b.port ∧ ¬ s.Contact p.port q.port

private lemma bridge_aux (hp : Placed s R p) (hq : Placed s R q)
    (h : Before s p.1 q.1) :
    ∃ u b : ℋ Tap, Cv u p ∧ Ev u.2.Good ∧ Ev (Bridge s R u q b) := by
  have hd := hp.good.d
  have mw := (hs.bij hp.mem hq.mem h).mapsTo hd
  have cf := (hs.lobby.ordinary_cofinite hs.good hq.ordinary.1.rad).countable.insert q.2.d
  obtain ⟨ε, hε, pos⟩ := exists_pos_cv_zero
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp (pos.mono fun h => sky_avoid mw cf h)
  obtain ⟨z, hz, hb⟩ := hs.reply hp.mem hq.mem h hd
    (cv_of_dist_lt cv_const (hw.mono fun h => h.2.1) hε) (hw.mono fun h => h.1)
  refine ⟨p.aim z, q.aim w, cv_aim hp.good hz,
    hb.mono (fun h => bend_good hp.good h.1), ?_⟩
  evt [hw, hb]
  have ord : s.Ordinary R (q.1, w) := by
    by_contra hn; exact hw.2.2 (.inr ⟨hw.1, hn⟩)
  have ne : w ≠ q.2.d := fun e => hw.2.2 (.inl e)
  refine ⟨⟨bend_good hq.good hw.1, ord, hq.start, hq.stop, hq.room⟩, rfl, ne,
    (hs.ping hp.mem hq.mem h hb.1 hw.1).mpr hb.2, ?_⟩
  intro eq
  exact ne (hb.2.symm.trans ((hs.ping hp.mem hq.mem h hb.1 hq.good.d).mp eq))

omit hs [c.Ready] in
lemma edge_before [Fintype I] {p q : I → Tap} {g : I → ℝ}
    (h : Edges s R p q g) (i : I) : Before s (p i).1 (q i).1 :=
  ((h.clean i i).compare id).before (h.early i)

private lemma bridge [Fintype I] {p q : I → Tap} {g : I → ℝ}
    (h : Edges s R p q g) :
    ∃ u b : I → Tap, Edges s R u q g ∧ ∀ i, Bridge s R (u i) (q i) (b i) := by
  choose u b hu mu bu using fun i =>
    hs.bridge_aux (h.receivers.placed i) (h.senders.placed i) (edge_before h i)
  have heu := hs.persist_edges h (u := fun i => u i) (v := q) hu
    (fun _ => cv_const) mu (fun i => Ev.all (h.senders.placed i).good)
  obtain ⟨_, h1, h2⟩ := (heu.and (Ev.forall_finite.mpr bu)).exists
  exact ⟨_, _, h1, h2⟩

end Base

/-! ### A double short leg -/

private lemma implicit_leg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ × E → E} {x v : E}
    (reg : ContDiffAt ℝ 1 F (0, x))
    (dy : HasFDerivAt (fun y => F (0, y)) (.id ℝ E) x)
    (dt : HasDerivAt (fun t => F (t, x)) (-v) 0) :
    ∃ y : ℝ → E, y 0 = x ∧ ContDiffAt ℝ 1 y 0 ∧ HasDerivAt y v 0 ∧
      ∀ᶠ t in 𝓝 0, F (t, y t) = F (0, x) := by
  have der := (reg.differentiableAt (by decide)).hasFDerivAt
  have hy : (fderiv ℝ F (0, x)) ∘L .inr ℝ ℝ E = .id ℝ E :=
    (der.comp x (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt).unique dy
  have hi : ((fderiv ℝ F (0, x)) ∘L .inr ℝ ℝ E).IsInvertible := by
    rw [hy]
    exact ⟨ContinuousLinearEquiv.refl _ _, rfl⟩
  refine ⟨_, reg.implicitFunction_apply_self (by decide) hi,
    reg.contDiffAt_implicitFunction (by decide) hi, ?_,
    reg.eventually_apply_implicitFunction (by decide) hi⟩
  have ha : HasDerivAt (fun t : ℝ => (t, x)) (1, 0) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const x _)).hasDerivAt
  have ht : fderiv ℝ F (0, x) (1, 0) = -v := (der.comp_hasDerivAt 0 ha).unique dt
  simpa only [neg_apply, ContinuousLinearMap.comp_apply,
    hy, ContinuousLinearMap.inverse_id, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.id_apply, ht, neg_neg] using
    (reg.hasStrictFDerivAt_implicitFunction (by decide) hi).hasFDerivAt.hasDerivAt

section
variable {G : X 4 → Mat 4}

private def hop (G : X 4 → Mat 4) (d : X 3) (z : ℝ × X 4) :=
  Sky.hit G z.2 d (z.2 0 + z.1)

private lemma hop_reg (hg : TemporalAt 2 G x) (hd : d ∈ shell 3) :
    ContDiffAt ℝ 1 (hop G d) (0, x) := by
  have h := Sky.hit_reg (k := 1) (Sky.good hg hd).flows (by
    rw [uIcc_self]
    rintro _ rfl
    rw [Sky.hit_self hg hd]
    exact hg.1)
  exact ContDiffAt.comp (f := fun z : ℝ × X 4 => (z.2, d, z.2 0 + z.1))
    (0, x) (by simpa only [add_zero] using! h) (by fun_prop)

private lemma hop_zero (G : X 4 → Mat 4) (d : X 3) (x : X 4) : hop G d (0, x) = x := by
  change Ray.event _ (Ray.flow _ _ _ (x 0 + 0) _) = _
  rw [add_zero, Ray.flow_self, Sky.event_phase]

/-- Solve for a backwards hop to arrive at the end of a forward hop. -/
private lemma two_leg (hg : TemporalAt 2 G x) (hd : d ∈ shell 3) (he : e ∈ shell 3) :
    ∃ y : ℝ → X 4, y 0 = x ∧ ContDiffAt ℝ 1 y 0 ∧
      HasDerivAt y ((G x).skyVec d + (G x).skyVec e) 0 ∧
      ∀ᶠ t in 𝓝 0, hop G e (-t, y t) = hop G d (t, x) := by
  let F (z : ℝ × X 4) := hop G e (-z.1, z.2) - hop G d (z.1, x)
  have reg : ContDiffAt ℝ 1 F (0, x) :=
    (ContDiffAt.comp (f := fun z => (-z.1, z.2)) (g := hop G e) ((0 : ℝ), x) (by
      simpa only [neg_zero] using hop_reg hg he) (by fun_prop)).sub
    ((hop_reg hg hd).comp (f := fun z => (z.1, x)) ((0 : ℝ), x) (by fun_prop))
  have dt : HasDerivAt (fun t => F (t, x)) (-((G x).skyVec d + (G x).skyVec e)) 0 := by
    rw [neg_add_rev, ← sub_eq_add_neg]
    apply HasDerivAt.sub
    · apply HasDerivAt.comp_const_sub (f := Sky.hit G x e) (x 0)
      rw [sub_zero]
      exact Sky.tangent hg he
    · apply HasDerivAt.comp_const_add (f := Sky.hit G x d) (x 0)
      rw [add_zero]
      exact Sky.tangent hg hd
  have dy : HasFDerivAt (fun y => F (0, y)) (.id ℝ _) x := by
    simp only [F, neg_zero, hop_zero]
    exact (hasFDerivAt_id x).sub_const x
  simpa only [F, neg_zero, hop_zero, sub_self, sub_eq_zero] using implicit_leg reg dy dt

end

private lemma sky_sum {g : Mat 4} (hg : Temporal g) (hd : d ∈ shell 3) (he : e ∈ shell 3)
    (hne : d ≠ e) : Timelike g dtCov (g.skyVec d + g.skyVec e) := by
  refine ⟨?_, by rw [dtCov_dot, Pi.add_apply, hg.skyVec_time, hg.skyVec_time]; norm_num⟩
  rw [Mat.skyVec, Mat.skyVec, ← Mat.mv_add, ← Mat.pull_bil, hg.skyFrame_pull,
    Mat.smul_bil, mink_bil, ← X.cons_add, X.cons_zero, X.tail_cons, ← len_sq_dot]
  apply mul_neg_of_pos_of_neg (pow_pos hg.lapse_pos _)
  have h := sq_pos_of_pos (len_pos.mpr (sub_ne_zero.mpr hne))
  rw [len_add_sq, len_of_mem_shell hd, len_of_mem_shell he]
  rw [len_sub_sq, len_of_mem_shell hd, len_of_mem_shell he] at h
  linarith only [h]

namespace Base

variable (hs : Base s R)
include hs

omit [c.Ready] in
private lemma curve {y : ℝ → X 4} (hx : y 0 ∈ tube R)
    (reg : ContDiffAt ℝ 1 y 0)
    (tm : Timelike (s.G .inner (y 0)) dtCov (deriv y 0)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → Before s (y 0) (y t) := by
  have dc : ContinuousAt (deriv y) 0 :=
    (reg.continuousAt_fderiv (by decide)).clm_apply (continuousAt_const (y := 1))
  have gc := (hs.continuous.continuousAt (hs.near_one hx)).comp reg.continuousAt
  have h := (reg.continuousAt.eventually (hs.near_one hx)).and
    ((reg.eventually (by decide)).and
      ((gc.prodMk (continuousAt_const.prodMk dc)).eventually tm.eventually))
  filter_upwards [tendsto_smallSets_iff.mp (tendsto_const_nhds.Icc tendsto_id) _ h] with t sub pos
  exact Ch.of_curve (regular_spacetime ((hs.lobby.cone.good.of_le (by decide)).good _)) pos
    (fun _ hx => (sub hx).1)
    (fun _ hx => ((sub hx).2.1.differentiableAt
      (by decide)).hasDerivAt.hasDerivWithinAt)
    (fun _ hx => (sub hx).2.2)

/-- Two hops give contact, with prescribed distinct directions, across
an infinitesimal time. Chronological order by the tangent formula. -/
private lemma short_relay (hx : rad x < R) (hd : d ∈ shell 3) (he : e ∈ shell 3)
    (hne : d ≠ e) :
    ∃ y : ℋ (X 4), Cv y x ∧ Ev (Before s x y ∧ s.Contact (x, d) (y, e)) := by
  have mx : x ∈ tube R := hx.le
  have hg := hs.glass_smooth mx
  obtain ⟨y, y0, reg, der, eq⟩ := two_leg (hg.of_le le_top) hd he
  have curve := hs.curve (y := y) (by rwa [y0]) reg (by
    rw [der.deriv, y0, ← (hs.lobby.glass_germ hs.good mx).self_of_nhds]
    exact sky_sum hg.temporal hd he hne)
  rw [y0] at curve
  obtain ⟨t, ht, pos⟩ := exists_pos_cv_zero
  have cy : Cv (y t) x := y0 ▸ reg.continuousAt.tendsto.comp ht
  have nd := ne_zero_of_mem_shell hd
  have lag := hs.reach_gt (r := (x, d)) mx nd
  have small := ht.eventually (gt_mem_nhds (sub_pos.mpr lag))
  refine ⟨_, cy, ?_⟩
  evt [pos, small, ht.ev curve, ht.ev eq, cy.ev (tube_near hx)] with pos small hc h my
  have time : y t 0 + -t = x 0 + t := congrFun h 0
  refine ⟨hc pos, (hs.lobby.contact_iff (p := (x, d)) (q := (y t, e))
    hs.good mx nd my (ne_zero_of_mem_shell he)).mpr
    ⟨x 0 + t, ⟨le_add_of_nonneg_right pos.le, ?_⟩, ?_, ?_⟩⟩
  · rw [← time]
    exact add_le_of_nonpos_right (neg_nonpos.mpr pos.le)
  · exact (lt_sub_iff_add_lt'.mp small).le
  · change Sky.hit _ _ (ang d) _ = Sky.hit _ _ (ang e) _
    rw [ang_of_mem hd, ang_of_mem he]
    unfold hop at h
    simp only [time] at h
    exact h.symm

private lemma finish_edge (hp : Placed s R p) (hq : Placed s R q)
    (h : Before s p.1 q.1) {b : Tap} (hb : Bridge s R p q b) :
    ∃ r : ℋ Tap, Cv r q ∧ Ev r.2.Good ∧ Ev (Triple s p b r) := by
  obtain ⟨mb, e, ne, ab, ac⟩ := hb
  obtain ⟨y, hy, hbc⟩ := hs.short_relay mb.ordinary.1.rad mb.good.d hq.good.d ne
  have cy : Cv y q.1 := e ▸ hy
  have cv : Cv (y, q.2) q := cy.prodMk_nhds cv_const
  have ac' := hs.clear_persist hp.ordinary hq.ordinary ac cv_const (Tap.cv_port cv)
  refine ⟨_, cv, Ev.all hq.good, ?_⟩
  evt [hbc, ac']
  exact ⟨by rwa [e], hbc.1, ab, hbc.2, ac'⟩

variable [Fintype I]

omit [c.Ready] hs in
private lemma done_ladder {p q r b : I → Tap} {g : I → ℝ}
    (h : Edges s R p q g) (hb : ∀ i, Bridge s R (p i) (q i) (b i))
    (h' : Edges s R p r g) (t : ∀ i, Triple s (p i) (b i) (r i))
    (bc : ∀ i j, i ≠ j → Comparable s (b i).1 (r j).1) :
    ∃ u : Pin I → Tap, Ladder s R u g := by
  have bc' (i j) : Comparable s (b i).1 (r j).1 := by
    by_cases e : i = j
    · subst j; exact Or.inl (t i).second
    · exact bc i j e
  have ab (i j) : Comparable s (p i).1 (b j).1 := by
    rw [(hb j).2.1]
    exact (h.clean i j).compare id
  have bb {i j} (ne : i ≠ j) : Comparable s (b i).1 (b j).1 := by
    rw [(hb i).2.1, (hb j).2.1]
    exact h.senders.distinct ne
  refine ⟨(fun x => ![p x.1, b x.1, r x.1] x.2), ⟨?_, ?_⟩, h', t⟩
  · rintro ⟨i, k⟩
    fin_cases k
    · exact h.receivers.placed i
    · exact (hb i).1
    · exact h'.senders.placed i
  · rintro ⟨i, k⟩ ⟨j, l⟩ ne
    fin_cases k <;> fin_cases l
    · exact h.receivers.distinct (fun e => ne (Prod.ext e rfl))
    · exact ab i j
    · exact (h'.clean i j).compare id
    · exact (ab j i).symm
    · exact bb (fun e => ne (Prod.ext e rfl))
    · exact bc' i j
    · exact ((h'.clean j i).compare id).symm
    · exact (bc' j i).symm
    · exact h'.senders.distinct (fun e => ne (Prod.ext e rfl))

end Base

variable [Fintype I]

/-- Upgrade edges to triples while retaining the endpoint design. -/
theorem addMiddle (hs : Base s R) {p q : I → Tap} {g : I → ℝ} (h : Edges s R p q g) :
    ∃ r : Pin I → Tap, Ladder s R r g := by
  obtain ⟨p, b, h, hb⟩ := hs.bridge h
  choose r cv gd tr using fun i => hs.finish_edge (h.receivers.placed i) (h.senders.placed i)
    (Base.edge_before h i) (hb i)
  have he := hs.persist_edges h (u := p) (v := fun i => r i)
    (fun _ => cv_const) cv (fun i => Ev.all (h.receivers.placed i).good) gd
  have ht := Ev.forall_finite.mpr tr
  have hc : Ev (∀ i j, i ≠ j → Comparable s (b i).1 (r j).1) := by
    simp only [Ev.forall_finite, Ev.imp_iff, Ev.const_iff]
    intro i j ne
    rw [(hb i).2.1]
    exact hs.comparable_persist (h.senders.distinct ne) (h.senders.placed i).mem
      (h.senders.placed j).mem cv_const (cv j).fst_nhds
  apply Ev.const_iff.mp
  evt [he, ht, hc]
  exact Base.done_ladder h hb he ht hc

/-! ### Avoiding other contacts -/

namespace Base

private def fan (s : Station c) (r : Pin I → Tap) (x : Pin I) : X 3 → X 3 :=
  let f := bounce s (r (x.1, 0)).1 (r (x.1, 1)).1
  let g := bounce s (r (x.1, 1)).1 (r (x.1, 2)).1
  ![id, f, g ∘ f] x.2

/-- Move a tap as the first direction in its triple varies. -/
private def leanTap (s : Station c) (r : Pin I → Tap) (x : Pin I) (z : X 3) :=
  (r x).aim (fan s r x z)

variable (hs : Base s R)
include hs

private lemma cv_bounced (hp : Placed s R p) (hq : Placed s R q) (h : Before s p.1 q.1)
    (hc : s.Contact p.port q.port) {z : ℋ (X 3)} (hz : Cv z p.2.d) :
    Cv (bounce s p.1 q.1 z) q.2.d := by
  rw [← (hs.ping hp.mem hq.mem h hp.good.d hq.good.d).mp hc]
  exact (hs.cont_bounce hp.mem hq.mem h hp.good.d).tendsto.comp hz

variable {r : Pin I → Tap} {g : I → ℝ} (h : Ladder s R r g)
include h

omit [c.Ready] in
private lemma fan_bij (x : Pin I) : BijOn (fan s r x) (shell 3) (shell 3) := by
  obtain ⟨i, k⟩ := x
  have m (j) := (h.row.placed (i, j)).mem
  have f := hs.bij (m _) (m _) (h.triple i).first
  fin_cases k
  · exact bijOn_id _
  · exact f
  · exact (hs.bij (m _) (m _) (h.triple i).second).comp f

private lemma cv_leanTap (x : Pin I) {z : ℋ (X 3)} (hz : Cv z (r (x.1, 0)).2.d) :
    Cv (leanTap s r x z) (r x) := by
  apply cv_aim (h.row.placed x).good
  obtain ⟨i, k⟩ := x
  have p (j) := h.row.placed (i, j)
  have t := h.triple i
  have b := hs.cv_bounced (p _) (p _) t.first t.ab hz
  fin_cases k
  · exact hz
  · exact b
  · exact hs.cv_bounced (p _) (p _) t.second t.bc b

private lemma triple_lean (i : I) {z : ℋ (X 3)} (hz : Cv z (r (i, 0)).2.d)
    (mz : Ev (z ∈ shell 3)) :
    Ev (Triple s (leanTap s r (i, 0) z) (leanTap s r (i, 1) z) (leanTap s r (i, 2) z)) := by
  have p (j) := h.row.placed (i, j)
  have t := h.triple i
  have c (j) := Tap.cv_port (hs.cv_leanTap h (i, j) hz)
  have ac := hs.clear_persist (p _).ordinary (p _).ordinary t.ac (c _) (c _)
  evt [mz, ac]
  have m (j) := (hs.fan_bij h (i, j)).mapsTo mz
  exact ⟨t.first, t.second,
    (hs.ping (p _).mem (p _).mem t.first (m 0) (m 1)).mpr rfl,
    (hs.ping (p _).mem (p _).mem t.second (m 1) (m 2)).mpr rfl, ac⟩

private def stray (s : Station c) (r : Pin I → Tap) (i j : I) (k : Fin 3 × Fin 3 × ℕ)
    (a b : X 3) : Prop :=
  let p := leanTap s r (i, k.1) a
  let q := (leanTap s r (j, k.2.1) b).shift (k.2.2 * s.L)
  Before s p.1 q.1 ∧ s.Contact p.port q.port

private lemma no_stray :
    ∃ z : ℋ (I → X 3), (∀ i, Cv (z i) (r (i, 0)).2.d) ∧ Ev (∀ i, z i ∈ shell 3) ∧
      Ev (∀ i j, i ≠ j → ∀ k, ¬ stray s r i j k (z i) (z j)) := by
  refine independent _ ?_ (fun i => (h.row.placed _).good.d)
  rintro i j ⟨k, l, n⟩ _ a ha b hb a' ha' b' hb' ⟨before, h1⟩ ⟨_, h2⟩
  have mx := (h.row.placed (i, k)).mem
  have my : ((r (j, l)).shift (n*s.L)).1 ∈ tube R := by
    rw [tube_mem, Tap.shift_rad]
    exact (h.row.placed _).mem
  have f := hs.fan_bij h (i, k)
  have g := hs.fan_bij h (j, l)
  have bf := (hs.bij mx my before).comp f
  have e1 := (hs.ping mx my before (f.mapsTo ha) (g.mapsTo hb)).mp h1
  have e2 := (hs.ping mx my before (f.mapsTo ha') (g.mapsTo hb')).mp h2
  rw [← bf.injOn.eq_iff ha ha', ← g.injOn.eq_iff hb hb', Function.comp_apply,
    Function.comp_apply, e1, e2]

omit [Fintype I] h in
private lemma stray_clean (z : I → X 3)
    (hz : ∀ i j, i ≠ j → ∀ k, ¬ stray s r i j k (z i) (z j))
    (row : Row s R (fun x => leanTap s r x (z x.1)))
    {x y : Pin I} (ne : x.1 ≠ y.1) :
    Clean s (mute x y) (leanTap s r x (z x.1)) (leanTap s r y (z y.1)) := by
  have px := row.placed x
  have py := row.placed y
  have c := row.distinct (fun e => ne (congrArg Prod.fst e))
  have avoid (n) : ¬ stray s r y.1 x.1 (y.2, x.2, n) (z y.1) (z x.1) := hz _ _ ne.symm _
  refine ⟨fun _ => c, fun _ => ?_, fun n hn hc => avoid n ⟨hs.before_later py px hn, hc⟩⟩
  rcases c with c | c
  · exact hs.no_back px py c.time
  · intro hc
    apply avoid 0
    simpa only [stray, Nat.cast_zero, zero_mul, Tap.shift_zero] using And.intro c hc

private lemma relay (ht : Tight s r) : ∃ u, Relay s R u g := by
  obtain ⟨z, hz, mz, avoid⟩ := hs.no_stray h
  let u : ℋ (Pin I → Tap) := fun x => leanTap s r x (z x.1)
  have cv (x) : Cv (u x) (r x) := hs.cv_leanTap h x (hz _)
  have gd (x) : Ev (u x).2.Good := mz.mono fun mz =>
    bend_good (h.row.placed x).good ((hs.fan_bij h x).mapsTo (mz _))
  have row := hs.row h.row cv gd
  have edges := hs.persist_edges h.edges (u := fun i => u (i, 0)) (v := fun i => u (i, 2))
    (fun i => cv _) (fun i => cv _) (fun i => gd _) (fun i => gd _)
  have triples := Ev.forall_finite.mpr fun i =>
    hs.triple_lean h i (hz i) (mz.mono fun m => m _)
  have clean : Ev (∀ x y, Clean s (mute x y) (u x) (u y)) := by
    simp only [Ev.forall_finite]
    intro x y
    by_cases e : x.1 = y.1
    · exact hs.clean (h.row.placed x) (h.row.placed y) (ht x y e) (cv x) (cv y)
    evt [row, avoid]
    exact hs.stray_clean z avoid row e
  apply Ev.const_iff.mp
  evt [row, edges, triples, clean]
  exact ⟨_, ⟨row, edges, triples⟩, clean⟩

end Base

/-- Repeat and perturb for avoiding stray contacts. -/
theorem refineWires (hs : Base s R) {r : Pin I → Tap} {g : I → ℝ}
    (h : Ladder s R r g) :
    ∃ (t : Station c), Base t R ∧ t.v = s.v ∧
      ∃ (E : Type) (_ : Fintype E) (r : Pin E → Tap), ∃ g, Relay t R r g := by
  obtain ⟨t, ht, hv, E, _, _, _, h, tight⟩ := hs.tighten h
  obtain ⟨u, hu⟩ := ht.relay h tight
  exact ⟨t, ht, hv, E, _, u, _, hu⟩

/-! ### Distinguishing past labels -/

/-- Infinitesimal angular change, same vertex. -/
structure Slide (p : Tap) (u : ℋ Tap) : Prop where
  cv : Cv u p
  same : Ev (u.1 = p.1)
  good : Ev u.2.Good

namespace Base
variable (hs : Base s R)
include hs

omit [c.Ready] in
private lemma past_inj (hp : Placed s R p) (t : ℝ) :
    InjOn (fun d => s.past ((p.aim d).port.shift t)) (shell 3) := by
  have h : rad (p.shift t).1 < R := (p.shift_rad t).trans_lt hp.ordinary.1.rad
  intro d hd e he eq
  apply (hs.lobby.cone.bijOn_pastLabel h).injOn hd he
  dsimp only [Station.past, Station.launch] at eq
  rw [show ang (((p.aim d).port.shift t).2) = d from ang_of_mem hd,
    show ang (((p.aim e).port.shift t).2) = e from ang_of_mem he] at eq
  exact eq

omit [c.Ready] in
lemma coat {p : I → Tap} (hp : Row s R p) :
    ∃ q : ℋ (I → Tap), (∀ i, Slide (p i) (q i)) ∧ Ev (Paint s q) := by
  let bad (i j : I) (n : ℤ) (d e : X 3) :=
    s.past ((p i).aim d).port = s.past (((p j).aim e).port.shift (n*s.L))
  have f (i) : InjOn (fun d => s.past ((p i).aim d).port) (shell 3) := by
    simpa only [← Tap.port_shift, Tap.shift_zero] using hs.past_inj (hp.placed i) 0
  obtain ⟨z, hz, mz, avoid⟩ := independent bad (by
    intro i j n _ a ha b hb c hc d hd h k
    unfold bad at h k
    rw [← (f i).eq_iff ha hc, ← (hs.past_inj (hp.placed j) (n*s.L)).eq_iff hb hd, h, k])
    (fun i => (hp.placed i).good.d)
  refine ⟨(fun i => (p i).aim (z i)), ?_, avoid⟩
  intro i
  have g := (hp.placed i).good
  exact ⟨cv_aim g (hz i), Ev.all rfl, mz.mono (fun m => bend_good g (m i))⟩

end Base

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard

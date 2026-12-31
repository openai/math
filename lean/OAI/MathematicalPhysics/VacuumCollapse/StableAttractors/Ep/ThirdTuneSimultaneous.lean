module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitReading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutNice
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneTuned
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.SoftFix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitReadingAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Serial.Fixture
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneActual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.SecondFoundryGateResults
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadMailAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip

/-!
# Simultaneous tuning

The two readings: the tests on the wire transfers, and the gate
jet readings at the (possibly moved) centers. We scale the latter
in units of `readGain`. In both cases the vector read, as a function
of the control, is identity plus an error not exceeding one. And
negligible changes cause only negligible changes. Thus simultaneous
tuning is available by a degree argument.

Here we prove the two properties for gate readings; for wire
test readings, see `Third.Transmit.ReadingAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Accelerate FastAdditive

noncomputable section
open scoped Dominance Tactic.Generic VDom

section

open Gauge
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {p : E} {x y z : ℋ E} {r : ℋ ℝ}

open Tune.Serial

theorem secant (hf : CAt 2 f p) (hr : Cv r 0)
    (hy : Tune.Serial.Joint y x p r) (hz : Tune.Serial.Joint z x p r) :
    ordinary.Dom (f z - f y - fderiv ℝ f x (z - y)) (r * r) := by
  apply dom_sub_linear (hz.diff.via hy.diff.switch)
  intro u hu
  have hc : Cv u p := by simpa using (hu.cv_zero hr).add hy.left
  refine ⟨hc.ev ?_, (hu.via hy.diff).post_cv ?_ hc hy.right⟩
  · exact (hf.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  · exact hf.fderiv_right (by decide)

variable [Epoch]

/-- Linear prediction on a moved gate.

Here x and y are station metric tapes at the preliminary and actual
gate center, z the host metric tape at the latter. b is the response
at the *preliminary* gate. The estimate uses the secant based at x,
so it doesn't need to differentiate a response at moving centers.
-/
theorem prediction {b : ℋ E} (hf : CAt 2 f p)
    (hy : Tune.Serial.Joint y x p error) (hz : Tune.Serial.Joint z x p error)
    (hn : K.Negl (f y))
    (hp : ordinary.Dom (z - y - readGain • b) (H.val ^ (-0.70 : ℝ))) :
    Ev (‖fderiv ℝ f x b - readGain⁻¹ • f z‖ ≤ 1) := by
  have s := secant hf small hy hz
  have hc : ContinuousAt (fderiv ℝ f) p := (hf.fderiv_right (m := 1) (by decide)).continuousAt
  have he := (hy.right.post hc).dom.eval hp
  simp only [map_sub, map_smul, one_mul] at he s
  have u : ordinary.Dom (readGain • fderiv ℝ f x b - f z) (H.val ^ (-0.70 : ℝ)) := by
    vdom [s, hn, he]
  have v := u.congr (x' := readGain • (fderiv ℝ f x b - readGain⁻¹ • f z)) (by
    evt []
    unfold readGain
    rw [smul_sub, smul_inv_smul₀ (Real.rpow_pos_of_pos H.pos _).ne'])
  unfold readGain at v ⊢
  dominance only [v]

end

section
variable [Epoch]

abbrev hostRead [Cur] (k : Knob) (g : Addr) :=
  Gate.read gateD (ER.tensor (gHostNiceOn k)) (sillOn k g).x

structure ReadReady : Prop where
  small {k : ℋ Knob} {g : ℋ Addr} :
    Ev (‖k‖ ≤ 1) → Ev (g ∈ board.gates) →
    Ev (∀ h : g ∈ board.gates, ‖k.2 ⟨g, h⟩ - readGain⁻¹ • hostRead k g‖ ≤ 1)
  stable {k l : ℋ Knob} {g : ℋ Addr} :
    Ev (‖k‖ ≤ 1) → Ev (‖l‖ ≤ 1) → K.Negl (k - l) → Ev (g ∈ board.gates) →
    K.Negl (hostRead k g - hostRead l g)

end

/-! ## Predicting gate readings -/

open Tune.Serial Tune.Paint

namespace Predict
open scoped EvRW Price

/-- Eliminate a scaled profile from a difference. No separate
regularity assumption on the profile is needed. -/
lemma tape_cor {g b : X 4 → Mat 4} {c : ℝ} {x : X 4} {n : ℕ}
    (hc : c ≠ 0) (h : CAt n g x) (he : CAt n (g - c • b) x) :
    tape n (g - c • b) x = tape n g x - c • tape n b x := by
  have hr : CAt n (c • b) x := by simpa using! h.sub he
  have hb : CAt n b x := by
    have eq : b = c⁻¹ • (c • b) := (inv_smul_smul₀ hc _).symm
    rw [eq]; exact (.smul contDiffAt_const hr)
  have e : tape n (c • b) x = c • tape n b x :=
    tape_clm (c • ContinuousLinearMap.id ℝ (Mat 4)) hb
  rw [← e]
  exact tape_sub h hr

variable [Epoch] [Fixture]

abbrev reference : Gate.Data gateD := tape gateD flatI site

lemma smooth : CAt ⊤ (Gate.readTape gateD) reference :=
  Gate.cAt_readTape site_temp

/-- Trial gate center. -/
def point [Cur] (k : Knob) (a : Addr) := ((trial k).repaint a).x

variable {k l : ℋ Knob} {a : ℋ Addr}

omit [Fixture] in
lemma host_read [Cur] (k : Knob) (a : Addr) :
    hostRead k a = Gate.read gateD (host k) (point k a) := by
  change Gate.read _ _ (Sill.make _ _ _).x = _
  rw [Sill.make_x]; rfl

lemma stable (hk : Legal k) (hl : Legal l) (hn : K.Negl (k - l)) (ha : Ev (a ∈ board.gates)) :
    K.Negl (hostRead k a - hostRead l a) := by
  simp only [host_read]
  have step (b : ℝ) (hb : b < 0) :
      ordinary.Dom (Gate.read gateD (host k) (point k a) -
        Gate.read gateD (host l) (point l a)) (K.val ^ b) := by
    have h := trial_twin hk hl hn hb
    have v := h.tape (h.paint ha).1
    exact (v.map (smooth.lower le_top)).diff
  intro b c he
  dominance only [step (min b 0 - 1) (by price only), he]

variable (hk : Legal k) (ha : Ev (a ∈ board.gates))
include hk ha

lemma moved : Tune.Serial.Joint (point k a) (seat a).x site error := by
  obtain ⟨v, _, _, e⟩ := (trial_lit hk).twin.paint ha
  evrw [e] at v; exact v

/-- So even at the moved gate the reference metric has negligible reading
by `station_gate_negl`. -/
lemma cluster_new : Ev (dist (point k a) site ≤ cluster ^ (0.5 : ℝ)) := by
  have hx := (moved hk ha).diff
  have hy : Ev (dist (seat a).x site ≤ cluster) :=
    (Seated.specs.choose_spec.2.and ha).mono fun h => h.1.near h.2
  have v : Ev (dist (point k a) (seat a).x ≤ cluster) := by
    simp only [dist_eq_norm_sub]
    dominance only [hx, Ev.all cluster_pos, cluster_mag]
  have hn : Ev (2 * cluster ≤ cluster ^ (0.5 : ℝ)) := by
    dominance only [Ev.all cluster_pos, cv_zero_iff.mp cluster_cv]
  vdom [v, hy, hn]

omit ha in
lemma minus {x : ℋ (X 4)} (hx : Cv x site) :
    Ev (tape gateD (host k - stationI) x =
      tape gateD (host k) x - tape gateD stationI x) :=
  tape_minus ((trial_lit hk).cv hx).sym (smooth_station hx)

/-- At the moved center the perturbation still has the jet predicted at the old
one: multiply perturbation and displacement scales to move one estimate to the other. -/
lemma noise {r : ℋ (Aug.Run cfg ℝ)}
    (hr : Ev (station.orbit.LinOrbit (.ofProfile (readMail k.2)) r)) :
    ordinary.Dom (tape gateD (host k) (point k a) - tape gateD stationI (point k a) -
      readGain • tape gateD (ER.tensor r.g) (seat a).x) (H.val ^ (-0.70 : ℝ)) := by
  have m := moved hk ha
  have near := host_near hk m.right
  have e : ordinary.Sym depth (host k - stationI - readGain • ER.tensor r.g)
      (seat a).x 1 (H.val ^ (-0.70 : ℝ)) := by
    have h := (Fixture.book hk).nice.host.predict hr (to_macro hk m.right)
    apply ((deep (b := -0.70) (by norm_num) h).clm ER.unpackCLM).congr
    evt [wide_germ m.right] with g
    filter_upwards [g] with y gy
    rw [Pi.sub_apply, Pi.sub_apply, gy]; rfl
  have le : (gateD : ℕ∞) ≤ depth := by exact_mod_cast Nat.le_add_right gateD 6
  have u : ordinary.Dom (tape gateD (host k - stationI) (seat a).x -
      readGain • tape gateD (ER.tensor r.g) (seat a).x) (H.val ^ (-0.70 : ℝ)) := by
    apply (grad e).val.congr
    evt [(near.uc.lower le).ev_nat, (e.uc.lower le).ev_nat] with g z
    exact tape_cor (Real.rpow_pos_of_pos H.pos _).ne' g z
  have v := tape_lip (host_near hk) m.left m.right m.diff
  evrw [← minus hk m.left]
  vdom [u, v]

end Predict

/-- Apply the abstract prediction calculation to `Gate.readTape`. The last step
identifies the predicted value with the knob itself, by the mail rule at the old seat. -/
theorem readReady : Usually ReadReady := by
  generic[4] ep =>
    have setup := demand% fixture
    refine ⟨?_, fun hk hl hn ha => Predict.stable hk hl hn ha⟩
    intro k a hk ha
    have rule := demand% readMail_rule
    obtain ⟨r, hr⟩ := Ev.exists_iff.mp
      (((demand% station_linOrbit).and rule.valid).mono fun h => h.1 _ (h.2 k.2))
    have old := Seated.center_cv ha
    have m := Predict.moved hk ha
    have u := prediction (Predict.smooth.lower le_top)
      (proto_lit.twin.tape m) ((trial_lit hk).twin.tape m)
      ((demand% station_gate_negl) gateD _ 0.5 (by norm_num) (Predict.cluster_new hk ha))
      (Predict.noise hk ha hr)
    unfold proto at u
    dsimp only at u
    evt [u, wide_germ old, rule.reads, hr] with u e h hr
    intro ha
    have v := h k.2 r hr ⟨a, ha⟩
    rw [Predict.host_read, ← v]
    rw [tape_congr e] at u
    exact u

section
open Metric
variable [Epoch]

/-! ## The joint problem -/

/-- Transfer the bound indexed by gates (dependent subtype at the reader index). -/
theorem readKnob_le {x : ℋ ReadKnob} {r : ℋ ℝ} (hr : Ev (0 ≤ r))
    (h : ∀ g : ℋ Addr, Ev (g ∈ board.gates) →
       Ev (∀ h : g ∈ board.gates, ‖x ⟨g, h⟩‖ ≤ r)) : Ev (‖x‖ ≤ r) := by
  have hall : Ev (∀ g : Addr, g ∈ board.gates →
      ∀ h : g ∈ board.gates, ‖x ⟨g, h⟩‖ ≤ r) :=
    Ev.forall_dep.mpr fun g => Ev.imp_iff.mpr (h g)
  evt [hall, hr]
  exact (pi_norm_le_iff_of_nonneg hr).mpr (fun g => hall g g.property g.property)

theorem adjust_ball (t : TxReady) (u : ReadReady) (k : ℋ Knob)
    (hk : Ev (‖k‖ ≤ 1)) : Ev (‖adjust k‖ ≤ 1) := by
  have hr : Ev (‖k.2 - readScale k‖ ≤ 1) :=
    readKnob_le (Ev.all zero_le_one) (fun _ => u.small hk)
  evt [t.small hk, hr] with ht hr
  exact max_le ht hr

theorem adjust_stable (t : TxReady) (u : ReadReady) (k l : ℋ Knob)
    (hk : Ev (‖k‖ ≤ 1)) (hl : Ev (‖l‖ ≤ 1)) (hn : K.Negl (k - l)) :
    K.Negl (adjust k - adjust l) := by
  have hr : K.Negl (readScale k - readScale l) := by
    intro b c he
    apply readKnob_le (by evt []; exact Real.rpow_nonneg K.pos.le _)
    intro g hg
    have h : K.Negl (readGain⁻¹ • (hostRead k g - hostRead l g)) := by
      unfold readGain
      dominance only [u.stable hk hl hn hg]
    evt [h b c he] with h
    rw [smul_sub] at h
    exact fun _ => h
  unfold adjust
  vdom +splitProd [hr, t.stable hk hl hn, hn]

/-- With both block estimates (`TxReady`, `ReadReady`), simultaneous tuning
by an approximate fixed point argument in the knob product space. -/
theorem tuned_joint (t : TxReady) (u : ReadReady) :
    K.Negl (txReading tuned, readScale tuned) := by
  obtain ⟨h, n⟩ := Tune.softFix_negl K (s := closedBall 0 1) (f := adjust)
    (by evt []; exact ⟨_, mem_closedBall_self zero_le_one⟩)
    (by evt []; exact isCompact_closedBall ..)
    (by evt []; exact convex_closedBall ..)
    (by simpa only [mem_closedBall_zero_iff] using adjust_ball t u)
    (by simpa only [mem_closedBall_zero_iff] using adjust_stable t u)
  intro b c hc
  evt [h, n b c hc] with h n
  unfold tuned
  dsimp only
  rw [ite_eq_left (mem_closedBall_zero_iff.mp h)]
  unfold adjust at n
  rwa [sub_sub_cancel] at n

end

public theorem tuned_transmission : Usually (K.Negl (txReading tuned)) := by
  apply Usually.mono (txReady.and readReady)
  rintro _ ⟨t, u⟩ b c hc
  evt [tuned_joint t u b c hc] with h
  exact (max_le_iff.mp h).1

public theorem tuned_read : Usually (∀ g : ℋ Addr, Ev (g ∈ board.gates) →
    K.Negl (Gate.read gateD (ER.tensor (gHostNiceOn tuned)) (sill g).x)) := by
  apply Usually.mono (txReady.and readReady)
  rintro _ ⟨t, u⟩ g hg
  have h : K.Negl (readGain⁻¹ • hostRead tuned g) := by
    intro b c hc
    evt [hg, tuned_joint t u b c hc] with hg h
    exact (norm_le_pi_norm (readScale tuned) ⟨g, hg⟩).trans (max_le_iff.mp h).2
  change K.Negl (hostRead tuned g)
  unfold readGain at h
  dominance only [h]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

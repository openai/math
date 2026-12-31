module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubePhoto

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Anchor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeMooringAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Leg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitDraftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitTrialAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWindEpoch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI

-- end internal

/-!
# Recover nominal launches for trial lenses

A trial leg is close to nominal (after recentering by a period) and has exactly the
same bend time. Take its bend ruling in the stationary geometry and run it
back in comoving coordinates to the nominal launch depth. Normalize the
momentum there so its radial component is `-1`.

* `View`: compactness after echoing a leg. Stable legs then give stable
  bend data, in particular ruling direction.
* `snap`: launch key determined by that direction and position. Uniform
  estimates around nominal use its flat-station basin and convergence there
  of the `view` map down to very deep radii. `Journey` identifies the resulting
  trajectory at the waist, including normalization.
* Thus the leg and its label are Lipschitz ordinary. For trials tuned more
  closely to nominal, the key agrees to shutter precision, as do fan velocities.

Output `photos` (end of file) proves the estimates packaged in `Tube.Photo`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

open scoped Tactic.Generic

set_option autoImplicit false

-- begin internal

noncomputable section
namespace Plate.Camera

open scoped Accelerate
open Set Filter Topology

section
open scoped Dominance VDom
open Ribbon
open Ray

local infix:50 " ≲ " => ordinary.Dom

lemma cv_pos {x : ℋ ℝ} {a : ℝ} (hx : Cv x a) (ha : 0 < a) :
    Ev (0 < x) ∧ x ≲ 1 ∧ (1 : ℋ ℝ) ≲ x :=
  ⟨hx.eventually (lt_mem_nhds ha), hx.dom, hx.lower_dom ha.ne'⟩

lemma post_shift {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y b : ℋ E} {a : E} {d : ℋ ℝ}
    {f : ℋ (E → F)} {g : E → F}
    (hx : Cv (x - b) a) (hy : Cv (y - b) a) (hxy : x - y ≲ d)
    (hf : ∀ z : ℋ E, Cv (z - b) a → CvJet 1 f z g a) :
    f x - f y ≲ d := by
  refine Gauge.dom_segment' fun z hz => ?_
  have c : Cv (z - b) a := by
    apply cv_segment hy hx
    evt [hz]
    simp only [sub_eq_neg_add, mem_segment_translate]
    exact hz
  have h := hf z c
  exact ⟨h.uc.diff le_rfl, by simpa using ((h.fderiv_cv le_rfl).dom.eval hxy)⟩

/-! ## Bend algebra -/

def cap (x : Mat 4 × X 2 × ℝ) :=
  (x.1.mm (Leg.rotation (x.2.2 • x.2.1))).tp 0

section
variable (G : X 4 → Mat 4) (l : Leg) (θ : ℝ)

def stalk : Phase 3 := ((l.before G).1, l.ruling G)
def foot : Phase 3 := dir (stalk G l)
def nose (l : Leg) (θ : ℝ) := cap (l.F, l.turn, θ)

variable {G l} (h : l.Live G)
include h

lemma stalk_ne : (stalk G l).2 ≠ 0 := h.ruling_ne

lemma nose_pos : 0 < nose l θ 0 := by
  change 0 < (l.frame θ).tp 0 _
  rw [← h.sweep_vel]
  exact vel_pos h.temporal ((radicand_zero_pos h.temporal).mpr (h.sweep_ne θ))

lemma momentum_foot : Ray.momentum G 0 l.t (foot G l) =
    -(freq (stalk G l))⁻¹ • (G (l.event G)).mv l.pole := by
  let a := (freq (stalk G l))⁻¹
  have ha : 0 < a := inv_pos.mpr (freq_pos.mpr (stalk_ne h))
  have c := cov_dil (μ := 0) (g := G (l.event G)) ha.le (l.ruling G)
  rw [mul_zero, ← mv_vel h.temporal _ (l.ruling G), h.ruling_vel, Mat.mv_neg, smul_neg,
    ← neg_smul] at c
  exact c

lemma nose_rule {C : ℝ} (hr : Regular G C) :
    event 1 (rhs G 0 l.t (dir (l.sweep G θ))) =
      (nose l θ 0)⁻¹ • nose l θ := by
  have k : Good G 0 l.t (l.sweep G θ) :=
    good_null.mpr ⟨(hr _).1, h.sweep_ne _⟩
  have v : velocity G 0 l.t (l.sweep G θ) = nose l θ := h.sweep_vel _
  rw [dir, rhs_dil G (inv_pos.mpr (freq_pos.mpr k.snd_ne))]
  change event 1 (rhs G 0 l.t (l.sweep G θ)) = _
  rw [k.base, k.tick_eq, v]

end

lemma cap_reg : ContDiff ℝ 1 cap := by
  refine contDiff_pi.mpr fun i => ?_
  simp [cap, Mat.mm, Mat.tp, Leg.rotation, dotProduct, Fin.sum_univ_four]
  fun_prop

lemma shifted {G : X 4 → Mat 4} {C a : ℝ} (hr : Regular G C)
    (hp : Function.Periodic G (X.cons a 0)) {l : Leg} (h : l.Live G) :
    foot G (l.shift a) = foot G l := by
  simp only [foot, stalk, h.shift_before hr hp, h.shift_ruling hr hp]

/-! ## Comparing bends -/

variable [Epoch]

/-- Compact view of a leg. Its epoch is arbitrary; after recentering we have
a nonsingular leg in the standard limit. -/
structure View (j : ℋ ℤ) (b : Leg) (l : ℋ Leg) : Prop where
  ok : Ev (l.Ok stationI)
  last : b.Ok flatI
  after : Leg.Converges (l.shift (mark j)) b

def tag [Cur] (l : Leg) := icon l (l.before stationI)

namespace View

variable {j : ℋ ℤ} {b : Leg} {l n : ℋ Leg} {d : ℋ ℝ}
variable (f : View j b l)
include f

lemma stable (h : Ev (n.Ok stationI)) (s : Leg.Stable n l d) (hd : Cv d 0) :
    View j b n := ⟨h, f.last, (s.shift _).converges hd f.after⟩

lemma turn : (1 : ℋ ℝ) ≲ ‖l.turn‖ :=
  Cv.lower_dom f.after.turn.norm (norm_ne_zero_iff.mpr f.last.turn_ne)

lemma triple {θ : ℋ ℝ} {a : ℝ} (ht : Cv θ a) :
    Cv (l.F, l.turn, θ) (b.F, b.turn, a) :=
  f.after.F.prodMk_nhds (f.after.turn.prodMk_nhds ht)

lemma tip {θ : ℋ ℝ} {a : ℝ} (ht : Cv θ a) :
    Cv (nose l θ) (nose b a) :=
  Cv.post (f.triple ht) cap_reg.continuous.continuousAt

lemma separated {θ : ℋ ℝ} {a : ℝ} (ht : Cv θ a) :
    Ev (0 < nose l θ 0) ∧ nose l θ ≲ 1 ∧ (1 : ℋ ℝ) ≲ (nose l θ 0) := by
  rcases cv_pos (Cv.post (f.tip ht) (continuous_apply 0).continuousAt)
    (nose_pos a f.last.live) with ⟨u, _, v⟩
  exact ⟨u, (f.tip ht).dom, v⟩

lemma nose_diff (g : View j b n) (s : Leg.Stable l n d) {θ : ℋ ℝ} {a : ℝ} (ht : Cv θ a) :
    nose l θ - nose n θ ≲ d := by
  refine Gauge.Dom.post_cv ?_ cap_reg.contDiffAt (f.triple ht) (g.triple ht)
  exact s.F.prodMk (s.turn.prodMk (show θ - θ ≲ d by vdom))

variable [TxPrep]

lemma before_eq :
    Ev ((l.shift (mark j)).before stationI = l.before stationI) := by
  evt [f.ok, TxPrep.metric.regular, TxPrep.periodic j] with h r p
  rcases r with ⟨_, r⟩
  exact h.live.shift_before r p

lemma ruling_eq :
    Ev ((l.shift (mark j)).ruling stationI = l.ruling stationI) := by
  evt [f.ok, TxPrep.metric.regular, TxPrep.periodic j] with h r p
  rcases r with ⟨_, r⟩
  exact h.live.shift_ruling r p

lemma before : Cv (l.before stationI) (b.before flatI) :=
  (f.after.before TxPrep.metric f.last.live).congr_ev f.before_eq

lemma enter : (1 : ℋ ℝ) ≲ ‖(l.before stationI).2‖ :=
  Cv.lower_dom (f.before.post continuous_snd.continuousAt).norm
    (norm_ne_zero_iff.mpr f.last.live.before_ne)

lemma first : Cv (stalk stationI l) (stalk flatI b) :=
  (f.before.post continuous_fst.continuousAt).prodMk_nhds
    ((f.after.ruling TxPrep.metric f.last.live).congr_ev f.ruling_eq)

lemma freq_size :
    Ev (0 < freq (stalk stationI l)) ∧ freq (stalk stationI l) ≲ 1 ∧
    (1 : ℋ ℝ) ≲ freq (stalk stationI l) :=
  cv_pos (f.first.post (freq_reg (stalk_ne f.last.live)).continuousAt)
    (freq_pos.mpr (stalk_ne f.last.live))

lemma size : tag l ≲ 1 :=
  f.before.dom.prodMk (f.after.F.dom.prodMk (f.after.turn.dom.prodMk
    (Gauge.Dom.pi fun _ => (f.after.kick _).dom)))

lemma before_diff (g : View j b n) (s : Leg.Stable l n d) (hd : Cv d 0) :
    l.before stationI - n.before stationI ≲ d := by
  have h := (s.shift _).before f.after TxPrep.metric f.last.live hd
  vdom [h, f.before_eq, g.before_eq]

lemma tag_diff (g : View j b n) (s : Leg.Stable l n d) (hd : Cv d 0) :
    tag l - tag n ≲ d :=
  (f.before_diff g s hd).prodMk (s.F.prodMk (s.turn.prodMk (Gauge.Dom.pi fun _ => s.kick _)))

lemma foot_diff (g : View j b n) (s : Leg.Stable l n d) (hd : Cv d 0) :
    foot stationI l - foot stationI n ≲ d := by
  have h := (s.shift _).ruling f.after TxPrep.metric f.last.live hd
  refine Gauge.Dom.post_cv ?_ ?_ f.first g.first
  · have h₁ : (l.before stationI).1 - (n.before stationI).1 ≲ d := by vdom! [f.before_diff g s hd]
    have h₂ : l.ruling stationI - n.ruling stationI ≲ d := by vdom [h, f.ruling_eq, g.ruling_eq]
    exact h₁.prodMk h₂
  · exact (dir_reg (stalk_ne f.last.live)).of_le (by simp)

end View

lemma sight [TxPrep] {i : ℋ Kit.Lens} {θ : ℋ ℝ} (hi : Ev (i.leg.Ok stationI)) :
    Ev (nose i.leg θ 0 • fanVel i θ = nose i.leg θ) := by
  evt [hi, TxPrep.metric.regular] with h r
  obtain ⟨_, r⟩ := r
  have eq : fanVel i θ = _ := nose_rule θ h.live r
  rw [eq, smul_inv_smul₀ (nose_pos θ h.live).ne']

lemma fan [TxPrep]
    {j : ℋ ℤ} {i : ℋ Kit.Lens} {b : Leg} {l : ℋ Leg} {θ d : ℋ ℝ}
    (f : View j b l) (g : View j b i.leg) (s : Leg.Stable l i.leg d)
    (ht : Ev (θ ∈ Icc 0 1)) :
    Ev (0 < nose l θ 0) ∧ (1 : ℋ ℝ) ≲ (nose l θ 0) ∧
    fanVel i θ ≲ 1 ∧ nose l θ - nose l θ 0 • fanVel i θ ≲ d := by
  obtain ⟨a, _, ha⟩ := exists_cv_mem isCompact_Icc ht
  obtain ⟨u, _, v⟩ := f.separated ha
  obtain ⟨_, q, r⟩ := g.separated ha
  have e := sight (θ := θ) g.ok
  have size : fanVel i θ ≲ 1 := by dominance only [e, q, r]
  refine ⟨u, v, size, ?_⟩
  have m := f.nose_diff g s ha
  have c : nose l θ 0 - nose i.leg θ 0 ≲ d := by vdom [m]
  have h : (nose l θ 0 - nose i.leg θ 0) • fanVel i θ ≲ d := by simpa using c.smul size
  apply (m.sub h).congr
  evt [e]
  rw [sub_smul, e, sub_sub_sub_cancel_right]

/-! ## Compactness applied to the trial legs -/

section Head

variable [TxPrep] [TxTrials] {i : ℋ Kit.Lens}

omit [TxTrials] in
lemma abs_ok {l : ℋ Leg} (h : Ev (l.Ok stationI)) (n : ℋ ℤ) :
    Ev ((l.shift (mark n)).Ok stationI) := by
  evt [h, TxPrep.metric.regular, TxPrep.periodic n] with h r p
  obtain ⟨_, r⟩ := r
  exact h.shift r p

lemma see_nominal (hi : Ev i.Ok) : ∃ j b, View j b i.leg := by
  obtain ⟨hp, hx⟩ := Ev.and_iff.mp hi
  have t := TxTrials.nominal hp
  obtain ⟨j, b, s, hb⟩ := t.compact hx
  refine ⟨j - i.epoch, b, abs_ok ((t.short hx).mono fun h => h.toOk) i.epoch, hb.toOk, ?_⟩
  have e [Cur] :
      i.leg.shift (mark (j - i.epoch)) =
      ((wire i.track).leg i.index).shift (mark j) := by
    change (Leg.shift _ _).shift _ = _
    rw [Leg.shift_shift, ← mark_add, add_sub_cancel]
  simpa only [e] using! s

variable {k : ℋ TxKnob}

def raw [Cur] (i : Kit.Lens) (k : TxKnob) : Leg := (txWire k i.track).leg i.index

omit [TxPrep] in
lemma short (hi : Ev i.Ok) (hk : Ev (‖k‖ ≤ 1)) :
    Ev ((raw i k).Short stationI district maxSpan) := by
  obtain ⟨hp, hx⟩ := Ev.and_iff.mp hi
  have t := TxTrials.trial hk hp
  apply t.stride.short
  exact (hx.and t.n).mono fun h => h.2.symm ▸ h.1

omit [TxPrep] in
lemma near (hi : Ev i.Ok) (hk : Ev (‖k‖ ≤ 1)) :
    Leg.Stable (i.txLeg k) i.leg txScale := by
  obtain ⟨hp, hx⟩ := Ev.and_iff.mp hi
  exact ((TxTrials.trial hk hp).near hx).shift (mark i.epoch)

end Head

lemma scale [Ladder] : ¬ K.g.Dom (1 : ℋ ℝ) txScale := by
  unfold txScale
  dominance only

lemma scale_zero [Ladder] : Cv txScale 0 := cv_zero_iff.mpr (by dominance only [scale])

lemma see [TxPrep] [TxTrials] [Ladder] {i : ℋ Kit.Lens} {j : ℋ ℤ} {b : Leg} {k : ℋ TxKnob}
    (hi : Ev i.Ok) (f : View j b i.leg) (hk : Ev (‖k‖ ≤ 1)) : View j b (i.txLeg k) :=
  f.stable (abs_ok ((short hi hk).mono fun h => h.toOk) i.epoch) (near hi hk) scale_zero

/-! ## Return to nominal launch depth -/

section
variable [Cur]

def depth (i : Kit.Lens) := i.t + (album i).s.lo
def plate (i : Kit.Lens) (x : Phase 3) := station.wideZoom.sample i.t i.t x (depth i)

def gain (i : Kit.Lens) (x : Phase 3) := (-(plate i x).2 0)⁻¹
def snap (i : Kit.Lens) (x : Phase 3) := Ray.dil (gain i x) (plate i x)

end

lemma deep {i : ℋ Kit.Lens} {b : ℋ ℝ} {a : ℝ} (ht : Cv (i.t - b) a) :
    Follows (depth i - b) atBot := by
  have h : Follows (album i).s.lo atBot :=
    tendsto_neg_atBot_iff.mpr ((tendsto_pow_atTop (n := 2) (by decide)).comp K.log_tendsto)
  exact (ht.add_atBot h).congr (fun _ => (add_sub_right_comm _ _ _).symm)

open Wedge

/-- Shared ambient hypotheses. -/
class Background : Prop where
  anchor (i : ℋ Kit.Lens) (hi : Ev i.Ok) :
    ∃ n : ℋ ℤ, ∃ t z,
      Cv (i.t - mark n) t ∧ Cv i.z z ∧ len z.1 < 1 ∧ flatStation.wideZoom.Basin t z
  follow (n : ℋ ℤ) : Zoom.FollowsZoom station.wideZoom (mark n) flatStation.wideZoom
  journey {i : ℋ Kit.Lens} (hi : Ev i.Ok) : Moor.Journey i
  echo : Ev (station.wideZoom.Echo Δ)
  region : ∀ y ∈ district.region, Cyl.rad y < 0.4
  master : Ev (EqOn stationI (station.G .inner) (Cyl.tube 1))

def Near (i : ℋ Kit.Lens) (x : ℋ (Phase 3)) := Cv (x - i.z) 0

lemma Near.cv {i : ℋ Kit.Lens} {x : ℋ (Phase 3)} (hx : Near i x) {z}
    (hz : Cv i.z z) : Cv x z := by
  have h : Cv (x - i.z + i.z) (0 + z) := Tendsto.add hx hz
  simpa using h

omit [Epoch] in
lemma offset_sub (b : ℝ) (a : Zoom.Launch) :
    Zoom.offset b a = a - (b, b, (0 : Phase 3)) := by
  simp [Zoom.offset, Prod.sub_def]

def retouch (z : Phase 3) := Ray.dil (-z.2 0)⁻¹ z

omit [Epoch] in
lemma retouch_reg {z : Phase 3} (hz : 0 < -z.2 0) :
    ContDiffAt ℝ 1 retouch z := by
  unfold retouch Ray.dil
  fun_prop (disch := exact hz.ne')

section
variable [Background]
variable {i : ℋ Kit.Lens} (hi : Ev i.Ok)
include hi

/-- Local Lipschitz estimate and gain size for the finite launch-depth key,
using convergence of the comoving tail map with derivatives at nearby points. -/
lemma exposure :
    ∃ p : Phase 3, 0 < -p.2 0 ∧
    (∀ x : ℋ (Phase 3), Near i x → Cv (plate i x) p) ∧
    ∀ (x y : ℋ (Phase 3)) {d : ℋ ℝ}, Near i x → Near i y → x - y ≲ d →
      plate i x - plate i y ≲ d := by
  obtain ⟨n, t, z, ht, hz, small, basin⟩ := Background.anchor i hi
  let b : ℋ Zoom.Launch := (mark n, mark n, 0)
  have jet (a : ℋ Zoom.Launch) (ha : Cv (a - b) (t, t, z)) :
      CvJet 1 (station.wideZoom.view (depth i)) a flatStation.wideZoom.aim (t, t, z) := by
    apply (Background.follow n).tail _ (deep ht) small basin
    simpa only [offset_sub] using ha
  have launch (x : ℋ (Phase 3)) (hx : Near i x) :
      Cv ((i.t, i.t, x) - b) (t, t, z) := by
    simp only [b, ← offset_sub]
    exact ht.prodMk_nhds (ht.prodMk_nhds (hx.cv hz))
  refine ⟨_, neg_pos.mpr (basin.label_neg t), fun x hx => (jet _ (launch x hx)).val, ?_⟩
  intro x y d hx hy hd
  have e : i.t - i.t ≲ d := by vdom
  have h := post_shift (launch x hx) (launch y hy) (e.prodMk (e.prodMk hd)) jet
  exact h

variable {x y : ℋ (Phase 3)} {d : ℋ ℝ}

lemma snap_diff (hx : Near i x) (hy : Near i y) (hd : x - y ≲ d) :
    snap i x - snap i y ≲ d := by
  obtain ⟨_, hp, cv, lip⟩ := exposure hi
  change retouch (plate i x) - retouch (plate i y) ≲ d
  exact (lip x y hx hy hd).post_cv (retouch_reg hp) (cv x hx) (cv y hy)

lemma balance (hx : Near i x) :
    Ev (0 < gain i x) ∧ gain i x ≲ 1 ∧ (1 : ℋ ℝ) ≲ gain i x := by
  obtain ⟨p, hp, cv, _⟩ := exposure hi
  have c := Cv.post (cv x hx)
    (f := fun z => (-z.2 0)⁻¹) (by fun_prop (disch := exact hp.ne'))
  exact cv_pos c (inv_pos.mpr hp)

lemma mark_key (hx : Near i x) : Ev ((snap i x).2 0 = -1) := by
  evt [(balance hi hx).1] with h
  have e := (inv_pos.mp h).ne'
  change (-(plate i x).2 0)⁻¹ * _ = _
  exact neg_injective (by rw [← mul_neg, inv_mul_cancel₀ e, neg_neg])

lemma returns (hx : Near i x) :
    Ev ((rail i).nominal.state 0 (snap i x) =
      (event 0 x, gain i x • Ray.momentum stationI 0 i.t x)) := by
  have h : Cv ((i.t, x) - Moor.base i) 0 := by
    change Cv ((i.t, x) - (i.t, i.z)) (0, 0)
    simp only [Prod.mk_sub_mk, sub_self]
    exact tendsto_const_nhds.prodMk_nhds hx
  evt [(Background.journey hi).returns _ h, (balance hi hx).1] with r p
  have e := (mem_of_mem_nhds (r _ p)).2
  change (rail i).nominal.state (i.t - i.t) (snap i x) =
    (event i.t x - X.cons i.t 0, _) at e
  simpa only [event, sub_self, ← X.cons_sub, sub_zero] using e

lemma base : Ev (snap i i.z = (rail i).key) := (Background.journey hi).key

end

/-! ## Assemble the certificate -/

lemma root [Cur] (i : Kit.Lens) : i.z = foot stationI i.leg := by
  change dir (X.tail (i.leg.event stationI), _) = _
  simp only [Leg.event, event, X.tail_cons]
  rfl

lemma radius [Cur] {l : Leg} (h : l.Short stationI district maxSpan) :
    l.event stationI ∈ district.region := by
  have z := h.region (h.bend_stage (θ := 0) (by constructor <;> norm_num))
  rw [h.live.pose_bend, h.live.sweep_zero] at z
  exact z

lemma master_nominal [Cur] (D : EqOn stationI (station.G .inner) (Cyl.tube 1))
    (i : Kit.Lens) (x : Phase 3) (hx : Cyl.rad (event i.t x) < 0.4) :
    (rail i).nominal.g (event 0 x) = stationI (event i.t x) := by
  unfold Ribbon.Launch.g
  rw [show event 0 x 0 = 0 from X.cons_zero _ _, mul_zero, Real.exp_zero, one_smul]
  change ER.tensor baseMaster (event 0 x + X.cons i.t 0) = _
  rw [show event 0 x + X.cons i.t 0 = event i.t x by simp [event, ← X.cons_add]]
  rw [D (show Cyl.rad (event i.t x) ≤ 1 by linarith only [hx])]
  unfold ER.tensor baseMaster
  rw [ite_eq_left (by linarith only [hx])]
  rfl

variable [Background]
variable [TxPrep] [TxTrials]
variable {i : ℋ Kit.Lens} {k : ℋ TxKnob} (hi : Ev i.Ok) (hk : Ev (‖k‖ ≤ 1))
include hi hk

def seed [Cur] (i : Kit.Lens) (k : TxKnob) := foot stationI (i.txLeg k)

/-- Label is defined using the *unshifted* leg. -/
lemma label : Ev (i.txLabel k = X.tail (snap i (seed i k)).1) := by
  evt [(near hi hk).t, short hi hk, TxPrep.metric.regular,
    TxPrep.periodic i.epoch, Background.echo] with e h r p echo
  obtain ⟨_, r⟩ := r
  let l := raw i k
  let x := foot stationI l
  have q := (echo.zsmul i.epoch).sample
    (t := l.t) (u := l.t + (album i).s.lo) (p := x)
    (r.flows _ _ (dir_ne (stalk_ne h.live))) l.t
  have sx : seed i k = x := shifted r p h.live
  have t : i.t = l.t + (i.epoch : ℝ) * Δ := e.symm
  have launch : plate i (seed i k) = station.wideZoom.sample l.t l.t x (l.t + (album i).s.lo) := by
    unfold plate depth
    rw [t, sx, add_right_comm _ _ (album i).s.lo]
    exact q
  change _ = X.tail (plate _ _).1
  rw [launch]
  unfold Kit.Lens.txLabel
  simp only [Leg.event, event, X.tail_cons]
  rfl

lemma station_g : Ev ((rail i).nominal.g (event 0 (pose i k)) =
    stationI ((i.txLeg k).event stationI)) := by
  evt [(near hi hk).t, short hi hk, TxPrep.metric.regular,
    TxPrep.periodic i.epoch, Background.master] with e h r p m
  obtain ⟨_, r⟩ := r
  have hx := Background.region _ (radius h)
  have before : pose i k = (raw i k).before stationI := h.live.shift_before r p
  have small : Cyl.rad (event i.t (pose i k)) < 0.4 := by
    simpa only [before, Leg.event, event, Cyl.rad, X.tail_cons] using hx
  rw [master_nominal m i _ small, show i.t = _ from e.symm]
  rfl

variable [Ladder]

def key [Cur] (i : Kit.Lens) (k : TxKnob) := snap i (seed i k)

lemma proximity {d : ℋ ℝ} (s : Leg.Stable (i.txLeg k) i.leg d) (hd : Cv d 0) :
    Near i (seed i k) ∧ key i k - (rail i).key ≲ d := by
  obtain ⟨_, _, g⟩ := see_nominal hi
  have h : seed i k - i.z ≲ d := by
    simpa only [root, seed] using (see hi g hk).foot_diff g s hd
  have c : Near i (seed i k) := h.cv_zero hd
  have ni : Near i i.z := by simp [Near, Cv]
  exact ⟨c, (snap_diff hi c ni h).congr ((base hi).mono fun e => by rw [e]; rfl)⟩

lemma close : Near i (seed i k) := (proximity hi hk (near hi hk) scale_zero).1

lemma stable {m : ℋ TxKnob} (hm : Ev (‖m‖ ≤ 1)) :
    (sign i k - sign i m ≲ ‖k - m‖) ∧ (i.txLabel k - i.txLabel m ≲ ‖k - m‖) := by
  obtain ⟨_, _, g⟩ := see_nominal hi
  have f := see hi g hk
  have e := see hi g hm
  obtain ⟨hp, hx⟩ := Ev.and_iff.mp hi
  have s := (TxTrials.stable hk hm hp hx).shift (mark i.epoch)
  have b : k - m ≲ 1 := by vdom [hk, hm]
  have hd : Cv (txScale * ‖k - m‖) 0 := by
    apply cv_zero_iff.mpr
    dominance only [b, cv_zero_iff.mp scale_zero]
  constructor
  · exact (f.tag_diff e s hd).trans (by dominance only [scale_zero.dom])
  · have h := snap_diff hi (close hi hk) (close hi hm) (f.foot_diff e s hd)
    have v : Ev (‖i.txLabel k - i.txLabel m‖ ≤ ‖snap i (seed i k) - snap i (seed i m)‖) := by
      evt [label hi hk, label hi hm] with a c
      rw [a, c, ← X.tail_sub]
      exact le_trans (X.norm_tail_le _) (le_max_left _ _)
    dominance only [h, v, scale_zero.dom]

def rho [Cur] (i : Kit.Lens) (k : TxKnob) :=
  gain i (seed i k) * (freq (stalk stationI (i.txLeg k)))⁻¹

lemma capture : Photo i k (key i k) (rho i k) := by
  obtain ⟨_, _, g⟩ := see_nominal hi
  have f := see hi g hk
  have c := close hi hk
  refine {
    size := f.size
    fits := f.ok.mono fun h => h.toFits
    turn := f.turn
    enter := f.enter
    key := (mark_key hi c).and ((label hi hk).mono fun e => e.symm)
    metric := station_g hi hk
    scale := ?_
    near := ?_
    travel := ?_
    sharp := ?_
    fan := ?_ }
  · obtain ⟨gp, gu, gl⟩ := balance hi c
    obtain ⟨p, u, l⟩ := f.freq_size
    unfold rho
    refine ⟨?_, ?_, ?_⟩
    · exact (gp.and p).mono fun ⟨a, b⟩ => mul_pos a (inv_pos.mpr b)
    · dominance only [gu, l]
    · dominance only [gl, p, u]
  · unfold Fleck
    dominance only [scale, (proximity hi hk (near hi hk) scale_zero).2]
  · evt [f.ok, returns hi c, (near hi hk).t] with h e t
    have t' : i.t = (i.txLeg k).t := t.symm
    unfold key
    rw [e, t']
    unfold seed
    rw [momentum_foot h.live, smul_smul, mul_neg]
    rfl
  · rintro ⟨d, hd, s⟩
    have dc : Cv d 0 := by
      unfold shutter at hd
      exact cv_zero_iff.mpr (by dominance only [hd])
    exact (proximity hi hk (s.shift (mark i.epoch)) dc).2.of_ordinary.trans hd
  · rintro ⟨d, hd, s⟩ θ ht
    obtain ⟨a, b, q, w⟩ := fan f g (s.shift (mark i.epoch)) ht
    exact ⟨a, b, q, w.of_ordinary.trans hd⟩

end

lemma background : Usually Background := by
  generic[6] e =>
    have w := demand% station_winds
    refine ⟨?_, demand% station_wideZoom, (demand% moored).journey, ?_, ?_, ?_⟩
    · intro i hi
      exact (demand% Kit.cast_anchor) (.rule i) hi (Ev.all (by rintro _ ⟨_, _, h, _⟩; cases h))
    · evt [w, demand% station_period] with w h
      rw [← h]
      exact w.wide_echo
    · intro y hy
      exact ((demand% flatStation_roomy).tube.region _ (subset_closure hy)).1
    · exact w.mono fun h => CoreModel.wide_eq h.opt.good h.opt.pos h.opt.periodic .inner

end Plate.Camera
end

-- end internal

public theorem photos : Usually Photos := /-impl-/
  open Plate.Camera in by
    generic[4] e =>
      have : Plate.Camera.Background := demand% background
      have : Ladder := demand% ladder
      have : TxPrep := demand% txPrep
      have : TxTrials := demand% txTrials
      exact ⟨fun hi hk => ⟨_, _, capture hi hk⟩, fun hi hk hm => stable hi hk hm⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

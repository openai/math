module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.ConnectingTrajectories
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.RegionGeometry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Strip
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Basic
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Carrying arrays

Through the playing windows of the outgoing and incoming journeys.
Here:

* `Show.sweep`: the aperture performance, with no alignment needs.
* `road_co` etc.: packed travel through alignment maneuvers.
* `Show.carry`: keep resolution control through the whole trip.
  We can **concatenate** travels of the three slabs;
  in particular one leg is cut right out of the sweep.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.TwoRegionControl.Assembly

open Analysis.AsymptoticField Return Kick Set Metric
open scoped FastCol

variable [Scale]

/-!
## Aperture sweep

A bridge between full stretches, covering approach, dwell, shear
(including reset) and departure. We ensure:

* trajectories of all labels in the aperture;
* the extra geometric data asked for in `Sweep`;
* resolution of slabs at scale 1 and with permission for
  a tight gap.

Before playback the aperture moves by pure stretch. So
also during playback we can treat each path slice as a
common postmap applied to stretched positions.
-/

lemma mono_untick {a z} (h : a < z) : Monotone (untick a z) := by
  intro t u le
  apply (strictMono_tick h).le_iff_le.mp
  rwa [tick_untick h, tick_untick h]

variable [Params]

section Sweeping

/-- Stretch schedules from the layout: same ramp in opposite directions. -/
public def ramps (l : Layout.Plan) : Ramps where
  down t := l.step (1 - untick tApproach tDwell t)
  up t := l.step (untick tDepart tPack t)

public theorem ramps_good {q l} (h : Layout.Correct q l) :
    (ramps l).Good (q ^ 4) := by
  have a := approach_lt_dwell
  have b := depart_lt_pack
  have ma : MapsTo (fun t => 1 - untick tApproach tDwell t) approachTime I :=
    fun _ ht => Icc.one_sub_mem (untick_mem a ht)
  have mb : MapsTo (untick tDepart tPack) departTime I := fun _ ht => untick_mem b ht
  unfold ramps
  constructor
  · exact h.step_ni.comp
      ((NearlyInternalOn.const 1).sub ((ni_untick ..).mono (subset_univ _))) ma
  · exact fun _ ht _ hu le => h.step_mono (ma hu) (ma ht) (sub_le_sub_left (mono_untick a le) _)
  · simp only [untick_left, sub_zero, h.step_one]
  · simp only [untick_right a, sub_self, h.step_zero]
  · exact h.step_ni.comp ((ni_untick ..).mono (subset_univ _)) mb
  · exact fun _ ht _ hu le => h.step_mono (mb ht) (mb hu) (mono_untick b le)
  · simp only [untick_left, h.step_zero]
  · simp only [untick_right b, h.step_one]

lemma step_range {q l} (h : Layout.Correct q l) {t} (ht : t ∈ I) :
    l.step t ∈ Icc 1 (q ^ 4) :=
  ⟨h.step_zero ▸ h.step_mono (left_mem_Icc.mpr zero_le_one) ht ht.1,
    h.step_one ▸ h.step_mono ht (right_mem_Icc.mpr zero_le_one) ht.2⟩

/-! ### Stretch during playback -/

/-- What we carry across all the windows of the sweep, at each slice.
Unit volume form in the aperture labels; spatial estimates in the slab labels. -/
structure Face (Q : 𝓡) (F : Frame) : Prop where
  det : ∀ x ∈ aperture Q, (jacobianWithin univ F x).det = 1
  res : Resolution Q (fee 315) 1 True (fun _ => F ∘ aim Q)

def Faced {s a z f g} {Q}
    (p : Bridge s (aperture Q) nook a z f g) : Prop :=
  ∀ t ∈ Icc a z, Face Q (p.path t)

lemma Faced.join {s a b z f g h Q} {p : Bridge s (aperture Q) nook a b f g}
    {q : Bridge s (aperture Q) nook b z g h}
    (hp : Faced p) (hq : Faced q) : Faced (p.join q) :=
  p.join_prop q (P := fun _ => Face Q) hp hq

variable {a z q k : 𝓡} {v w : Wind} {U : Set AsymptoticVector3} {R : ℝ}

namespace Clip

variable (c : Clip a z v w U nook R) {t : 𝓡} (ht : t ∈ I)

include ht

/-- Verify the certificate from a sufficiently cheap postmap.
For the jet test we can indeed undo the stretch on a neighborhood. -/
lemma stretched {Q} (hk : k ≠ 0) (hm : MapsTo (stretch k) (aperture Q) U)
    (hr : R ≤ e 201) {F} (hf : EqOn F (c.map t ∘ stretch k) (aperture Q)) :
    Stretched Q k F where
  jet x hx := by
    refine ((c.post.jet t ht _ (hm hx)).mono_set (closedBall_subset_closedBall
      (by trop [hr, c.price.1]))).congr ?_
    have gc := continuousOn_univ.mp (regular_stretch k⁻¹).continuousOn
    have hx' : stretch k x ∈ stretch k⁻¹ ⁻¹' aperture Q := by
      rwa [mem_preimage, stretch_inv hk]
    filter_upwards [((isOpen_aperture Q).preimage gc).mem_nhds hx'] with y hy
    rw [Function.comp_apply, hf hy, Function.comp_apply, stretch_inv' hk]
  lip hx hy := by
    rw [hf hx, hf hy]
    exact (c.post.lip _ ht (hm hx) (hm hy)).trans
      (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  co hx hy := by
    rw [hf hx, hf hy]
    exact (c.post.co _ ht (hm hx) (hm hy)).trans
      (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

lemma face [FarApart] (hq : Pull q) (hk : k ∈ Icc 1 (q ^ 4))
    (hm : MapsTo (stretch k) (aperture (q ^ 4)) U) :
    Face (q ^ 4) (c.map t ∘ stretch k) where
  det x hx := by
    have hs := ((regular_stretch k).regAt Filter.univ_mem (x := x)).diff
    rw [jacobianWithin_comp (c.post.jet _ ht _ (hm hx)).reg.diff hs, Matrix.det_mul,
      det_stretch (zero_lt_one.trans_le hk.1).ne', c.post.det t ht _ (hm hx), mul_one]
  res := by
    rw [Function.comp_assoc]
    exact (Layout.stretch_res hk).clip hq.Q_pos.ne' (by trop []) (by trop [])
      c ht (fun _ _ hx => hm (aim_mem hq.Q_pos.ne' hx))

end Clip

variable [FarApart]

/-- A stretch interval with schedule `r`. Ask for the stretched property
also up to equality on the aperture. -/
def Stretching {s f g Q}
    (p : Bridge s (aperture Q) nook a z f g) (r : 𝓡 → 𝓡) : Prop :=
  ∀ t ∈ Icc a z, ∀ F, EqOn F (p.path t) (aperture Q) → Stretched Q (r t) F

/-- For approach or departure, when the ideal is a pure stretch. -/
lemma Clip.sweep {K : 𝓡 → 𝓡} (hq : Pull q) (hn : NearlyInternalOn K I)
    (hr : MapsTo K I (Icc 1 (q ^ 4))) {f g}
    (hf : stretch (K 0) = f) (hg : stretch (K 1) = g)
    (ht : ∀ x ∈ aperture (q ^ 4), CTraj v (fun t => stretch (K t) x) I)
    (c : Core a z v w (e 205)) :
    ∃ p : Bridge (single w) (aperture (q ^ 4)) nook a z f g,
      Faced p ∧ Stretching p (K ∘ untick a z) := by
  have nz {t} (h : t ∈ I) := (zero_lt_one.trans_le (hr h).1).ne'
  have hm (t) (h : t ∈ I) : MapsTo (stretch (K t)) (aperture (q ^ 4)) plusBall :=
    fun _ hx => mem_closedBall_zero_iff.mpr ((hq.norm_stretch (hr h) hx).trans (by trop []))
  let p := Bridge.direct v zero_le_one (F := fun t => stretch (K t))
    (regularOn_stretch.ni.comp
      ((hn.comp NearlyInternalOn.id.fst (fun _ h => h.1)).prod NearlyInternalOn.id.snd)
      (fun _ h => nz h.1))
    (fun _ _ => (regular_stretch _).mono (subset_univ _))
    hm (fun _ _ => congrFun hf _) (fun _ _ => congrFun hg _) ht
  refine ⟨c.play p, fun t h => ?_, fun t h => ?_⟩
  · have h := untick_mem c.lt h
    exact c.face h hq (hr h) (hm _ h)
  · have h := untick_mem c.lt h
    exact fun _ => c.stretched h (nz h) (hm _ h) (by trop [])

/-- From dwell or shear. The ideal holds still (stretch factor 1).
The postmap itself is the chart `F`, up to normalization of time. -/
lemma Clip.rest (hq : Pull q) (hm : aperture (q ^ 4) ⊆ U)
    (c : Clip a z 0 w U nook R) {F : Wind} (hf : c.map = F ∘ tick a z) :
    ∃ p : Bridge (single w) (aperture (q ^ 4)) nook a z id id,
      Faced p ∧ ∀ t, p.path t = F t := by
  let p := Bridge.still (v := 0) (room := U) zero_le_one RegularOn.id
    (fun _ hx => hm hx) (fun _ _ _ _ => rfl)
  refine ⟨c.play p, fun t h => ?_, fun t => ?_⟩
  · have g := c.face (untick_mem c.lt h) hq ⟨le_rfl, hq.Q_large.le⟩
    rw [stretch_one] at g
    exact g (fun _ hx => hm hx)
  · change c.map (untick a z t) = F t
    rw [hf, Function.comp_apply, tick_untick c.lt]

/-! ### Sweep, made of approach, dwell, shear and departure -/

namespace Show
variable [Capacity] (j : Show)

abbrev gate := aperture j.d.Q
abbrev arch := stretch j.d.Q

lemma approach :
    ∃ p : Bridge (single (stream j.u)) j.gate nook tApproach tDwell j.arch id,
      Faced p ∧ Stretching p (ramps j.layout).down :=
  j.reel.approach.sweep (K := fun t => j.layout.step (1 - t)) j.good.q
    (j.correct.step_ni.comp ((NearlyInternalOn.const 1).sub NearlyInternalOn.id)
      (fun _ => Icc.one_sub_mem))
    (fun _ h => step_range j.correct (Icc.one_sub_mem h))
    (by rw [sub_zero, j.correct.step_one])
    (by rw [sub_self, j.correct.step_zero, stretch_one])
    j.correct.approaches

lemma depart :
    ∃ p : Bridge (single (stream j.u + j.b)) j.gate nook tDepart tPack id j.arch,
      Faced p ∧ Stretching p (ramps j.layout).up :=
  j.reel.depart.sweep j.good.q j.correct.step_ni
    (fun _ => step_range j.correct)
    (by rw [j.correct.step_zero, stretch_one])
    (by rw [j.correct.step_one])
    j.correct.departs

lemma dwell :
    ∃ p : Bridge (single (stream j.u)) j.gate nook tDwell tTurn id id,
      Faced p ∧ ∀ t, p.path t = j.d.dwell.chart t := by
  have hm : j.gate ⊆ Dwell.sideBall := fun _ hx =>
    mem_closedBall_zero_iff.mpr ((j.good.q.norm_aperture hx).trans (by trop []))
  exact j.pause.rest j.good.q hm rfl

lemma shear :
    ∃ p : Bridge (single (stream j.u + j.b)) j.gate nook tTurn tDepart id id,
      Faced p ∧ ∀ t, p.path t = j.reel.shear.map t := by
  exact j.scan.rest j.good.q j.good.q.aperture_subset_tube rfl

abbrev Pass := Bridge j.sched j.gate nook tApproach tPack j.arch j.arch

lemma aperture_pass [HarmCol] :
    ∃ p : j.Pass, Faced p ∧ Sweep j.u j.d (ramps j.layout) j.b p.path := by
  obtain ⟨a, ha, a'⟩ := j.approach
  obtain ⟨b, hb, b'⟩ := j.dwell
  obtain ⟨c, hc, c'⟩ := j.shear
  obtain ⟨d, hd, d'⟩ := j.depart
  let l : Bridge j.sched .. := (a.join b).pre le_rfl
  let r : Bridge j.sched .. := (c.join d).sw le_rfl
  let p := l.join r
  have hl : Faced l := ha.join hb
  have hr : Faced r := hc.join hd
  have h : Faced p := hl.join hr
  refine ⟨p, h, {
    ni := p.ni
    reg := p.reg
    det := fun _ ht => (h _ ht).det
    loc := fun _ ht _ hx => p.loc _ ht hx
    pre := fun _ hx => p.traj_pre r.le hx
    sw := fun _ hx => p.traj_sw l.le hx
    sound_pre := sound_pre j.active
    sound_sw := sound_sw j.active j.breeze
    start := p.start
    finish := p.finish
    approach := fun t ht => a' t ht _ ((l.join_left r (ht.2.trans b.le)).trans
      (a.join_left b ht.2))
    depart := fun t ht => d' t ht _ ((l.join_right r (c.le.trans ht.1)).trans
      (c.join_right d ht.1))
    dwell := fun t ht => ?_
    shear := ⟨_, j.reel.shear.shape, fun t ht => ?_⟩
  }⟩
  · rw [← b' t]
    exact (l.join_left r ht.2).trans (a.join_right b ht.1)
  · rw [← c' t]
    exact (l.join_right r ht.1).trans (c.join_left d ht.2)

/-- Sweep through the aperture. -/
public theorem sweep [HarmCol] :
    ∃ G, Sweep j.u j.d (ramps j.layout) j.b G := by
  obtain ⟨_, _, s⟩ := j.aperture_pass
  exact ⟨_, s⟩

end Show

end Sweeping

/-!
## Through alignment

We carry the packed slab array through placement and registration
using roads (`Align.Roads`). The common road map at any time has
gas to spare: full jet bounds independent of Q. Incompressibility
gives lower differential bounds. On the small packing ball, by
linearization, also inverse Lipschitz.

Consequently these common maps also take resolutions to resolutions
without loss of Q powers; and keep the entering positions in a bunch.
-/

section
variable [FarApart] {v F : Wind} (h : Align.Roads v packed (fee 304) F)
include h

lemma road_rides (hv : Motor v (e 183) (e 183)) : Rides I packed (fee 304) v F where
  __ := h
  sound := {
    ni := hv.reg.ni.mono (subset_univ _)
    reg t _ := hv.reg.comp ((RegularOn.const t).prod RegularOn.id) (mapsTo_univ _ _)
    div _ _ _ _ := hv.div _ _
    jet t _ x _ := by
      refine ((hv.jet (t, x)).right ?_).mono (by trop [])
      intro y hy
      rw [mem_closedBall_zero_iff] at hy ⊢
      trop [hy]
  }

variable {t : 𝓡} (ht : t ∈ I) {x y : AsymptoticVector3} (hx : x ∈ packed) (hy : y ∈ packed)
include ht

lemma road_det (hv : Motor v (e 183) (e 183)) {s} (hs : s ∈ I) {r : 𝓡}
    (e : EqOn (F s) (fun x => r • x) packed) :
    (jacobianWithin univ (F t) 0).det = r ^ 3 := by
  have z : 0 ∈ packed := mem_closedBall_self (Real.exp_pos _).le
  rw [Rides.det_eq (road_rides h hv) (Real.exp_pos _) ordConnected_Icc isOpen_packed
      z t ht s hs,
    jacobianWithin_congr (e.eventuallyEq_of_mem (isOpen_packed.mem_nhds z)), det_jacobianWithin_scale]

include hx hy

lemma road_lip : ‖F t x - F t y‖ ≤ fee 305 * ‖x - y‖ :=
  ((h.reg t ht).lip_of_cjet isOpen_packed (fun _ => segment_closedBall hy hx)
    (by trop []) (h.jet t ht)).trans (by trop [])

/-- Inverse Lipschitz at any time if there's a dilation at some time. -/
lemma road_co (hv : Motor v (e 183) (e 183))
    {s} (hs : s ∈ I) {r : 𝓡} (hr : 1 ≤ ‖r‖)
    (e : EqOn (F s) (fun x => r • x) packed) :
    ‖x - y‖ ≤ fee 305 * ‖F t x - F t y‖ := by
  -- Linearize differences at the origin of the packing ball.
  have pos : 0 < (fee 304)⁻¹ := by trop []
  have err := (h.reg t ht).approx_closedBall isOpen_packed (h.jet t ht) pos Subset.rfl hy hx
  -- Pay for inverse differential from determinant control.
  have hd : 1 ≤ ‖(jacobianWithin univ (F t) 0).det‖ := by
    rw [road_det h ht hv hs e]
    trop [hr]
  have jet := h.jet t ht 0 (mem_closedBall_self (Real.exp_pos _).le)
  have low := jet.dirDerivWithin_lower (K := fee 305) pos (norm_pos_iff.mp (by trop [hd]))
    (by trop [hd]) (x - y)
  trop [err, low]

end

namespace Show

variable [Capacity] (j : Show)

lemma seat_reg (i) : RegularOn (seat j.d.q) (slab i) := by
  obtain ⟨_, p⟩ := j.correct.packs
  exact (p.reg i 1 ⟨zero_le_one, le_rfl⟩).congr (fun _ hx => (p.finish i _ hx).symm)

lemma seat_resolution :
    Resolution j.d.Q Layout.price ‖j.d.q‖⁻¹ False (fun _ => seat j.d.q) := by
  obtain ⟨_, p⟩ := j.correct.packs
  obtain ⟨_, r, -, e⟩ := p.res 1 ⟨zero_le_one, le_rfl⟩
  rw [e rfl] at r
  exact r.congr (fun i _ hx => (p.finish i _ hx).symm)

variable [FarApart]

lemma seat_map (i) : MapsTo (seat j.d.q) (slab i) packed :=
  fun _ hx => mem_closedBall_zero_iff.mpr
    ((Layout.seat_small j.good.q hx).trans (by trop []))

variable {v F : Wind} (h : Align.Roads v packed (fee 304) F)
include h

lemma seated_resolution (hv : Motor v (e 183) (e 183))
    {s} (hs : s ∈ I) {r : 𝓡} (hr : 1 ≤ ‖r‖)
    (e : EqOn (F s) (fun x => r • x) packed)
    {t} (ht : t ∈ I) :
    Resolution j.d.Q (fee 310) ‖j.d.q‖⁻¹ False (fun _ => F t ∘ seat j.d.q) :=
  j.seat_resolution.after j.good.q.Q_pos.ne' j.seat_map
    (fun _ hx => (((h.jet t ht _ hx).mono (show _ ≤ fee 305 from by trop [])).mono_set
      (closedBall_subset_closedBall (by trop []))).toOffset)
    (fun _ _ hx hy => road_co h ht hx hy hv hs hr e) (by trop []) (by trop []) (by trop [])

lemma seated_bunch {i k x y} (hx : x ∈ slab i) (hy : y ∈ slab k)
    {t} (ht : t ∈ I) :
    ‖F t (seat j.d.q x) - F t (seat j.d.q y)‖ ≤ (fee 318)⁻¹ :=
  (road_lip h ht (j.seat_map i hx) (j.seat_map k hy)).trans (by
    trop [Layout.seat_small j.good.q hx, Layout.seat_small j.good.q hy])

end Show

/-!
## Whole trip

We use:

* bridges per slab (bundled);
* a resolution policy for outgoing / incoming uniform over
  different legs, allowing composition;
* the sweep bridge itself as source of the aperture carry;
* road bridges for the common movement of the packed arrays through
  placement/registration.
-/

/-! ### Bundle of three bridges -/

abbrev Sites := Fin 3 → Frame

structure Bundle (s : Schedule) (room : Set AsymptoticVector3) (a z : 𝓡) (f g : Sites) where
  leg (i) : Bridge s (slab i) room a z (f i) (g i)

/-- Which resolution scales and gaps are acceptable where. -/
structure Policy where
  tight : 𝓡 → Prop
  scale : 𝓡 → ℝ → Prop

variable {s : Schedule} {room : Set AsymptoticVector3} {a b z : 𝓡} {f g h : Sites} {v w : Wind}

namespace Bundle

def slice (p : Bundle s room a z f g) (t : 𝓡) : Sites :=
  fun i => (p.leg i).path t

def join (p : Bundle s room a b f g) (q : Bundle s room b z g h) :
    Bundle s room a z f h :=
  ⟨fun i => (p.leg i).join (q.leg i)⟩

def pre (p : Bundle (single v) room a z f g) (hz : z ≤ tTurn) :
    Bundle (switch v w) room a z f g :=
  ⟨fun i => (p.leg i).pre hz⟩

def sw (p : Bundle (single w) room a z f g) (ha : tTurn ≤ a) :
    Bundle (switch v w) room a z f g :=
  ⟨fun i => (p.leg i).sw ha⟩

def play {U R} (p : Bundle (single v) U 0 1 f g) (c : Clip a z v w U room R) :
    Bundle (single w) room a z f g :=
  ⟨fun i => c.play (p.leg i)⟩

/-- Paying slice-by-slice in local units. We'll trade this fee for a
slightly larger one to get our final results in slot coordinates. -/
def Paid (p : Bundle s room a z f g) (Q : 𝓡) (P : Policy) (t : 𝓡) : Prop :=
  ∃ δ, Resolution Q (fee 315) δ (P.tight t) (p.slice t) ∧ P.scale t δ

def Funded (p : Bundle s room a z f g) (Q : 𝓡) (P : Policy) : Prop :=
  ∀ t ∈ Icc a z, p.Paid Q P t

variable {Q : 𝓡} {P : Policy}

section

variable (p : Bundle s room a b f g) (q : Bundle s room b z g h) {t : 𝓡}

lemma left (hl : t ≤ b) (i) :
    EqOn ((p.join q).slice t i) (p.slice t i) (slab i) :=
  (p.leg i).join_left _ hl

lemma right (hl : b ≤ t) (i) :
    EqOn ((p.join q).slice t i) (q.slice t i) (slab i) :=
  (p.leg i).join_right _ hl

lemma seam (i) : EqOn ((p.join q).slice b i) (g i) (slab i) :=
  (p.left q le_rfl i).trans (p.leg i).finish

lemma paid_left (le : t ≤ b) (h : p.Paid Q P t) : (p.join q).Paid Q P t := by
  obtain ⟨_, r, m⟩ := h
  exact ⟨_, r.congr (p.left q le), m⟩

lemma paid_right (le : b ≤ t) (h : q.Paid Q P t) : (p.join q).Paid Q P t := by
  obtain ⟨_, r, m⟩ := h
  exact ⟨_, r.congr (p.right q le), m⟩

variable {p q}

lemma Funded.join (hp : p.Funded Q P) (hq : q.Funded Q P) :
    (p.join q).Funded Q P := by
  intro t ht
  rcases le_total t b with le | le
  · exact p.paid_left q le (hp t ⟨ht.1, le⟩)
  · exact p.paid_right q le (hq t ⟨le, ht.2⟩)

end

variable [FarApart] {p : Bundle s nook a z f g}

lemma Funded.cost (hp : p.Funded Q P) (i) : (p.leg i).Cost (fee 315) := by
  intro t ht
  obtain ⟨_, r, _⟩ := hp t ht
  exact r.affordable i (by trop [])
    (fun _ hx => (nook_small ((p.leg i).loc _ ht hx)).le.trans (by trop []))

lemma Funded.slot_res (hp : p.Funded Q P) (hne : Q ≠ 0) (o)
    {t} (ht : t ∈ Icc a z) :
    ∃ δ, Resolution Q carryFee δ (P.tight t) (fun i => slot o (p.leg i).path t) ∧
      P.scale t δ := by
  obtain ⟨_, r, m⟩ := hp t ht
  exact ⟨_, r.toSlot hne (fun i => (p.leg i).loc t ht) o, m⟩

/-- Transfer a resolution estimate on the ideal motion. -/
lemma play_paid {U R} (b : Bundle (single v) U 0 1 f g)
    (c : Clip a z v w U room R) (hne : Q ≠ 0)
    {t} (ht : t ∈ Icc a z) {A δ} (ha : A ∈ Icc 1 (fee 310))
    (r : Resolution Q A δ False (b.slice (untick a z t)))
    (k : P.scale t δ) :
    (b.play c).Paid Q P t := by
  have h := untick_mem c.lt ht
  have res := r.clip hne ha.1 ha.2 c h (fun i => (b.leg i).loc _ h)
  exact ⟨_, res.relax False.elim, k⟩

def ofLayout {F} (m : Layout.Moves v F)
    (hf : ∀ i, ∀ s ∈ slab i, F i 0 s = f i s)
    (hg : ∀ i, ∀ s ∈ slab i, F i 1 s = g i s) :
    Bundle (single v) plusBall 0 1 f g :=
  ⟨fun i => Bridge.direct v zero_le_one (m.ni i) (m.reg i)
    (fun _ h _ hx => mem_closedBall_zero_iff.mpr
      ((m.loc _ h _ _ hx).trans (by trop [])))
    (fun _ => hf i _) (fun _ => hg i _) (m.traj i)⟩

end Bundle

namespace Show

variable [Capacity] [FarApart] (j : Show)

def outgoing : Policy where
  tight t := t ∈ Ioo tApproach tPack
  scale t δ := (t ∈ Icc tLoad tPack → δ = 1) ∧ (t = tBack → δ = ‖j.d.q‖⁻¹)

def incoming : Policy where
  tight _ := False
  scale t δ := (t = tGap → δ = 1) ∧ (t = tEnter → δ = ‖j.d.q‖⁻¹)

abbrev Out := Bundle j.sched nook
abbrev In := Bundle (single (localWind 0 j.u)) nook

abbrev loaded := loadAt j.d.Q
abbrev spread : Sites := fun _ => fullStretch j.d.Q
abbrev seats : Sites := fun _ => seat j.d.q
abbrev grown : Sites := fun _ x => Nscl • seat j.d.q x
abbrev finalSites := unpackAt j.d.Q

omit [FarApart] in
lemma Q_ne : j.d.Q ≠ 0 := j.good.q.Q_pos.ne'

/-! ### Layout legs -/

omit [Scale] [Capacity] in
lemma price : Layout.price ∈ Icc 1 (fee 310) := ⟨by trop [], by trop []⟩

lemma loading :
    ∃ b : j.Out tLoad tApproach j.loaded j.spread, b.Funded j.d.Q j.outgoing := by
  obtain ⟨_, m⟩ := j.correct.loads
  let b := Bundle.ofLayout (f := j.loaded) (g := j.spread) m.toMoves m.start m.finish
  refine ⟨(b.play j.reel.load).pre watch.approach_turn.le, fun t ht => ?_⟩
  have lt : t < tBack := ht.2.trans_lt (watch.approach_turn.trans turn_lt_back)
  exact b.play_paid j.reel.load j.Q_ne ht price (m.res _ (untick_mem j.reel.load.lt ht))
    ⟨fun _ => rfl, fun e => (lt.ne e).elim⟩

lemma packing :
    ∃ b : j.Out tPack tPlace j.spread j.seats, b.Funded j.d.Q j.outgoing := by
  obtain ⟨_, m⟩ := j.correct.packs
  let b := Bundle.ofLayout (f := j.spread) (g := j.seats) m.toMoves m.start m.finish
  refine ⟨(b.play j.reel.pack).sw watch.turn_pack.le, fun t ht => ?_⟩
  obtain ⟨_, r, e₀, -⟩ := m.res _ (untick_mem j.reel.pack.lt ht)
  have lt := ht.2.trans_lt place_lt_back
  exact b.play_paid j.reel.pack j.Q_ne ht price r
    ⟨fun h => e₀ (by rw [h.2.antisymm ht.1, untick_left]), fun e => (lt.ne e).elim⟩

lemma unpacking :
    ∃ b : j.In tUnpack tGap j.grown j.finalSites, b.Funded j.d.Q j.incoming := by
  obtain ⟨_, m⟩ := j.correct.unpacks
  let b := Bundle.ofLayout (f := j.grown) (g := j.finalSites) m.toMoves m.start m.finish
  refine ⟨b.play j.reel.unpack, fun t ht => ?_⟩
  obtain ⟨_, r, e₁⟩ := m.res _ (untick_mem j.reel.unpack.lt ht)
  have lt := enter_lt_unpack.trans_le ht.1
  exact b.play_paid j.reel.unpack j.Q_ne ht price r
    ⟨fun h => e₁ (by rw [h, untick_right j.reel.unpack.lt]), fun e => (lt.ne' e).elim⟩

/-! ### Lay through sweep -/

/-- Cut the slab motions out of the sweep. -/
def parade (p : j.Pass) : j.Out tApproach tPack j.spread j.spread :=
  ⟨fun _ => (p.relabel ((regular_aim j.d.Q).mono (subset_univ _))
    (fun _ hx => aim_mem j.Q_ne hx)).ends
      (fun _ _ => stretch_aim j.Q_ne _) (fun _ _ => stretch_aim j.Q_ne _)⟩

lemma parade_paid {p : j.Pass} (hp : Faced p) {t} (ht : t ∈ Ioo tApproach tPack) :
    (j.parade p).Paid j.d.Q j.outgoing t := by
  have lt : t < tBack := ht.2.trans watch.pack_back
  exact ⟨1, (hp t ⟨ht.1.le, ht.2.le⟩).res.relax (fun _ => ht),
    fun _ => rfl, fun e => (lt.ne e).elim⟩

/-- Through from loading to end of packing. -/
lemma through {p : j.Pass} (hp : Faced p) :
    ∃ b : j.Out tLoad tPlace j.loaded j.seats, b.Funded j.d.Q j.outgoing ∧
      ∀ t ∈ apertureTime, ∀ i, EqOn (b.slice t i) (p.path t ∘ aim j.d.Q) (slab i) := by
  obtain ⟨l, hl⟩ := j.loading
  obtain ⟨r, hr⟩ := j.packing
  let m := j.parade p
  refine ⟨(l.join m).join r, ?_,
    fun _ ht i => ((l.join m).left r ht.2 i).trans (l.right m ht.1 i)⟩
  -- Sweep pays in open interval (the only times permitting tight gaps).
  -- At the endpoints, charge to loading and packing.
  intro t ht
  rcases lt_or_ge t tPack with h | h
  · apply (l.join m).paid_left r h.le
    rcases le_or_gt t tApproach with g | g
    · exact l.paid_left m g (hl t ⟨ht.1, g⟩)
    · exact l.paid_right m g.le (j.parade_paid hp ⟨g, h⟩)
  · exact (l.join m).paid_right r h (hr t ⟨h, ht.2⟩)

/-! ### Packed legs -/

/-- A common road for all seats. -/
def aboard {F} (r : Align.Roads v packed (fee 304) F) {s u}
    (h₀ : EqOn (F 0) s packed) (h₁ : EqOn (F 1) u packed) :
    Bundle (single v) plusBall 0 1 (fun _ => s ∘ seat j.d.q) (fun _ => u ∘ seat j.d.q) :=
  ⟨fun i => (drive r h₀ h₁).relabel (j.seat_reg i) (j.seat_map i)⟩

lemma placement {F} (r : Align.Roads j.placing packed (fee 304) F)
    (h₀ : EqOn (F 0) id packed) :
    ∃ b : j.Out tPlace tBack j.seats (fun _ => F 1 ∘ seat j.d.q),
      b.Funded j.d.Q j.outgoing := by
  let b := j.aboard r h₀ (fun _ _ => rfl)
  refine ⟨(b.play j.reel.place).sw watch.turn_place.le, fun t ht => ?_⟩
  have res := j.seated_resolution r j.placingMotor (s := 0) ⟨le_rfl, zero_le_one⟩
    (r := 1) (by trop []) (fun _ hx => (h₀ hx).trans (one_smul _ _).symm)
    (untick_mem j.reel.place.lt ht)
  exact b.play_paid j.reel.place j.Q_ne ht ⟨by trop [], le_rfl⟩ res
    ⟨fun h => (pack_lt_place.not_ge (ht.1.trans h.2)).elim, fun _ => rfl⟩

lemma registration {F} (r : Align.Roads j.entry packed (fee 304) F)
    (h₁ : EqOn (F 1) (fun x => Nscl • x) packed) :
    ∃ b : j.In tEnter tUnpack (fun _ => F 0 ∘ seat j.d.q) j.grown,
      b.Funded j.d.Q j.incoming := by
  let b := j.aboard r (fun _ _ => rfl) h₁
  refine ⟨b.play j.reel.enter, fun t ht => ?_⟩
  have lt := ht.2.trans_lt unpack_lt_gap
  have res := j.seated_resolution r j.entryMotor ⟨zero_le_one, le_rfl⟩ (by trop []) h₁
    (untick_mem j.reel.enter.lt ht)
  exact b.play_paid j.reel.enter j.Q_ne ht ⟨by trop [], le_rfl⟩ res
    ⟨fun h => (lt.ne h).elim, fun _ => rfl⟩

structure Match (B : ReturnData) (f g : Sites) : Prop where
  connect (i) (x) (hx : x ∈ slab i) : g i x ∈ coveBall ∧ B (g i x) = f i x
  bunch {i k x y} (hx : x ∈ slab i) (hy : y ∈ slab k) :
    ‖g i x - g k y‖ ≤ (fee 318)⁻¹

variable {l : Shore} {B : ReturnData}

/-- Thus we can link up the seats. -/
lemma matched (h : Align.Success l B j.placing j.entry) :
    ∃ (f g : Sites) (a : j.Out tPlace tBack j.seats f) (b : j.In tEnter tUnpack g j.grown),
      a.Funded j.d.Q j.outgoing ∧ b.Funded j.d.Q j.incoming ∧ Match B f g := by
  obtain ⟨_, _, hf, hg, link⟩ := h.travel
  obtain ⟨a, ha⟩ := j.placement hf (fun _ hx => (link _ hx).1)
  obtain ⟨b, hb⟩ := j.registration hg (fun _ hx => (link _ hx).2.2.2)
  refine ⟨_, _, a, b, ha, hb, ⟨?_, fun hx hy => j.seated_bunch hg hx hy ⟨le_rfl, zero_le_one⟩⟩⟩
  intro i x hx
  obtain ⟨-, h, e, -⟩ := link _ (j.seat_map i hx)
  exact ⟨h, e⟩

/-! ### Conclusion in slot coordinates -/

def trip (a : j.Out tLoad tBack j.loaded f) (b : j.In tEnter tGap g j.finalSites)
    (p : j.Pass) : Trip where
  send i := slot pSide (a.leg i).path
  receive i := slot 0 (b.leg i).path
  openChart := p.path

variable [HarmCol]

lemma carries_trip
    {a : j.Out tLoad tBack j.loaded f} {b : j.In tEnter tGap g j.finalSites}
    {p : j.Pass}
    (ha : a.Funded j.d.Q j.outgoing) (hb : b.Funded j.d.Q j.incoming)
    (sa : ∀ i, EqOn (a.slice tPlace i) (j.seats i) (slab i))
    (sb : ∀ i, EqOn (b.slice tUnpack i) (j.grown i) (slab i))
    (m : Match B f g) (s : Sweep j.u j.d (ramps j.layout) j.b p.path)
    (pass : ∀ t ∈ apertureTime, ∀ i, EqOn (a.slice t i) (p.path t ∘ aim j.d.Q) (slab i)) :
    Carries j.u j.d (ramps j.layout) j.b B (j.trip a b p) := by
  have recu (i t x) : (j.trip a b p).receive i t x = rSide • (b.leg i).path t x :=
    zero_add _
  have arr (i x) (hx : x ∈ slab i) : (j.trip a b p).arrival i x = g i x := by
    rw [Trip.arrival, recu, inv_smul_smul₀ rSide_ne, (b.leg i).start hx]
  have charge : Charge (fee 315) carryFee := ⟨by trop [], by trop []⟩
  exact {
    send := fun i => j.outbound (ha.cost i) charge
    receive := fun i => j.inbound (hb.cost i) charge
    start := fun i _ hx => congrArg ofSide ((a.leg i).start hx)
    finish := fun i _ hx => by rw [recu, (b.leg i).finish hx]
    seated := fun i _ hx => ⟨congrArg ofSide (sa i hx),
      (recu ..).trans (congrArg (rSide • ·) (sb i hx))⟩
    aligned := fun i _ hx => by
      obtain ⟨h, e⟩ := m.connect i _ hx
      rw [arr i _ hx, e]
      exact ⟨h, congrArg ofSide ((a.leg i).finish hx)⟩
    bunch := fun hx hy => by
      rw [arr _ _ hx, arr _ _ hy]
      exact m.bunch hx hy
    aperture := s
    passes := fun i t ht _ hx => congrArg ofSide (pass t ht i hx)
    send_res := fun _ ht => ha.slot_res j.Q_ne pSide ht
    receive_res := fun _ ht => hb.slot_res j.Q_ne 0 ht
  }

/-- Carry the slabs through to arrival rooms. -/
public theorem carry (h : Align.Success l B j.placing j.entry) :
    ∃ c, Carries j.u j.d (ramps j.layout) j.b B c := by
  obtain ⟨p, hp, s⟩ := j.aperture_pass
  obtain ⟨a, ha, pass⟩ := j.through hp
  obtain ⟨_, _, b, c, hb, hc, m⟩ := j.matched h
  obtain ⟨d, hd⟩ := j.unpacking
  refine ⟨_, j.carries_trip (ha.join hb) (hc.join hd) (a.seam b) (c.seam d) m s ?_⟩
  intro t ht i
  exact (a.left b (ht.2.trans pack_lt_place.le) i).trans (pass t ht i)

end Show
end HarmonicTransfer.TwoRegionControl.Assembly

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AssemblyCost
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Align
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Layout.Geometry
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Kick.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.SpatialPortEstimates
import OAI.Analysis.AsymptoticField.MVT

/-!
# Connecting trajectories

Internal interface, used in both side and arrival units.
* `Bridge`: a connection along trajectories, between two maps of
  labels. Supports velocity schedules since the effective velocity
  can switch at the turn.
* Join bridges, preserving their time slices.
* `Clip.play`: post-compose ideal bridge with the postmap, from
  normalized-time motor to slot-time actual field.
* Cost estimates for this playback (including the conversion from
  local space coordinates to the slot), and for the associated
  velocity fields.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.TwoRegionControl

open Set Metric Analysis.AsymptoticField Kick
open scoped FastCol

variable [Scale]

namespace Assembly

open Program Return

/-!
## Per-window playback data

Internal interface between the pulse builder and motion proofs.
`Clip` is for processing one window: we handle motion in local
space units and with window time normalized to length one. The
ideal velocities (`v`) are for normalized time; actual field (`w`)
is in slot time. A postmap as in Kick intertwines them.
-/

section

variable [Params]

def unitTime (a z : 𝓡) (w : Wind) : Wind :=
  fun t x => (z - a) • w (tick a z t) x

structure Short (a z : 𝓡) : Prop where
  lt : a < z
  short : ‖z - a‖ ≤ 1

structure Clip (a z : 𝓡) (v w : Wind) (U room : Set AsymptoticVector3) (R : ℝ) extends Short a z where
  map : Wind
  post : Post v (unitTime a z w) map U R
  price : R ∈ Icc 1 (e 181)
  loc : ∀ t ∈ I, MapsTo (map t) U room

abbrev nook : Set AsymptoticVector3 := {x | ‖x‖ ≤ wi 0.01}
abbrev rim : Set AsymptoticVector3 := {x | ‖x‖ = 1}

abbrev Core (a z v w) := Clip a z v w plusBall nook
abbrev Outer (a z v w) := Clip a z v w Dwell.mainBall rim

theorem rim_main [FarApart] {x} (hx : x ∈ Dwell.mainBall) : ‖x‖ = 1 := by
  have h : ‖(Pi.single 2 (-1) : AsymptoticVector3)‖ = 1 := by rw [Pi.norm_single]; trop []
  trop [h, Metric.mem_closedBall.mp hx]

variable [Capacity]

def localWind (p₀ : AsymptoticVector3) (u : Wave degree) : Wind :=
  fun t x => rSide⁻¹ • command u t (p₀ + rSide • x)

structure Scene (d : Base) (w : Wind) where
  map : Wind
  shape : Shear.Shape d.pilot map
  traj (x) (hx : x ∈ Shear.tube) :
    CTraj w (fun t => map t x) Shear.window

structure Reel (d : Base) (l : Layout.Plan) (entry placing b : Wind) (u : Wave degree) where
  enter : Core tEnter tUnpack entry (localWind 0 u) (e 181)
  unpack : Core tUnpack tGap l.unpack (localWind 0 u) (e 181)
  load : Core tLoad tApproach l.load (stream u) (e 181)
  approach : Core tApproach tDwell l.approach (stream u) (e 205)
  dwell : EqOn (stream u) d.dwell.velocity Dwell.window
  shear : Scene d (stream u + b)
  depart : Core tDepart tPack l.depart (stream u + b) (e 205)
  pack : Core tPack tPlace l.pack (stream u + b) (e 181)
  place : Core tPlace tBack placing (stream u + b) (e 181)
  loadOuter : Outer tLoad tApproach l.load (stream u) (e 181)
  approachOuter : Outer tApproach tDwell l.approach (stream u) (e 205)

/-- In motion proofs we'll work with a particular performance, with
fixed diagnoses and pulse. -/
structure Show where
  d : Base
  layout : Layout.Plan
  entry : Wind
  placing : Wind
  b : Wind
  u : Wave degree
  good : d.Good
  correct : Layout.Correct d.q layout
  entryMotor : Motor entry (e 183) (e 183)
  placingMotor : Motor placing (e 183) (e 183)
  breeze : Breeze b
  active : Active tEnter tBack u (e 140)
  reel : Reel d layout entry placing b u

end

/-! ## Bridges -/

section
open Function

/-- Which velocity on which times. -/
abbrev Schedule := Wind → Set 𝓡 → Prop

def single (v : Wind) : Schedule := fun w S => w = v ∧ S = univ

def switch (v w : Wind) : Schedule :=
  fun u S => u = v ∧ S = Iic tTurn ∨ u = w ∧ S = Ici tTurn

structure Bridge (s : Schedule) (L room : Set AsymptoticVector3) (a z : 𝓡) (f g : Frame) where
  path : Wind
  le : a ≤ z
  ni : NearlyInternalOn (uncurry path) (Icc a z ×ˢ L)
  reg (t) (ht : t ∈ Icc a z) : RegularOn (path t) L
  loc (t) (ht : t ∈ Icc a z) : MapsTo (path t) L room
  start : EqOn (path a) f L
  finish : EqOn (path z) g L
  follows {w S} : s w S → ∀ x ∈ L, CTraj w (fun t => path t x) (Icc a z ∩ S)

variable {s : Schedule} {L room : Set AsymptoticVector3} {a b z : 𝓡} {f g h : Frame} {v w : Wind}

namespace Bridge

def direct (v : Wind) (hz : a ≤ z) {F : Wind}
    (hn : NearlyInternalOn (uncurry F) (Icc a z ×ˢ L))
    (hr : ∀ t ∈ Icc a z, RegularOn (F t) L)
    (hl : ∀ t ∈ Icc a z, MapsTo (F t) L room)
    (hf : EqOn (F a) f L) (hg : EqOn (F z) g L)
    (ht : ∀ x ∈ L, CTraj v (fun t => F t x) (Icc a z)) :
    Bridge (single v) L room a z f g :=
  ⟨F, hz, hn, hr, hl, hf, hg, by rintro _ _ ⟨rfl, rfl⟩; rwa [inter_univ]⟩

theorem traj (p : Bridge (single v) L room a z f g) {x} (hx : x ∈ L) :
    CTraj v (fun t => p.path t x) (Icc a z) := by
  simpa only [inter_univ] using p.follows ⟨rfl, rfl⟩ x hx

def still (hz : a ≤ z) (hr : RegularOn f L) (hf : MapsTo f L room)
    (hv : ∀ x ∈ L, ∀ t ∈ Icc a z, v t (f x) = 0) :
    Bridge (single v) L room a z f f :=
  direct _ hz (F := fun _ => f) (hr.ni.comp NearlyInternalOn.id.snd fun _ h => h.2) (fun _ _ => hr)
    (fun _ _ => hf) (fun _ _ => rfl) (fun _ _ => rfl) fun x hx =>
      ⟨.const _, fun t ht => by
        rw [hv x hx t ht]
        exact (hasDerivAt_const t (f x)).hasDerivWithinAt⟩

def relabel (p : Bridge s L room a z f g) {L' : Set AsymptoticVector3} {r : Frame}
    (hr : RegularOn r L') (hm : MapsTo r L' L) :
    Bridge s L' room a z (f ∘ r) (g ∘ r) where
  path t := p.path t ∘ r
  le := p.le
  ni := p.ni.comp (NearlyInternalOn.id.fst.prod (hr.ni.comp NearlyInternalOn.id.snd fun _ h => h.2))
    fun _ h => ⟨h.1, hm h.2⟩
  reg t ht := (p.reg t ht).comp hr hm
  loc t ht := (p.loc t ht).comp hm
  start _ hx := p.start (hm hx)
  finish _ hx := p.finish (hm hx)
  follows h _ hx := p.follows h _ (hm hx)

/-- Change endpoints off the label set. -/
def ends (p : Bridge s L room a z f g) {f' g' : Frame}
    (hf : EqOn f f' L) (hg : EqOn g g' L) :
    Bridge s L room a z f' g' where
  __ := p
  start := p.start.trans hf
  finish := p.finish.trans hg

/-- Put a single-velocity bridge before the turn. -/
def pre (p : Bridge (single v) L room a z f g) (hz : z ≤ tTurn) :
    Bridge (switch v w) L room a z f g where
  __ := p
  follows := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x hx
    · exact (p.traj hx).mono inter_subset_left
    · refine ⟨(p.traj hx).ni.mono inter_subset_left, fun _ _ =>
        HasFDerivWithinAt.of_subsingleton fun _ ht _ hu => ?_⟩
      exact le_antisymm ((ht.1.2.trans hz).trans hu.2) ((hu.1.2.trans hz).trans ht.2)

/-- Put a single-velocity bridge after the turn. -/
def sw (p : Bridge (single w) L room a z f g) (ha : tTurn ≤ a) :
    Bridge (switch v w) L room a z f g where
  __ := p
  follows := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x hx
    · refine ⟨(p.traj hx).ni.mono inter_subset_left, fun _ _ =>
        HasFDerivWithinAt.of_subsingleton fun _ ht _ hu => ?_⟩
      exact le_antisymm ((le_trans ht.2 ha).trans hu.1.1) ((le_trans hu.2 ha).trans ht.1.1)
    · exact (p.traj hx).mono inter_subset_left

theorem traj_pre (p : Bridge (switch v w) L room a z f g) (hz : tTurn ≤ z) {x}
    (hx : x ∈ L) : CTraj v (fun t => p.path t x) (Icc a tTurn) :=
  (p.follows (.inl ⟨rfl, rfl⟩) _ hx).mono fun _ ht => ⟨⟨ht.1, ht.2.trans hz⟩, ht.2⟩

theorem traj_sw (p : Bridge (switch v w) L room a z f g) (ha : a ≤ tTurn) {x}
    (hx : x ∈ L) : CTraj w (fun t => p.path t x) (Icc tTurn z) :=
  (p.follows (.inr ⟨rfl, rfl⟩) _ hx).mono fun _ ht => ⟨⟨ha.trans ht.1, ht.2⟩, ht.1⟩

/-! ### Join -/

lemma any_deriv {x : 𝓡 → AsymptoticVector3} {S : Set 𝓡} (h : CTraj w x (Icc a b ∩ S))
    {t} (ht : t ∈ S) :
    HasDerivWithinAt x (w t (x t)) (Icc a b ∩ S) t := by
  by_cases hi : t ∈ Icc a b
  · exact h.deriv t ⟨hi, ht⟩
  · exact HasFDerivWithinAt.of_notMem_closure fun hm =>
      hi (closure_minimal inter_subset_left isClosed_Icc hm)

section

variable (p : Bridge s L room a b f g) (q : Bridge s L room b z g h)

def piece (t : 𝓡) := if t ≤ b then p.path t else q.path t

theorem piece_left {t} (ht : t ≤ b) : p.piece q t = p.path t := ite_eq_left ht

theorem piece_right {t} (ht : b ≤ t) : EqOn (p.piece q t) (q.path t) L := by
  unfold piece
  split_ifs with ht'
  · rw [ht'.antisymm ht]
    exact p.finish.trans q.start.symm
  · exact fun _ _ => rfl

theorem piece_prop {P : 𝓡 → Frame → Prop}
    (hp : ∀ t ∈ Icc a b, P t (p.path t)) (hq : ∀ t ∈ Icc b z, P t (q.path t)) :
    ∀ t ∈ Icc a z, P t (p.piece q t) := by
  intro t ht
  unfold piece
  split_ifs with hb
  · exact hp t ⟨ht.1, hb⟩
  · exact hq t ⟨le_of_not_ge hb, ht.2⟩

theorem piece_ni : NearlyInternalOn (uncurry (p.piece q)) (Icc a z ×ˢ L) :=
  NearlyInternalOn.Icc_prod_union (p.ni.congr fun _ h => congrFun (p.piece_left q h.1.2) _)
    (q.ni.congr fun _ h => p.piece_right q h.1.1 h.2)

theorem piece_follows {S} (hw : s w S) {x} (hx : x ∈ L) :
    CTraj w (fun t => p.piece q t x) (Icc a z ∩ S) := by
  refine ⟨(p.piece_ni q).comp (NearlyInternalOn.id.prod (.const x)) (fun _ h => ⟨h.1, hx⟩), ?_⟩
  have l : CTraj w (fun t => p.piece q t x) (Icc a b ∩ S) :=
    (p.follows hw x hx).congr fun _ h => congrFun (p.piece_left q h.1.2) _
  have r : CTraj w (fun t => p.piece q t x) (Icc b z ∩ S) :=
    (q.follows hw x hx).congr fun _ h => p.piece_right q h.1.1 hx
  intro t ht
  rw [← Icc_union_Icc_eq_Icc p.le q.le, union_inter_distrib_right]
  exact (any_deriv l ht.2).union (any_deriv r ht.2)

/-- Join two bridges; the left path owns the common vertex time,
but of course we have equality on the label set from either side. -/
def join : Bridge s L room a z f h where
  path := p.piece q
  le := p.le.trans q.le
  ni := p.piece_ni q
  reg := p.piece_prop q (P := fun _ F => RegularOn F L) p.reg q.reg
  loc := p.piece_prop q (P := fun _ F => MapsTo F L room) p.loc q.loc
  start := by rw [piece_left _ _ p.le]; exact p.start
  finish := (p.piece_right q q.le).trans q.finish
  follows hw _ hx := p.piece_follows q hw hx

theorem join_left {t} (ht : t ≤ b) : EqOn ((p.join q).path t) (p.path t) L :=
  fun _ _ => congrFun (p.piece_left q ht) _

theorem join_right {t} (ht : b ≤ t) : EqOn ((p.join q).path t) (q.path t) L :=
  p.piece_right q ht

theorem join_prop {P : 𝓡 → Frame → Prop}
    (hp : ∀ t ∈ Icc a b, P t (p.path t)) (hq : ∀ t ∈ Icc b z, P t (q.path t)) :
    ∀ t ∈ Icc a z, P t ((p.join q).path t) :=
  p.piece_prop q hp hq

end

end Bridge

variable {A : ℝ}

def Bridge.Cost (p : Bridge s L room a z f g) (A : ℝ) : Prop :=
  ∀ t ∈ Icc a z, Affordable L A (p.path t)

theorem Bridge.Cost.join {p : Bridge s L room a b f g} {q : Bridge s L room b z g h}
    (hp : p.Cost A) (hq : q.Cost A) :
    (p.join q).Cost A :=
  p.join_prop q (P := fun _ => Affordable L A) hp hq

/-! ### Playing clips -/

variable [Params] {U : Set AsymptoticVector3} {R : ℝ}

/-- Roads, as a bridge. -/
def drive [FarApart] {F} (h : Align.Roads v U A F)
    (hf : EqOn (F 0) f U) (hg : EqOn (F 1) g U) :
    Bridge (single v) U plusBall 0 1 f g :=
  Bridge.direct _ zero_le_one h.ni h.reg
    (fun _ ht _ hx => mem_closedBall_zero_iff.mpr
      ((h.norm_le _ ht _ hx).trans (by trop []))) hf hg h.traj

namespace Clip

variable (k : Clip a z v w U room R)

/-- Pull a function back to slot time and apply the postmap there. -/
def playPath (F : Wind) : Wind :=
  fun t => k.map (untick a z t) ∘ F (untick a z t)

theorem playPath_tick (F : Wind) (t) :
    k.playPath F (tick a z t) = k.map t ∘ F t := by
  rw [playPath, untick_tick k.lt]

def play (p : Bridge (single v) L U 0 1 f g) : Bridge (single w) L room a z f g :=
  Bridge.direct w k.lt.le (F := k.playPath p.path)
    (by
      have hn := k.post.ni.comp (NearlyInternalOn.id.fst.prod p.ni) fun _ h => ⟨h.1, p.loc _ h.1 h.2⟩
      exact hn.comp (((ni_untick a z).comp NearlyInternalOn.id.fst
        fun _ _ => trivial).prod NearlyInternalOn.id.snd)
        fun _ h => ⟨untick_mem k.lt h.1, h.2⟩)
    (fun _ ht =>
      have h := untick_mem k.lt ht
      (k.post.reg _ h).comp (p.reg _ h) (p.loc _ h))
    (fun _ ht =>
      have h := untick_mem k.lt ht
      (k.loc _ h).comp (p.loc _ h))
    (by
      intro x hx
      rw [playPath, untick_left]
      exact (k.post.start (p.loc 0 ⟨le_rfl, p.le⟩ hx)).trans (p.start hx))
    (by
      intro x hx
      rw [playPath, untick_right k.lt]
      exact (k.post.finish (p.loc 1 ⟨p.le, le_rfl⟩ hx)).trans (p.finish hx))
    (by
      intro x hx
      apply (ctraj_tick k.lt).mp
      simp only [playPath_tick]
      exact k.post.tracks Subset.rfl ordConnected_Icc _ (fun _ h => p.loc _ h hx) (p.traj hx))

theorem affordable {t} (ht : t ∈ I) : Affordable U (e 181) (k.map t) := by
  have hr := k.price
  intro x hx
  exact ((k.post.jet t ht _ hx).mono (hr.1.trans hr.2)).mono_set
    (closedBall_subset_closedBall (by trop [hr.1, hr.2]))

theorem play_cost {p : Bridge (single v) L U 0 1 f g} (hp : p.Cost A) {B}
    (ha : 1 ≤ A) (hc : A ^ 2 * e 181 ≤ B) :
    (k.play p).Cost B := by
  intro t ht
  have hu := untick_mem k.lt ht
  exact (hp _ hu).after (k.affordable hu) (p.loc _ hu) ha (k.price.1.trans k.price.2) hc

end Clip

/-! ### Clips on static ideals

When given a chart on the labels, make it a postmap:
the ideal trajectories here hold the label still.
-/

namespace Clip

def static (F : Wind) (ha : Short a z) (price : R ∈ Icc 1 (e 181))
    (ni : NearlyInternalOn (uncurry F) (Icc a z ×ˢ U))
    (reg : ∀ t ∈ Icc a z, RegularOn (F t) U)
    (start : EqOn (F a) id U) (finish : EqOn (F z) id U)
    (traj : ∀ x ∈ U, CTraj w (fun t => F t x) (Icc a z))
    (det : ∀ t ∈ Icc a z, ∀ x ∈ U, (jacobianWithin univ (F t) x).det = 1)
    (jet : ∀ t ∈ Icc a z, ∀ x ∈ U, JetBound (closedBall 0 R⁻¹) (F t) x 1)
    (loc : ∀ t ∈ Icc a z, MapsTo (F t) U room)
    (bi : ∀ t ∈ Icc a z, ∀ x y, x ∈ U → y ∈ U →
      ‖F t x - F t y‖ ≤ R * ‖x - y‖ ∧ ‖x - y‖ ≤ R * ‖F t x - F t y‖) :
    Clip a z 0 w U room R := by
  have mt := @tick_mem _ a z ha.lt.le
  refine ⟨ha, F ∘ tick a z, ?_, price, fun _ h => loc _ (mt h)⟩
  exact {
    ni := ni.comp
      (((ni_tick a z).comp NearlyInternalOn.id.fst (fun _ _ => trivial)).prod NearlyInternalOn.id.snd)
      fun _ h => ⟨mt h.1, h.2⟩
    reg _ h := reg _ (mt h)
    jet _ h := jet _ (mt h)
    det _ h := det _ (mt h)
    tracks := by
      intro J sub ord x xm xt
      rcases J.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
      · exact ⟨(NearlyInternalOn.const (0 : AsymptoticVector3)).congr (by simp), by simp⟩
      have along := (ctraj_tick ha.lt).mpr (traj _ (xm hs))
      refine (along.mono sub).congr fun t ht => congrArg (F (tick a z t)) ?_
      have xt' := xt.mono (ord.uIcc_subset hs ht)
      exact xt'.ni.eq_of_deriv_zero xt'.deriv
    start := by simpa only [comp_apply, tick_zero]
    finish := by simpa only [comp_apply, tick_one]
    lip _ h _ _ hx hy := (bi _ (mt h) _ _ hx hy).1
    co _ h _ _ hx hy := (bi _ (mt h) _ _ hx hy).2
  }

end Clip

namespace Show

variable [Capacity] [FarApart] (j : Show)

def dwellClip
    (hd : j.d.dwell.Flows U) (hl : ∀ t ∈ Dwell.window, MapsTo (j.d.dwell.chart t) U room) :
    Clip tDwell tTurn 0 (stream j.u) U room (e 201) :=
  .static _
    ⟨dwell_lt_turn, norm_turn_sub_dwell.le⟩
    ⟨by trop [], by trop []⟩
    hd.ni hd.reg hd.start hd.finish
    (fun x hx => (hd.traj x hx).congr_field fun _ ht => congrFun (j.reel.dwell ht) _)
    hd.det hd.jet hl
    (fun t h _ _ hx hy => hd.bilip t h hx hy)

def pause : Clip tDwell tTurn 0 (stream j.u) Dwell.sideBall nook (e 201) :=
  j.dwellClip j.good.dwell.side (fun _ h _ hx => j.good.dwell.side_norm _ h _ hx)

def pauseOuter : Outer tDwell tTurn 0 (stream j.u) (e 201) :=
  j.dwellClip j.good.dwell.main (fun _ h _ hx => j.good.dwell.main_norm _ h _ hx)

omit [Capacity] [FarApart] in
lemma shearShort : Short tTurn tDepart := by
  refine ⟨turn_lt_reset.trans reset_lt_depart, ?_⟩
  rw [tDepart, add_sub_right_comm]
  have h : ‖tReset - tTurn‖ = 1 := by norm_num [tReset, tTurn, norm_div, norm_ofNat_col]
  trop [h, norm_apTime_lt]

def scan :
    Clip tTurn tDepart 0 (stream j.u + j.b) Shear.tube nook ((e 195) ^ 3) := by
  have h := j.reel.shear.shape
  refine Clip.static _ shearShort ⟨by trop [], by trop []⟩ h.ni h.reg h.start h.finish
    j.reel.shear.traj h.vol ?_ ?_ (fun t ht _ _ hx hy => h.bilip t ht hx hy)
  · intro t ht x hx
    refine ((h.jet t ht x hx).mono (by trop [])).mono_set fun v hv => ?_
    change ‖v‖ ≤ _
    trop [mem_closedBall_zero_iff.mp hv]
  · intro t ht x hx
    exact (h.jet t ht x hx).norm.trans (by trop [])

end Show

end

/-!
## Velocity control, locally and in slot coordinates

The commanded velocity is sound on the large ball.
On the side in local units we include also the breeze.
-/

section

section
variable [HarmCol] {I : Set 𝓡} {M : ℝ}
variable [Params] [Capacity]

theorem sound_command {u : Wave degree} {a z} (h : Active a z u M) :
    Sound I (fun _ => closedBall 0 ‖Rc‖) ‖Rc‖ M (command u) :=
  Slot.spread_sound (fun _ _ _ => mem_closedBall_zero_iff.mp) le_rfl
    (h.reg.ni.mono (subset_univ _)) (fun t _ => (h.jet t).norm)

end

variable [Params] [Capacity]

theorem blown_ofSide (u b t x) :
    blown u b t (ofSide x) = rSide • (stream u + b) t x := by
  rw [blown, to_of, Pi.add_apply, Pi.add_apply, stream, smul_add,
    smul_inv_smul₀ rSide_ne]

variable [FarApart] [HarmCol] {a z : 𝓡} {u : Wave degree} {b : Wind}
variable (hu : Active a z u (e 140)) (hb : Breeze b)
include hu

theorem sound_pre {I} : Sound I (fun _ => swBall) 1 (e 139) (stream u) := by
  refine sound_affine (sound_command hu) pSide rSide rSide⁻¹ ?_ (by trop []) (by trop [])
  intro t _ x hx
  exact mem_closedBall_zero_iff.mpr ((norm_of (mem_ball_zero_iff.mp hx).le).trans (by trop []))

include hb

theorem sound_sw : Sound swTime (fun _ => swBall) 1 (e 139) (stream u + b) := by
  have h : Sound swTime (fun _ => swBall) 1 mist b :=
    ⟨hb.ni, hb.reg, hb.div, hb.jet⟩
  exact ((sound_pre hu).add h).mono Subset.rfl
    (fun _ _ => Subset.rfl) le_rfl (max_le le_rfl (by trop []))

theorem sound_blown :
    Sound swTime (fun _ => toSide ⁻¹' swBall) 1 (e 138) (blown u b) := by
  let p := -(rSide⁻¹ • pSide)
  have H (x) : toSide x = p + rSide⁻¹ • x := by
    rw [toSide, smul_sub, sub_eq_neg_add]
  have eq : blown u b =
      fun t x => rSide • (stream u + b) t (p + rSide⁻¹ • x) := by
    funext t x; rw [← H, ← blown_ofSide, of_to]
  rw [eq]
  refine sound_affine (sound_sw hu hb) p rSide⁻¹ rSide ?_ (by trop []) (by trop [])
  intro t _ x hx
  rwa [← H]

end

/-!
## From local to slot-coordinate bridges

Convert jet-costed bridges in local space coordinates to
`Rides`, `Outbound`, `Inbound`. We charge a small factor for this.
-/

variable {s : Schedule} {L room : Set AsymptoticVector3} {a z : 𝓡} {f g : Frame}
  {A B : ℝ}

variable [Params]

def slot (o : AsymptoticVector3) (F : Wind) : Wind :=
  fun t x => o + rSide • F t x

theorem ctraj_slot (o : AsymptoticVector3) {I} {v w : Wind} {x : 𝓡 → AsymptoticVector3}
    (h : CTraj v x I) (scale : ∀ t y, w t (o + rSide • y) = rSide • v t y) :
    CTraj w (fun t => o + rSide • x t) I where
  ni := (NearlyInternalOn.const o).add ((NearlyInternalOn.const rSide).smul h.ni)
  deriv _ ht := by rw [scale]; exact ((h.deriv _ ht).const_smul rSide).const_add o

structure Charge (A B : ℝ) : Prop where
  above : fee 279 ≤ A
  cover : ‖rSide‖ * A ≤ B

variable [FarApart]

theorem Charge.big (hc : Charge A B) : fee 279 ≤ B := by
  trop [hc.above, hc.cover]

variable {p : Bridge s L room a z f g}

theorem Bridge.rides (hp : p.Cost A) (hc : Charge A B) (o) (ho : ‖o‖ ≤ ‖rSide‖)
    {I} (hi : I ⊆ Icc a z) {v w : Wind}
    (traj : ∀ x ∈ L, CTraj v (fun t => p.path t x) I)
    (scale : ∀ t y, w t (o + rSide • y) = rSide • v t y)
    (sound : Sound I (fun t => tube L B⁻¹ (slot o p.path t)) B⁻¹ B w) :
    Rides I L B w (slot o p.path) where
  ni := (NearlyInternalOn.const o).add
    ((NearlyInternalOn.const rSide).smul (p.ni.mono fun _ h => ⟨hi h.1, h.2⟩))
  reg _ ht := (RegularOn.const o).add ((RegularOn.const rSide).smul (p.reg _ (hi ht)))
  jet _ ht _ hx :=
    (((JetBound.const o).add ((JetBound.const rSide).smul (hp _ (hi ht) _ hx))).mono
      (max_le (by trop [hc.big, ho]) hc.cover)).mono_set
        (closedBall_subset_closedBall (by trop [hc.above, hc.cover]))
  sound := sound
  traj _ hx := ctraj_slot o (traj _ hx) scale

theorem nook_small {x} (hx : x ∈ nook) : ‖x‖ < 1 :=
  lt_of_le_of_lt hx (by trop [])

omit [FarApart] in
theorem slot_loc (o) (ho : ‖o‖ ≤ ‖rSide‖)
    (hr : ∀ y ∈ room, ‖y‖ ≤ 1) {t} (ht : t ∈ Icc a z) {x} (hx : x ∈ L) :
    ‖slot o p.path t x‖ ≤ ‖rSide‖ := by
  unfold slot
  trop [ho, hr _ (p.loc _ ht hx)]

omit [FarApart] in
theorem slot_side {p : Bridge s L nook a z f g} {t} (ht : t ∈ Icc a z) {x} (hx : x ∈ L) :
    ‖toSide (slot pSide p.path t x)‖ ≤ wi 0.01 := by
  change ‖toSide (ofSide _)‖ ≤ _
  rw [to_of]
  exact p.loc t ht hx

theorem tube_side {p : Bridge s L nook a z f g} (hc : Charge A B)
    {t} (ht : t ∈ Icc a z) :
    tube L B⁻¹ (slot pSide p.path t) ⊆ toSide ⁻¹' swBall := by
  rintro y ⟨x, hx, hy⟩
  apply mem_ball_zero_iff.mpr
  trop [hc.big, slot_side (p := p) ht hx,
    Metric.mem_closedBall.mp hy, dist_to y (slot pSide p.path t x)]

variable [Capacity] [HarmCol] {a' z' : 𝓡} {u : Program.Wave degree}

theorem rides_command (hu : Active a' z' u (e 140))
    (hp : p.Cost A) (hc : Charge A B) (o) (ho : ‖o‖ ≤ ‖rSide‖)
    (hr : ∀ y ∈ room, ‖y‖ ≤ 1) {I} (hi : I ⊆ Icc a z)
    (traj : ∀ x ∈ L, CTraj (localWind o u) (fun t => p.path t x) I) :
    Rides I L B (command u) (slot o p.path) := by
  refine Bridge.rides hp hc o ho hi traj (fun _ _ => (smul_inv_smul₀ rSide_ne _).symm)
    ((sound_command (I := I) hu).mono Subset.rfl ?_
      (by trop [hc.big]) (by trop [hc.big]))
  rintro t ht y ⟨x, hx, hy⟩
  rw [mem_closedBall_zero_iff]
  trop [hc.big, slot_loc (p := p) o ho hr (hi ht) hx, Metric.mem_closedBall.mp hy]

theorem rides_blown {b} {p : Bridge s L nook a z f g} (hu : Active a' z' u (e 140))
    (hb : Breeze b) (hp : p.Cost A) (hc : Charge A B) {I}
    (hi : I ⊆ Icc a z) (hi' : I ⊆ swTime)
    (traj : ∀ x ∈ L, CTraj (stream u + b) (fun t => p.path t x) I) :
    Rides I L B (blown u b) (slot pSide p.path) :=
  Bridge.rides hp hc pSide norm_pSide.le hi traj (blown_ofSide _ _)
    ((sound_blown hu hb).mono hi' (fun _ ht => tube_side hc (hi ht))
      (by trop [hc.big]) (by trop [hc.big]))

namespace Show

variable (j : Show)

abbrev sched := switch (stream j.u) (stream j.u + j.b)

theorem inbound {p : Bridge (single (localWind 0 j.u)) L nook tEnter tGap f g}
    (hp : p.Cost A) (hc : Charge A B) :
    Inbound j.u L B (slot 0 p.path) where
  toRides := rides_command j.active hp hc 0 (by trop []) (fun _ h => (nook_small h).le) Subset.rfl
    (fun _ hx => p.traj hx)
  loc _ ht _ hx := slot_loc 0 (by trop []) (fun _ h => (nook_small h).le) ht hx

theorem outbound {p : Bridge j.sched L nook tLoad tBack f g}
    (hp : p.Cost A) (hc : Charge A B) :
    Outbound j.u j.b L B (slot pSide p.path) := by
  have h := watch.load_turn.le
  have k := turn_lt_back.le
  exact ⟨rides_command j.active hp hc pSide norm_pSide.le (fun _ h => (nook_small h).le)
      (Icc_subset_Icc_right k) (fun _ hx => p.traj_pre k hx),
    rides_blown j.active j.breeze hp hc (Icc_subset_Icc_left h) Subset.rfl
      (fun _ hx => p.traj_sw h hx),
    fun _ ht _ hx => slot_side ht hx⟩

end Show
end Assembly

/-! ## Costs for arrays in playback -/

open Assembly Return

variable {A δ : ℝ}
variable [Params] {Q : 𝓡} {tight : Prop} {f : Fin 3 → Frame}

namespace Resolution

theorem clip [FarApart] {a z v w U room R}
    (h : Resolution Q A δ tight f) (hq : Q ≠ 0)
    (ha : 1 ≤ A) (hb : A ≤ fee 310)
    (k : Clip a z v w U room R) {t} (ht : t ∈ I)
    (hm : ∀ i, MapsTo (f i) (slab i) U) :
    Resolution Q (fee 315) δ tight (fun i => k.map t ∘ f i) :=
  h.after hq hm (fun _ hx => (k.affordable ht _ hx).toOffset)
    (fun _ _ hx hy => (k.post.co _ ht hx hy).trans
      (mul_le_mul_of_nonneg_right k.price.2 (norm_nonneg _)))
    ha (by trop []) (by trop [ha, hb])

theorem toSlot [FarApart] (h : Resolution Q (fee 315) δ tight f) (hq : Q ≠ 0)
    (hm : ∀ i, MapsTo (f i) (slab i) nook) (o : AsymptoticVector3) :
    Resolution Q carryFee δ tight (fun i x => o + rSide • f i x) := by
  refine h.after (g := fun x => o + rSide • x) (B := ‖rSide‖) hq hm ?_ ?_
    (by trop []) norm_rSide.le (by trop [])
  · intro x hx
    have j : JetBound (closedBall 0 ‖rSide‖⁻¹) id x 1 :=
      JetBound.id (nook_small hx).le (fun _ hv =>
        (mem_closedBall_zero_iff.mp hv).trans (by trop []))
    exact (((j.toOffset.const_smul rSide).mono (mul_one _).le).const_add o)
  · intro x y _ _
    rw [add_sub_add_left_eq_sub, ← smul_sub]
    trop []

end Resolution
end HarmonicTransfer.TwoRegionControl

end

end OAI.MathematicalPhysics.NavierStokes

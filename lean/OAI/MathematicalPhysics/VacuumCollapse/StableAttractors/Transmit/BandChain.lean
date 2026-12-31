module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Sounder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Screen
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd

/-!
# Relaying along a chain

On each cut, a band of poses indexed by starting labels y. After
successful tuning we will have:

* The centers and tangent planes match (for use in the long-chain
  estimate).
* Bands match accurately at small y.
* At the centers, frames transported with small error up to tilts.

The assumptions here are links: one-leg estimates between successive
bands. See `BandCell` for the actual construction. See `Chain.position`
and `Chain.rotation` for transmission accuracy across a whole wire by
telescoping: exploit clear-flight estimates for *suffixes*, not
iteration of many one-leg comparisons.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped EvRW

open Ep
open scoped Cache

/-- Poses at a cut, parametrized by initial gate labels. With reference frame. -/
structure Band where
  line : X 3 → Pose
  frame : Mat 4

def Band.ctr (b : Band) := b.line 0
def Band.pl (b : Band) := fderiv ℝ b.line 0

/-- Estimated tilt at one step, to be summed across the wire. -/
def turn (g : Met) (l : Leg) (b d : Band) : X 2 :=
  lever (excess b.frame d.frame (l.realPar g l.z))

variable [Epoch]

structure Band.Good (b : ℋ Band) : Prop where
  frame : K.Bd 0 b.frame
  line {r : ℝ} {y : ℋ (X 3)} :
    r ≤ -0.995 → H.Bd r y → H.Bd r (b.line y - b.ctr)
  pl : K.Bd 0 b.pl
  iso {u v : ℋ (X 3)} : K.Bd 0 u → K.Bd 0 v →
    ¬ K.Lo 0 (Ray.omega (b.pl u) (b.pl v))
  pos {v : ℋ (X 3)} : K.Mag 0 v → K.Lo 0 (b.pl v).1

/-- Estimates between bands at successive cuts.

* Centers match to negligible error: one at the leg launch pose,
  the other at its actual output.
* Tangent planes pass through the **ideal** sweeps with positive
  position (no focus); at the end they agree up to power errors.
* At each small label, there is an actual one-leg input whose input
  and output poses match those of the bands to high accuracy.
* Transport from the leg launch matches the reference frames up to
  tilt and a small error.
-/
structure Link (g : ℋ Met) (l : ℋ Leg) (b d : ℋ Band) : Prop where
  left : Band.Good b
  right : Band.Good d
  start : K.Negl (b.ctr - l.z)
  stop : K.Negl (d.ctr - l.realOut g l.z)
  stage {v : ℋ (X 3)} {u θ : ℋ ℝ} :
    K.Mag 0 v → Ev (l.Stage u θ) →
    K.Lo 0 (fderiv ℝ (l.ap stationI txJ u θ) 0 (b.pl v)).1
  plane {v : ℋ (X 3)} : K.Bd 0 v →
    ¬ K.Lo 0 (fderiv ℝ (l.apOut stationI txJ) 0 (b.pl v) - d.pl v)
  follow {y : ℋ (X 3)} : H.Bd (-0.995) y →
    ∃ z : ℋ Pose, K.Bd (-20) (z - b.line y) ∧
      K.Bd (-20) (l.realOut g z - d.line y)
  tame : K.Bd 0 (turn g l b d)
  transport : H.Bd (-0.1)
    ((l.realPar g l.z).mm b.frame - d.frame.mm (tilt (turn g l b d)))

/-- Relay hypothesis before using the chain estimates for actual
flights carried by the wire. In fact it's this relay that **enables**
those estimates, through `Relay.matched`. -/
structure Relay (w : ℋ Wire) (g : ℋ Met) (b : ℋ (ℕ → Band)) : Prop where
  pos : Ev (0 < w.n)
  count : K.Bd 0 (fun [_] => (w.n : ℝ))
  cut {i : ℋ ℕ} : Ev (i < w.n) →
    Ev (w.cut i = (w.leg i).start ∧ w.cut (i+1) = (w.leg i).stop)
  link {i : ℋ ℕ} : Ev (i < w.n) →
    Link g (w.leg i) (b i) (b (i+1))

/-! ## Phase plane matching -/

def plan (b : ℕ → Band) : Wire.Plan :=
  ⟨fun i => (b i).ctr, fun i => (b i).pl⟩

namespace Relay

variable {w : ℋ Wire} {g : ℋ Met} {b : ℋ (ℕ → Band)}
variable (s : Relay w g b)
include s

theorem good {i : ℋ ℕ} (hi : Ev (i ≤ w.n)) : Band.Good (b i) := by
  by_cases h : Ev (i < w.n)
  · exact (s.link h).left
  · have hj : Ev (w.n-1 < w.n) := s.pos.mono fun p => Nat.sub_lt p Nat.one_pos
    have e : Ev (i = w.n-1+1) := by evt [s.pos, hi, Ev.not_iff.mpr h] with p hi h; omega
    evrw [e]
    exact (s.link hj).right

theorem matched : Wire.Matched w g stationI (plan b) where
  start h := (s.link h).start
  stop h := (s.link h).stop
  pl h := (s.good h).pl
  iso h := (s.good h).iso
  pos h := (s.good h).pos
  stage h := (s.link h).stage
  end_pl h := (s.link h).plane

end Relay

/-! ## Telescope -/

/-- A relay provided with chain estimates. -/
structure Chain (w : ℋ Wire) (g : ℋ Met) (b : ℋ (ℕ → Band)) (L : ℋ ℝ) : Prop
    extends Relay w g b where
  zoom : Zoom L
  chain : Wire.Chain w g (plan b) L

theorem a_le : a ≤ 1 := by
  rw [a, Epoch.tiny, Epoch.big]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (Epoch.num_pos _))

namespace Chain
open scoped Dominance Price VDom

def flow (w : Wire) (g : Met) (i : ℕ) : Pose → Pose :=
  Ray.flow g 0 (w.cut i) (w.cut w.n)

def par (w : Wire) (g : Met) (i : ℕ) : Pose → Mat 4 :=
  Ray.transport g 0 (w.cut i) (w.cut w.n)

omit [Epoch] in
@[simp] theorem flow_end (w : Wire) (g : Met) (x : Pose) :
    flow w g w.n x = x := Ray.flow_self

omit [Epoch] in
@[simp] theorem par_end (w : Wire) (g : Met) (x : Pose) :
    par w g w.n x = Mat.one _ := Ray.transport_self

variable {w : ℋ Wire} {g : ℋ Met} {b : ℋ (ℕ → Band)} {L : ℋ ℝ}
variable {i j : ℋ ℕ} {x y : ℋ Pose} (s : Chain w g b L)

abbrev Near (d : ℋ Band) (x : ℋ Pose) : Prop :=
  H.Bd (-0.995) (x - d.ctr)

theorem Near.move {d : ℋ Band} (hx : Near d x) (h : K.Bd (-20) (y-x)) :
    Near d y := by
  unfold Near at *
  vdom [hx, h, a_le]

theorem near_center (d : ℋ Band) : Near d d.ctr := by
  unfold Near; simp only [sub_self]; dominance only

private theorem shot_segment {d : ℋ Band} (hx : Near d x) (hy : Near d y)
    {t : ℋ ℝ} {z : ℋ Lens.Shot} (hz : Ev (z ∈ segment ℝ (t, x) (t, y))) :
    Ev (z = (t, z.2)) ∧ Near d z.2 := by
  have zz : Ev (z.1 = t ∧ z.2 ∈ segment ℝ x y) := by
    evt [hz]
    obtain ⟨a, b, ha, hb, hab, e⟩ := hz
    rw [← e]
    exact ⟨show a*t+b*t = t by rw [← add_mul, hab, one_mul], a, b, ha, hb, hab, rfl⟩
  refine ⟨zz.mono fun h => Prod.ext h.1 rfl, fun c hc => ?_⟩
  evt [zz, hx c hc, hy c hc] with zz hx hy
  rw [← dist_eq_norm] at hx hy ⊢
  exact (convex_closedBall d.ctr _).segment_subset hx hy zz.2

private theorem lip {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (Lens.Shot → F)} {d : ℋ Band} (hx : Near d x) (hy : Near d y)
    {t c r : ℋ ℝ}
    (hd : ∀ z : ℋ Pose, Near d z → K.g.Drift ⊤ f (t, z) (fun _ => c) r) :
    K.g.Dom (f (t, x) - f (t, y)) (r*c*‖x-y‖) := by
  have h : Ev (‖(t, x) - (t, y)‖ = ‖x-y‖) := by
    evt []
    simp [Prod.norm_def]
  evrw [← h]
  apply Gauge.dom_segment
  intro z hz
  obtain ⟨e, hz⟩ := shot_segment hy hx hz
  evrw [e]
  exact ⟨(hd _ hz).uc.diff le_top, fun i => ((hd _ hz).pd (l := 0) i le_top).val⟩

include s

/-- Available clear flights. -/
theorem clear (hi : Ev (i < j)) (hj : Ev (j ≤ w.n)) (hx : Near (b i) x) :
    Lens.ClearFlight g (w.cut i) (w.cut j) x L⁻¹ := by
  unfold Near at hx
  have z : ¬ K.Lo 0 (L⁻¹ • (x - (b i).ctr)) := by dominance only [s.zoom.large, hx]
  have e : Ev ((plan b).ctr i + L • (L⁻¹ • (x - (b i).ctr)) = x) := by
    evt [s.zoom.pos] with h
    rw [smul_inv_smul₀ h.ne']
    exact add_sub_cancel _ _
  have c := s.chain.clear hi hj z
  evrw [e] at c
  exact c

theorem suffix (hi : Ev (i ≤ w.n)) (hx : Near (b i) x) (hy : Near (b i) y) :
    H.Bd 0 (par w g i x) ∧
    K.g.Dom (flow w g i x - flow w g i y) ‖x-y‖ ∧
    K.g.Dom (par w g i x - par w g i y) (L⁻¹ * ‖x-y‖) := by
  rcases Ev.or_iff.mp (hi.mono LE.le.eq_or_lt) with h|h
  · evrw [h]
    simp only [flow_end, par_end, sub_self]
    exact ⟨H.const_bd _, .self_norm, .zero⟩
  · have hc {z : ℋ Pose} (hz : Near (b i) z) := s.clear h (Ev.all le_rfl) hz
    have q : K.g.Dom (par w g i x) 1 := (hc hx).par.val
    refine ⟨by dominance only [q], ?_, ?_⟩
    · exact (lip hx hy (fun _ hz => (hc hz).pose)).trans (by dominance only)
    · exact (lip hx hy (fun _ hz => (hc hz).par.drift)).congr_right (Ev.all (by simp))

theorem par_bd (hi : Ev (i ≤ w.n)) (hx : Near (b i) x) :
    H.Bd 0 (par w g i x) := (s.suffix hi hx hx).1

/-- Extend the suffix by one more leg. -/
theorem cross (hi : Ev (i < w.n)) (hx : Near (b i) x) :
    Ev (flow w g i x = flow w g (i+1) ((w.leg i).realOut g x) ∧
      par w g i x = (par w g (i+1) ((w.leg i).realOut g x)).mm ((w.leg i).realPar g x)) := by
  have fst := (s.clear (Ev.all (Nat.lt_succ_self i)) hi hx).flows
  have all := (s.clear hi (Ev.all le_rfl) hx).flows
  evt [fst, all, s.cut hi] with f u c
  rw [Leg.realOut, Leg.realPar, ← c.1, ← c.2]
  exact ⟨(f.flow_change u).symm, (f.transport_change u).symm⟩

omit s [Epoch] in
private theorem telescope {E : Type} [SeminormedAddCommGroup E]
    (f : ℋ (ℕ → E)) {n : ℋ ℕ} {R : Scale} {β : ℝ}
    (hn : R.Bd 0 (fun [_] => (n : ℝ)))
    (h : ∀ i : ℋ ℕ, Ev (i < n) → R.Bd β (f i - f (i+1))) :
    R.Bd β (f 0 - f n) := by
  have hs : R.Bd 0 (fun [_] => ((Finset.range n).card : ℝ)) := by simpa
  simpa only [Finset.sum_range_sub'] using
    hs.hsum_zero (f := fun i => f i - f (i+1)) fun i hi => h i (hi.mono Finset.mem_range.mp)

/-- High accuracy of the pose after true propagation. -/
theorem position {u : ℋ (X 3)} (hu : H.Bd (-0.995) u) :
    K.Bd (-20) (flow w g 0 ((b 0).line u) - (b w.n).line u) := by
  let f : ℋ (ℕ → Pose) := fun i => flow w g i ((b i).line u)
  suffices K.Bd (-20) (f 0 - f w.n) by simpa [f]
  apply telescope f s.count
  intro i hi
  have r := s.link hi
  obtain ⟨x, hx, hy⟩ := r.follow hu
  have a : Near (b i) ((b i).line u) := r.left.line le_rfl hu
  have d : Near (b (i+1)) ((b (i+1)).line u) := r.right.line le_rfl hu
  have g₁ := (s.suffix (hi.mono Nat.le_of_lt) (a.move hx) a).2.1
  have g₂ := (s.suffix hi (d.move hy) d).2.1
  have e := (s.cross hi (a.move hx)).mono And.left
  have g₁' := Scale.of_dom_bd g₁ hx.norm
  have g₂' := Scale.of_dom_bd g₂ hy.norm
  exact (g₂'.sub g₁').congr (by evt [e]; rw [e, sub_sub_sub_cancel_left])

theorem flows {u : ℋ (X 3)} (hu : H.Bd (-0.995) u) :
    Ev (Ray.Flows g 0 (w.cut 0) (w.cut w.n) ((b 0).line u)) :=
  (s.clear s.pos (Ev.all le_rfl) ((s.link s.pos).left.line le_rfl hu)).flows

theorem center :
    K.Negl (flow w g 0 (b 0).ctr - (b w.n).ctr) :=
  s.chain.ctr s.pos (Ev.all le_rfl)

/-! ## Relaying the frames -/

section
open scoped Est
omit s

open scoped EstAuto in
theorem tilt_bd {u : ℋ (X 2)} (h : H.Bd 0 u) : H.Bd 0 (tilt u) := by
  unfold tilt
  est

variable {p : ℝ} {A B C : ℋ (Mat 4)}

theorem hop (hab : H.Bd p (A - B)) (hbc : H.Bd p (B - C)) :
    H.Bd p (A - C) := by
  simpa using hab.add hbc

theorem hop_left (ha : H.Bd 0 A) (hd : H.Bd p (B - C)) :
    H.Bd p (A.mm B - A.mm C) := by
  simpa only [Mat.mm_sub, zero_add] using ha.mm hd

theorem hop_right (hd : H.Bd p (A - B)) (hc : H.Bd 0 C) :
    H.Bd p (A.mm C - B.mm C) := by
  simpa only [Mat.sub_mm, add_zero] using hd.mm hc

end

def paid (w : Wire) (g : Met) (b : ℕ → Band) (i : ℕ) : X 2 :=
  ∑ j ∈ Finset.range i, turn g (w.leg j) (b j) (b (j+1))

theorem span (hi : Ev (i ≤ w.n)) :
    H.Bd 0 (fun [_] => (i : ℝ)) := by
  have hn : H.Bd 0 (fun [_] => (w.n : ℝ)) := by dominance only [s.count]
  apply hn.mono_left
  evt [hi]
  simpa

theorem paid_bd (hi : Ev (i ≤ w.n)) : H.Bd 0 (paid w g b i) := by
  have hs : H.Bd 0 (fun [_] => ((Finset.range i).card : ℝ)) := by simpa using s.span hi
  apply hs.hsum_zero
  intro j hj
  have h : Ev (j < w.n) := by evt [hj, hi]; exact (Finset.mem_range.mp hj).trans_le hi
  dominance only [(s.link h).tame]

/-- Moving negligibly from the band center. -/
theorem neighbor (hi : Ev (i ≤ w.n)) (hx : K.Negl ((b i).ctr - x)) :
    Near (b i) x ∧ H.Bd (-0.1) (par w g i (b i).ctr - par w g i x) := by
  have hz : Near (b i) x := by
    unfold Near
    evrw [← Ev.all (neg_sub (b i).ctr x)]
    dominance only [hx]
  have h := (s.suffix hi (near_center _) hz).2.2
  exact ⟨hz, by dominance only [h, hx, s.zoom.large]⟩

theorem frame_bd (hi : Ev (i ≤ w.n)) : H.Bd 0 (b i).frame := by
  dominance only [(s.toRelay.good hi).frame]

def suffixFrame (w : Wire) (g : Met) (b : ℕ → Band) (i : ℕ) :=
  (par w g i (b i).ctr).mm (b i).frame

theorem step (hi : Ev (i < w.n)) :
    H.Bd (-0.1) (suffixFrame w g b i -
      (suffixFrame w g b (i+1)).mm (tilt (turn g (w.leg i) (b i) (b (i+1))))) := by
  have l := s.link hi
  obtain ⟨na, ha⟩ := s.neighbor (hi.mono Nat.le_of_lt) l.start
  obtain ⟨nb, hb⟩ := s.neighbor hi l.stop
  have tp : H.Bd 0 (tilt (turn g (w.leg i) (b i) (b (i+1)))) :=
    tilt_bd (by dominance only [l.tame])
  unfold suffixFrame
  apply hop (hop_right ha (s.frame_bd (hi.mono Nat.le_of_lt)))
  evrw [(s.cross hi na).mono And.right]
  simp only [Mat.mm_assoc]
  apply hop (hop_left (s.par_bd hi nb) l.transport)
  exact hop_right (by simpa using hb.neg)
    (((s.frame_bd hi).mm tp).mono (by simp))

/-- Transport of the reference frame from the first center; tilt
accumulates additively (`paid` is the cumulative tilt parameter). -/
theorem center_rotation :
    H.Bd (-0.1) (suffixFrame w g b 0 - (b w.n).frame.mm (tilt (paid w g b w.n))) := by
  let f : ℋ (ℕ → Mat 4) :=
    fun i => (suffixFrame w g b i).mm (tilt (paid w g b i))
  suffices H.Bd (-0.1) (f 0 - f w.n) by
    simpa [f, paid, tilt_zero, suffixFrame]
  apply telescope f (s.span (Ev.all le_rfl))
  intro i hi
  apply (hop_right (s.step hi) (tilt_bd (s.paid_bd (hi.mono Nat.le_of_lt)))).congr
  evt []
  have e : paid w g b (i+1) = turn g (w.leg i) (b i) (b (i+1)) + paid w g b i := by
    rw [paid, Finset.sum_range_succ]
    exact add_comm _ _
  rw [Mat.mm_assoc, ← tilt_add, ← e]

/-- Rotation with small adjustments of the two frames. -/
theorem rotation {A B : ℋ (Mat 4)} (ha : H.Bd (-0.2) (A - (b 0).frame))
    (hb : H.Bd (-0.2) (B - (b w.n).frame))
    {r : ℝ} {u : ℋ (X 3)} (h₁ : -1 ≤ r) (h₂ : r ≤ -0.995) (hu : H.Bd r u) :
    H.Bd (r+0.981) ((par w g 0 ((b 0).line u)).mm A -
      B.mm (tilt (paid w g b w.n))) := by
  have hi : Ev (0 ≤ w.n) := Ev.all (Nat.zero_le _)
  have h := (s.toRelay.good hi).line h₂ hu
  obtain ⟨bd, _, lip⟩ := s.suffix hi (h.mono h₂) (near_center _)
  have diff : H.Bd (r+0.981) (par w g 0 ((b 0).line u) - par w g 0 (b 0).ctr) := by
    dominance only [lip, h, s.zoom.large]
  have bound : (-0.2 : ℝ) ≤ r + 0.981 := by price only [h₁]
  apply hop (hop_left bd (ha.mono bound))
  apply hop (hop_right diff (s.frame_bd hi))
  apply hop (s.center_rotation.mono (by price only [h₁]))
  exact hop_right (by simpa using hb.neg.mono bound)
    (tilt_bd (s.paid_bd (Ev.all le_rfl)))

end Chain

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

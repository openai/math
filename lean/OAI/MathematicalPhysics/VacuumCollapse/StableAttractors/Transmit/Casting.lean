module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitLegReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Leg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Casting ideal legs

Geometry of the leg casting process (see `Cell` for definitions).
See `Cast.Good` here for:
* the pose formula `out` (via the big-cell lemma)
* the rotation reading formula `angle_sin` (via screen transport in both metrics).

See `Meet.exact_bend` for realizing a prescribed bend in this
casting parametrization.

Also:
* smooth convergence of the cast data
* flexibility lemma (ruling direction map, `fan_flexible`)
* cell bank (stencil coefficient data through which the jet readings factor),
  and smooth convergence of readings with just low order metric convergence
* openness of regularity conditions on cells (around ordered times)
* persistence of solutions to the exact ideal reading equations
* `Cell.Weak.solve`: solutions with zero-time legs give solutions with
  strict times.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Entries Est

section

open scoped Accelerate FastAdditive Cache SpaceMemo

/-! ## Rebuilding blocks -/

section

variable {G : Met}

/-- Two marked rays meet at time t. -/
structure Meet (G : Met) (e f : Endpt) (t : ℝ) : Prop where
  first : e.z.2 ≠ 0
  last : f.z.2 ≠ 0
  pos : (Ray.flow G 0 e.time t e.z).1 = (Ray.flow G 0 f.time t f.z).1

open Ray

theorem Meet.path {e f : Endpt} {t : ℝ} (h : Meet G e f t) (g : Flowing G) :
    path G e.time t f.time e.z (Endpt.motion G e f t).2 = f.z := by
  unfold Transmit.path
  rw [h.pos]
  exact (g.flows _ _ h.last).flow_symm

theorem Meet.finish {e f : Endpt} {s : Spot} (h : Meet G e f s.1) (g : Flowing G) :
    (rejoin G e f s).finish G = f :=
  Prod.ext rfl (h.path g)

/-- Reconstruct outgoing momentum. -/
theorem Cast.Good.reverse {b : Cast} (h : b.Good G) (g : Flowing G) :
    flow G 0 (b.finish G).time b.spot.1 (b.finish G).z =
      ((flow G 0 b.left.time b.spot.1 b.z).1, b.q) :=
  (g.flows (z := (_, b.q)) _ _ h.ne).flow_symm

theorem Cast.Good.meet {b : Cast} (h : b.Good G) (g : Flowing G) :
    Meet G b.begin (b.finish G) b.spot.1 :=
  ⟨h.first.ne, h.last.ne, by rw [h.reverse g]; rfl⟩

theorem Cast.Good.rejoin {b : Cast} (h : b.Good G) (g : Flowing G)
    (hz : b.angle = 0) :
    rejoin G b.begin (b.finish G) b.spot = b :=
  have eqn := congrArg Prod.snd (h.reverse g)
  Prod.ext rfl (Prod.ext (Prod.ext rfl eqn) hz.symm)

variable {n : ℕ}

theorem runBlock_joined {a : Fin (n+1) → Endpt} {s : Fin n → Spot}
    (g : Flowing G) (h : ∀ i : Fin n, Meet G (a i.castSucc) (a i.succ) (s i).1) :
    (runBlock G a s).Joined G :=
  gaps_zero (fun j => (a j).z) rfl rfl (fun _ => rfl) fun j => ((h j).path g).symm

namespace Block.Exact

variable {D : District} {span : ℝ} {b : Block n}
variable (h : b.Exact D G span)
include h

theorem joined : b.Joined G := h.join

theorem eq_cast (g : Flowing G) (j : Fin n) :
    rejoin G (b.anchor j.castSucc) (b.anchor j.succ) (b.mold.spot j) = b.cast j := by
  rw [b.anchor_start, h.joined.stop]
  exact (h.sound j).rejoin g (congrFun h.straight j)

theorem meet (g : Flowing G) (j : Fin n) :
    Meet G (b.anchor j.castSucc) (b.anchor j.succ) (b.mold.spot j).1 := by
  rw [b.anchor_start, h.joined.stop]
  exact (h.sound j).meet g

theorem rebuild (g : Flowing G) : runBlock G b.anchor b.mold.spot = b := by
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (funext fun j => ?_) h.straight.symm)
  · exact Prod.ext (congrArg Endpt.z h.joined.first) (congrArg Endpt.z b.anchor_last)
  · have e := congrArg (fun c : Cast => c.2.1) (h.eq_cast g j)
    exact e

end Block.Exact

variable {J : ℕ} {c : Cell J n} {D : District} {span : ℝ}

theorem Cell.Ideal.exact (h : c.Ideal G D span) : c.block.Exact D G span := by
  refine ⟨h.block, fun j => ⟨(h.strict j).1.le, (h.strict j).2.le⟩, h.joined, ?_⟩
  funext j
  have hx := abs_lt.mp ((h.angles j).trans (one_lt_two.trans_le Real.two_le_pi))
  exact (Real.sin_eq_zero_iff_of_lt_of_lt hx.1 hx.2).mp
    (congrFun (congrArg (fun r : Readout J n => r.1.2) h.hit) j)

end

/-! ## Geometry of a cast -/

variable {G : Met} {D : District} {span : ℝ} {J n : ℕ}
open Mat

namespace Cast

variable (b : Cast) (G)

/-- Before and after the instantaneous bend, geometrically. -/
def pre : Pose := Ray.flow G 0 b.left.time b.spot.1 b.z

def post : Pose := ((b.pre G).1, b.q)

/-- Frame during the bend (cylinder units, pole tilt removed). -/
def wheel (θ : ℝ) : Mat 4 :=
  (b.incoming G).mm (bend (b.tiltVec G) (θ • b.turn G))

theorem frame (k : Kick J) (θ : ℝ) :
    (b.leg G k).frame θ = (b.wheel G θ).mm (tilt (b.tiltVec G)) :=
  (bend_polarize ..).symm

theorem kick (k : Kick J) : kickOf J (b.leg G k) = k := by
  funext i
  simp [kickOf, leg, pad, i.isLt]

namespace Good

variable {b G} (h : b.Good G)
include h

theorem turn_ne : b.turn G ≠ 0 := h.big.b_ne

variable (g : Flowing G)
include g

theorem incoming : Pointing G b.spot.1 (b.pre G) (b.incoming G) :=
  (h.first.pointing g).carry g _

theorem outgoing : Pointing G b.spot.1 (b.post G) (b.outgoing G) := by
  have p := Pointing.carry ((h.last.pointing g).bySpin (rot_ok b.angle)) g b.spot.1
  rw [h.reverse g] at p
  exact p

/-- The outgoing frame carried backwards agrees on screen with the end
of the bend, and in particular the first columns agree. -/
theorem match_frames : Tilted (b.wheel G 1) (b.outgoing G) := by
  have i := (h.incoming g).toEquipped
  have o := (h.outgoing g).toEquipped
  have p := h.big.solve (frame_relative i.nullFrame o.nullFrame) (i.relative_det o)
  have l := p.mm (b.incoming G)
  unfold relative at l
  rw [cancel_inv i.det.ne'] at l
  rw [wheel, one_smul]
  exact l

variable (k : Kick J)

theorem pole : Pointing G b.spot.1 (b.pre G) (b.leg G k).F :=
  (h.incoming g).byTilt _

theorem live : (b.leg G k).Live G :=
  let p := h.pole g k
  ⟨⟨p.nullFrame, p.first, p.det⟩, g.flows _ _ h.first.ne⟩

theorem sweep : (b.leg G k).sweep G 1 = b.post G := by
  refine Prod.ext rfl ?_
  change nose (G (Ray.event b.spot.1 (b.post G))) ((b.leg G k).frame 1) = _
  rw [frame, nose_tilt, nose, (h.match_frames g).first]
  exact (h.outgoing g).nose

theorem out : (b.leg G k).out G = (b.finish G).z := by
  rw [Leg.out, Leg.pose, h.sweep g k]
  rfl

theorem ok (lt₁ : b.left.time < b.spot.1) (lt₂ : b.spot.1 < b.right.time) :
    (b.leg G k).Ok G :=
  let p := h.live g k
  ⟨p.toFits, lt₁, lt₂, h.turn_ne, p.incoming, g.flows _ _ (p.sweep_ne 1)⟩

theorem twist (θ : ℝ) :
    ((b.leg G k).twist θ).mm (b.incoming G) = b.wheel G θ := by
  have u := (h.live g k).twist_frame θ
  rw [frame] at u
  change mm _ ((b.incoming G).mm (tilt _)) = _ at u
  rw [← mm_assoc] at u
  have e := congrArg (fun A => A.mm (tilt (-(b.tiltVec G)))) u
  simpa only [mm_assoc, ← tilt_add, add_neg_cancel, tilt_zero, mm_one] using e

/-- Cylinder parallel transport through the leg. -/
theorem transport :
    Tilted
      (((b.leg G k).transport G b.right.time 1).mm (b.begin.frame G))
      (((b.finish G).frame G).mm (spin (rot b.angle))) := by
  have f := (h.first.pointing g).tilted g b.spot.1
  have t := f.mm ((b.leg G k).twist 1)
  change Tilted _ (mm _ (b.incoming G)) at t
  rw [h.twist g] at t
  have l := Pointing.tilted ((h.last.pointing g).bySpin (rot_ok b.angle)) g b.spot.1
  have q := (t.trans (h.match_frames g)).trans l.symm
  have p := q.mm (Ray.transport G 0 b.spot.1 b.right.time (b.post G))
  have w := g.flows (b.finish G).time b.spot.1 h.last.ne
  have cancel := w.transport_trans w.symm
  rw [h.reverse g, Ray.transport_self] at cancel
  change (Ray.transport G 0 b.spot.1 b.right.time (b.post G)).mm _ = _ at cancel
  rw [← mm_assoc _ (Ray.transport G 0 (b.finish G).time _ _), cancel, one_mm] at p
  rw [Leg.transport, h.sweep g]
  simp only [mm_assoc]
  exact p

theorem angle_rot :
    Tilted (((b.finish G).frame G).inv.mm
      (((b.leg G k).transport G b.right.time 1).mm (b.begin.frame G)))
      (spin (rot b.angle)) := by
  have p := (h.transport g k).mm ((b.finish G).frame G).inv
  rwa [inv_cancel (h.last.pointing g).det.ne'] at p

theorem angle_sin :
    (((b.finish G).frame G).inv.mm
      (((b.leg G k).transport G b.right.time 1).mm (b.begin.frame G))) 2 1 =
      Real.sin b.angle := by
  obtain ⟨t, e⟩ := (h.angle_rot g k).symm
  rw [e]
  entries (defs := [spin, rot, tilt])

end Good
end Cast

/-! ## Coding a given bend -/

def Endpt.sendFrame (e : Endpt) (G : Met) (t : ℝ) :=
  carry G e.time t e.z (e.frame G)

namespace Meet

variable {e f : Endpt} {s : Spot} {t : ℝ}

theorem q (h : Meet G e f s.1) (g : Flowing G) : (rejoin G e f s).q ≠ 0 :=
  g.ne _ _ h.last

theorem outgoing (h : Meet G e f s.1) (g : Flowing G) :
    (rejoin G e f s).outgoing G = f.sendFrame G s.1 := by
  rw [Cast.outgoing, h.finish g,
    show (rejoin G e f s).angle = 0 from rfl, rot_zero, spin_one, mm_one]
  rfl

/-- An exact bend can be realized using the branch seed given by
its turn. Here the desired outgoing frame agrees even including tilt. -/
theorem exact_bend (h : Meet G e f t) (g : Flowing G) (he : e.Good G) (hf : f.Good G)
    {a b : X 2} (ne : b ≠ 0)
    (hf' : f.sendFrame G t = (e.sendFrame G t).mm (bend a b)) :
    let c := rejoin G e f (t, b)
    c.Good G ∧ c.tiltVec G = a ∧ c.turn G = b := by
  intro c
  have co : c.outgoing G = _ := outgoing (s := (t, b)) h g
  have ci : c.incoming G = e.sendFrame G t := rfl
  have d : (e.sendFrame G t).det ≠ 0 :=
    ((he.pointing g).carry g t).det.ne'
  have r : c.relative G = bend a b := by
    rw [Cast.relative, co, ci]
    rw [hf', inv_cancel d]
  refine ⟨⟨he, q h g, ?_, ?_⟩, ?_, ?_⟩
  · have l : c.finish G = f := finish h g
    rwa [l]
  · rw [r]; exact Bruhat.big_bend a ne
  · rw [Cast.tiltVec, r]; exact Bruhat.recover_a a ne
  · rw [Cast.turn, r]; exact Bruhat.recover_b a ne

end Meet

namespace Block.Good

variable {b : Block n}
variable (h : b.Good D G span)
include h

theorem safePassage (k : Kicks J n) (j : Fin n) :
    SafePassage D G span (b.leg G k j) :=
  let s := h.safe j
  ⟨s.short, s.stage, s.ruling⟩

theorem short (g : Flowing G) (hs : b.mold.Strict) (k : Kicks J n) (j : Fin n) :
    (b.leg G k j).Short G D span :=
  let s := h.safePassage k j
  ⟨(h.sound j).ok g _ (hs j).1 (hs j).2, s.short,
    fun hx => (s.stage hx).1, fun hx => (s.stage hx).2, s.ruling⟩

end Block.Good

variable {c : Cell J n}

theorem Cell.Good.short (h : c.Good G D span) (strict : c.mold.Strict)
    (g : Flowing G) (j : Fin n) :
    (c.leg G j).Short G D span :=
  h.block.short g strict c.kicks j

theorem Cell.Good.sweep (h : c.Good G D span) (g : Flowing G) (j : Fin n) :
    ((c.leg G j).sweep G 1).2 = (c.block.cast j).q :=
  congrArg Prod.snd ((h.block.sound j).sweep g (c.kicks j))

theorem Cell.Good.out (h : c.Good G D span) (g : Flowing G) (j : Fin n) :
    (c.leg G j).out G = ((c.block.cast j).finish G).z :=
  (h.block.sound j).out g (c.kicks j)

/-! ## Passing through blocks -/

theorem route_zero {E : Type*} (f : Fin n → E → E) (x : E) :
    route f x 0 = x := rfl

theorem route_succ {E : Type*} (f : Fin n → E → E) (x : E) (i : Fin n) :
    route f x i.succ = f i (route f x i.castSucc) :=
  Fin.induction_succ ..

namespace Block

variable (b : Block n) (G : Met) (k : Kicks J n)

theorem pass_initial (x : Pose) : b.pass G k x 0 = x := rfl

theorem pass_succ (x : Pose) (i : Fin n) :
    b.pass G k x i.succ = (b.leg G k i).apOut G J (b.pass G k x i.castSucc) :=
  route_succ ..

theorem pass_zero (j : Fin (n+1)) : b.pass G k 0 j = 0 := by
  induction j using Fin.induction with
  | zero => exact pass_initial ..
  | succ i h => rw [pass_succ, h]; exact Leg.ap_zero ..

theorem pass_smooth (j : Fin (n+1)) (m : ℕ∞) :
    ContDiff ℝ m (fun x => b.pass G k x j) := by
  induction j using Fin.induction with
  | zero => exact contDiff_id
  | succ i h =>
    simp only [pass_succ]
    exact (Leg.ap_smooth _ _ _ _ _ _).comp h

end Block

end

/-! ## Smooth convergence -/

section

open Filter Topology
open scoped Accelerate FastAdditive Cache SpaceMemo

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ∞}
  {J n : ℕ} {G : 𝕊 Met}

namespace Reg

variable {c : 𝕊 (E → Cast)}

@[est] theorem cast_left (h : Reg k c x) :
    Reg k (fun y => (c y).left) x := h.fst.fst

@[est] theorem cast_right (h : Reg k c x) :
    Reg k (fun y => (c y).right) x := h.fst.snd.fst

@[est] theorem cast_spot (h : Reg k c x) :
    Reg k (fun y => (c y).spot) x := h.fst.snd.snd

@[est] theorem cast_z (h : Reg k c x) :
    Reg k (fun y => (c y).z) x := h.snd.fst.fst

@[est] theorem cast_q (h : Reg k c x) :
    Reg k (fun y => (c y).q) x := h.snd.fst.snd

@[est] theorem cast_angle (h : Reg k c x) :
    Reg k (fun y => (c y).angle) x := h.snd.snd

@[est] theorem cast_begin (h : Reg k c x) :
    Reg k (fun y => (c y).begin) x := h.cast_left.pair h.cast_z

theorem pad {q : 𝕊 (E → Kick J)} (h : Reg k q x) (i : ℕ) :
    Reg k (fun y => Cast.pad (q y) i) x := by
  cases i with
  | zero => exact .fix 0
  | succ i =>
    by_cases hi : i < J
    · simp only [Cast.pad, dite_eq_left hi]; exact h.apply _
    · simp only [Cast.pad, dite_eq_right hi]; exact .fix 0

end Reg

/-- Regular cast family. -/
structure Casting (G : 𝕊 Met) (k : ℕ∞) (c : 𝕊 (E → Cast)) (x : E) : Prop where
  ambient : Ambient G
  bound : k ≤ 2
  reg : Reg k c x
  good : (tip c x).Good (tip G)

namespace Casting

variable {c : 𝕊 (E → Cast)} (h : Casting G k c x)
include h

theorem pre : Reg k (fun y => (c y).pre G) x :=
  h.ambient.flow h.reg.cast_left.fst h.reg.cast_spot.fst h.reg.cast_z h.good.first.ne h.bound

theorem post : Reg k (fun y => (c y).post G) x :=
  h.pre.fst.pair h.reg.cast_q

theorem finish : Reg k (fun y => (c y).finish G) x :=
  h.reg.cast_right.pair (h.ambient.flow h.reg.cast_spot.fst h.reg.cast_right.fst
    h.post h.good.ne h.bound)

theorem incoming : Reg k (fun y => (c y).incoming G) x :=
  let b := h.reg.cast_begin
  let f := h.ambient.frame b h.good.first (h.bound.trans (by decide))
  h.ambient.carry b.time h.reg.cast_spot.fst b.endZ f h.good.first.ne h.bound

theorem outgoing : Reg k (fun y => (c y).outgoing G) x :=
  let f := h.ambient.frame h.finish h.good.last (h.bound.trans (by decide))
  let b := f.mm h.reg.cast_angle.rot.spin
  h.ambient.carry h.finish.time h.reg.cast_spot.fst h.finish.endZ b h.good.last.ne h.bound

theorem relative : Reg k (fun y => (c y).relative G) x :=
  (h.incoming.invMat (h.good.incoming h.ambient.limit).det.ne').mm h.outgoing

theorem tilt : Reg k (fun y => (c y).tiltVec G) x :=
  h.relative.brA h.reg.cast_spot.snd h.good.big

theorem turn : Reg k (fun y => (c y).turn G) x :=
  h.relative.brB h.reg.cast_spot.snd h.good.big

theorem leg {q : 𝕊 (E → Kick J)} (hq : Reg k q x) :
    LegCalm G k (fun y => (c y).leg G (q y)) x :=
  ⟨⟨h.reg.cast_left.fst, h.reg.cast_right.fst, h.reg.cast_spot.fst, h.reg.cast_z,
    h.incoming.mm h.tilt.tilt, h.turn, hq.pad⟩, h.ambient, h.good.live h.ambient.limit _, h.bound⟩

theorem direction : Reg k (fun y => (c y).direction G) x :=
  let l := h.leg (.fix (0 : Kick 0))
  l.ruling.momDir l.live.ruling_ne

end Casting

namespace Ambient

variable (h : Ambient G)
include h

theorem cast_id {c : Cast} (hc : c.Good (tip G)) :
    Casting G 2 (fun y => y) c :=
  ⟨h, le_rfl, .id, hc⟩

theorem good_cast {c : 𝕊 Cast} (hc : Close c) (hg : (tip c).Good (tip G)) :
    Ev ((row c).Good (row G)) :=
  let j := h.cast_id hg
  let l := h.good_end (j.reg.cast_begin.close hc) hg.first
  let n := (j.reg.cast_q.close hc).cv.ev (eventually_ne_nhds hg.ne)
  let r := h.good_end (j.finish.close hc) hg.last
  let b := ((j.relative.pair j.reg.cast_spot.snd).close hc).cv.ev
    (Bruhat.isOpen.mem_nhds hg.big)
  (l.and (n.and (r.and b))).mono fun a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2⟩

variable {a b : 𝕊 (E → Endpt)}

theorem motion {t : 𝕊 (E → ℝ)} (ha : Reg k a x) (hb : Reg k b x) (ht : Reg k t x)
    (hg : (tip b x).z.2 ≠ 0) (hk : k ≤ 2 := by decide) :
    Reg k (fun y => Endpt.motion G (a y) (b y) (t y)) x :=
  ha.endZ.pair (h.flow hb.time ht hb.endZ hg hk).snd

theorem rejoin {s : 𝕊 (E → Spot)} (ha : Reg k a x) (hb : Reg k b x) (hs : Reg k s x)
    (hg : (tip b x).z.2 ≠ 0) (hk : k ≤ 2 := by decide) :
    Reg k (fun y => rejoin G (a y) (b y) (s y)) x :=
  (ha.cut.pair (hb.cut.pair hs)).pair ((h.motion ha hb hs.fst hg hk).pair (.fix 0))

theorem steady : Ambient (tip G) :=
  ⟨Ev.all h.limit, h.limit, fun x => Reg.fixed (h.reg x).cat⟩

end Ambient

end

/-! ## Ruling flexibility

For a good leg geometry, consider rejoining its endpoints with varying
seeds (boost and spin). We show the ruling direction map is full rank
even in each of these seeds separately. The difference of the two seeds
can be read off smoothly from the ruling direction:

* pair the ruling tangent with incoming and outgoing tangents (before
  changing seeds); their ratio reads the boost;
* project the screen columns to be orthogonal to the ruling
  (by adding multiples of ray tangents); then their pairings read the spin.

The geometry behind this: working in a basis with last column the ruling,
the projected screen vectors have first coordinate zero, and we measure
their relative orientation in the quotient transverse to the ruling.
-/

section

open Filter Topology Mat
open scoped Accelerate FastAdditive Cache SpaceMemo

/-- Pair of seed variations (at consecutive bookmarks). -/
abbrev Duo := X 2 × X 2

def swing (G : Met) (a b : Endpt) (s : Spot) (u : Duo) :=
  rejoin G (a.addSeed u.1) (b.addSeed u.2) s

/-- Pole direction map from seeds at two adjacent cuts. -/
def fan (G : Met) (a b : Endpt) (s : Spot) (u : Duo) :=
  (swing G a b s u).direction G

structure Flexible (f : 𝕊 (Duo → X 3)) : Prop where
  reg : Reg 2 f 0
  left (v : X 2) : fderiv ℝ (tip f) 0 (v, 0) = 0 → v = 0
  right (v : X 2) : fderiv ℝ (tip f) 0 (0, v) = 0 → v = 0

namespace Decode

/-- Relative seed observable. -/
def data (u : Duo) : ℝ × ℝ :=
  (Real.exp ((u.2 - u.1) 0), Real.sin ((u.2 - u.1) 1))

section

variable (g : Mat 4) (n : X 4)

def q (H : Mat 4) (i : Fin 4) : ℝ :=
  g.bil (H.tp i) n

def project (H : Mat 4) (i : Fin 4) : X 4 :=
  H.tp i - (q g n H i / q g n H 0) • H.tp 0

def decode (I O : Mat 4) : ℝ × ℝ :=
  (q g n I 0 / q g n O 0,
    g.bil (project g n O 2) (project g n I 1))

variable {g} {F : Mat 4}

theorem q_mm (h : NullFrame g F) (H : Mat 4) (i : Fin 4) :
    q g (F.mv n) (F.mm H) i = q nullMink n H i := by
  rw [q, col_mm, h.bil_mv]; rfl

theorem project_mm (h : NullFrame g F) (H : Mat 4) (i : Fin 4) :
    project g (F.mv n) (F.mm H) i = F.mv (project nullMink n H i) := by
  simp only [project, q_mm _ h, mv_sub, mv_smul, col_mm]

structure Reports (g : Mat 4) (n : X 4) (I O : Mat 4) (u : Duo) : Prop where
  i : q g n I 0 ≠ 0
  o : q g n O 0 ≠ 0
  read : decode g n I O = data u

theorem reports_mm (h : NullFrame g F) {I O : Mat 4} {u : Duo}
    (r : Reports nullMink n I O u) :
    Reports g (F.mv n) (F.mm I) (F.mm O) u := by
  constructor
  · rw [q_mm _ h]; exact r.i
  · rw [q_mm _ h]; exact r.o
  · rw [decode, q_mm _ h, q_mm _ h, project_mm _ h, project_mm _ h, h.bil_mv]
    exact r.read

end

def back (b a x : X 2) : Mat 4 :=
  (Leg.rotation b).mm ((tilt a).mm (coneZoom x))

def bottom (r : ℝ) : X 4 := r • ((one 4).tp 3)

theorem q_zero (b a x : X 2) (r : ℝ) :
    q nullMink (bottom r) (back b a x) 0 = r * Real.exp (x 0) := by
  entries (defs := [q, nullMink, bottom, back, Leg.rotation, tilt, coneZoom, boost, spin])

theorem angle (b c a d x y : X 2) {r : ℝ} (hr : r ≠ 0) :
    nullMink.bil (project nullMink (bottom r) (back c d y) 2)
      (project nullMink (bottom r) (back b a x) 1) = Real.sin (x 1 - y 1) := by
  rw [Real.sin_sub, project, project, q_zero, q_zero]
  entries (defs := [q, nullMink, bottom, back, Leg.rotation, tilt, coneZoom, boost, spin, rot])
    [hr, Real.exp_ne_zero (y 0), Real.exp_ne_zero (x 0)]

theorem flat (b c a d : X 2) (u : Duo) {r : ℝ} (hr : r ≠ 0) :
    Reports nullMink (bottom r) (back b a (-u.1)) (back c d (-u.2)) u := by
  constructor
  · rw [q_zero]; exact mul_ne_zero hr (Real.exp_ne_zero _)
  · rw [q_zero]; exact mul_ne_zero hr (Real.exp_ne_zero _)
  · rw [decode, q_zero, q_zero, angle _ _ _ _ _ _ hr, mul_div_mul_left _ _ hr, ← Real.exp_sub]
    simp only [data, Pi.neg_apply, neg_sub_neg, Pi.sub_apply]

theorem factor {F I : Mat 4} {b x : X 2}
    (h : Tilted (F.mm (Leg.rotation b)) (I.mm (coneZoom x))) :
    ∃ a, I = F.mm (back b a (-x)) := by
  obtain ⟨a, e⟩ := h
  refine ⟨a, ?_⟩
  rw [back, ← mm_assoc, ← mm_assoc, ← e, mm_assoc, ← coneZoom_add,
    add_neg_cancel, coneZoom_zero, mm_one]

def read (g I O : Mat 4) (p : X 3) :=
  decode g (Fan.post g p) I O

theorem diff {g I O : Mat 4} {u : Duo} {p : X 3}
    (t : Temporal g) (hp : p ≠ 0) (h : Reports g (Fan.post g p) I O u) :
    DifferentiableAt ℝ (read g I O) p := by
  suffices Reg 1 (read g I O) p from this.cat.diff1
  have n : Reg 1 (Fan.post g) p :=
    ((Reg.fix g).vel .id t hp).neg
  have m (H i) : Reg 1 (fun y => q g (Fan.post g y) H i) p :=
    (Reg.fix g).bil (.fix _) n
  have w (H i) (hn : q g (Fan.post g p) H 0 ≠ 0) :
      Reg 1 (fun y => project g (Fan.post g y) H i) p :=
    .sub (.fix _) (((m H i).div (m H 0) hn).smul (.fix _))
  exact .pair ((m I 0).div (m O 0) h.o)
    ((Reg.fix g).bil (w O 2 h.o) (w I 1 h.i))

/-- Decoding the relative seeds smoothly from the ruling direction. -/
theorem gets {g F I O : Mat 4} {b : X 2} {u : Duo}
    (t : Temporal g) (f : Equipped g F)
    (h : Tilted F (I.mm (coneZoom u.1)))
    (k : Tilted (F.mm (Leg.rotation b)) (O.mm (coneZoom u.2))) :
    read g I O (Fan.north g F) = data u ∧
      DifferentiableAt ℝ (read g I O) (Fan.north g F) := by
  have h' : Tilted (F.mm (Leg.rotation 0)) (I.mm (coneZoom u.1)) := by
    rwa [turn_zero, mm_one]
  obtain ⟨a, rfl⟩ := factor h'
  obtain ⟨d, rfl⟩ := factor k
  let r := (len (poleMom g F))⁻¹
  have n : F.mv (bottom r) = Fan.post g (Fan.north g F) := by
    rw [Fan.post_north t f, bottom, mv_smul, ← col_mm, mm_one]
  have pn := Fan.pole_ne t f
  have hr : r ≠ 0 := inv_ne_zero (len_ne_zero.mpr pn)
  have l := reports_mm _ f.nullFrame (flat 0 b a d u hr)
  rw [n] at l
  exact ⟨l.read, diff t (dir_nonzero pn) l⟩

theorem data_deriv (v : Duo) :
    HasDerivAt (fun t : ℝ => data (t • v)) ((v.2 - v.1) 0, (v.2 - v.1) 1) 0 := by
  simp only [data, Prod.smul_fst, Prod.smul_snd, ← smul_sub, Pi.smul_apply, smul_eq_mul]
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const ((v.2 - v.1) 0)).exp.prodMk
    (((hasDerivAt_id' (0 : ℝ)).mul_const ((v.2 - v.1) 1)).sin))

theorem rank {f : Duo → X 3} (hf : DifferentiableAt ℝ f 0)
    (r : X 3 → ℝ × ℝ)
    (h : ∀ᶠ u in 𝓝 0, r (f u) = data u ∧ DifferentiableAt ℝ r (f u))
    (v : Duo) (hv : fderiv ℝ f 0 v = 0) : v.2 = v.1 := by
  have d : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have t : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using d.continuousAt.tendsto
  have l := h.self_of_nhds.2.hasFDerivAt.comp 0 hf.hasFDerivAt
  have p := l.comp_hasDerivAt_of_eq 0 d (zero_smul _ _).symm
  rw [ContinuousLinearMap.comp_apply, hv, map_zero] at p
  have e := (data_deriv v).unique
    (p.congr_of_eventuallyEq ((t.eventually h).mono fun _ a => a.1.symm))
  apply sub_eq_zero.mp
  funext i
  fin_cases i
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

end Decode

section

variable {G : Met} (g : Flowing G) {a b : Endpt} {s : Spot} {t : ℝ}
include g

theorem Endpt.sendFrame_addSeed (ha : a.z.2 ≠ 0) (x : X 2) :
    (a.addSeed x).sendFrame G t = (a.sendFrame G t).mm (coneZoom x) := by
  rw [sendFrame, addSeed_frame, addSeed_z, g.carry_dil ha _ _ _ (Real.exp_pos _), carry_zoom]
  rfl

theorem Endpt.addSeed_pos (ha : a.z.2 ≠ 0) (x : X 2) :
    (Ray.flow G 0 (a.addSeed x).time t (a.addSeed x).z).1 = (Ray.flow G 0 a.time t a.z).1 := by
  rw [addSeed_z, (g.flows _ _ ha).flow_dil (Real.exp_pos _)]
  rfl

theorem Meet.addSeed (m : Meet G a b t) (x y : X 2) :
    Meet G (a.addSeed x) (b.addSeed y) t :=
  ⟨smul_ne_zero (Real.exp_ne_zero _) m.first, smul_ne_zero (Real.exp_ne_zero _) m.last,
    by rw [Endpt.addSeed_pos g m.first, Endpt.addSeed_pos g m.last, m.pos]⟩

def decoder (G : Met) (a b : Endpt) (t : ℝ) :=
  Decode.read (G (Ray.event t (Ray.flow G 0 a.time t a.z)))
    (a.sendFrame G t) (b.sendFrame G t)

theorem decoded (m : Meet G a b s.1) (u : Duo) (h : (swing G a b s u).Good G) :
    decoder G a b s.1 (fan G a b s u) = Decode.data u ∧
    DifferentiableAt ℝ (decoder G a b s.1) (fan G a b s u) := by
  let c := swing G a b s u
  let k : Kick 0 := 0
  let l := c.leg G k
  have ev : l.event G = Ray.event s.1 (Ray.flow G 0 a.time s.1 a.z) :=
    congrArg (X.cons s.1) (Endpt.addSeed_pos g m.first u.1)
  rw [decoder, ← ev]
  refine Decode.gets (b := (1 : ℝ) • l.turn) (g.temporal _) (h.pole g k).toEquipped ?_ ?_
  · rw [← Endpt.sendFrame_addSeed g m.first]
    exact Tilted.symm ⟨_, rfl⟩
  · rw [← Endpt.sendFrame_addSeed g m.last,
      ← Meet.outgoing (s := s) (m.addSeed g u.1 u.2) g]
    have w : Tilted (c.wheel G 1) (l.frame 1) := ⟨_, c.frame G k 1⟩
    exact w.symm.trans (h.match_frames g)

end

theorem Ambient.casts {G : 𝕊 Met} (h : Ambient G) {c : Cast} (g : c.Good (tip G)) :
    ∀ᶠ d in 𝓝 c, d.Good (tip G) :=
  eventually_of_follows fun d hd => h.steady.good_cast (c := lay d c) hd g

/-- Flexibility at a regular limit: local smooth convergence in both seeds,
plus injective differential in either seed at the limit. -/
theorem fan_flexible {G : 𝕊 Met} (h : Ambient G)
    {a b : 𝕊 Endpt} {s : 𝕊 Spot} (ha : Close a) (hb : Close b) (hs : Close s)
    (m : Meet (tip G) (tip a) (tip b) (tip s).1)
    (g : (rejoin (tip G) (tip a) (tip b) (tip s)).Good (tip G)) :
    Flexible (fan G a b s) := by
  have c : Casting G 2 (swing G a b s) 0 := by
    refine ⟨h, le_rfl, ?_, ?_⟩
    · have i : Reg 2 (fun y => y) (0 : Duo) := .id
      refine h.rejoin ((Reg.const ha).addSeed i.fst)
        ((Reg.const hb).addSeed i.snd) (.const hs) ?_
      change ((tip b).addSeed 0).z.2 ≠ 0
      simpa only [Endpt.addSeed_zero] using m.last
    · simpa only [tip, swing, Prod.fst_zero, Prod.snd_zero, Endpt.addSeed_zero] using g
  have reg : Reg 2 (fan G a b s) 0 := c.direction
  have d := reg.cat.differentiableAt (by decide)
  have rank := Decode.rank d _
    ((c.reg.cat.continuousAt.eventually (h.casts c.good)).mono fun u => decoded h.limit m u)
  exact ⟨reg, fun v hv => (rank (v, 0) hv).symm, fun v hv => rank (0, v) hv⟩

end

/-!
# Smooth dependence and persistence of cells

We derive smooth convergence of all the data of interest in an ideal cell,
for smooth metric convergence on compact sets. We also show stability of
the open regularity conditions for cells (around ordered cells); thus they
can be used in perturbation arguments even before achieving strict times,
which is especially useful for the flat game construction.
-/

open Filter Topology
open scoped Accelerate FastAdditive Cache SpaceMemo

variable {J n : ℕ}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Stencil coefficients of the cell response

While metric regularity here is low, the jet readings involve taking
many derivatives in aperture variables. Factor the response through a
bank of stencil coefficients; the test readings are smooth in the bank.
-/

namespace Reg

variable {x : E × X 3}

theorem pd_slice {f : 𝕊 (E × X 3 → F)} (h : Reg ⊤ f x) (i : Fin 3) :
    Reg ⊤ (fun z => pd i (fun y => f (z.1, y)) z.2) x :=
  (h.slice le_top).eval (.fix _)

theorem pds_slice {f : 𝕊 (E × X 3 → F)} (h : Reg ⊤ f x) (w : List (Fin 3)) :
    Reg ⊤ (fun z => pds w (fun y => f (z.1, y)) z.2) x := by
  induction w with
  | nil => exact h
  | cons i _ ih => exact ih.pd_slice i

variable {f : 𝕊 (E × X 3 → Pose)}

theorem position (h : Reg ⊤ f x) :
    Reg ⊤ (fun z => positionError (fun y => f (z.1, y)) z.2) x := by
  unfold positionError scr
  est

theorem vertical (h : Reg ⊤ f x) (i : Fin 3) :
    Reg ⊤ (fun z => verticalError (fun y => f (z.1, y)) i z.2) x :=
  h.snd.dot (h.fst.pd_slice i)

theorem test [FiniteDimensional ℝ E] {x : E} (h : Reg ⊤ f (x, 0)) (J : ℕ) :
    Reg ⊤ (fun z => test J (fun y => f (z, y))) x :=
  let i : Reg ⊤ (fun z => (z, (0 : X 3))) x := .pair .id (.fix 0)
  .pair
    (.pi fun w => i.chain (h.position.pds_slice w.seq))
    (.pi fun w => i.chain ((h.vertical w.val.2).pds_slice w.val.1.seq))

theorem run {k : ℕ∞} {S : 𝕊 (E → Stencil J)} {v : 𝕊 (E → Pose)} {x : E}
    (h : Reg k S x) (hv : Reg k v x) :
    Reg k (fun y => (S y).run (v y)) x :=
  (h.pair hv).smooth (stencil_cat contDiffAt_fst contDiffAt_snd)

end Reg

abbrev Bank (J n : ℕ) := Op × Op × (Fin n → Stencil J)

namespace Cache
variable (J n : ℕ)
memo_space (Bank J n)
end Cache

namespace Bank

variable (b : Bank J n)

def pass (x : Pose) :=
  route (fun i => (b.2.2 i).run) x

theorem pass_succ (x : Pose) (i : Fin n) :
    b.pass x i.succ = (b.2.2 i).run (b.pass x i.castSucc) :=
  route_succ ..

def sheet (y : X 3) :=
  b.2.1 (b.pass (b.1 (horizontal y)) (Fin.last _))

def read := test J b.sheet

variable {k : ℕ∞} {x : E} {B : 𝕊 (E → Bank J n)}

theorem reg_pass {f : 𝕊 (E → Pose)} (h : Reg k B x) (hf : Reg k f x) (j : Fin (n+1)) :
    Reg k (fun y => (B y).pass (f y) j) x := by
  induction j using Fin.induction with
  | zero => exact hf
  | succ i ih =>
    simp only [pass_succ]
    exact (h.snd.snd.apply i).run ih

theorem reg_sheet {f : 𝕊 (E → X 3)} (h : Reg k B x) (hf : Reg k f x) :
    Reg k (fun y => (B y).sheet (f y)) x :=
  h.snd.fst.eval (reg_pass h (h.fst.eval (hf.clm horizontal)) _)

theorem reg_read : Reg ⊤ read b :=
  let i := Reg.id (x := (b, (0 : X 3))) (k := ⊤)
  (reg_sheet i.fst i.snd).test J

end Bank

namespace Cell

variable (c : Cell J n) (G : Met)

/-- The coefficient bank for a cell. -/
def bank : Bank J n :=
  (c.left.enter G, (align c.A).comp (c.right.exit G),
    fun i => stencil G J (c.leg G i) (c.leg G i).stop 1)

theorem bank_pass : (c.bank G).pass = c.block.pass G c.kicks := by
  funext x
  simp only [Bank.pass, bank, stencil_leg]; rfl

theorem bank_sheet : (c.bank G).sheet = c.sheet G := by
  funext y; rw [Bank.sheet, bank_pass]; rfl

theorem bank_read : (c.bank G).read = (c.read G).2 := by
  rw [Bank.read, bank_sheet]; rfl

end Cell

/-! ## Regular cells in smooth limits -/

namespace Reg

variable {k : ℕ∞} {x : E}

theorem snoc {a : 𝕊 (E → Fin n → F)} {b : 𝕊 (E → F)}
    (ha : Reg k a x) (hb : Reg k b x) :
    Reg k (fun y => (Fin.snoc (a y) (b y) : Fin (n+1) → F)) x := by
  apply pi
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa using hb
  · simpa using ha.apply i

theorem cons {a : 𝕊 (E → F)} {b : 𝕊 (E → Fin n → F)}
    (ha : Reg k a x) (hb : Reg k b x) :
    Reg k (fun y => (Fin.cons (a y) (b y) : Fin (n+1) → F)) x := by
  apply pi
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa using ha
  · simpa using hb.apply i

theorem gaps {a b : 𝕊 (E → Pose)} {u v : 𝕊 (E → Fin n → Pose)}
    (ha : Reg k a x) (hb : Reg k b x) (hu : Reg k u x) (hv : Reg k v x) :
    Reg k (fun y => gaps (a y) (b y) (u y) (v y)) x :=
  (hu.snoc hb).sub (ha.cons hv)

variable {c : 𝕊 (E → Cell J n)} (h : Reg k c x)
include h

theorem mold : Reg k (fun y => (c y).mold) x :=
  h.fst.fst

theorem left : Reg k (fun y => (c y).left) x :=
  (h.mold.fst.fst.apply 0).pair h.mold.snd.fst

theorem right : Reg k (fun y => (c y).right) x :=
  (h.mold.fst.fst.apply (Fin.last _)).pair h.mold.snd.snd

theorem A : Reg k (fun y => (c y).A) x :=
  h.fst.snd

theorem block : Reg k (fun y => (c y).block) x :=
  h.mold.pair h.snd.fst

theorem kicks : Reg k (fun y => (c y).kicks) x :=
  h.snd.snd

theorem task : Reg k (fun y => (c y).task) x :=
  (h.left.pair h.right).pair h.A

theorem cast (i : Fin n) : Reg k (fun y => (c y).block.cast i) x :=
  ((h.mold.fst.fst.apply i.castSucc).pair
    ((h.mold.fst.fst.apply i.succ).pair (h.mold.fst.snd.apply i))).pair
    ((h.block.snd.fst.apply i).pair (h.block.snd.snd.apply i))

end Reg

/-- The regular limit situation for all fixed-length arguments here.
Not yet assuming full `Good`. -/
structure Focus (G : 𝕊 Met) (c : Cell J n) : Prop where
  ambient : Ambient G
  left : c.left.Good (tip G)
  right : c.right.Good (tip G)
  sound (i) : (c.block.cast i).Good (tip G)
  det : 0 < c.A.det

variable {G : 𝕊 Met} {D : District} {span : ℝ}

theorem Cell.Good.focus {c : Cell J n} (h : c.Good (tip G) D span) (g : Ambient G) :
    Focus G c :=
  ⟨g, h.block.left, h.block.right, h.block.sound, h.det⟩

namespace Focus

variable {c : Cell J n} (h : Focus G c)
include h

theorem casting (i : Fin n) :
    Casting G 1 (fun d => d.block.cast i) c :=
  ⟨h.ambient, by decide, Reg.id.cast i, h.sound i⟩

theorem leg (i : Fin n) :
    LegCalm G 1 (fun d => d.leg G i) c :=
  (h.casting i).leg (Reg.id.kicks.apply i)

theorem gaps :
    Reg 1 (fun d => d.block.gaps G) c :=
  Reg.gaps Reg.id.left.endZ Reg.id.right.endZ
    (.pi fun i => (h.casting i).reg.cast_z)
    (.pi fun i => (h.casting i).finish.endZ)

theorem enter : Reg 1 (fun d => d.left.enter G) c :=
  h.ambient.enter Reg.id.left h.left

theorem exit : Reg 1 (fun d => d.right.exit G) c :=
  h.ambient.exit Reg.id.right h.right

theorem bank : Reg 1 (fun d => d.bank G) c :=
  h.enter.pair (((Reg.id.A.align h.det.ne').op_comp h.exit).pair
    (.pi fun i => (h.leg i).stencil J (h.leg i).stop (.fix 1)))

/-- Ideal readings vary regularly, for the full set of cell parameters. -/
theorem read : Reg 1 (fun d => d.read G) c :=
  let s := Reg.pi fun i => (h.casting i).reg.cast_angle.sin
  let j := h.bank.chain ((Bank.reg_read _).lower le_top)
  (h.gaps.pair s).pair (j.congr_fun fun d => d.bank_read G)

end Focus

/-- Tracking a regular limit. -/
structure Tracks (G : 𝕊 Met) (c : 𝕊 (Cell J n)) : Prop extends Focus G (tip c) where
  close : Close c

variable {c : 𝕊 (Cell J n)}

theorem Cell.Good.tracks (h : (tip c).Good (tip G) D span) (g : Ambient G)
    (hc : Close c) : Tracks G c :=
  ⟨h.focus g, hc⟩

/-! ## Compactness and rank helpers -/

theorem ev_ne {p : ℋ (E → Prop)}
    [FiniteDimensional ℝ E]
    (h : ∀ x : ℋ E, ∀ y : E, Cv x y → y ≠ 0 → Ev (p x)) :
    Ev (∀ x : E, ‖x‖ = 1 → p x) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  have hx' : Ev (x ∈ Metric.sphere (0 : E) 1) :=
    hx.mono fun hn => mem_sphere_zero_iff_norm.mpr hn
  obtain ⟨y, hy, cv⟩ := exists_cv_mem (isCompact_sphere _ _) hx'
  exact h x y cv (by rintro rfl; simp at hy)

theorem unit_factor {x : E} (hx : x ≠ 0) :
    ∃ (r : ℝ) (y : E), r ≠ 0 ∧ ‖y‖ = 1 ∧ x = r • y := by
  have hn := norm_ne_zero_iff.mpr hx
  exact ⟨‖x‖, ‖x‖⁻¹ • x, hn, by simp [norm_smul, hn], (smul_inv_smul₀ hn x).symm⟩

section

variable [FiniteDimensional ℝ E]

theorem Close.onto [FiniteDimensional ℝ F]
    {L : 𝕊 (E →L[ℝ] F)} (h : Close L) (hs : Function.Surjective ⇑(tip L)) :
    Ev (Function.Surjective ⇑(row L)) := by
  have h' : Ev (∀ y : F, ‖y‖ = 1 → ∃ x, row L x = y) := by
    refine ev_ne fun y z hy _ => ?_
    obtain ⟨a, rfl⟩ := hs z
    have r : Reg 1 (fun x => L x) a := .eval (.const h) .id
    obtain ⟨x, -, e⟩ := r.solve (by simpa [tip] using hs) hy
    exact e.mono fun h => ⟨_, h⟩
  evt [h'] with h
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by rw [hy, map_zero]⟩
  obtain ⟨r, z, _, hz, rfl⟩ := unit_factor hy
  obtain ⟨x, rfl⟩ := h z hz
  exact ⟨r • x, map_smul ..⟩

theorem Reg.der_close {f : 𝕊 (E → F)} {x : 𝕊 E} (h : Reg 1 f (tip x)) (hx : Close x) :
    Close (fderiv ℝ f x) :=
  (h.der (m := 0) (by decide)).close hx

end

@[est] theorem Close.eval {L : 𝕊 (E →L[ℝ] F)} {x : 𝕊 E} (h : Close L) (hx : Close x) :
    Close (L x) :=
  h.cv.clm_apply hx.cv

theorem ev_each {ι : Type} [Finite ι] {p : ℋ (ι → Prop)} (h : ∀ i, Ev (p i)) :
    Ev (∀ i, p i) :=
  eventually_all.mpr h

namespace Tracks

variable (h : Tracks G c)
include h

theorem readings : Reg 1 (c.readings G) (tip c).ctrl :=
  ((Reg.const h.close.fst).pair .id).chain h.read

theorem kickRead : Reg 1 (c.kickRead G) (tip c).kicks :=
  (((Reg.const h.close.snd.fst).pair .id).chain h.readings).snd

theorem read_close : Close (c.read G) :=
  h.read.close h.close

theorem slope : Close (c.slope G) :=
  h.readings.der_close h.close.snd

theorem kickSlope : Close (c.kickSlope G) :=
  h.kickRead.der_close h.close.snd.snd

theorem leg_cv (i : Fin n) :
    Leg.Converges ((row c).leg (row G) i) ((tip c).leg (tip G) i) :=
  (h.leg i).toLegReg.converges h.close.cv

theorem enter_close : Close (c.left.enter G) :=
  h.enter.close h.close

theorem exit_close : Close (c.right.exit G) :=
  h.exit.close h.close

theorem bank_close : Close (c.bank G) :=
  h.bank.close h.close

theorem pass (j : Fin (n+1)) (x : Pose) :
    Reg ⊤ (fun y => c.block.pass G c.kicks y j) x :=
  (Bank.reg_pass (.const h.bank_close) .id j).congr_fun fun y => by rw [Cell.bank_pass]

theorem sheet (x : X 3) :
    Reg ⊤ (c.sheet G) x :=
  (Bank.reg_sheet (.const h.bank_close) .id).congr_fun fun y => by rw [Cell.bank_sheet]

theorem through (i : Fin n) {u θ : 𝕊 ℝ} (hu : Close u) (hθ : Close θ) (x : Pose) :
    Reg ⊤ (c.block.through G c.kicks i u θ) x := by
  have s := ((h.leg i).stencil J (.const hu) (.const hθ)).close h.close
  refine ((Reg.const s).run (h.pass i.castSucc x)).congr_fun fun y => ?_
  rw [stencil_leg]
  rfl

end Tracks

/-! ## Persistence of clarity -/

namespace Block

variable {g : Met} {b : Block n} {k : Kicks J n}

theorem Safe.smul {x : Pose} (h : b.Safe g k x) {r : ℝ} (hr : r ≠ 0) :
    b.Safe g k (r • x) := by
  intro i u θ hs
  rw [map_smul]
  exact smul_ne_zero hr (h i u θ hs)

theorem clear_of_unit (h : ∀ y, ‖y‖ = 1 → b.Safe g k (b.left.enter g (horizontal y))) :
    b.Clear g k := by
  intro y hy
  obtain ⟨r, z, hr, hz, rfl⟩ := unit_factor hy
  rw [map_smul, map_smul]
  exact (h z hz).smul hr

end Block

def Cell.Clear (c : Cell J n) (g : Met) : Prop :=
  c.block.Clear g c.kicks

namespace Tracks

variable (h : Tracks G c)
include h

theorem safe {x : 𝕊 Pose} (hx : Close x)
    (hs : (tip c).block.Safe (tip G) (tip c).kicks (tip x)) :
    Ev ((row c).block.Safe (row G) (row c).kicks (row x)) := by
  refine ev_each fun i => Ev.forall_iff.mpr fun u =>
    Ev.forall_iff.mpr fun θ => Ev.imp_iff.mpr fun hu => ?_
  obtain ⟨u₀, θ₀, a, b, s⟩ := (h.leg_cv i).stage hu
  have r := h.through i (u := lay u u₀) (θ := lay θ θ₀) a b 0
  have d := ((r.lower le_top).der_close (.fixed 0)).eval hx
  exact d.fst.cv.ev (eventually_ne_nhds (hs i _ _ s))

theorem clear (hs : (tip c).Clear (tip G)) :
    Ev ((row c).Clear (row G)) := by
  refine (ev_ne ?_).mono fun h => Block.clear_of_unit h
  intro y z a b
  have yz : Close (lay y z) := a
  have cl := h.enter_close.eval ((Close.fixed horizontal).eval yz)
  exact (h.safe cl (hs z b) :)

end Tracks

/-! ## Persistence of the open conditions

The district axiom for rulings only gives openness over the region.
Thus we refer to a bend `Stage` at the central geometry, using order.
This is why the "open conditions" are used around ordered cells.
-/

theorem SafePassage.region {g : Met} {l : Leg}
    (h : SafePassage D g span l) (s : l.Live g) (o : l.start ≤ l.t ∧ l.t ≤ l.stop) :
    l.event g ∈ D.region := by
  have z : l.Stage l.t 0 :=
    ⟨o, ⟨le_rfl, zero_le_one⟩, fun _ => rfl, fun v => (lt_irrefl _ v).elim⟩
  have p := h.stage z
  rw [s.pose_bend] at p
  exact p.1

theorem Ambient.passage (g : Ambient G) (d : D.Ok (tip G))
    {l : ℋ Leg} {l₀ : Leg} (hl : Leg.Converges l l₀)
    (h : SafePassage D (tip G) span l₀) (s : l₀.Live (tip G))
    (o : l₀.start ≤ l₀.t ∧ l₀.t ≤ l₀.stop) :
    Ev (SafePassage D (row G) span l) := by
  have j : LegCalm G 1 (fun _ => lay l l₀) (0 : ℝ) :=
    ⟨hl.reg, g, s, by decide⟩
  have a := (hl.stop.sub hl.start).eventually (gt_mem_nhds h.short)
  have b := (j.event.pair j.ruling).at_cv.ev
    (d.rulings.isOpen.mem_nhds ⟨h.region s o, h.ruling⟩)
  have w : Ev (∀ u θ, l.Stage u θ → Admitted D u (l.pose (row G) u θ)) := by
    refine Ev.forall_iff.mpr fun u => Ev.forall_iff.mpr fun θ => Ev.imp_iff.mpr fun st => ?_
    obtain ⟨u₀, θ₀, x, y, st₀⟩ := hl.stage st
    have p := j.pose (.cv_const x) (.cv_const y)
    exact (((Reg.cv_const x).event p).pair p.snd).at_cv.ev
      (d.corridor.isOpen.mem_nhds (h.stage st₀))
  evt [a, b, w] with ha hb hw
  exact ⟨ha, fun hs => hw _ _ hs, hb.2⟩

theorem Tracks.block (j : Tracks G c) (d : D.Ok (tip G))
    (h : (tip c).block.Good D (tip G) span) (o : (tip c).mold.Ordered) :
    Ev ((row c).block.Good D (row G) span) := by
  have id : Reg 1 (fun a => a) (tip c) := .id
  have l := j.ambient.good_end (id.left.close j.close) h.left
  have r := j.ambient.good_end (id.right.close j.close) h.right
  have b := ev_each fun i => j.ambient.good_cast ((id.cast i).close j.close) (h.sound i)
  have p := ev_each fun i =>
    j.ambient.passage d (j.leg_cv i) (h.safePassage (tip c).kicks i) (j.leg i).live (o i)
  evt [l, r, b, p] with hl hr hb hp
  exact ⟨hl, hr, hb, fun i => ⟨(hp i).short, (hp i).stage, (hp i).ruling⟩⟩

theorem Ambient.good (g : Ambient G) (d : D.Ok (tip G)) (hc : Close c)
    (h : (tip c).Good (tip G) D span) (o : (tip c).mold.Ordered) :
    Ev ((row c).Good (row G) D span) := by
  have j := h.tracks g hc
  have p := hc.fst.snd.cv.ev (Mat.continuous_det.continuousAt.eventually (lt_mem_nhds h.det))
  have a := ev_each fun i => ((j.casting i).reg.cast_angle.close hc).cv.ev
    (continuous_abs.continuousAt.eventually (gt_mem_nhds (h.angles i)))
  evt [j.block d h.block o, p, a, j.clear h.clear,
    j.slope.onto h.rank, j.kickSlope.onto h.kick_rank] with b p a w s k
  exact ⟨h.length_pos, b, p, a, w, s, k⟩

theorem Mold.Strict.ordered {m : Mold n} (o : m.Strict) : m.Ordered :=
  fun i => ⟨(o i).1.le, (o i).2.le⟩

theorem Close.strict {m : 𝕊 (Mold n)} (h : Close m) (o : (tip m).Strict) :
    Ev ((row m).Strict) := by
  refine ev_each fun i => ?_
  have a := (h.fst.fst.apply i.castSucc).fst
  have b := (h.fst.snd.apply i).fst
  have l := (h.fst.fst.apply i.succ).fst
  exact (a.cv.eventually_lt b.cv (o i).1).and (b.cv.eventually_lt l.cv (o i).2)

namespace Ambient

theorem good_strict (g : Ambient G) (d : D.Ok (tip G)) (hc : Close c)
    (h : (tip c).Good (tip G) D span) (o : (tip c).mold.Strict) :
    Ev ((row c).Good (row G) D span ∧ (row c).mold.Strict) :=
  (g.good d hc h o.ordered).and (hc.fst.fst.strict o)

theorem isOpen (g : Ambient G) (d : D.Ok (tip G)) :
    IsOpen {c : Cell J n | c.Good (tip G) D span ∧ c.mold.Strict} :=
  isOpen_iff_mem_nhds.mpr fun c h => eventually_of_follows fun b hb =>
    g.steady.good_strict (c := lay b c) d hb h.1 h.2

end Ambient

/-! ## Solving with perturbed mold or task -/

/-- Ideal tuning achieved, but some flights may still have length zero. -/
structure Cell.Weak (c : Cell J n) (g : Met) (D : District) (span : ℝ) : Prop
    extends c.Good g D span where
  ordered : c.mold.Ordered
  hit : c.read g = 0

theorem Cell.Ideal.weak {c : Cell J n} {g : Met} (h : c.Ideal g D span) :
    c.Weak g D span :=
  ⟨h.toGood, h.strict.ordered, h.hit⟩

/-- Holding the task (even the mold) of each cell in the sequence,
we can re-solve to accomplish the task. Here we just record the task
and overall success. -/
theorem Ambient.retarget (g : Ambient G) (d : D.Ok (tip G)) (hc : Close c)
    (h : (tip c).Weak (tip G) D span) (o : Ev ((row c).mold.Strict)) :
    ∃ b : ℋ (Cell J n), Cv b (tip c) ∧
      Ev (b.task = (row c).task ∧ b.Ideal (row G) D span) := by
  have j := h.toGood.tracks g hc
  have hx : Cv (0 : ℋ (Readout J n)) ((tip c).read (tip G)) := by
    rw [h.hit]; exact cv_const
  obtain ⟨z, hz, he⟩ := j.readings.solve h.rank hx
  have b : Close (c.set (lay z (tip c).ctrl)) := hc.fst.pair hz
  refine ⟨(row c).set z, b, ?_⟩
  evt [g.good d b h.toGood h.ordered, o, he] with r o he
  exact ⟨rfl, r, o, he⟩

/-- Persistence of ideal cells to perturbed tasks. -/
theorem Ambient.persist (g : Ambient G) (d : D.Ok (tip G))
    {a : Cell J n} (h : a.Ideal (tip G) D span) {t : ℋ Task} (ht : Cv t a.task) :
    ∃ b : ℋ (Cell J n), Cv b a ∧ Ev (b.task = t ∧ b.Ideal (row G) D span) := by
  let cuts : ℋ (Fin (n+1) → Cut) := fun i =>
    if i = 0 then t.1.1.cut else if i = Fin.last n then t.1.2.cut else a.mold.cut i
  have p : Cv cuts a.mold.cut := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases l : i = 0
    · subst i; simp only [cuts, ite_true]
      exact ht.fst_nhds.fst_nhds.fst_nhds
    by_cases r : i = Fin.last n
    · subst i; simp only [cuts, ite_eq_right l, ite_true]
      exact ht.fst_nhds.snd_nhds.fst_nhds
    simp only [cuts, ite_eq_right l, ite_eq_right r]
    exact tendsto_const_nhds
  let m : ℋ (Mold n) := ((cuts, a.mold.spot), t.1.1.z, t.1.2.z)
  let y : ℋ (Cell J n) := ((m, t.2), a.ctrl)
  have u := ht.fst_nhds.fst_nhds.snd_nhds.prodMk_nhds ht.fst_nhds.snd_nhds.snd_nhds
  have v : Cv m a.mold := (p.prodMk_nhds tendsto_const_nhds).prodMk_nhds u
  have w : Close (lay y a) :=
    (v.prodMk_nhds ht.snd_nhds).prodMk_nhds tendsto_const_nhds
  obtain ⟨b, hb, e⟩ := g.retarget d w h.weak (w.fst.fst.strict h.strict)
  refine ⟨b, hb, ?_⟩
  evt [e] with e
  refine ⟨e.1.trans ?_, e.2⟩
  have ne : Fin.last n ≠ 0 := fun e => h.length_pos.ne' (congrArg Fin.val e)
  have l : cuts 0 = _ := ite_eq_left rfl
  have r : cuts (Fin.last n) = t.1.2.cut := by simp only [cuts, ite_eq_right ne, ite_true]
  exact Prod.ext (Prod.ext (Prod.ext l rfl) (Prod.ext r rfl)) rfl

/-! ## Strict times -/

namespace Mold

variable (m : Mold n)

def step : ℝ := (m.right.time - m.left.time) / n

def mix (r i t : ℝ) :=
  (1-r) * t + r * (m.left.time + i * m.step)

def spread (r : ℝ) : Mold n :=
  (((fun j => (m.mix r j.val (m.cut j).time, (m.cut j).2)),
    fun i => (m.mix r (i.val + 1/2) (m.bendTime i), (m.spot i).2)), m.2)

theorem spread_left (r : ℝ) : (m.spread r).left = m.left := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change m.mix r (0 : ℕ) m.left.time = m.left.time
  rw [mix, Nat.cast_zero]; ring

theorem spread_right (hn : 0 < n) (r : ℝ) : (m.spread r).right = m.right := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change m.mix r n m.right.time = m.right.time
  rw [mix, step, mul_div_cancel₀ _ (by positivity)]
  ring

theorem spread_cv {r : ℋ ℝ} (hr : Cv r 0) : Cv (m.spread r) m := by
  have v (i t) : Cv (m.mix r i t) t := by
    have w := ((tendsto_const_nhds (x := (1 : ℝ))).sub hr).mul_const t |>.add
      (hr.mul_const (m.left.time + i * m.step))
    simpa only [sub_zero, zero_mul, one_mul, add_zero] using! w
  exact ((tendsto_pi_nhds.mpr fun _ => (v _ _).prodMk_nhds tendsto_const_nhds).prodMk_nhds
    (tendsto_pi_nhds.mpr fun _ => (v _ _).prodMk_nhds tendsto_const_nhds)).prodMk_nhds
      tendsto_const_nhds

theorem spread_strict (hn : 0 < n) (o : m.Ordered) (ht : m.left.time < m.right.time)
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (m.spread r).Strict := by
  have d : 0 < m.step := div_pos (sub_pos.mpr ht) (by positivity)
  have f {i j s t : ℝ} (a : i < j) (b : s ≤ t) : m.mix r i s < m.mix r j t :=
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hr.2))
      (mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_right a d) _) hr.1)
  intro i
  refine ⟨f ?_ (o i).1, f ?_ (o i).2⟩
  · simp
  · norm_num

end Mold

/-- A weak cell suffices, if there is a positive total time. -/
theorem Cell.Weak.solve {g : Met} {a : Cell J n} (h : a.Weak g D span)
    (t : Ground g D span) (ht : a.left.time < a.right.time) :
    ∃ b : Cell J n, b.task = a.task ∧ b.Ideal g D span := by
  have s : ∃ᶠ r in 𝓝 0, r ∈ Set.Ioc (0 : ℝ) 1 :=
    (show ∀ᶠ r in 𝓝[>] 0, r ∈ Set.Ioc (0 : ℝ) 1 from
      Ioc_mem_nhdsGT zero_lt_one).frequently.filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, er⟩ := exists_follows s
  let w : ℋ (Cell J n) := ((a.mold.spread r, a.A), a.ctrl)
  have cv : Close (lay w a) :=
    ((a.mold.spread_cv hr).prodMk_nhds cv_const).prodMk_nhds cv_const
  obtain ⟨b, _, e⟩ := t.ambient.retarget t.district cv h
    (er.mono fun i => a.mold.spread_strict h.length_pos h.ordered ht i)
  apply Ev.const_iff.mp
  evt [e] with e
  exact ⟨b, e.1.trans (Prod.ext (Prod.ext (Mold.spread_left ..)
    (Mold.spread_right _ h.length_pos _)) rfl), e.2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

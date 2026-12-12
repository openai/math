import OAI.Geometry.ExoticSphere.Sweep.OppositeRingMotions
import OAI.Geometry.ExoticSphere.Sweep.UnwrappedIntervals

/-!
Build a torus graph with prescribed regular rings and finitely many critical slices.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing Manifold.Cutting _root_.Topology Filter Set Function
open Manifold.Surface hiding logPolar
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily
open CrossingBounds (TangentMap)
open Skein.FramedCurve (spin)

open Sweep Skein.FramedInsertion
open OppositeRingMotions (middleTime)

namespace SmoothedRingMotion

private def movingStart (t : OrderedTriple) : ℝ := t.l.c

private def movingEnd (t : OrderedTriple) : ℝ := t.r.c - 1

private def spectatorStart (t : OrderedTriple) : ℝ := t.m.f (- (1/2))

private def spectatorEnd (t : OrderedTriple) : ℝ := t.m.f (1/2)

private structure Endpoints (t : OrderedTriple) (p : OppositeRingMotions) : Prop where
  movingStart : p.x false 0 = movingStart t
  movingEnd : p.x false 1 = movingEnd t
  spectatorStart : p.x true 0 = spectatorStart t
  spectatorEnd : p.x true 1 = spectatorEnd t

private lemma ca (i : Interval) : i.lo < i.c ∧ i.c < i.hi := by
  rw [i.lo_eq, i.hi_eq]
  constructor <;> linarith [i.pos]

private lemma spec (t : OrderedTriple) :
    t.m.lo < spectatorStart t ∧ spectatorStart t < spectatorEnd t ∧ spectatorEnd t < t.m.hi :=
  ⟨t.m.mono (by norm_num), t.m.mono (by norm_num), t.m.mono (by norm_num)⟩

variable {t : OrderedTriple}

private lemma exists_motion_with_endpoints (h : t.hull.Short) : ∃ p : OppositeRingMotions, Endpoints t p := by
  obtain ⟨m0, m, m1⟩ := spec t
  have n : movingEnd t < movingStart t := by
    rw [Interval.short_iff, OrderedTriple.hull, t.lr.lo, t.lr.hi] at h
    unfold movingEnd movingStart
    linarith [(ca t.r).2, (ca t.l).1]
  have start : movingStart t < spectatorStart t := (ca t.l).2.trans (t.lm.before.trans m0)
  have finish : spectatorEnd t < movingEnd t + 1 := by
    rw [movingEnd, sub_add_cancel]
    exact m1.trans (t.mr.before.trans (ca t.r).1)
  let D := (spectatorEnd t - spectatorStart t) - (movingEnd t - movingStart t)
  have d : 0 < D := by dsimp [D]; linarith
  let p : OppositeRingMotions :=
    { α := fun b => if b then spectatorStart t else movingStart t
      β := fun b => if b then spectatorEnd t - spectatorStart t else movingEnd t - movingStart t
      lo := (movingStart t - spectatorStart t) / D
      hi := (movingStart t + 1 - spectatorStart t) / D
      neg := sub_neg.mpr n
      pos := sub_pos.mpr m
      early := (div_neg_of_neg_of_pos (sub_neg.mpr start) d)
      late := (lt_div_iff₀ d).mpr (by dsimp [D]; linarith)
      start_eq := by simp; field_simp; dsimp [D]; ring
      finish_diff_one := by simp; field_simp; dsimp [D]; ring }
  exact ⟨p, by constructor <;> simp [OppositeRingMotions.x, p]⟩

private lemma first {p} (j : Endpoints t p) {z} (e : p.crossingTime z ≤ 0) :
    z ∈ spin '' t.first.openBall := by
  obtain ⟨u, m, b, rfl⟩ := p.movingExterior z
  rw [p.crossingTime_ringPosition m] at e
  refine ⟨p.x b u, ?_, rfl⟩
  rw [t.first.openBall_real,OrderedTriple.first,t.lm.lo,t.lm.hi]
  constructor
  · exact ((ca t.l).1.trans_eq j.movingStart.symm).trans_le
      ((p.antitone.antitone e).trans (p.arc m.1 b).1)
  · exact ((p.arc m.1 b).2.trans (p.monotone.monotone e)).trans_lt
      (j.spectatorStart.trans_lt ((spec t).2.1.trans (spec t).2.2))

private lemma last {p} (j : Endpoints t p) {z} (e : 1 ≤ p.crossingTime z) :
    z ∈ spin '' t.last.openBall := by
  obtain ⟨u, m, b, rfl⟩ := p.movingExterior z
  rw [p.crossingTime_ringPosition m] at e
  have l : t.m.lo < p.x true u :=
    (((spec t).1.trans (spec t).2.1).trans_eq j.spectatorEnd.symm).trans_le (p.monotone.monotone e)
  have r : p.x false u + 1 < t.r.hi := by
    have h := (p.antitone.antitone e).trans_eq j.movingEnd
    unfold movingEnd at h
    linarith [(ca t.r).2]
  have a := p.width m.2
  rw [t.last.openBall_real, OrderedTriple.last, t.mr.lo, t.mr.hi]
  cases b
  · exact ⟨p.x false u + 1, ⟨l.trans_le a, r⟩,
      by simpa [OppositeRingMotions.ringPosition] using Manifold.PlanarIsotopy.spin_z (p.x false u) 1⟩
  · exact ⟨p.x true u, ⟨l, a.trans_lt r⟩, rfl⟩

private lemma track_zero (i : Interval) : i.f 0 = i.c := by simp [LittleDisks.Homothety.f]

def movingPosition (t : OrderedTriple) (u : unitInterval) :=
  (t.l.move t.r.dn u).c

def spectatorPosition (t : OrderedTriple) (u : unitInterval) := t.m.f (u.val - 1/2)

private lemma interp (p : OppositeRingMotions) (b) (u) :
    p.x b u = (1-u)*p.x b 0 + u*p.x b 1 := by unfold OppositeRingMotions.x; ring

private lemma locs {p} (j : Endpoints t p) (u : unitInterval) :
    p.x false u = movingPosition t u ∧ p.x true u = spectatorPosition t u := by
  constructor
  · rw [movingPosition, interp, j.movingStart, j.movingEnd, ← track_zero, Interval.move_f, Interval.dn,
      Interval.mul_f, Interval.shift_f, track_zero, track_zero, movingStart, movingEnd, Int.cast_neg, Int.cast_one]
    ring
  · rw [spectatorPosition, interp, j.spectatorStart, j.spectatorEnd, spectatorStart, spectatorEnd]
    simp only [LittleDisks.Homothety.f, smul_eq_mul]
    ring

lemma apart (h : t.hull.Short) (u : unitInterval) :
    spin (movingPosition t u) ≠ spin (spectatorPosition t u) := by
  obtain ⟨p, j⟩ := exists_motion_with_endpoints h
  rw [← (locs j u).1, ← (locs j u).2]
  exact p.apart (p.mid u.prop)

lemma middleTime_lt : (middleTime 0).val < (middleTime 1).val := by
  change ((0 : ℝ)+1)/3 < (1+1)/3
  norm_num

structure RealizesTriple (t : OrderedTriple) (s : Band) (a b c : ℝ)
    (g : FramedInsertion.Graph FramedRing.tor.toOpenManifold) :
    Prop where
  depth : g.depth = s
  mark : g.depthWeight = b
  direction_agrees : 0 < g.timeWeight * a
  opposite : c*a < 0
  finite u : ({z | u = g.height z ∧ g.slope z = 0} : Set _).Finite
  first (z) : (g.height z).val ≤ (middleTime 0).val → z.2 ∈ spin '' t.first.openBall
  last (z) : (middleTime 1).val ≤ (g.height z).val → z.2 ∈ spin '' t.last.openBall
  regularTime (u) : ¬ ({z | middleTime u = g.height z ∧ g.slope z = 0} : Set _).Nonempty
  slice (u) : g.slice (middleTime u) = (show Frame FramedRing.T from
    (FramedRing.diagonalFrame (movingPosition t u) s.val a b).torusFrame + (FramedRing.diagonalFrame (spectatorPosition t u) s.val c b).torusFrame)

theorem long (h : t.hull.Short) (s : Band) {a b : ℝ} (A : a ≠ 0) (B : b ≠ 0) :
    ∃ c g, SmoothedRingMotion.RealizesTriple t s a b c g := by
  obtain ⟨p, j⟩ := exists_motion_with_endpoints h
  let tick := -p.β false * 3 * a
  have ta : 0 < tick * a := by
    rw [show tick * a = (-p.β false * 3) * (a*a) by dsimp [tick]; ring]
    exact mul_pos (mul_pos (neg_pos.mpr p.neg) (by norm_num)) (mul_self_pos.mpr A)
  obtain ⟨g, dp, tk, mk, fr, l, r, k⟩ := p.exists_synchronizedGraph s (left_ne_zero_of_mul ta.ne') B
  have ok : 0 < g.timeWeight * a := by rwa [tk]
  let c := -(g.timeWeight * (p.β true)⁻¹ / 3)
  refine ⟨c,g,dp,mk,ok,?_,?_,fun z e => SmoothedRingMotion.first j ((k.compare z 0).1.mp e),
    fun z e => last j ((k.compare z 1).2.mp e), k.regularTime, ?_⟩
  · rw [show c * a = -((g.timeWeight * a) * (p.β true)⁻¹ / 3) by dsimp [c]; ring]
    exact neg_neg_of_pos (div_pos (mul_pos ok (inv_pos.mpr p.pos)) (by norm_num))
  · intro u
    exact (fr u).1.subset (fun _ hz => ⟨hz.1.symm, hz.2⟩)
  · intro u
    refine (k.slice u).trans ?_
    have x : -(g.timeWeight * (p.β false)⁻¹ / 3) = a := by
      rw [tk]
      dsimp [tick]
      field_simp [p.nz false]
    unfold OppositeRingMotions.motion
    rw [(locs j u).1, (locs j u).2, dp, mk, x]

end SmoothedRingMotion

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

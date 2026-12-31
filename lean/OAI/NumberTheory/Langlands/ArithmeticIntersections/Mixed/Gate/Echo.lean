module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Play
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RampHit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowTrial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Good.RampOrd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Rich.GoodTaper
import OAI.NumberTheory.Langlands.PrismSandwich
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# The secondary paired score recovers the target ramp by truncation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate

open Arith

theorem Plays.echo {R : Arith} [Full R] [HaveCanSpec] {X : R.Bundle} {u : LayerRamp X}
    (hu : u.Good) {x : Score X.Cut} {S} (hx : Plays S u.level x)
    (v : R.Place) {t : ℝ} (ht : 0 < t) :
    (v.canSpec.prism X).send (x.scale t) ⊓ shift 0 t = u.lat v t := by
  have hs := (Prism.sends_bounded (v.canSpec.prism X) (hx.band.scale ht.le).bounded).inf_constant t
  have e : x.scale t ⊓ Score.constant t = u.score.scale t := by
    apply Score.ext_gt
    intro a
    rw [Score.gt_inf, Score.gt_constant, Score.gt_scale _ ht, Score.gt_scale _ ht]
    split
    next h =>
      rw [inf_top_eq]
      have ha : a/t < 1 := (div_lt_one ht).mpr h
      rcases lt_or_ge (a/t) 0 with hb|hb
      · have e {s : Score X.Cut} (b : Score.constant 0 ≤ s) : s.gt (a/t) = ⊤ := by
          have h := s.ge_le_gt hb
          rwa [(Score.ge_eq_top ..).mpr b, top_le_iff] at h
        rw [e hx.band.1, e u.score_range.1]
      exact (hx.gt hb).trans (hu.unit.gt ⟨hb,ha⟩).symm
    next h =>
      rw [inf_bot_eq]
      symm
      have hr := u.score_range.mono le_rfl ((one_le_div ht).mpr (not_lt.mp h))
      exact (Score.gt_eq_bot ..).mpr hr.2
  rw [e] at hs
  exact hs.unique (hu.sends v ht.le)

end Gate

namespace Gate.Trip

open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField}

def ramp (s : Trip z p F) (j : ℤ) (c : F.G) : LayerRamp z.d.X :=
  (z.hub.taper p s.q.r s.q.u).ramp j c

variable {s : Trip z p F}

theorem Valid.good (h : s.Valid) : (z.hub.taper p s.q.r s.q.u).Good :=
  h.stage.hub.toRooted.rich.good_taper s.le h.task.fits

theorem Valid.good_ramp (h : s.Valid) (j c) : (s.ramp j c).Good :=
  h.good.ramp j c

theorem Valid.echo (h : s.Valid) {j c} {y : Score z.d.X.Cut} (he : s.Echo j c y)
    (v : B.R.Place) {t : ℝ} (ht : 0 < t) :
    (v.canSpec.prism z.d.X).send (y.scale t) ⊓ shift 0 t = (s.ramp j c).lat v t :=
  Plays.echo (h.good_ramp j c) he v ht

end Gate.Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

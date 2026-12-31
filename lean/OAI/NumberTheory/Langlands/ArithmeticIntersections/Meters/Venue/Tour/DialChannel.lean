module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Venue.Dial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Venue.Reader.TowerRing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.SnowCall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Ready.Lamp

/-!
# Transport across channels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

open Node
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes} {d : Press B}

variable {b : Booth d E}

namespace Venue

namespace Tour

open Geometry.Langlands Probability.Langlands

variable {v : Venue b} {p : E} {e : (v.hall p).Eval}
variable (t : v.Tour)

open Lantern

lemma snow {s : Stock d.U} {x y : Gleam p s} {a a'}
    (h : (t.read p e).Sees x a) (k : (t.read p e).Sees y a')
    (hs : ∀ᶠ j in (t.read p e).filter, Snow (x (d.lamp j)) (y (d.lamp j))) :
    Snow a a' := by
  let r := t.read p e
  apply displacement_eq _ _ (integrable_snow _)
  intro s
  refine tendsto_nhds_unique ?_ (r.gap k (r.shift h s))
  refine ((continuous_snow_call s).tendsto _ |>.comp (r.dist h k)).congr' ?_
  filter_upwards [hs] with j hj
  exact (congrArg (fun μ => callPayoff μ s) hj).symm.trans (callPayoff_displacement ..)

set_option backward.isDefEq.respectTransparency.types false in
open scoped SG in
lemma couple {s u : Stock d.U} {x : Gleam p s} {y : Gleam p u} {a a'}
    (h : (t.read p e).Sees x a) (k : (t.read p e).Sees y a') :
    (t.read p e).Sees (s := s ⋄₉ u)
      (fun j => j.couple (x j) (y j))
      (e.system.act (v.rig.mulIso _ _) (e.system.mul a a')) := by
  have l := (t.read p e).sensorMul h k
  rwa [LMS.pull_act,LMS.pull_mul,← LMS.act_trans] at l


variable [B.Regular] [v.home.Regular] [B.R.Grouping] [B.R.GroupingEval]
variable [v.home.R.Grouping] [v.home.R.GroupingEval]

lemma channel (hr : d.Ready) (T : PlaceTower) (hT : ∀ s, (d.c.X s).T = T)
    (p : E) (e : (v.hall p).Eval) :
    t.dial.Channel T e := by
  let r := t.read p e
  have tr : Tendsto d.lamp r.filter (t.dial.f e) := tendsto_iff_comap.mpr <| by
    rw [t.dial_f]
    exact le_comap_map
  refine {
    ne := by rw [t.dial_f]; infer_instance
    sky := by
      rw [t.dial_f]
      exact fun _ h => r.eventually (hr.often h)
    level := fun m w hw => by
      rw [t.dial_f]
      exact Reader.level r hr T hT m w hw
    base := fun s => by
      rw [t.shows]
      exact r.congr (r.ref (r.sensor s)) (.of_forall (hr.ref s))
    congr := by
      intro s x y a h eq
      rw [t.shows] at h ⊢
      exact r.congr h (tr.eventually eq)
    length := by
      intro s x y a b h k
      rw [t.shows] at h k
      rw [t.dial_f,tendsto_map'_iff]
      exact r.dist h k
    snow := by
      intro s x y a b h k hs
      rw [t.shows] at h k
      exact t.snow h k (tr.eventually hs)

    couple := by
      intro s u x y a b h k
      rw [t.shows] at h k ⊢
      exact t.couple h k
    wire := by
      intro s u x a h g y hw
      rw [t.shows] at h ⊢
      exact r.sensorGate g h (tr.eventually hw)
  }

end Tour
end Venue
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

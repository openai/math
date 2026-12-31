module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Front.Good.FrontValues
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lane.LaneBasic
import OAI.NumberTheory.Langlands.SatMonoReduce
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp

/-!
# Conditional completion from front
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac
open Arith

variable {R : Arith}

open Offset Filter

variable {P : PrimePlaces R} {s : Spindle R} {r : ℝ}
  {B C D : Box 0.54} {p q : Nat.Primes} {u v w : ℝ}

namespace Front.Good

variable {f : Front s} (h : f.Good P r)
include h

theorem lane (B) (hne : q ≠ p) :
    (f.out.lane B).Good (P.place p) s.radT q where
  ev _ := h.ev_rad _ _
  rad_self _ := h.rad_self _ _
  rad_trans _ := h.rad_trans _ _
  rad_comm _ _ := h.rad_comm _ _ _
  iso le _ := (h.sharp _ _ le).away (h.places.coprime trivial trivial hne) _ _
  broad _ := (eventually_gt_atTop B.mass).mono fun _ hw => (h.ev_sat hw).reduce_monic ..

variable (fit : ∀ p a b {B w}, B.mass < w →
  ((P.reduce p a b).map (f.out.ev B w)).range = P.sp p a b (s.X w) (s.box w B))
include fit

theorem sends {a b j} (hc : Cross p j B C a b) :
    (f.out.lane C).Sends (f.out.lane B) (P.place p) a b := by
  obtain ⟨i,hi⟩ := away p
  apply Lane.sends_of_eventually (h.lane _ hi) (h.lane _ hi) hc.le
  filter_upwards [eventually_gt_atTop B.mass, eventually_gt_atTop C.mass] with w hw hw'
  change ((P.reduce p a b).map (f.out.ev C w)).range ≤
    ((P.reduce p a b).map (f.out.ev B w)).range
  rw [fit _ _ _ hw', fit _ _ _ hw]
  exact h.box.cross hc hw hw'

theorem complete : f.out.Good P r where
  laws := {
    mult_pos := h.box.pos
    neutral hw := (h.box.shaft.node hw).neutral
    rank hw := (h.box.shaft.node hw).rank
    pos := by norm_num
    short := le_rfl
    rankS := h.rank
    res_self := h.res_self
    res_res := h.res_res
    res_ev := h.res_ev
    radT_self _ := radT_self h.box.shaft _
    radT_trans _ := radT_trans h.box.shaft _
    radT_comm _ _ := radT_comm h.box.shaft _ _
    radS_self := h.rad_self
    radS_trans _ _ := h.rad_trans _ _
    radS_comm _ _ _ := h.rad_comm _ _ _
    res_radS _ := h.res_rad _
    ev_radT _ _ := h.ev_rad _ _
    twoPrime := radT_twoPrime h.box.shaft
    sharp _ _ := h.sharp _ _
    lower _ _ := h.lower _ _
    price := h.price
    period {p t x y z} hz {w a b} part eq hw le := by
      refine Eq.trans ?_ (h.box.period hz part eq hw le)
      apply Finset.sup_congr rfl
      intro I _
      apply fit
      rw [hw]
      exact mul_lt_mul_of_pos_left (I.len_le.trans_lt (tapeBandwidth_lt_logPrime p)) hz
    cross_ev hc := (h.sends fit hc).crosses.ev
    cross_radS q := fun hc => (h.sends fit hc).crosses.rad q
    res_sat := h.res_sat
    ev_sat := h.ev_sat
  }
  ev := h.evG
  deg _ _ {_} hv := by
    rw [h.box.d_eq hv, EReal.toReal_coe]
    exact h.deg _ _ hv

end Front.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

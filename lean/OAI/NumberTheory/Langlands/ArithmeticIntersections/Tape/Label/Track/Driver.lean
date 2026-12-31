module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Sky.Stamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Flag.Share
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Period
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ActualAlignment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
public import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Driver flag

Based on kernels (dually) of radices. Moving the track down in width
gives a map lowering ages on this flag exactly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Filter RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}

/-- A journey to large widths with a fixed local evaluation. -/
structure Track (l : t.Label G) (h : P.Eval p → G) (_ : P.Eval p) where
  w : ℕ → ℝ
  tends : Tendsto w far atTop
  val : l.ValidAt p h

namespace Track

variable (r : Track l h e)

abbrev source (n : ℕ) : R.C := (t.T (r.w n)).obj

abbrev S := Sky e r.source

lemma late (a) : ∀ᶠ n in far, a ≤ r.w n :=
  r.tends.eventually (eventually_ge_atTop a)

/-- Move down by age s. -/
def down (s : ℝ) : Track l h e where
  w n := r.w n - s * logPrime p
  tends := tendsto_atTop_add_const_right _ _ r.tends
  val := r.val

def rad (s : ℝ) (n) : Mor ((r.down s).source n) (r.source n) :=
  t.radT p ((r.down s).w n) (r.w n)

def jump (s : ℝ) : r.S → (r.down s).S := Sky.pull e (r.rad s)

lemma commutes (s : ℝ) : Commutes (r.jump s) := Sky.pull_commutes ..

/-- Driver rectangle. -/
def cam (a d : ℝ) : r.S :=
  Sky.point e d (fun n => (mp (P.place p) d (r.rad a n)).range)

lemma pp : 0 < logPrime p :=
  (show (0:ℝ) < 0.54 by norm_num).trans (tapeBandwidth_lt_logPrime p)

lemma down_le {a : ℝ} (a0 : 0 ≤ a) (n) : (r.down a).w n ≤ r.w n :=
  sub_le_self _ (mul_nonneg a0 pp.le)

private lemma gap_range {v : R.Place} (e : v.Eval) {X Y : R.C}
    (hx : v.IsLocal X) (hy : v.IsLocal Y) {f : Mor X Y} (hf : f.Monic) :
    e.gap ⊤ f.range = e.len Y - e.len X := by
  have b := e.gap_gc hx hy f ⊤ ⊥
  rw [Mor.push_top,Mor.pull_bot,hf.ker,← e.subrank_gap hy,← e.subrank_gap hx,
      Subrank.gap,Subrank.gap,inf_bot_eq,inf_bot_eq,e.subrank_top,e.subrank_bot,
      e.subrank_bot] at b
  rw [← e.subrank_gap hy,Subrank.gap,top_inf_eq,e.subrank_top]
  linarith

variable {a b d z : ℝ}

lemma len_window (A : R.Bundle) (d0 : 0 ≤ d) :
    e.len ((P.place p).reduce (-d) 0 A.obj) = d * A.rank := by
  rw [e.len_reduce]
  rw [width,zero_sub,neg_neg,max_eq_left d0,A.rank_eq_rk]

lemma gap_cam (a0 : 0 ≤ a) (d0 : 0 ≤ d) :
    ∀ᶠ n in far, e.gap ⊤ (mp (P.place p) d (r.rad a n)).range = t.mult * logPrime p * a * d := by
  filter_upwards [(r.down a).late 0] with n n0
  rw [gap_range e ((P.place p).isLocal_reduce ..) ((P.place p).isLocal_reduce ..)]
  · dsimp only [source]
    rw [len_window _ d0,len_window _ d0,r.val.tape.rank n0,
        r.val.tape.rank (n0.trans (r.down_le a0 n))]
    dsimp [down]; ring
  · exact r.val.tape.radTR_monic p r.val.mem n0 (r.down_le a0 n) ..

lemma stamp_cam (a0 : 0 ≤ a) (d0 : 0 ≤ d) :
    Sky.Stamp d (fun n => (mp (P.place p) d (r.rad a n)).range) (r.cam a d) :=
  Sky.point_stamp ((r.gap_cam a0 d0).mono fun _ u => u.le)

lemma rk_cam (a0 : 0 ≤ a) (d0 : 0 ≤ d) :
    rk (r.cam a d) = t.mult * logPrime p * a * d :=
  tendsto_nhds_unique_of_eventuallyEq (r.stamp_cam a0 d0).rank tendsto_const_nhds
    (r.gap_cam a0 d0)

private lemma range_comp {u v w : ℝ} (u0 : 0 ≤ u) (uv : u ≤ v) (vw : v ≤ w)
    (ht : t.Valid) (hp : p ∈ t.uses) (d) :
    (t.radTR p p u w (-d) 0).range =
      (t.radTR p p v w (-d) 0).push (t.radTR p p u v (-d) 0).range := by
  unfold Tape.radTR
  rw [← Mor.range_seq,← ht.radT_trans hp u0 uv vw]
  simp

lemma cam_age (a0 : 0 ≤ a) (d0 : 0 ≤ d) (ab : a ≤ b) : r.cam a d ≤ r.cam b d := by
  apply (r.stamp_cam a0 d0).mono (r.stamp_cam (a0.trans ab) d0)
  filter_upwards [(r.down b).late 0] with n n0
  have le : (r.down b).w n ≤ (r.down a).w n :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right ab pp.le) _
  exact (range_comp n0 le (r.down_le a0 n) r.val.tape r.val.mem d).trans_le
    (Mor.push_le_range ..)

/-- The driver rectangle can also be represented by the specialization
of a generic range. -/
lemma stamp_cam_sp (a0 : 0 ≤ a) (d0 : 0 ≤ d) :
    Sky.Stamp d (fun n => (P.spec p).sp (-d) 0 (t.T (r.w n))
      (t.radTG p ((r.down a).w n) (r.w n)).range) (r.cam a d) := by
  apply (r.stamp_cam a0 d0).cong
  filter_upwards [(r.down a).late 0] with n n0
  exact r.val.tape.sp_radT r.val.mem r.val.mem n0 (r.down_le a0 n) ..

lemma cam_duration (a0 : 0 ≤ a) (d0 : 0 ≤ d) (dz : d ≤ z) :
    r.cam a d ≤ r.cam a z := by
  have := r.val.tape.places.spec r.val.mem
  refine ((r.stamp_cam_sp a0 d0).widen dz).mono
    (r.stamp_cam_sp a0 (d0.trans dz)) (Eventually.of_forall fun n => ?_)
  exact ((slide (P.place p) z d _).gc ..).mp
    ((P.spec p).slide_suffix_push_sp (neg_le_neg dz) (neg_nonpos.mpr d0) ..).le

lemma skip_cam (a0 : 0 ≤ a) (z0 : 0 ≤ z) (zd : z ≤ d) :
    skip z (r.cam a d) = r.cam a (d-z) := by
  have := r.val.tape.places.spec r.val.mem
  refine ((r.stamp_cam_sp a0 (z0.trans zd)).skip z0 (sub_add_cancel d z).symm.le).eq
    (r.stamp_cam_sp a0 (sub_nonneg.mpr zd)) (Eventually.of_forall fun n => ?_)
  have time : width (-d) 0 = width (-(d-z)) z := by rw [neg_sub]; exact timing ..
  rw [grab_as (neg_sub d z) time, (P.spec p).translate_sp]
  exact (P.spec p).slide_prefix_pull_sp (by linarith) z0 ..

def driver : RowGeometry.Flag r.S where
  rect := r.cam
  rate := t.mult * logPrime p
  mono a0 d0 ab dz := (r.cam_age a0 d0 ab).trans (r.cam_duration (a0.trans ab) d0 dz)
  rank := r.rk_cam
  skip_short := r.skip_cam

private lemma pull_range {u u' v w} (eq : u = u') (u0 : 0 ≤ u) (uv : u ≤ v) (vw : v ≤ w)
    (ht : t.Valid) (hp : p ∈ t.uses) (d) :
    (t.radTR p p v w (-d) 0).pull (t.radTR p p u w (-d) 0).range =
      (t.radTR p p u' v (-d) 0).range := by
  subst u'
  rw [range_comp u0 uv vw ht hp]
  exact (ht.radTR_monic p hp (u0.trans uv) vw ..).pull_push _

lemma shifts {s} (s0 : 0 ≤ s) : r.driver.Shifts (r.jump s) s (r.down s).driver where
  map := r.commutes s
  step := s0
  rate := rfl
  shift {a d} a0 d0 := by
    refine ((r.stamp_cam (add_nonneg a0 s0) d0).pull (r.rad s)).eq
      ((r.down s).stamp_cam a0 d0) ?_
    filter_upwards [(r.down (a+s)).late 0] with n n0
    have eq : (r.down (a+s)).w n = ((r.down s).down a).w n := by dsimp [down]; ring
    exact pull_range eq n0 (eq.trans_le ((r.down s).down_le a0 n))
      (r.down_le s0 n) r.val.tape r.val.mem d

end Track
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

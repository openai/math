module
public import OAI.NumberTheory.EllipticRank.Oscillator.Wind.Cinema
public import OAI.NumberTheory.EllipticRank.Oscillator.Wind.Start

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Drift

open Disk Arena.Pt

theorem Movie.faster {P : Disk scl} {T : Type} [AddCommGroup T] (m : Movie P T) :
    m.e endTime 0 ≤ m.e 0 0 := by
  let f k := m.e (slot k) 0
  have e : f 0 ≤ f kTop := by
    apply Legal.ascend (by unfold f; legal) mod_top
    intro k hk
    refine (m.e_post k hk 0).trans ?_
    simpa only [add_zero] using m.e_pre k hk 0 (show 0 ≤ kTop by standardize; omega) le_rfl
  unfold f at e
  rwa [show slot 0 = endTime by unfold slot endTime; standardize; simp,
    show slot kTop = 0 by unfold slot; standardize; simp] at e

namespace Spinning

variable {A : Arena topS} {V : A.Obj} {f : ℝˢ → V.Pt}
variable [Oven V] (s : Spinning f)

theorem drop_eq {t} (h : t ≤ endTime) (x y : Notes) :
    drop ((wind f t x.val).d (wind f t y.val)) =
      (pool _).d ((s.movie.frame t).x x) ((s.movie.frame t).x y) := by
  change _ = drop ((wind f (min t endTime) _).d (wind f _ _))
  rw [min_eq_left h]

theorem e_eq {t} (h : t ≤ endTime) :
    drop ((wind f t 0).d (wind f t mesh)) ^ 2 = s.movie.e t 0 := by
  have e := s.drop_eq h 0 (pitch 0)
  rw [pitch_base] at e
  exact congrArg (· ^ 2) e

include s
omit [Oven V] in
theorem nudge_mod {t} (h : t ≤ endTime) :
    scl.Mod ((wind f t 0).d (wind f t mesh)).val := by
  rw [← pitch_base]
  exact s.finite h h 0 _

variable (w : WideEnough f)
include w

theorem raw_fast : (s.movie.e 0 0).val ≼ mesh^2 := by
  have a : 0 ≤ endTime := by standardize; omega
  rw [← s.e_eq a]
  unfold drop
  rtrop [raw_step f s.legal w,s.nudge_mod a]

theorem fast : ((wind f endTime 0).d (wind f endTime mesh)).val ≼ mesh := by
  have h := s.movie.faster
  rw [← s.e_eq le_rfl] at h; unfold drop at h
  rtrop [s.raw_fast w,s.nudge_mod le_rfl]

theorem slower : (s.movie.step endTime 0).val ≺ fault^2 := by
  have h := s.movie.accel
  unfold shrinkBy at h
  have n := s.movie.step_nn endTime 0 (by standardize; omega)
  rtrop [s.raw_fast w,headway]

theorem defect_limit (x : Notes) :
    Polygon.defect (wind f endTime x.val) (wind f endTime (x.val+mesh))
      (wind f endTime (x.val+mesh+mesh)) ≤ topS.res fault ^ 2 := by
  let F (x : Notes) := wind f endTime x.val
  let a := s.movie.tap 0
  have eq : a.val = mesh := pitch_base
  rw [← eq]
  let b := (F x).d (F (x+a))
  let c := (F (x+a)).d (F (x+a+a))
  let d := (F x).d (F (x+a+a))
  have b1 : scl.Mod b.val := s.finite le_rfl le_rfl _ _
  have c1 : scl.Mod c.val := s.finite le_rfl le_rfl _ _
  have d1 : scl.Mod d.val := s.finite le_rfl le_rfl _ _
  let v := (b^2+c^2)*(1/2) - d^2*((1/2)*(1/2))
  change (b^2+c^2)/2 - d^2/4 ≤ _
  rw [show _ - _ = v by unfold v; ring]
  have m : scl.Mod v.val := by unfold v; rtrop
  have rep (u r : Notes) : drop ((F u).d (F (u+r)))^2 = (s.movie.frame endTime).e r := by
    unfold F Curve.e
    rw [s.drop_eq le_rfl,← (s.movie.frame endTime).rod 0 r u,zero_add,add_comm]
  have e : drop v = s.movie.step endTime 0 := by
    unfold v
    simp (disch := rtrop) only [drop_sub,drop_add,drop_pow,drop_mul,drop_half]
    rw [s.movie.step_eq endTime 0 (by standardize; omega)]
    unfold b c d
    rw [rep,rep,add_assoc x,rep]
    unfold Curve.step a
    ring
  have h := s.slower w
  rw [← e] at h; unfold drop at h
  rtrop

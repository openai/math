module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Overlap
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Center

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

inductive Side | plus | minus

namespace Side
variable (d : Side)

def hit : V.Flag → V.Flag → G.R := match d with
  | plus => topHit
  | minus => bottomHit

@[legal] theorem legal_hit : Legal (d.hit (V:=V)) := by cases d <;> unfold hit <;> legal

theorem nn (x y : V.Flag) : 0 ≤ d.hit x y := by
  cases d
  · exact topHit_nn ..
  exact bottomHit_nn ..

def start : ℝˢ := match d with
  | plus => 1/10000
  | minus => -2/10000
def label : ℕˢ := match d with
  | plus => 1
  | minus => 0
end Side

/-- Pick positive or negative side for a one-cut grading. -/
structure Pick (d : Side) (g : Bins G) (i : g.Row) : Prop where
  n : g.n = 1
  a : g.a = d.start
  h : g.h = 1/10000
  val : hval i = d.label

namespace Pick
variable {d : Side} {g : Bins G} {i : g.Row} (k : Pick d g i) (q : g.Shift)
include k

theorem line : d.start ≤ g.line q 0 ∧ g.line q 0 ≤ d.start + 1/10000 := by
  unfold Bins.line; rw [hnatCast_zero,zero_mul]; trop [g.error_range q,k.h,k.a]

theorem lo (y : V.Flag) : (g.part q y i).lo =
    (match d with | .plus => ⊥ | .minus => y.cut (g.line q 0)) := by
  change g.post q y (hval i + 1) = _
  rw [g.post_succ,k.val,k.n]
  cases d <;> simp [Side.label]

theorem hi (y : V.Flag) : (g.part q y i).hi =
    (match d with | .plus => y.cut (g.line q 0) | .minus => ⊤) := by
  change g.post q y (hval i) = _
  rw [k.val,Bins.post,k.n]
  cases d <;> simp [Side.label]

theorem hit_le (x y : V.Flag) : d.hit x y ≤
    (((g.part q y i).see x).cut strip).dim + (g.part q y i).obj.dim -
      (((g.part q y i).see x).cut (-strip)).dim := by
  simp only [Sector.cut_see,Sector.dim_down,Sector.dim_obj,k.lo q y,k.hi q y]
  have l := k.line q
  cases d <;> simp only [Side.start,Side.hit,topHit,bottomHit] at * <;>
    stage x y <;> intros <;> simp [strip,ite_and] <;> split_ifs <;> cash

omit k in theorem detect (x y : V.Flag) (u : y.Within (-grain) grain) :
    (x.cut strip).dim + V.dim - (x.cut (-strip)).dim ≤ 10^8 * e x y := by
  unfold e; stage x y [u]; intro a b _ _ h
  have : grain < 1/1000000 := by trop
  simp [strip]; split_ifs <;> cash

theorem signal (x y z : V.Flag) (u : z.Within (-grain) grain) :
    d.hit x y ≤ 10^8 * e ((g.part q y i).see x) ((g.part q y i).see z) :=
  (k.hit_le q x y).trans (detect _ _ (u.map _))

theorem mass_low (x y : V.Flag) : d.hit x y ≤ (g.part q y i).obj.dim :=
  (k.hit_le q x y).trans (by
    stage ((g.part q y i).see x) ((g.part q y i).see x)
    intros; simp [strip]; split_ifs <;> cash)

theorem mass_high (y z : V.Flag) (u : z.Within (-grain) grain) :
    (g.part q y i).obj.dim ≤ 10^10 * y.excess z (1/1000000) := by
  rw [Sector.dim_obj,k.lo,k.hi]
  have l := k.line q
  have : grain < 1/1000000 := by trop
  cases d <;> simp only [Side.start] at * <;>
    unfold Flag.excess <;> stage y z [u] <;> intros <;> simp <;> split_ifs <;> cash

theorem near (x y : V.Flag) (u : x.Within (-grain) grain) :
    x.excess (g.trim y) 2 = 0 := by
  have : grain < 1/1000000 := by trop
  unfold Bins.trim Flag.excess
  stage x y [u]; intros
  simp [Bins.b,k.n,k.a,k.h]; cases d <;> simp [Side.start] <;> cash

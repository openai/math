module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Arena.Mound.NoteLimit
public import OAI.NumberTheory.Langlands.BlochKato.SR.Realign
public import OAI.NumberTheory.Langlands.BlochKato.SR.Stock
import OAI.NumberTheory.Langlands.BlochKato.SR.CutPrice
import OAI.NumberTheory.Langlands.BlochKato.SR.Venue.BrineDraw
import OAI.NumberTheory.Langlands.BlochKato.SR.Arena.Loop.OnAir

/-!
# Stock from pressure funds
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Arena.Mound
variable {A : Arena T} {r : Root A.toVenue} (h : A.Mound r)
include h

def wallet (_h : A.Mound r) : Funds (A.g.X T.bed) where
  G x := limUnder T.U.f fun i => r.stash i (A.rep i x)
  usual := A.J
  plus o x t := limUnder T.U.f fun i =>
    A.brine o i (A.rep i x) t - A.call o i (r.seat i T.bed) 0

variable {x y : A.g.X T.bed} {u v : ∀ i, T.W i T.bed}

lemma stash (hx : A.Sees x u) :
    Tendsto (fun i => r.stash i (u i)) T.U.f (𝓝 (h.wallet.G x)) := by
  refine h.limit (M := Real.sqrt (mass n m)) (C := 0) ?_ tendsto_const_nhds
    (fun _ => by rw [r.seat_stash,abs_zero]) hx
  intro i x y
  rw [abs_sub_le_iff]
  exact ⟨dist_comm y x ▸ r.stash_speed i y x,r.stash_speed ..⟩

lemma brine (o t) (hx : A.Sees x u) :
    Tendsto (fun i => A.brine o i (u i) t - A.call o i (r.seat i T.bed) 0)
      T.U.f (𝓝 (h.wallet.plus o x t)) :=
  h.meter (fun _ => h.good.gauge_sq _ _) (h.good.toRunning.allowance o) (r.seat_brine o) t hx

lemma brines (o t s) (hx : A.Sees x u) (hy : A.Sees y v) :
    Tendsto (fun i => A.brine o i (u i) t - A.brine o i (v i) s)
      T.U.f (𝓝 (h.wallet.plus o x t - h.wallet.plus o y s)) := by
  simpa using (h.brine o t hx).sub (h.brine o s hy)

lemma switch_gauge (o t s) (hx : A.Sees x u) (hy : A.Sees y v) :
    Tendsto (fun i => A.brine o i (u i) t - A.call o i (v i) s)
      T.U.f (𝓝 (h.wallet.plus o x t - h.wallet.usual o y s)) := by
  simpa using! (h.brine o t hx).sub (h.call o s hy)

private lemma head (hx : A.Sees x u) (l L) :
    Tendsto (fun i => A.cover i (u i) l L) T.U.f (𝓝 (h.wallet.head A.s.C l x L)) :=
  tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
    ((h.switch_gauge _ _ _ hx hx).sub_const _).const_mul _

private lemma back (l t) :
    Tendsto (fun i => r.back i l t) T.U.f (𝓝 (A.arrearsFn l t)) := by
  unfold Root.back arrearsFn kickback
  exact tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
    ((h.calls _ _ _ (h.seat T.nil) (h.seat _)).const_add _).const_mul _

lemma grade (hs : A.Smooth) (l) (hl : l ≤ A.s.K + 1) :
    h.wallet.Grade (A.g.d T.bed) (mass n m) T.ζ A.s.C l (A.arrears l) := by
  intro x hx L hL
  obtain ⟨u,hu,m,note⟩ := h.both hx
  apply hs.kick
  intro t ht
  have d := h.good.toRunning.dust_small.const_mul (L+t)
  rw [mul_zero] at d
  refine le_of_tendsto_of_tendsto
    (((((((note false).add (note true)).add (h.stash hu)).add_const _).add
      (h.head hu l L)).const_mul t).add ((h.back l _).const_mul _)) d ?_
  filter_upwards [m,h.good.toRunning.primed] with i mi pi using r.cut_price hl pi mi hL ht

lemma hang (o x t) : A.Sees (A.g.split (T.bedJoin o) x t) (fun i => T.hang o i (A.rep i x) t) :=
  h.close (h.ins _ _ (h.sees x)) (h.good.toRunning.bulb_hang ..)

theorem stock : A.Stock h.wallet T.allowance where
  usual := h.sq_J
  plus o x y t s :=
    le_of_tendsto_of_tendsto'
      ((h.brines o t s (h.sees x) (h.sees y)).pow 2)
      (((h.tracks _ x y).pow 2).add_const _) (fun _ => h.good.gauge_sq ..)
  G x y :=
    le_of_tendsto_of_tendsto'
      ((h.stash (h.sees y)).sub (h.stash (h.sees x)))
      ((h.tracks _ x y).const_mul _) (fun _ => r.stash_speed ..)
  center := tendsto_nhds_unique (h.stash (h.seat _)) (by simp [r.seat_stash])
  nil o := h.zero_J o _
  cap o :=
    le_of_tendsto_of_tendsto' (h.brine o 0 (h.seat _)).abs
      (h.good.toRunning.allowance o) (r.seat_brine o)
  shear o x t := by
    have c := le_of_tendsto_of_tendsto'
      (h.switch_gauge o t t (h.hang o x t) (h.hang o x 0)).abs
      (h.good.toRunning.allowance o) (fun _ => h.good.shear_hang ..)
    linarith [(abs_le.mp c).1]
  draw o x y t s a ha := by
    have g := ((h.toLoop.onAir r.booked.leased).capital.horiz o
      (h.good.row_limited o ha.le)).tends x y (h.sees x) (h.sees y)
    exact le_of_tendsto_of_tendsto'
      (((g.add_const _).sub ((h.brines o t s (h.sees x) (h.sees y)).const_mul _)).pow 2)
      ((((h.tracks _ x y).pow 2).add_const _).mul_const _) (fun _ => h.good.draw o _ ha.le ..)
  grade := h.grade

end Arena.Mound
end OAI.NumberTheory.Langlands.BlochKato.SR

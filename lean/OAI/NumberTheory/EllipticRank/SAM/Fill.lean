module
public import OAI.NumberTheory.EllipticRank.SAM.Return
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Incidence

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open Flag
variable {X Y Z : V.Flag}

theorem pair_marker (X : V.Flag) (U : V.Sub) : X.pair U.flag = X.moment U :=
  (X.pair_comm _).trans (U.pair_flag X)

theorem moment_mono (h : X.Within 0 1) : Monotone X.moment := by
  intro u v e
  have l := moment_mono_slope ((within_iff _ _ _).mp h).1 e
  rw [moment_const,moment_const] at l
  simpa using l

theorem pair_mono (h : X.Within 0 1) (e : Y ≤ Z) : X.pair Y ≤ X.pair Z := by
  rw [pair_comm X Y,pair_comm X Z,pair,pair]
  layer t
  exact sub_le_sub (moment_mono h (e t)) le_rfl

theorem moment_nonneg (h : X.Within 0 1) (u : V.Sub) : 0 ≤ X.moment u :=
  X.moment_bot ▸ moment_mono h bot_le

theorem moment_slope (h : X.Within 0 1) {u v : V.Sub} (e : u ≤ v) :
    X.moment v - X.moment u ≤ v.dim - u.dim := by
  have l := moment_mono_slope ((within_iff _ _ _).mp h).2 e
  simpa using l

theorem moment_le (h : X.Within 0 1) (u : V.Sub) : X.moment u ≤ u.dim :=
  by simpa using moment_slope h (bot_le (a:=u))

theorem moment_mid (X Y : V.Flag) (U) :
    (X.moment U + Y.moment U) / 2 ≤ (X.mid Y).moment U := by
  simp only [←pair_marker]; exact mid_pair ..

theorem tr_mid (X Y : V.Flag) : (X.mid Y).tr = (X.tr + Y.tr) / 2 := by
  rw [mid,tr_scale,tr_add,show max (G.res (1/2)) 0 = 1/2 by rtrop]; ring

theorem moment_lip (U : V.Sub) (X Y : V.Flag) :
    |X.moment U - Y.moment U| ≤ X.d Y * (1 + V.dim) := by
  simp only [←pair_marker]
  apply (pair_lip ..).trans
  apply mul_le_mul_of_nonneg_left _ (d_nonneg ..)
  linarith only [norm_unit U.flag_within,sq_nonneg (U.flag.norm-1/2)]

variable {W : C.Obj} (f : V ⟶ₕ W)

/-- Moment of restricted rank (see `fill_lift`); also related to leakage
(`fill_leak`). -/
def fill (X : V.Flag) := X.tr - X.moment f.ker

@[legal] theorem legal_fill : Legal (@fill G kx C) := by unfold fill; legal

theorem fill_mid (X Y : V.Flag) : fill f (X.mid Y) ≤ (fill f X + fill f Y) / 2 := by
  rw [fill,tr_mid,fill,fill]; linarith only [moment_mid X Y f.ker]

theorem fill_lip (X Y : V.Flag) : |fill f X - fill f Y| ≤ X.d Y * (2 + 2 * V.dim) := by
  rw [fill,fill,←moment_top,←moment_top]
  exact abs_le.mpr (by constructor <;>
    linarith only [abs_le.mp (moment_lip ⊤ X Y),abs_le.mp (moment_lip f.ker X Y)])

theorem fill_marker (U : V.Sub) : fill f U.flag = (f.image U).dim := by
  rw [fill,U.tr_flag,U.moment_flag,inf_comm]
  linarith only [f.dim_inf_ker_add_image U]

theorem fill_nonneg (h : X.Within 0 1) : 0 ≤ fill f X :=
  sub_nonneg.mpr (by rw [←moment_top]; exact moment_mono h le_top)

theorem fill_le (h : X.Within 0 1) : fill f X ≤ V.dim := by
  rw [fill,←moment_top]
  apply (sub_le_self _ (moment_nonneg h _)).trans
  simpa using moment_le h ⊤

/-- Fill pays for pairing with a marker through nullity there. -/
theorem pay_marker (U) (h : X.Within 0 1) :
    X.moment U ≤ fill f X + (U ⊓ f.ker).dim := by
  rw [fill,←moment_top]
  linarith only [X.supermodular_moment U f.ker,moment_le h (U ⊓ f.ker),
    moment_mono h (le_top (a:=U ⊔ f.ker))]

theorem fill_lift (X : V.Flag) : fill f X = X.lift (fun U => (f.image U).dim) := by
  rw [fill,tr,moment]
  layer t
  rw [inf_comm,inf_comm f.ker]
  linarith only [f.dim_inf_ker_add_image (X.cut t),f.dim_inf_ker_add_image ((0 : V.Flag).cut t)]

theorem fill_leak (h : X.Within 0 1) : fill f X = X.leak f 0 := by
  rw [fill_lift]
  layer t
  simp only [cut_zero]
  split
  · rw [h.low ‹_›]; simp
  · simp

end OAI.NumberTheory.EllipticRank.SAM

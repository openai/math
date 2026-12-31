module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Sail
import OAI.Probability.Langlands.Call

/-!
# Error accounting during specialization
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open Probability.Langlands
open EN Lab BT _root_.MeasureTheory

universe u v w
variable {K : LabelKit} {G : Geo K}
variable {I : Type v} {U : Ultrafilter I} {J : Type w} {V : Ultrafilter J}
variable {R : Room.{u} G} {A : Lab K} {H : Hub R U}


/-- Bounding the sp-image of a state via two intermediary states with Gaussian
cross-displacement. -/
def Spoke.Haze (D : Spoke H V) (x : Cloud U (State G A)) (y : Cloud V (State G A))
    (c : ℝ) : Prop :=
  ∃ p q, H.Has (R.print p) ∧
    dist x p + dist (D.sp (R.print p)) (R.print q) + dist q y ≤ c ∧
    displacement (D.sp (R.print p)) (R.print q) =
      bell (dist (D.sp (R.print p)) (R.print q))

abbrev chance (k : ℝ) := (bell 1).real (Set.Ioi k)

/-- Convenient Mills inequalities. -/
structure Lip (k M : ℝ) : Prop where
  nonneg : 0 ≤ M
  height : callPayoff (bell 1) M ≤ M * chance k
  slope {d : ℝ} : 0 ≤ d → chance k - chance (k+d) ≤ d*M*chance k

namespace Lip

open Geometry.Langlands

variable {k M : ℝ}

lemma gap_le {X : Type*} [Lattice X] [Ranked X] [BT X] {x y : X}
    (h : Lip k M) {d : ℝ} (hd : 0 ≤ d) (hdist : displacement x y = bell d) :
    gap y (shift x (d*M)) ≤ d * (M*chance k) := by
  rw [← callPayoff_displacement, hdist, ← bell_scale, callPayoff_map_mul _ hd]
  exact mul_le_mul_of_nonneg_left h.height hd

lemma triangle {X : Type*} [Lattice X] [Ranked X] [BT X] {x y z : X} {a b : ℝ}
    (ha : gap y (shift x (a*M)) ≤ a * (M*chance k))
    (hb : gap z (shift y (b*M)) ≤ b * (M*chance k)) :
    gap z (shift x ((a+b)*M)) ≤ (a+b) * (M*chance k) := by
  rw [add_mul, ← shift_shift]
  refine (gap_triangle _ (shift y (b*M)) _).trans ?_
  rw [gap_shift_shift, add_mul, add_comm]
  exact add_le_add ha hb

lemma haze {D : Spoke H V} (h : Lip k M) {c : ℝ}
    {x : Cloud U (State G A)} {y : Cloud V (State G A)}
    (hx : H.Has (R.print x)) (hz : D.Haze x y c) :
    gap (R.print y) (shift (D.sp (R.print x)) (c*M)) ≤ c * (M*chance k) := by
  obtain ⟨p,q,hp,le,t⟩ := hz
  refine (gap_anti_right (shift_mono le_rfl (mul_le_mul_of_nonneg_right le h.nonneg)) _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right le (mul_nonneg h.nonneg measureReal_nonneg))
  refine triangle (triangle (y := D.sp (R.print p)) ?_ (h.gap_le dist_nonneg t))
    (h.gap_le dist_nonneg ((R.ink A).bell q y))
  exact ((D.drift A).tight_shift hp hx _).trans (h.gap_le dist_nonneg ((R.ink A).bell x p))

end Lip

lemma bell_no_atom (k : ℝ) : bell 1 {k} = 0 := by
  unfold bell
  norm_num
  have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  simp

lemma Room.flat [AptAPI.{max v u}] (R : Room.{u} G) (U : Ultrafilter I) (A) :
    Flat (R.air U A) := by
  have := BTMetric.rankCC (R.air U A)
  infer_instance

/-- Threshold coupon of an ambient ray. -/
def Room.flag (R : Room.{u} G) (x : ℝ → Cloud U (State G A)) (k h : ℝ) :=
  snip 0 (fun s => R.print (x s)) k h

variable [AptAPI.{max v u}]

attribute [local instance] Room.flat

lemma Sail.flag {x : ℝ → Cloud U (State G A)} (hx : Sail x) (R : Room.{u} G) (k : ℝ) :
    Shears 0 (fun s => R.print (x s)) k (chance k) (R.flag x k) :=
  (hx.spear R).shears (bell_no_atom k)

lemma Sail.flag_has {x : ℝ → Cloud U (State G A)} (hx : Sail x)
    (a : ∀ s, H.Has (R.print (x s))) (k : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    H.Has (R.flag x k h) :=
  (hx.spear R).has (bell_no_atom k) hh (H.closed A) (fun s _ => a s)

variable [AptAPI.{max w u}]

lemma Spoke.lost {x : ℝ → Cloud U (State G A)} {y : ℝ → Cloud V (State G A)}
    (D : Spoke H V)
    (hx : Sail x) (hy : Sail y) (a : ∀ s, H.Has (R.print (x s)))
    {k M ε : ℝ} (hm : Lip k M) (he : 0 < ε)
    (hz : ∀ s, 0 < s → D.Haze (x s) (y s) (ε^2*s)) {h : ℝ} (hh : 0 ≤ h) :
    gap (R.flag y k h) (D.sp (R.flag x k h)) ≤ (3*ε*M)*(h*chance k) := by
  have c := (hy.flag R k).count hh
  have crude : gap (R.flag y k h) (D.sp (R.flag x k h)) ≤ h*chance k := by
    have z := (D.drift A).mono hub_zero (hx.flag_has a k hh) ((hx.flag R k).lo hh)
    rw [D.zero] at z
    refine (gap_anti_right z _).trans ?_
    rw [gap, inf_eq_right.mpr ((hy.flag R k).lo hh), c, add_sub_cancel_left]
  rcases hh.eq_or_lt with e|hpos
  · rw [← e, zero_mul] at crude ⊢
    simpa using crude
  have kp : 0 ≤ chance k := measureReal_nonneg
  by_cases hi : 1 ≤ 3*ε*M
  · exact crude.trans (le_mul_of_one_le_left (mul_nonneg hh kp) hi)
  let s := h/ε
  have hs : 0 < s := div_pos hpos he
  have ec : ε^2*s = h * ε := by unfold s; field_simp
  have b : ε^2*s*M ≤ h := by
    rw [ec, mul_assoc]
    exact mul_le_of_le_one_right hh (by linarith)
  have q := (D.drift A).overlap (hx.spear R) hs
    (mul_nonneg (mul_nonneg (sq_nonneg _) hs.le) hm.nonneg) b
    (by rw [D.zero]; exact (hy.spear R).law hs)
    hub_zero (a s) (hx.flag_has a k hh)
    ((hx.flag R k).below hh hs) (c := R.flag y k h)
    (y := R.print (y s)) (by rw [D.zero]; exact (hy.flag R k).below hh hs)
  rw [D.zero, c, add_sub_cancel_left, show h / s = ε by unfold s; field_simp] at q
  refine q.trans ((add_le_add le_rfl (hm.haze (a s) (hz s hs))).trans ?_)
  have sub := mul_le_mul_of_nonneg_left (hm.slope he.le) hh
  have anti : chance (k+ε) ≤ chance k :=
    measureReal_mono (Set.Ioi_subset_Ioi (by linarith))
  have mul := mul_le_mul_of_nonneg_left anti
    (show 0 ≤ h*ε*M from mul_nonneg (mul_nonneg hh he.le) hm.nonneg)
  rw [ec]
  change h * chance k - (h - h*ε*M) * chance (k+ε) + _ ≤ _
  linarith only [sub,mul]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

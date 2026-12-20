module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Stats
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Refine

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast

variable {κ : Bool → ℝ} (u : Line)
  {A : ℕ → Arena κ} [∀ n, (A n).Valid]
  {m : ℕ → ℕ}

/-- A sequence of plans. -/
abbrev Plans (A : ℕ → Arena κ) (m : ℕ → ℕ) := ∀ n, Plan (A n) (m n)

abbrev Plans.grade (p : Plans A m) (h : ∀ n, (A n).Grade) : Plans A m :=
  fun n => (p n).grade (h n)

structure Balanced (p : Plans A m) : Prop where
  sound : ∀ᶠ n in u.l, (A n).Sound
  env : u.g (fun n => (p n).E) ≺ 1
  slope : u.g (fun n => (p n).slope) ≺ 1
  fourth : u.g (fun n => (p n).Q4) ≼ 1

structure Strong (p : Plans A m) : Prop extends Balanced u p where
  gap : 1 ≼ u.g (fun n => (p n).B)
  moment (j : ℕ) : u.g (fun n => (p n).M j) ≼ 1

structure Central (p : Plans A m) : Prop extends Strong u p where
  full : u.g (fun n => (p n).D) ≈ᵢ u.g (fun n => (p n).S)

theorem Line.bound_upper {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ∃ C, ∀ᶠ n in u.l, f n ≤ C) : u.g f ≼ 1 :=
  u.bound_iff.mpr <| h.imp fun _ h' => h'.mono fun n hn => (abs_of_nonneg (hf n)).trans_le hn

theorem Input.strong {h : ∀ n, (A n).Grade} (hi : Input u.l A h) :
    Strong u (m := fun n => (A n).r) (fun n => Plan.init (A n) (h n)) where
  sound := hi.err
  env := u.much_iff.mpr hi.env
  slope := u.much_iff.mpr hi.slope
  fourth := u.bound_upper (fun _ => Shape.Q4_nn _) hi.fourth
  gap := by
    change 1 ≼ u.g (fun n => (A n).B (h n))
    obtain ⟨_,hd,hb⟩ := hi.gap
    gtrop u [hb, hd]
  moment j := u.bound_upper (fun _ => Shape.M_nn ..) (hi.moment j)

/-- Euler value on two covariance tests. -/
theorem e_T_asym (hs : ∀ᶠ n in u.l, (A n).Sound)
    {w : ∀ n, Shape (A n) (m n)} (he : u.g (fun n => (w n).E) ≺ 1)
    (i j) :
    u.g (fun n => (A n).e ((w n).T i) ((w n).T j)) +
      u.c (kij κ i j) * (u.g (fun n => (w n).S) / 2) ≺ 1 := by
  gtrop u [hs.mono (fun n hn => (w n).e_T hn i j), he]

/-- A generic consequence of the sharp estimate. -/
theorem GG_bound (p : Plans A m) (i)
    (ht : u.g (fun n => ‖(A n).G (p n).h ((p n).T i)‖) ≼ 1)
    (he : u.g (fun n => (A n).e ((p n).T i) ((p n).T i)) ≼ 1) :
    u.g (fun n => (p n).GG i) ≼ 1 := by
  gtrop u [ht, he, fun n => (p n).sharp i, k_pos (A := A 0) i, fun n => (p n).GG_nn i]

namespace Balanced

variable {u} {p : Plans A m} (h : Balanced u p)

include h

omit [∀ n, (A n).Valid] in
theorem grade (h' : ∀ n, (A n).Grade)
    (hs : u.g (fun n => (p.grade h' n).slope) ≺ 1) :
    Balanced u (p.grade h') := ⟨h.sound, h.env, hs, h.fourth⟩

omit [∀ n, (A n).Valid] in
theorem S : u.g (fun n => (p n).S) ≼ 1 := by
  gtrop u [h.fourth, fun n => (p n).S_sq]

theorem D : u.g (fun n => (p n).D) ≼ 1 :=
  u.bdd_of_le (fun n => (p n).D_nn) (fun n => (p n).D_le) h.S

theorem B : u.g (fun n => (p n).B) ≼ 1 := by
  gtrop u [h.S, fun n => (p n).B_le, fun n => (p n).B_nn]

theorem e_T (i j) :
    u.g (fun n => (A n).e ((p n).T i) ((p n).T j)) +
      u.c (kij κ i j) * (u.g (fun n => (p n).S) / 2) ≺ 1 :=
  e_T_asym u h.sound h.env i j

theorem e_T_bound (i j) :
    u.g (fun n => (A n).e ((p n).T i) ((p n).T j)) ≼ 1 := by
  trop only [h.e_T i j, h.S]

theorem G_T (i) :
    u.g (fun n => ‖(A n).G (p n).h ((p n).T i)‖) ≺ 1 := by
  gtrop u [h.slope, h.e_T i (!i), fun n => (p n).T_bound i] with [kij_not]

theorem g_T (i) :
    u.g (fun n => ‖(A n).g (p n).h ((p n).T i)‖) ≺ 1 := by
  apply u.small (fun _ => norm_nonneg _)
  gtrop u [h.G_T i, fun n => (A n).norm_g (p n).h ((p n).good_T i)]

theorem GG (i) : u.g (fun n => (p n).GG i) ≼ 1 :=
  GG_bound u p i (h.G_T i).grow (h.e_T_bound i i)

theorem gg (i) : u.g (fun n => (p n).gg i) ≼ 1 :=
  u.bdd_of_le (fun n => (p n).gg_nn _) (fun n => (p n).gg_le i) (h.GG i)

theorem GG_eq (i) : u.g (fun n => (p n).GG i) ≈ᵢ u.g (fun n => (p n).S) := by
  gtrop +ring u [fun n => κ i * ((p n).GG i - (p n).S),
    h.GG i, h.G_T i, h.e_T i i, k_pos (A := A 0) i,
    fun n => (p n).sharp i, fun n => (p n).cal_nn i,
    fun n => (p n).cal_le i] with [kij_self]

/-- Calibration. The comparison flag approximates the optimizer in RMS. -/
theorem cal (i) : u.g (fun n => (p n).calibration i) ≺ 1 := by
  gtrop u [h.GG_eq i, fun n => (p n).cal_nn i, fun n => (p n).cal_le i]

theorem gg_eq (i) : u.g (fun n => (p n).gg i) ≈ᵢ u.g (fun n => (p n).D) := by
  gtrop u [h.cal i, h.D, h.gg i, fun n => (p n).gg_sub i, fun n => (p n).D_sub i]

/-- Direct estimate if comparison flag is close to center. -/
theorem mean_core (v : ∀ n, (A n).U)
    (hv : u.g (fun n => ‖v n‖) ≼ 1)
    (hc : u.g (fun n => (p n).R.off ((A n).p (p n).h (v n))) ≺ 1) :
    u.g (fun n => (p n).mean (v n)) ≤ᵢ 0 := by
  gtrop u [hv, hc, h.cal false, h.GG false, h.g_T false,
    fun n => (p n).mean_core false (v n)]

/-- Refine to reduce to the previous case, reusing calibration. -/
theorem mean (v : ∀ n, (A n).U)
    (hv : u.g (fun n => ‖v n‖) ≼ 1) :
    u.g (fun n => (p n).mean (v n)) ≤ᵢ 0 := by
  obtain ⟨h', t, hs, hc⟩ := simul u (fun n => (p n).h) _ (fun n => (p n).good_K)
    (fun _ : Unit => fun n => (A n).p (p n).h (v n))
    (fun _ => by simpa only [norm_p] using hv)
    (fun _ => .of_le (u.nonneg fun n => (p n).d_K (v n)))
    h.slope
  calc
    _ ≤ u.g (fun n => (p.grade h' n).mean (v n)) :=
      u.le fun n => (p n).mean_mono (t n) _
    _ ≤ᵢ 0 := by
      apply (h.grade h' hs).mean_core v hv
      simpa only [Arena.Move.tr_p] using hc ()

theorem width : u.g (fun n => (p n).width) ≺ 1 := by
  choose v hv hw using fun n => (p n).near_width (Line.tiny_pos n)
  have hn : u.g (fun n => ‖v n‖) ≼ 1 := by
    gtrop u [hv, fun n => norm_nonneg (v n)]
  gtrop u [h.mean v hn, hw, fun n => (p n).width_nn]

end Balanced

/-! ## Centralized sequence -/

variable {u} {p : Plans A m}

theorem Central.grade (h : Central u p) {h' : ∀ n, (A n).Grade}
    (t : ∀ n, (A n).Move (p n).h (h' n))
    (hs : u.g (fun n => (p.grade h' n).slope) ≺ 1) :
    Central u (p.grade h') where
  toBalanced := h.toBalanced.grade h' hs
  moment := h.moment
  gap := by gtrop u [h.gap, fun n => (p n).B_nn, fun n => (p n).B_mono (t n)]
  full := by
    gtrop u [h.full, fun n => (p.grade h' n).D_le, fun n => (p n).D_mono (t n)]

theorem Central.gg_full (h : Central u p) (i) :
    u.g (fun n => (p n).gg i) ≈ᵢ u.g (fun n => (p n).S) :=
  (h.gg_eq i).trans h.full

namespace Plan

section

variable {κ' : Bool → ℝ} {a : Arena κ'} [a.Valid] {k : ℕ} (q : Plan a k)

/-- Mean-squared residual. -/
def residual (i) := avg (gauss _) (fun z => dist (q.G i z) (q.center i z)^2)

/-- Mean-squared distance from center to comparison flag. -/
def comparison (i) := avg (gauss _) (fun z => dist (q.center i z) (q.pc z)^2)

theorem residual_eq (i) : q.residual i = q.GG i - q.gg i := by
  rw [residual, GG, gg, ← avg_sub]
  refine avg_congr fun z => ?_
  rw [center, ← q.proj_G]
  exact off_sq _

theorem comparison_nn (i) : 0 ≤ q.comparison i := ann2 _ (by fun_prop)

theorem comparison_le (i) : q.comparison i ≤ 2 * (q.residual i + q.calibration i) := by
  rw [comparison, residual, calibration, ← avg_add, ← avg_const_mul]
  refine amono _ fun z => ?_
  apply (pow_le_pow_left₀ dist_nonneg (dist_triangle_left _ _ (q.G i z)) _).trans
  nlinarith [sq_nonneg (dist (q.G i z) (q.center i z) - dist (q.G i z) (q.pc z))]

end
end Plan

namespace Central

variable (h : Central u p)
include h

theorem residual (i) : u.g (fun n => (p n).residual i) ≺ 1 := by
  gtrop u [h.gg_full i, h.GG_eq i] with [Plan.residual_eq]

theorem comparison (i) : u.g (fun n => (p n).comparison i) ≺ 1 := by
  gtrop u [h.residual i, h.cal i,
    fun n => (p n).comparison_nn i, fun n => (p n).comparison_le i]

theorem b_T (i j) :
    u.g (fun n => (A n).b (p n).h ((p n).T i) ((p n).T j)) ≺ 1 := by
  gtrop +ring u [h.gg_full i, h.e_T i j, h.g_T i,
    fun n => kij κ i j * ((p n).gg i - ‖(A n).g (p n).h ((p n).T i)‖^2 - (p n).S)]
    with [Plan.b_T]

theorem b_K : u.g (fun n => (A n).b (p n).h (p n).K (p n).K) ≺ 1 := by
  simp only [Shape.K, map_add, LinearMap.add_apply, g_pull]
  exact ((h.b_T _ _).add (h.b_T _ _)).add ((h.b_T _ _).add (h.b_T _ _))

end Central

end OAI.NumberTheory.BSD.RADCOM.Frames

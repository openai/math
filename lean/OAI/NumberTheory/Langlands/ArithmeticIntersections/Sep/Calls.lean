module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tangent
import OAI.Combinatorics.Langlands.GapSup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.LMS.RepeatProject
import OAI.NumberTheory.Langlands.LMS.Basic

/-! Displacement calls and an approximate center for clipping. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Combinatorics.Langlands

open Set MeasureTheory

section

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {x y : X} {s H : ℝ}

private theorem sqGap_cut (h : x ≤ shift y H) (hH : 0 ≤ H) :
    sqGap x y ≤ 2*H*gap x y := by
  have e := sqGap_sub_shift x y H
  rw [sqGap_of_le h, sub_zero] at e
  rw [e, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have mono : ∀ s ∈ Icc (0:ℝ) H, gap x (shift y s) ≤ gap x y :=
    fun s hs ↦ gap_anti_right (le_shift _ hs.1) _
  simpa using intervalIntegral.integral_mono_on (μ := volume) hH
    ((continuous_gap_shift ..).intervalIntegrable ..) intervalIntegrable_const mono

theorem chop_call (z x y : X) (H : ℝ) (hs : 0 ≤ s) :
    gap (chop z x H) (shift (chop z y H) s) ≤ gap x (shift y s) := by
  rw [chop, chop, shift_sup, shift_inf]
  refine (gap_sup₂ ..).trans ?_
  rw [gap_eq_zero.mpr (le_shift _ hs), add_zero]
  refine (gap_inf₂ ..).trans ?_
  rw [gap_eq_zero.mpr (le_shift _ hs), add_zero]

theorem chop_loss_lower (z x : X) (H : ℝ) :
    gap x (chop z x H) ≤ gap x (shift z H) := by
  rw [chop]
  refine (gap_anti_right le_sup_left x).trans ?_
  simp [gap]

theorem chop_loss_upper (z x : X) (H : ℝ) :
    gap (chop z x H) x ≤ gap (shift z (-H)) x := by
  rw [chop, sup_comm, BT.gap_sup_of_le _ inf_le_left]

theorem chop_cut (z x y : X) (hH : 0 ≤ H) :
    chop z x H ≤ shift (chop z y H) (2*H) := by
  refine (chop_le _ _ hH).trans (le_trans ?_ (shift_mono (le_chop ..) le_rfl))
  rw [shift_shift, show -H + 2*H = H by ring]

private theorem sqGap_exp {b : ℝ} (hb : 0 < b)
    (h : ∀ s, 0 < s → gap x (shift y s) ≤ b * Real.exp (-s/b)) : sqGap x y ≤ 2*b^2 := by
  have hn : -b⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hb)
  unfold sqGap
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∫ s in Ioi (0:ℝ), b * Real.exp (-b⁻¹ * s) := by
      apply setIntegral_mono_on (integrableOn_gap_shift ..)
        ((integrableOn_exp_mul_Ioi hn _).const_mul _) measurableSet_Ioi
      intro s hs
      rw [show -b⁻¹ * s = -s/b by ring]
      exact h s hs
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi hn]
      simp [sq]

variable [MetricSpace X] [BTMetric X]

theorem dist_sq_exp {b : ℝ} (hb : 0 < b)
    (h : ∀ s, 0 < s → gap x (shift y s) ≤ b * Real.exp (-s/b))
    (k : ∀ s, 0 < s → gap y (shift x s) ≤ b * Real.exp (-s/b)) :
    dist x y ^ 2 ≤ 4*b^2 := by
  rw [BTMetric.dist_sq]
  linarith [sqGap_exp hb h, sqGap_exp hb k]

theorem dist_sq_cut (h : x ≤ shift y H) (k : y ≤ shift x H) (hH : 0 ≤ H)
    (hr : rk x = rk y) : dist x y ^ 2 ≤ 4*H*gap x y := by
  have m := sqGap_cut k hH
  rw [show gap y x = gap x y by linarith [gap_sub_gap_swap x y]] at m
  rw [BTMetric.dist_sq]
  linarith [sqGap_cut h hH]

end

section
variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]
  [CAT0 X] [BT.Flat X]

omit [CAT0 X] in
private theorem gap_interp (x y u v : X) {d t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : gap x u ≤ d) (hy : gap y v ≤ d) :
    gap (interp x y t) (interp u v t) ≤ d := by
  rw [gap_eq, BT.rk_interp _ _ ht ht']
  have m : interp x y t ⊔ interp u v t ≤ interp (x ⊔ u) (y ⊔ v) t :=
    sup_le (BT.interp_mono le_sup_left le_sup_left t)
      (BT.interp_mono le_sup_right le_sup_right t)
  refine (sub_le_sub_right (rk_mono m) _).trans ?_
  rw [BT.rk_interp _ _ ht ht']
  rw [gap_eq] at hx hy
  linear_combination (1-t)*hx + t*hy

private theorem cx (x y : X) (d : ℝ) :
    GeoConvex {z | gap x z ≤ d ∧ gap z y ≤ d} := by
  intro _ ha _ hb t ht ht'
  exact ⟨by simpa using gap_interp _ _ _ _ ht ht' ha.1 hb.1,
    by simpa using gap_interp _ _ _ _ ht ht' ha.2 hb.2⟩

omit [CAT0 X] [BT.Flat X] in
private theorem cl (x y : X) (d : ℝ) :
    IsClosed {z | gap x z ≤ d ∧ gap z y ≤ d} :=
  (isClosed_le (BTMetric.continuous_gap.comp (continuous_const.prodMk continuous_id))
    continuous_const).inter
    (isClosed_le (BTMetric.continuous_gap.comp (continuous_id.prodMk continuous_const))
      continuous_const)
end

/-- Approximate shift window. -/
@[expose] def Near {X : Type*} [Lattice X] [Ranked X] [BT X]
    (H d : ℝ) (x y : X) : Prop := gap x (shift y H) ≤ d ∧ gap y (shift x H) ≤ d

theorem Near.trans {X : Type*} [Lattice X] [Ranked X] [BT X]
    {x y z : X} {H d : ℝ} (h : Near H d x y) (k : Near H d y z) :
    Near (2*H) (2*d) x z := by
  rw [two_mul H, two_mul d]
  unfold Near
  rw [← shift_shift, ← shift_shift]
  constructor
  · refine (gap_triangle x (shift y H) _).trans ?_
    rw [gap_shift_shift]
    exact add_le_add h.1 k.1
  · refine (gap_triangle z (shift y H) _).trans ?_
    rw [gap_shift_shift]
    exact add_le_add k.2 h.2

universe u

theorem exists_rep_near {C : Ac.{u}} [Tensor C] [Rows C] [QLinear C]
    [RepDescent.{u}] [BT.AptAPI.{u}]
    {S : LMS C} {A : Row C} {I : Type} [Finite I] [Nonempty I]
    {H d : ℝ} {x : S (A.reps I)}
    (hx : IsScalarBound 0 x)
    (hs : Near H d (S.tile I x)
      (S.gate (.ofEquiv (Equiv.prodComm I I)) (S.tile I x))) :
    ∃ y : S A, IsScalarBound 0 y ∧ Near (2*H) (2*d) x (S.rep I y) := by
  have orbit (g : MatIso I I) : Near (2*H) (2*d) x (S.gate g x) := by
    let w := S.gate (.ofEquiv (Equiv.prodComm I I)) (S.tile I x)
    have m : Near H d w (S.tile I (S.gate g x)) := by
      unfold w
      rw [← S.gate_switched_tile g, ← S.gate_tile (.refl I) g x]
      simp only [Near, ← S.gate_shift, S.gap_gate]
      exact ⟨hs.2,by rw [S.gate_shift]; exact hs.1⟩
    simpa only [Near, ← S.tile_shift, S.gap_tile] using hs.trans m
  let R := S (A.reps I)
  have := BTMetric.rankCC R
  have := BTMetric.orderClosedTopology R
  obtain ⟨M,hlo,hhi⟩ := hx
  let s := Icc (shift (0 : R) (-M)) (shift 0 M) ∩
    {z | gap (shift x (-(2*H))) z ≤ 2*d ∧ gap z (shift x (2*H)) ≤ 2*d}
  have sorb (g : MatIso I I) : S.gate g x ∈ s := by
    have hl := (S.gate_le_gate g).mpr hlo
    have hh := (S.gate_le_gate g).mpr hhi
    rw [S.gate_shift, S.gate_zero] at hl hh
    refine ⟨⟨hl,hh⟩, ?_, (orbit g).2⟩
    rw [gap_shift_left, neg_neg]
    exact (orbit g).1
  have b : ∀ v ∈ s, IsScalarBound 0 v := fun _ h ↦ ⟨M,h.1⟩
  obtain ⟨y,hy⟩ := LMS.exists_rep_mem (s := s) (isClosed_Icc.inter (cl ..))
    ((geoConvex_Icc ..).inter (cx ..)) b sorb
  refine ⟨y,(S.scalarBound_rep_iff I).mp (b _ hy), ?_,hy.2.2⟩
  simpa only [gap_shift_left, neg_neg] using hy.2.1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer.Cadence
public import OAI.NumberTheory.Langlands.ClearCost
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Mood rigidity

Rank identities and order relations on a peak sample propagate.
In particular after a one-sided PP operation, to establish mood
we need only check rank linearity on such a sample.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer

open CategoryTheory.Langlands

open scoped Ac
open Cyc Jensen BLine Rack

variable {p : ℕ} [Fact p.Prime] {C : Ac.{0}}
  [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  {A B : FB C} {M : Mixer p C}
  {x x' : K p → BL A} {y : K p → BL B} {i : Side}

section
omit [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]

lemma rank_move (L : BL A) (t) :
    rk (L.move t) = rk L + len C (win 1 A) * t :=
  Length.bRank_move ..

lemma Modest.rank (h : Modest x) :
    ∃ c : ℝ, ∀ z, Good z → |rk (x z)| ≤ c * v z := by
  obtain ⟨t,h⟩ := h
  refine ⟨len C (win 1 A) * t, fun z hz => abs_le.mpr ?_⟩
  simpa only [rank_move, BL.rk_base, zero_add, mul_neg, mul_assoc] using
    And.intro (rk_mono (h z hz).1) (rk_mono (h z hz).2)

lemma Modest.gap (h : Modest x) (k : Modest x') :
    ∃ c : ℝ, ∀ z, Good z → gap (x z) (x' z) ≤ c * v z := by
  obtain ⟨t,_,h,k⟩ := h.common k
  refine ⟨2 * (len C (win 1 A) * t), fun z hz => ?_⟩
  refine (gap_mono_left (h z hz).2 _).trans ((gap_anti_right (k z hz).1 _).trans ?_)
  rw [Langlands.gap, inf_eq_right.mpr ((h z hz).1.trans (h z hz).2), rank_move,rank_move]
  exact le_of_eq (by ring)

end

namespace Cadence

lemma signed (h : M.Cadence i x) {U g} (w : M.watch U g) :
    SignedBL U g i x := by
  simpa only [Function.comp_def,Cyc.pow_one_apply] using h.mark w 1

variable [Subsingleton (Eval C)] [NatTransferWorks.{0,0}]

lemma rank (h : M.Cadence .pos x) (vM : M.Valid) :
    ClearCost (fun z => rk (x z)) where
  wpsh :=
    let ⟨_,w⟩ := vM.some_watch
    (h.signed w).rank (vM.domain w).1 (vM.on w)
  bound := h.modest.rank.imp fun _ k z hz => (le_abs_self _).trans (k z hz)
  calm ε hε := by
    obtain ⟨t,p,h⟩ := h.tuneful ε hε
    refine ⟨t,p,fun z hz w hw => le_trans ?_ (h z hz w hw)⟩
    exact le_trans (le_abs_self _) (abs_rk_sub_le_rdist ..)

lemma neg_rank (h : M.Cadence .neg x) (vM : M.Valid) :
    ClearCost (fun z => -rk (x z)) where
  wpsh :=
    let ⟨_,w⟩ := vM.some_watch
    (h.signed w).neg_rank (vM.domain w).1 (vM.on w)
  bound := h.modest.rank.imp fun _ k z hz => (neg_le_abs _).trans (k z hz)
  calm ε hε := by
    obtain ⟨t,p,h⟩ := h.tuneful ε hε
    refine ⟨t,p,fun z hz w hw => le_trans ?_ (h z hz w hw)⟩
    rw [← neg_sub']
    exact le_trans (neg_le_abs _) (abs_rk_sub_le_rdist ..)

lemma gap (h : M.Cadence .pos x) (k : M.Cadence .neg x') (vM : M.Valid) :
    ClearCost (fun z => gap (x z) (x' z)) where
  wpsh :=
    let ⟨_,w⟩ := vM.some_watch
    (h.signed w).gap (k.signed w) (vM.domain w).1 (vM.on w)
  bound := h.modest.gap k.modest
  calm ε hε := by
    obtain ⟨t,p,h⟩ := h.tuneful.pair k.tuneful ε hε
    refine ⟨t,p,fun z hz w hw => le_trans ?_ (h z hz w hw)⟩
    rw [rdist_comm (x' w)]
    linarith [gap_triangle (x w) (x z) (x' w), gap_triangle (x z) (x' z) (x' w),
      gap_le_rdist (x w) (x z), gap_le_rdist (x' z) (x' w)]

variable {I : Type*} {Z : I → K p}

lemma slope (h : M.Cadence i x) (vM : M.Valid) (hp : Peaks Z) {c : ℝ}
    (q : ∀ j, rk (x (Z j)) = c * v (Z j)) (z) (hz : Good z) :
    rk (x z) = c * v z := by
  cases i with
  | pos => exact (h.rank vM).eq hp q z hz
  | neg =>
    have e j : -rk (x (Z j)) = -c * v (Z j) := by rw [q, neg_mul]
    simpa only [neg_mul, neg_inj] using (h.neg_rank vM).eq hp e z hz

omit [Subsingleton (Eval C)] in
lemma mood (h : M.Cadence i x) (vM : M.Valid) (c : ℝ)
    (q : ∀ z, Good z → rk (x z) = c * v z) : M.Mood x where
  mark w a := (h.mark w a).mark (((harmOn_v.mono (vM.domain w).2).const_mul c).congr (by
    intro u hu
    filter_upwards [(tendsto_pt_cn u).eventually ((vM.domain w).1.eventually_mem hu)] with z hz
    rw [Function.comp_apply,q _ ((vM.good w hz).pow _),v_pow]))
  modest := h.modest
  tuneful := h.tuneful

lemma promote (h : M.Cadence i x) (vM : M.Valid) (hp : Peaks Z) (c : ℝ)
    (q : ∀ j, rk (x (Z j)) = c * v (Z j)) : M.Mood x :=
  h.mood vM c (h.slope vM hp q)

lemma le (h : M.Cadence .pos x) (k : M.Cadence .neg x') (vM : M.Valid) (hp : Peaks Z)
    (e : ∀ j, x (Z j) ≤ x' (Z j)) (z) (hz : Good z) : x z ≤ x' z := by
  have r j : Langlands.gap (x (Z j)) (x' (Z j)) = 0 * v (Z j) := by rw [zero_mul]; exact gap_eq_zero.mpr (e j)
  apply gap_eq_zero.mp
  simpa only [zero_mul] using (h.gap k vM).eq hp r z hz

end Cadence

omit [LMS.CompletionTheory.{0}] in
lemma _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.ClearCost.add {f g : K p → ℝ} (hf : ClearCost f) (hg : ClearCost g) :
    ClearCost (fun z => f z + g z) where
  wpsh := hf.wpsh.add hg.wpsh
  bound :=
    let ⟨a,h⟩ := hf.bound
    let ⟨b,k⟩ := hg.bound
    ⟨a+b, fun z hz => (add_le_add (h z hz) (k z hz)).trans_eq (add_mul ..).symm⟩
  calm ε hε := by
    obtain ⟨t,p,h⟩ := hf.calm _ (half_pos hε)
    obtain ⟨s,-,k⟩ := hg.calm _ (half_pos hε)
    refine ⟨max t s,lt_max_of_lt_left p,fun z hz w hw => ?_⟩
    linarith [h z hz w (hw.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hz.vpos.le)),
      k z hz w (hw.mono (mul_le_mul_of_nonneg_right (le_max_right ..) hz.vpos.le))]

variable [Subsingleton (Eval C)] [NatTransferWorks.{0,0}]

lemma Mood.eq (h : M.Mood x) (k : M.Mood x') (vM : M.Valid)
    {I : Type*} {Z : I → K p} (hp : Peaks Z)
    (e : ∀ j, x (Z j) = x' (Z j)) (z) (hz : Good z) : x z = x' z :=
  le_antisymm (h.pos.le k.neg vM hp (fun j => (e j).le) z hz)
    (k.pos.le h.neg vM hp (fun j => (e j).ge) z hz)

lemma Mood.rdist (h : M.Mood x) (k : M.Mood x') (vM : M.Valid) :
    ClearCost (fun z => rdist (x z) (x' z)) :=
  (h.pos.gap k.neg vM).add (k.pos.gap h.neg vM)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer

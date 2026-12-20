module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enhanced
import OAI.NumberTheory.HeckeWeil.EN.Determinant

/-!
# Prove enhanced determinant

Use the seed proof of the one-input determinant. At grading, retain the
usually-discarded first grade's cost. For a twist, this grade has a formula
in terms of push, the right adjoint of pull. We'll need push (not just
pull as in the seed) preserves indicators. This has a simple proof via
truncation.
-/

namespace OAI.NumberTheory.HeckeWeil.Ent.Both

open AR

section
variable {s : Scale} {A B : Reg s} {f : Value A B} [IntegralAPI]

section Push

variable {G : Geo s} [ProjLaw G] [Conical G] [EA G]

lemma dil_push_le (hf : Quasi f) {t : ℝ} (ht : 0 ≤ t) (b : ℝ) (x : Em G A) :
    dil t (push b f x) ≤ push (t*b) f (dil t x) := by
  rw [hf.le_push, Em.val_dil, Em.val_dil, ← dil_anchor ht]
  exact ⟨dil_mono t (hf.push_upper ..), (hf.emit_push ..).dil _⟩

lemma dil_push (hf : Quasi f) {t : ℝ} (ht : 0 < t) (x : Em G A) :
    dil t (push 1 f x) = push t f (dil t x) := by
  apply le_antisymm
  · simpa only [mul_one] using dil_push_le hf ht.le 1 x
  rw [← dil_le_dil_iff (inv_pos.mpr ht), inv_dil_dil ht]
  simpa only [inv_mul_cancel₀ ht.ne', inv_dil_dil ht] using
    dil_push_le hf (inv_pos.mpr ht).le t (dil t x)

variable [RecognitionAPI.{1}]

lemma ind_pushObj (hf : Quasi f) (Y : Obj (Em G A)) :
    ind (pushObj f Y) = push 1 f (ind Y) := by
  have hc := hf.push_cap zero_le_one (ENProof.cap_ind Y)
  refine ENProof.ind_of_scale_inf hc (fun t ht ht' => ?_)
  rcases eq_or_lt_of_le ht with rfl | ht
  · rw [inf_eq_right.mpr hc.1, anchor_zero, dil_nonpos le_rfl]
  rw [hf.push_lowering ht', dil_push hf ht, ← dil_ind_inf Y ht.le ht',
    dil_one, hf.push_inf, hf.push_anchor, inf_eq_left.mpr (hf.push_upper ..)]

lemma gap_pullObj_pushObj (hf : Quasi f)
    (X : Obj (Em G B)) (Y : Obj (Em G A)) :
    gap (pullObj f X) Y = gap X (pushObj f Y) := by
  rw [← ENProof.gap_indicator, ← ENProof.gap_indicator X,
    hf.ind_pullObj, ind_pushObj hf]
  exact hf.gap_pull_push (ENProof.cap_ind Y).1 (ENProof.cap_ind X).2

end Push

variable {ι : Type} {ν : ι → ℝ} (S : Sys s ν)

/-- `grade_det` in EN.Determinant with the port cost retained. -/
lemma grade_both {x : Em S.G (A ×ₑ B)} (hx : InCap 0 1 x) (h : size x ^ 2 = len x)
    (V : Finset ι) (t : ι → ℝ) (ht : ∀ v ∈ V, 0 ≤ t v) :
    S.emH x.port + S.emH x.ker +
      ↑(∑ v ∈ V, ν v * (t v * len x.ker - len (S.emR v (dil (t v) x)).ker) : ℝ) ≤
      S.emH x := by
  have k := ENProof.em_aug_grade S V (fun v => anchor (t v)) (fun _ => anchor 0) x
  simp only [aug_zero_ref,
    fun v => ((S.arithmetic A).ordered v).charge_anchor_right,
    fun v => ((S.arithmetic B).ordered v).charge_anchor_right,
    zero_mul, mul_zero, Finset.sum_const_zero, neg_zero, WithTop.coe_zero, add_zero] at k
  rw [WT.le_slide, neg_neg, add_right_comm (S.emH x.port), add_assoc,
    ← WithTop.coe_add, neg_add_eq_sub, ← Finset.sum_sub_distrib] at k
  refine le_trans (add_le_add le_rfl (WithTop.coe_le_coe.mpr (le_of_eq ?_))) k
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [ENProof.charge_grade S hx h v (ht v hv), mul_add, add_sub_cancel_left]

variable [S.FullEA]

lemma loc_twist (hf : Quasi f) (y : Em S.G A) (x : Em S.G B) (v : ι) (t : ℝ) :
    S.emR v (dil t (twist f y x)) =
      twist f (S.emR v (dil t y)) (S.emR v (dil t x)) := by
  apply Em.ext
  simp [Sys.emR, hf.val_twist, ← Gate.act_dil, dil_tensor]

lemma ker_loss (hf : Quasi f) {y : Em S.G A} (hy : InCap 0 1 y)
    (x : Em S.G B) (v : ι) {t : ℝ} (ht : 0 ≤ t) :
    t * len (twist f y x).ker - len (S.emR v (dil t (twist f y x))).ker =
      t * gap (pull 0 f x) y -
        gap (pull 0 f (S.emR v (dil t x))) (S.emR v (dil t y)) := by
  have r := (S.arithmetic A).ordered v
  have hy' : InCap 0 t (S.emR v (dil t y)) := r.inCap (by simpa using hy.dil ht)
  rw [gap_eq_sup, gap_eq_sup, loc_twist S hf, hf.ker_twist hy.1, hf.ker_twist hy'.1,
    sup_comm y, sup_comm (S.emR v (dil t y)), r.len, len_dil ht]
  ring

variable [RecognitionAPI.{1}]

lemma enhancedWT (hf : Quasi f) (X : Obj (Em S.G B)) (Y : Obj (Em S.G A))
    (V : Finset ι) (t : ι → ℝ) (ht : ∀ v ∈ V, 0 ≤ t v) :
    S.emH (ind (X ⊓ pushObj f Y)) + S.emH (ind (pullObj f X ⊔ Y)) +
      ↑(∑ v ∈ V, ν v * (t v * gap (pullObj f X) Y -
        gap (pull 0 f (S.emR v (dil (t v) (ind X)))) (S.emR v (dil (t v) (ind Y)))) : ℝ) ≤
      S.emH (ind X) + S.emH (ind Y) := by
  have cx := ENProof.cap_ind X
  have cy := ENProof.cap_ind Y
  have k : size (twist f (ind Y) (ind X)) ^ 2 = len (twist f (ind Y) (ind X)) := by
    rw [← Em.size_val, ← Em.len_val, hf.val_twist, Gate.size_act, Gate.len_act,
      size_sq_tensor, len_tensor]
    simp [ind_size_sq, ind_len]
  have h : S.emH (twist f (ind Y) (ind X)) = S.emH (ind X) + S.emH (ind Y) := by
    rw [Sys.emH, hf.val_twist, S.h_act, S.h_tensor, add_comm]
  rw [← h, ind_meet, ind_pushObj hf, ← hf.port_twist _ cx.2,
    ind_join, hf.ind_pullObj, sup_comm, ← hf.ker_twist cy.1]
  refine le_trans (add_le_add le_rfl (WithTop.coe_le_coe.mpr (le_of_eq ?_)))
    (grade_both S (hf.twist_cap cy cx) k V t ht)
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [ker_loss S hf cy _ _ (ht v hv), ← ENProof.gap_indicator, hf.ind_pullObj]

end

noncomputable def nn (a : WithTop ℝ) : ENNReal := WithTop.map Real.toNNReal a

lemma nn_mono : Monotone nn := by
  intro a b
  induction a <;> induction b
  · exact fun _ => le_rfl
  · simp
  · exact fun _ => le_top
  · exact fun h => WithTop.coe_le_coe.mpr (Real.toNNReal_le_toNNReal (WithTop.coe_le_coe.mp h))

lemma nn_add {a b : WithTop ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : nn (a+b) = nn a + nn b := by
  have top : nn ⊤ = ⊤ := rfl
  induction a <;> induction b
  · simp [top]
  · simp [top]
  · simp [top]
  · exact congrArg (fun x : NNReal => (x : ENNReal))
      (Real.toNNReal_add (WithTop.coe_le_coe.mp ha) (WithTop.coe_le_coe.mp hb))

lemma nn_move {a b c d : WithTop ℝ} {s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a+b+↑s ≤ c+d) (h₀ : a+b ≤ c+d) :
    nn a + nn b + ENNReal.ofReal s ≤ nn c + nn d := by
  rw [← nn_add ha hb, ← nn_add hc hd]
  rcases le_total s 0 with hs | hs
  · rw [ENNReal.ofReal_of_nonpos hs, add_zero]
    exact nn_mono h₀
  rw [show ENNReal.ofReal s = nn ↑s from rfl,
    ← nn_add (add_nonneg ha hb) (WithTop.coe_le_coe.mpr hs)]
  exact nn_mono h

public theorem provide : Enhanced where
  pullObj_id := by
    intro _ _ _ _ _ _ _ A X
    rw [← ind_inj, Quasi.id.ind_pullObj, pull_id, sup_eq_left]
    exact (ENProof.cap_ind X).1
  pullObj_zero := by
    intro _ _ _ _ _ _ _ A B X
    rw [← ind_inj, Quasi.zero.ind_pullObj, pull_zero, anchor_zero, ind_bot]
  pullObj_bot := by
    intro _ _ _ _ _ _ _ A B f hf
    rw [← ind_inj, hf.ind_pullObj, ind_bot, ind_bot]
    simpa only [anchor_zero] using hf.pull_anchor 0
  pullObj_tiny := by
    intro _ _ _ _ _ _ _ A B f hf g ht X
    unfold pullObj
    rw [hf.pull_tiny ht]
  pullObj_add := by
    intro _ _ _ _ _ _ _ A B f hf g hg X
    rw [← ind_le_ind_iff, (hf.add hg).ind_pullObj, ind_join, hf.ind_pullObj, hg.ind_pullObj]
    exact hf.pull_add hg _ _
  pullObj_comp := by
    intro _ _ _ _ _ _ _ A B f hf C g hg X
    rw [← ind_inj, (hf.comp hg).ind_pullObj, hg.ind_pullObj, hf.ind_pullObj, hf.pull_comp hg]
  ind_pushObj hf := ind_pushObj hf
  gap_pullObj_pushObj hf := gap_pullObj_pushObj hf
  enhanced := by
    intro _ _ _ _ _ S _ A B f hf X Y V t ht
    refine nn_move ((S.arithmetic B).nonneg _) ((S.arithmetic A).nonneg _)
      ((S.arithmetic B).nonneg _) ((S.arithmetic A).nonneg _) (enhancedWT S hf X Y V t ht) ?_
    simpa using enhancedWT S hf X Y ∅ (fun _ => 0) (fun _ _ => le_rfl)

end OAI.NumberTheory.HeckeWeil.Ent.Both

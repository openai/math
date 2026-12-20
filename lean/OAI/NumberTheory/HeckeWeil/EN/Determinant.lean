module
public import OAI.NumberTheory.HeckeWeil.EN.PullInd
public import OAI.NumberTheory.HeckeWeil.EN.EmArithmetic
public import OAI.NumberTheory.HeckeWeil.AR.Angle

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {A B : Reg s}

variable {ι : Type} {ν : ι → ℝ} (S : Sys s ν)

section
variable [EmAPI]

lemma em_aug_grade (V : Finset ι) (p : ∀ v, Em (S.L v) A) (q : ∀ v, Em (S.L v) B)
    (x : Em S.G (A ×ₑ B)) :
    aug ν S.emR S.emH V p 0 x.port + aug ν S.emR S.emH V q 0 x.ker ≤
      aug ν S.emR S.emH V (fun v => p v ⊞ₑ q v) 0 x := by
  simp only [val_aug, Em.val_zero, val_port, val_ker, val_box]
  exact aug_grade' S ..

lemma charge_grade {x : Em S.G (A ×ₑ B)} (hx : InCap 0 1 x)
    (h : size x ^ 2 = len x) (v) {t : ℝ} (ht : 0 ≤ t) :
    charge (S.emR v) x (anchor t ⊞ₑ anchor 0) =
      t * len x.port + (t * len x.ker - len (S.emR v (dil t x)).ker) := by
  have r := (arithmetic S (A ×ₑ B)).ordered v
  have cap : InCap 0 t ((anchor t : Em (S.L v) A) ⊞ₑ (anchor 0 : Em (S.L v) B)) :=
    ⟨by rw [← box_anchor, box_le_box]; exact ⟨anchor_mono ht, le_rfl⟩,
     by rw [← box_anchor t (A := A) (B := B), box_le_box]; exact ⟨le_rfl, anchor_mono ht⟩⟩
  have c : InCap 0 t (S.emR v (dil t x)) := r.inCap (by simpa using hx.dil ht)
  rw [r.charge_len_of_square (by simpa using hx.1) hx.2 h ht cap,
    inf_comm, tag_inf ht c, box_len, len_anchor, mul_zero, add_zero]
  have k := split_len (S.emR v (dil t x))
  rw [r.len, len_dil ht, ← split_len x] at k
  linarith

lemma grade_det {x : Em S.G (A ×ₑ B)} (hx : InCap 0 1 x) (h : size x ^ 2 = len x)
    (V : Finset ι) (t : ι → ℝ) (ht : ∀ v ∈ V, 0 ≤ t v) :
    S.emH x.ker + ↑(∑ v ∈ V, ν v * (t v * len x.ker - len (S.emR v (dil (t v) x)).ker) : ℝ) ≤
      S.emH x := by
  have k := em_aug_grade S V (fun v => anchor (t v)) (fun _ => anchor 0) x
  simp only [aug_zero_ref,
    fun v => ((arithmetic S A).ordered v).charge_anchor_right,
    fun v => ((arithmetic S B).ordered v).charge_anchor_right,
    zero_mul, mul_zero, Finset.sum_const_zero, neg_zero, WithTop.coe_zero, add_zero] at k
  rw [WT.le_slide, neg_neg, add_right_comm (S.emH x.port), add_assoc,
    ← WithTop.coe_add] at k
  apply le_trans _ k
  refine add_le_add (le_add_of_nonneg_left ((arithmetic S A).nonneg _)) ?_
  rw [WithTop.coe_le_coe, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  exact le_of_eq (Finset.sum_congr rfl fun v hv => by
    rw [charge_grade S hx h v (ht v hv), mul_add, add_sub_cancel_left])

end

variable [EmAPI] [S.FullEA] {f : Value A B}

lemma local_kernel (hf : Quasi f) (x : Em S.G B) (v) (t : ℝ) :
    (S.emR v (dil t (twist f (anchor 0) x))).ker = pull 0 f (S.emR v (dil t x)) := by
  rw [pull]
  congr 1
  apply Em.ext
  simp [Sys.emR, val_twist hf, ← Gate.act_dil, dil_tensor]

variable [RecognitionAPI.{1}]

lemma specialization (hf : Quasi f) (v) (U : Obj (Em S.G B)) (t : ℝ) :
    pull 0 f (specialize (S.emR v) U t) ≤ specialize (S.emR v) (pullObj f U) t := by
  rw [specialize, specialize, ind_pullObj hf, ← pull_dil hf, pull_le hf]
  refine ⟨?_, (pull_emit hf ..).map (S.solar v)⟩
  rw [← ((arithmetic S A).ordered v).anchor]
  exact ((arithmetic S A).ordered v).mono (pull_lower hf ..)

lemma determinant (hf : Quasi f) (U : Obj (Em S.G B))
    (V : Finset ι) (t : ι → ℝ) (ht : ∀ v ∈ V, 0 ≤ t v) :
    S.emH (ind (pullObj f U)) +
      (↑(∑ v ∈ V, ν v * (t v * len (pullObj f U) -
        len (pull 0 f (specialize (S.emR v) U (t v)))) : ℝ) : WithTop ℝ) ≤
      S.emH (ind U) := by
  have e : S.emH (twist f (anchor 0) (ind U)) = S.emH (ind U) := by
    rw [Sys.emH, val_twist hf, S.h_act, S.h_tensor, Em.val_anchor, (good S _).anchor, zero_add]
  rw [← ind_len (pullObj f U), ind_pullObj hf, ← e]
  have c := twist_cap hf ⟨le_rfl, anchor_mono zero_le_one⟩ (cap_ind U)
  have k : size (twist f (anchor 0) (ind U)) ^ 2 = len (twist f (anchor 0) (ind U)) := by
    rw [← Em.size_val, ← Em.len_val, val_twist hf, Gate.size_act, Gate.len_act,
      size_sq_tensor, len_tensor]
    simp [ind_size_sq, ind_len]
  refine le_trans (add_le_add le_rfl ?_) (grade_det S c k V t ht)
  exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun v _ => by
    rw [local_kernel S hf, specialize]
    rfl))

end OAI.NumberTheory.HeckeWeil.Ent.ENProof

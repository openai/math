module
public import OAI.NumberTheory.HeckeWeil.EN.IntegralAPI
public import OAI.NumberTheory.HeckeWeil.EN.RankFusion
public import OAI.NumberTheory.HeckeWeil.AR.Ind

/-!
# Preservation of indicators

Raising the floor computes the upper tail of the image of an indicator;
valuation then shows its lower truncation agrees with its shrink.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

section
variable {X : Type*} [Flags X]

lemma cap_ind (U : Obj X) : InCap 0 1 (ind U) :=
  ⟨by simpa using ind_nonneg U, ind_le_one _⟩

lemma ind_of_scale_inf {x : X} (hx : InCap 0 1 x)
    (h : ∀ t, 0 ≤ t → t ≤ 1 → x ⊓ anchor t = dil t x) :
    ind (cut x 1) = x := by
  have h0 : 0 ≤ x := by simpa using hx.1
  refine cut_ext (fun t => ?_)
  rw [cut_ind]
  split_ifs with ht ht'
  · exact (hx.cut_top ht).symm
  · refine le_antisymm (antitone_cut _ ht') ?_
    replace ht := not_le.mp ht
    rw [← dil_ind_le zero_lt_one h0, dil_one, ← dil_le_dil_iff ht, ← h t ht.le ht']
    exact le_inf ((dil_ind_le ht h0).mpr le_rfl) (by
      simpa [dil_anchor ht.le] using dil_mono t (ind_le_one (cut x t)))
  · exact (hx.cut_bot (not_le.mp ht')).symm

-- Also in AR CutTheory; proved here so as not to need such a hypothesis.
lemma gap_indicator (U V : Obj X) : gap (ind U) (ind V) = gap U V := by
  rw [gap_eq, ← ind_meet, ind_len, ind_len, gap_eq]

end

variable [EA G] [EmAPI] [ProjLaw G] [Conical G] {f : Value A B}

lemma pull_dil_le (hf : Quasi f) (t : ℝ) (x : Em G B) :
    pull 0 f (dil t x) ≤ dil t (pull 0 f x) := by
  rw [pull_le hf, Em.val_dil, Em.val_dil]
  exact ⟨by simpa using dil_mono t (pull_lower hf 0 x), (pull_emit hf ..).dil _⟩

lemma pull_dil (hf : Quasi f) (t : ℝ) (x : Em G B) :
    pull 0 f (dil t x) = dil t (pull 0 f x) := by
  refine le_antisymm (pull_dil_le hf ..) ?_
  rcases le_or_gt t 0 with ht | ht
  · rw [dil_nonpos ht, ← anchor_zero]
    exact pull_lower hf ..
  rw [← dil_le_dil_iff (inv_pos.mpr ht), inv_dil_dil ht]
  simpa [inv_dil_dil ht] using pull_dil_le hf (t⁻¹) (dil t x)

variable [RecognitionAPI.{1}]

lemma ind_pullObj (hf : Quasi f) (U : Obj (Em G B)) :
    ind (pullObj f U) = pull 0 f (ind U) := by
  have hx := pull_cap hf zero_le_one (cap_ind U)
  refine ind_of_scale_inf hx (fun t ht ht' => ?_)
  have s : pull 0 f (ind U) ⊔ anchor t = shift (dil (1 - t) (pull 0 f (ind U))) t := by
    rw [pull_raise hf ht, ← pull_dil hf, shift_pull hf, zero_add, ← dil_ind_sup U ht ht',
      pull_sup hf, dil_one, pull_anchor hf, sup_eq_left.mpr (pull_lower hf ..)]
  symm
  refine eq_of_len (le_inf ?_ (by simpa using (hx.dil ht).2)) ?_
  · rw [← pull_dil hf, ← dil_ind_inf U ht ht', dil_one]
    exact pull_mono hf _ inf_le_left
  · have k := len_val (pull 0 f (ind U)) (anchor t)
    rw [s, len_shift, len_dil (sub_nonneg.mpr ht'), len_anchor] at k
    rw [len_dil ht]
    linarith

lemma gap_pullObj (hf : Quasi f) (U V : Obj (Em G B)) :
    gap (pullObj f U) (pullObj f V) ≤ gap U V := by
  rw [← gap_indicator, ← gap_indicator U, ind_pullObj hf, ind_pullObj hf]
  exact gap_pull hf ..

lemma len_pullObj (hf : Quasi f) (U : Obj (Em G B)) :
    len (pullObj f U) ≤ len U := by
  rw [← ind_len, ← ind_len U, ind_pullObj hf]
  exact len_pull_zero hf (ind_nonneg U)

end OAI.NumberTheory.HeckeWeil.Ent.ENProof

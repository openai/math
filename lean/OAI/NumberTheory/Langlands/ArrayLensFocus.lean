module

public import OAI.NumberTheory.Langlands.ArrayLensFlag

/-!
# Focusing to a factor (rest absorbed as auxiliary)

Switch on the focused array is the cost of exchanging that
factor with a fresh copy. We give formulas also allowing the
fresh factor in a larger spectator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open bipro

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
  {I J K S : Type*} [Finite I] [Finite J] [Finite K] [Finite S]

namespace ArrayLens

section

variable {I J K : Type*}

def splitLeft (e : J ≃ I × K) : ArrayLens I J :=
  (left I K).trans (ofEquiv e.symm)

@[simp] theorem get_splitLeft (e : J ≃ I × K) (j : J) :
    (splitLeft e).get j = (e j).1 := rfl

@[simp] theorem put_splitLeft (e : J ≃ I × K) (j : J) (i : I) :
    (splitLeft e).put j i = e.symm (i, (e j).2) := rfl

def cutLeft (p : ArrayLens I J) : J ≃ I × p.Rest :=
  p.cut.trans (Equiv.prodComm ..)

@[simp] theorem split_cutLeft (p : ArrayLens I J) : splitLeft p.cutLeft = p := rfl

end

variable (p : ArrayLens I J) (F : Score (Sb (copies J E)))

def focus : Score (Sb (copies I (copies p.Rest E))) :=
  F.group p.cutLeft

omit [LengthComplete C] [Finite I] in
theorem focus_pos [Nonempty J] (h : 0 < len C E) :
    0 < len C (copies p.Rest E) := by
  rw [copies.len_eq]
  exact mul_pos (by exact_mod_cast Nat.card_pos) h

variable {F}

theorem _root_.OAI.NumberTheory.Langlands.Score.InRange.focus {a b : ℝ} (h : F.InRange a b) :
    (p.focus F).InRange a b :=
  h.group _

theorem _root_.OAI.NumberTheory.Langlands.Score.L2.focus (h : F.L2) : (p.focus F).L2 := h.group _

theorem _root_.OAI.NumberTheory.Langlands.Score.Bounded.focus (h : F.Bounded) : (p.focus F).Bounded := h.group _

variable (F) [QLinear C]

theorem act_group (e : J ≃ I × K) (g : MatIso I I) :
    g.act (F.group e) = (((splitLeft e).mat g).act F).group e := by
  rw [splitLeft, mat_trans, mat_ofEquiv, mat_left]
  exact (g.group_kronecker_act ..).symm

theorem moved2_group (e : J ≃ I × K) (g : MatIso I I) :
    (F.group e).moved2 g = F.moved2 ((splitLeft e).mat g) := by
  simp only [Score.moved2, act_group, Score.nd2_group]

theorem moved2_focus (g : MatIso I I) :
    (p.focus F).moved2 g = F.moved2 (p.mat g) :=
  moved2_group ..

theorem moved2_repl_group (e : J ≃ I × K) (g : MatIso (S × I) (S × I)) :
    ((F.group e).replicate S).moved2 g =
      (F.replicate S).moved2 (((whole S).prod (splitLeft e)).mat g) := by
  let d := ((Equiv.refl S).prodCongr e).trans (Equiv.prodAssoc _ _ _).symm
  have h : (F.group e).replicate S = (F.replicate S).group d := by
    apply Score.ext_array₂
    simp [d]
  rw [h, moved2_group]
  rfl

theorem moved2_repl_focus (g : MatIso (S × I) (S × I)) :
    ((p.focus F).replicate S).moved2 g =
      (F.replicate S).moved2 (((whole S).prod p).mat g) :=
  moved2_repl_group ..

theorem moved2_repl_emb [Nonempty J] [Nonempty K] (q : ArrayLens S K)
    (g : MatIso (S × I) (S × I)) :
    ((p.focus F).replicate S).moved2 g =
      (F.replicate K).moved2 ((q.prod p).mat g) := by
  have k : q.prod p = ((whole S).prod p).trans (q.prod (whole J)) := rfl
  rw [moved2_repl_focus, ← flag_right, ← flag_right (J := K)]
  have h := right_prod q (whole J)
  rw [whole_trans] at h
  rw [k, ← h, mat_trans, flag_trans, moved2_flag]

end ArrayLens

variable [QLinear C]

theorem Score.switch_eq_moved2 (F : Score (Sb (copies I E))) :
    F.switch = (F.replicate I).moved2 (MatIso.ofEquiv (Equiv.prodComm ..)) := by
  rw [switch, moved2, MatIso.ofEquiv_act, tile_eq]
  rfl

namespace ArrayLens

omit [Finite I] [Finite J] [Finite K] in
@[simps! apply]
def swap (p : ArrayLens I K) (q : ArrayLens I J) : Equiv.Perm (K × J) :=
  (p.prod q).perm (Equiv.prodComm ..)

theorem switch_emb [Nonempty J] [Nonempty K] (p : ArrayLens I J)
    (q : ArrayLens I K) (F : Score (Sb (copies J E))) :
    (p.focus F).switch = (F.replicate K).moved2 (MatIso.ofEquiv (q.swap p)) := by
  rw [Score.switch_eq_moved2, moved2_repl_emb _ _ q, mat_perm]
  rfl

theorem switch_lr [Nonempty I] [Nonempty J]
    {F : Score (Sb (copies (I × J) E))} (hf : F.L2) :
    F.switch ≤ ((left I J).focus F).switch + ((right I J).focus F).switch := by
  rw [Score.switch_eq_moved2, switch_emb _ (left I J), switch_emb _ (right I J)]
  apply le_of_eq_of_le _ (Score.moved2_mul (hf.replicate _) _ _)
  rw [MatIso.mul_def, ← MatIso.ofEquiv_trans]
  rfl

/-- Externalize a gate on two registers: after focusing on the second,
the first can be supplied afresh at a cost controlled by its switch. -/
theorem externalize [Nonempty I] [Nonempty J]
    {F : Score (Sb (copies (I × J) E))} (hf : F.L2)
    (P : MatIso (I × J) (I × J)) :
    (((right I J).focus F).replicate I).moved2 P ≤
      F.moved2 P + 2 * ((left I J).focus F).switch := by
  let e := (whole I).swap (left I J)
  have h : (whole I).prod (right I J) =
      (right _ (I × J)).trans (ofEquiv e.symm) := rfl
  rw [switch_emb _ (whole I), moved2_repl_focus, h, mat_trans, mat_ofEquiv,
    Equiv.symm_symm, MatIso.pull_eq, MatIso.ofEquiv_symm, Score.moved2_iso]
  let g := MatIso.ofEquiv e
  have i := hf.replicate I
  have z := (abs_le.mp (Score.abs_moved2_sub i (i.act g) ((right I _).mat P))).1
  rw [mat_right, Score.moved2_replicate] at z
  rw [mat_right]
  unfold Score.moved2 at *
  linarith only [z]

end OAI.NumberTheory.Langlands.ArrayLens

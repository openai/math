module

public import OAI.NumberTheory.Langlands.FB.FBTensor
public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.OfCategory
import OAI.CategoryTheory.Langlands.TailTensorExact

import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Window cylinders -/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands
open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C]

section
variable {X Y : C} (A : FB C) {d : ℝ}

theorem tensor_win_sub_ker (f : Mor X Y) (hy : Killed d Y) :
    (tRight (win d A)).sub f.ker = ((tRight (win d A)).map f).ker := by
  have hf := monic_tensor_win A hy (f.quotKerIsoRange.hom_monic.seq f.range.incl_monic)
  rw [(tRight_rightExact _).sub_eq_ker_proj]
  change ((tRight _).map _).Monic at hf
  rw [← hf.ker_seq, ← AF.map_seq, ← Mor.seq_assoc]
  simp

theorem tensor_win_sub_pull (f : Mor X Y) (hy : Killed d Y) (S : Sb Y) :
    (tRight (win d A)).sub (f.pull S) =
      ((tRight (win d A)).map f).pull ((tRight (win d A)).sub S) := by
  rw [← S.ker_proj, ← Mor.ker_seq, tensor_win_sub_ker A _ (hy.epic S.proj_epic),
    tensor_win_sub_ker A _ (hy.epic S.proj_epic), AF.map_seq, Mor.ker_seq]


theorem tensor_win_sub_inf (hy : Killed d Y) (S T : Sb Y) :
    (tRight (win d A)).sub (S ⊓ T) =
      (tRight (win d A)).sub S ⊓ (tRight (win d A)).sub T := by
  rw [← T.range_incl, ← Mor.push_pull,(tRight_rightExact _).sub_push,
    tensor_win_sub_pull A _ hy,Mor.push_pull,(tRight_rightExact _).sub_range]

theorem push_winTail (d : ℝ) (S : Sb X) :
    (winTail d X).push S = S.tensor ⊤ := by
  rw [Sb.tensor_top]
  conv_lhs =>
    rw [← S.range_incl, ← Mor.range_seq, winTail_nat,(winTail_epi _ _).range_seq]
  rfl

end

variable (C)

/-- The predicate system of a window carries tensor cylinders. -/
@[instance_reducible] def winTensorPP (d : ℝ) :
    TensorPP (win (C := C) d).pp.toRawPP where
  cyl Y _ S := Sb.tensor S ⊤
  cyl_top Y := Sb.top_tensor_top _ (win d Y)
  cyl_bot Y := Sb.bot_tensor _ _
  cyl_sup Y _ S T := Sb.sup_tensor S T (⊤ : Sb (win d Y))
  cyl_inf Y X S T := by
    erw [Sb.tensor_top,Sb.tensor_top,Sb.tensor_top]
    exact tensor_win_sub_inf Y (killed_win d X) S T
  cyl_map Y _ _ f S := by
    erw [Sb.tensor_top,Sb.tensor_top]
    exact (tRight_rightExact (win d Y)).sub_push ((win d).map f) S
  cyl_pre Y _ _ f S := by
    erw [Sb.tensor_top,Sb.tensor_top]
    exact tensor_win_sub_pull Y ((win d).map f) (killed_win d _) S
  cyl_nat {X Y Y'} g S := by
    change (win d X ◁ₐ (win d).map g).push ((S : Sb _).tensor ⊤) ≤
      Sb.tensor S (⊤ : Sb (win d Y'))
    rw [Sb.push_tensor,Mor.aid_push]
    exact Sb.tensor_mono le_rfl le_top
  cyl_assoc {X} S Y Z := by
    have h := Sb.assoc_push_tensor (S : Sb (win d X))
      (⊤ : Sb (win d Y)) (⊤ : Sb (win d Z))
    rw [Sb.top_tensor_top] at h
    exact h
  cyl_unit {X} S := by
    change ((win d).map (tRUnit X).hom).push (Sb.tensor S _) = _
    erw [← push_winTail d, ← FB.win_tRUnit_inv, ← Mor.seq_push, ← AF.map_seq]
    simp

variable {C} {X : C} (B : FB C) {d : ℝ}

theorem winTensorPP_cyl {A : FB C} (S : Sb (win d A)) :
    (winTensorPP C d).cyl B (X := A) S = S.tensor ⊤ := rfl

theorem winTensorPP_lcyl {A : FB C} (S : Sb (win d A)) :
    (winTensorPP C d).lcyl B (Y := A) S = (⊤ : Sb (win d B)).tensor S :=
  Sb.braid_push_tensor S (⊤ : Sb (win d B))

theorem evsb_tensor_win (e : Eval C) (hx : Killed d X) (S : Sb X) :
    (evlen e).sb (S.tensor (⊤ : Sb (win d B))) =
      (evlen e).sb S * evlen e (win 1 B) := by
  rw [Sb.tensor_top]
  exact ((evlen e).rk_monic (monic_tensor_win B hx S.incl_monic)).trans
    (evlen_tensor_win _ (hx.monic S.incl_monic) _)

theorem evsb_win_tensor (e : Eval C) (hx : Killed d X) (S : Sb X) :
    (evlen e).sb ((⊤ : Sb (win d B)).tensor S) =
      evlen e (win 1 B) * (evlen e).sb S := by
  rw [Sb.top_tensor]
  exact ((evlen e).rk_monic (monic_win_tensor B hx S.incl_monic)).trans
    (evlen_win_tensor _ _ (hx.monic S.incl_monic))

open MeasureTheory

theorem sb_tensor_win {k : ℝ} (hk : ∀ e, evlen e (win 1 B) = k)
    (hx : Killed d X) (S : Sb X) :
    (len C).sb (S.tensor (⊤ : Sb (win d B))) = (len C).sb S * k := by
  unfold Length.sb
  rw [← integral_evlen, ← integral_evlen, ← integral_mul_const]
  congr 1
  funext e
  simpa only [hk, Length.sb] using evsb_tensor_win B e hx S

theorem sb_win_tensor {k : ℝ} (hk : ∀ e, evlen e (win 1 B) = k)
    (hx : Killed d X) (S : Sb X) :
    (len C).sb ((⊤ : Sb (win d B)).tensor S) = k * (len C).sb S := by
  unfold Length.sb
  rw [← integral_evlen, ← integral_evlen, ← integral_const_mul]
  congr 1
  funext e
  simpa only [hk, Length.sb] using evsb_win_tensor B e hx S

end OAI.CategoryTheory.Langlands

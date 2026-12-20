module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Ten
public import OAI.NumberTheory.BSD.RADCOM.Cat.StrictZero
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-! # Colors of products and functor images -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob

variable {C D : Sheet} [C.Tensor] [C.Tag]
variable {X : C.Ob} {s : Set ℝ}

namespace Ob

theorem tag_eq_zero [C.Ab] [C.StrictZero] (r : ℝ) : X.tag r = 0 ↔ X = 0 := by
  have h := (iso_enter X r).mono.src_full_eq_bot
  rwa [(iso_enter X r).epi.im, src_enter, tgt_enter, full_eq_bot, full_eq_bot, Iff.comm] at h

theorem tag_zero [C.Ab] [C.StrictZero] (r : ℝ) : tag (C := C) 0 r = 0 :=
  (tag_eq_zero _).mpr rfl

theorem Colors.pow (h : X.Colors s) (n : ℕ) : (X ^ n).Colors s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact .mul ih h

variable {ι : Type*} {A : ι → C.Ob} {t : Finset ι}

theorem colors_ten (h : ∀ i ∈ t, (A i).Colors s) : (t.ten A).Colors s :=
  Finset.ten_induction (fun x : C.Ob => x.Colors s) (fun _ _ => Colors.mul) (.one s) h

theorem colors_ten_union {f : ι → Set ℝ} (h : ∀ i ∈ t, (A i).Colors (f i)) :
    (t.ten A).Colors (⋃ i ∈ t, f i) :=
  colors_ten fun i hi => (h i hi).mono (Set.subset_biUnion_of_mem hi)

end Ob

theorem Map.colors_ob [D.Tensor] [D.Tag] [D.Ab] [D.StrictZero]
    (F : C.Map D) [F.Total] [F.Sym] [F.StrictTag] [F.StrictMul]
    (h : X.Colors s) : (F.ob X).Colors s := by
  induction h with
  | one => rw [F.ob_one]; exact .one _
  | of_zero =>
    rw [full_eq_bot.mp F.full_ob_zero]
    exact colors_zero _
  | tag _ hr =>
    rw [F.ob_tag (F.dom_all _)]
    exact .tag _ hr
  | mul _ _ ih ig =>
    rw [F.ob_mul (F.dom_all _) (F.dom_all _)]
    exact .mul ih ig

end OAI.NumberTheory.BSD.RADCOM.Sheet

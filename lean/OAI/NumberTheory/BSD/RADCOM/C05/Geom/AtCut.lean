module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SheetFlag
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Push

/-!
# Convenience lemmas for flags on sheet cuts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Length] [C.Complete] {U : C.Cut} {X : C.Ob}

theorem Cut.rate_flag (U : C.Cut) : rate U.Flag = len U := rate_F (Set.Iic U)

theorem Ob.rate_flag (X : C.Ob) : rate X.Flag = X.rk := X.full.rate_flag

theorem atCut_zero (t : ℝ) : (0 : U.Flag).atCut t = if t ≤ 0 then U else ⊥ := by
  rw [F.atCut, cut_zero]; split <;> rfl

theorem atCut_anchor (a t : ℝ) :
    (anchor a : U.Flag).atCut t = if t ≤ a then U else ⊥ := by
  rw [F.atCut, cut_anchor]; split <;> rfl

theorem atCut_indic (A : Set.Iic U) (t : ℝ) :
    (indic A).atCut t = if t ≤ 0 then U else if t ≤ 1 then (A : C.Cut) else ⊥ := by
  rw [F.atCut, indic, cut_ind]
  split
  · rfl
  · split <;> rfl

theorem atCut_shift (x : U.Flag) (s t : ℝ) :
    (shift x s).atCut t = x.atCut (t - s) :=
  congrArg Subtype.val (cut_shift ..)

theorem atCut_clip (x : U.Flag) (a b t : ℝ) :
    (clip x a b).atCut t = if t ≤ a then U else if t ≤ b then x.atCut t else ⊥ := by
  rw [F.atCut, cut_clip]
  split
  · rfl
  · split <;> rfl

theorem atCut_dil {a : ℝ} (ha : 0 < a) (x : U.Flag) (t : ℝ) :
    (dil a x).atCut t = x.atCut (t / a) :=
  congrArg Subtype.val (cut_dil ha ..)

theorem atCut_inf (x y : U.Flag) (t : ℝ) :
    (x ⊓ y).atCut t = x.atCut t ⊓ y.atCut t :=
  congrArg Subtype.val (cut_inf x y t)

theorem atCut_sup (x y : U.Flag) (t : ℝ) :
    (x ⊔ y).atCut t = x.atCut t ⊔ y.atCut t :=
  congrArg Subtype.val (cut_sup x y t)

theorem Cut.ofCuts_eq {g : ℝ → C.Cut} {x : U.Flag} (h : ∀ t, g t = x.atCut t) :
    U.ofCuts g = x := by
  rw [funext h, ofCuts_atCut]

theorem Ob.ofCuts_eq {g : ℝ → C.Cut} {x : X.Flag} (h : ∀ t, g t = x.atCut t) :
    X.ofCuts g = x := Cut.ofCuts_eq h

theorem simple_iff_atCut {x : U.Flag} :
    Simple x ↔ (Set.range x.atCut).Finite := by
  have h : Set.range x.atCut = Subtype.val '' (Set.range (cut x) : Set (Set.Iic U)) :=
    Set.range_comp _ _
  rw [h, Set.finite_image_iff Subtype.val_injective.injOn]
  rfl

theorem atCut_pushF {M : Type*} [RankLat M] {f : M → Set.Iic U} {c : ℝ}
    (h : Push c f) (x : F M) (t : ℝ) :
    (pushF f x).atCut t = f (cut x t) :=
  congrArg Subtype.val (h.cut_pushF x t)

end OAI.NumberTheory.BSD.RADCOM.Sheet

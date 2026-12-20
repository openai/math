module

public import OAI.NumberTheory.BSD.Cat.Opp.Blocks
public import OAI.NumberTheory.HeckeWeil.G.Testable
public import OAI.NumberTheory.HeckeWeil.G.Trim
public import OAI.NumberTheory.BSD.C02.Cuts

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.HeckeWeil.G

open AR BSD.C02 BSD.C02.Win

variable {P : Type} {ν : P → ℝ}

namespace Bare

variable (S : Bare ν) [Windowed S]

@[implicit_reducible] def rev : Bare ν where
  F := S.F
  pos := S.pos
  X := S.X.rev
  Y v := (S.Y v).rev
  R v := S.R v
  solar {_} v := {
    toIsSolar := (S.solar v).toIsSolar
    shift x t := (S.solar v).shift x (-t)
  }
  R_act := S.R_act
  R_ten := S.R_ten
  R_stack := S.R_stack
  R_mix v I g := S.R_mix v I (contra I g)

instance : Windowed S.rev where
  generic := inferInstanceAs (Windows S.X.rev)
  loc v := inferInstanceAs (Windows (S.Y v).rev)

lemma rev_testable {A : S.F} {x : S.X A} (hx : S.Testable x) :
    S.rev.Testable (S.X.mirror x) := by
  induction hx with
  | anchor A t =>
    rw [S.X.mirror_anchor]
    exact .anchor ..
  | act g _ h => exact .act (S := S.rev) g h
  | ten _ _ h k => exact .ten h k
  | stack I _ h => exact .stack I h
  | mix I g _ h =>
    rw [← contra_contra I g, S.X.mirror_mix]
    exact .mix I _ h

lemma of_rev_testable {A : S.rev.F} {x : S.rev.X A} (hx : S.rev.Testable x) :
    S.Testable (S.X.mirror.symm x) := by
  induction hx with
  | anchor A t => exact .anchor (S := S) A (-t)
  | act g _ h => exact .act (S := S) g h
  | ten _ _ h k => exact .ten h k
  | stack I _ h => exact .stack I h
  | mix I g _ h => exact .mix I (contra I g) h

lemma rev_test {A : S.F} (x : S.X A) (z) :
    S.rev.tests.test (S.X.mirror x) (fun v => (S.Y v).mirror (z v)) ↔ S.tests.test x z :=
  and_congr ⟨of_rev_testable S, rev_testable S⟩ Iff.rfl

end Bare

namespace Stage

variable (S : Stage ν) [Windowed S.toBare]

/-- The stage with opposite orientation, preserving metric data/height. -/
@[implicit_reducible] def rev : Stage ν where
  toBare := S.toBare.rev
  h := S.h
  isHeight := {
    arith {A} := {
      weights := (S.arith (A := A)).weights
      solar := S.toBare.rev.solar
      nonneg := S.arith.nonneg
      anchor t := S.arith.anchor (-t)
      homog := S.arith.homog
      lsc := S.arith.lsc
      aug_convex := S.arith.aug_convex
      mono i _ _ h := S.arith.mono i h
      aug_submod s z x y := by
        rw [add_comm]
        exact (S.arith (A := A)).aug_submod s z x y
    }
    h_act := S.isHeight.h_act
    h_ten := S.isHeight.h_ten
    h_stack := S.isHeight.h_stack
    h_mix I g := S.isHeight.h_mix I (contra I g)
  }

instance : Windowed S.rev.toBare := inferInstanceAs (Windowed S.toBare.rev)

lemma trimmed_rev (ht : S.Trimmed) : S.rev.Trimmed := ht

lemma robust_rev (hr : Robust S) : Robust S.rev := hr

lemma witnessed_rev (hw : Witnessed S.tests S.h) : Witnessed S.rev.tests S.rev.h where
  lower := by
    intro A x s hs m z ht
    exact hw.lower (A := A) x hs ⟨S.of_rev_testable ht.1, ht.2⟩
  witness := by
    intro A x a ha
    obtain ⟨n, hn, B, y, s, hs, m, z, ht, k⟩ := hw.witness (A := A) x a ha
    exact ⟨n, hn, B, y, s, hs, m, z, (S.rev_test ..).mpr ht, k⟩

variable {A B : S.F}

/-- Generic points mirror. Definitional identity underlying. -/
def revX : S.X A ≃ S.rev.X A := S.X.mirror

lemma len_revX (x : S.X A) : len (S.revX x) = -len x := rfl

lemma h_revX (x : S.X A) : S.rev.h (S.revX x) = S.h x := rfl

/-- Local points mirror. -/
def revY (v : P) : S.Y v A ≃ S.rev.Y v A := (S.Y v).mirror

lemma len_revY (v : P) (x : S.Y v A) : len (S.revY v x) = -len x := rfl

lemma revY_le (v : P) (x y : S.Y v A) : S.revY v x ≤ S.revY v y ↔ y ≤ x := Iff.rfl

lemma revY_inf (v : P) (x y : S.Y v A) :
    S.revY v (x ⊓ y) = S.revY v x ⊔ S.revY v y := rfl

lemma revY_sup (v : P) (x y : S.Y v A) :
    S.revY v (x ⊔ y) = S.revY v x ⊓ S.revY v y := rfl

lemma revY_R (v : P) (x : S.X A) :
    S.revY v (S.R v x) = S.rev.R v (S.revX x) := rfl

/-! ## Cuts -/

open OrderDual

lemma isInd_revX (x : S.X A) : IsInd (shift (S.revX x) 1) ↔ IsInd x := by
  rw [IsInd, le_shift_iff, anchor, shift_le_shift_iff, IsInd,
    len_shift, size_sq_shift, len_revX]
  change (x ≤ shift 0 (- -1) ∧ 0 ≤ x ∧
    size x ^ 2 + _ + _ = _) ↔ _
  rw [neg_neg, and_left_comm]
  refine and_congr_right' (and_congr_right' ?_)
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- Reverse the cut represented by an indicator. The complementary
indicator is the mirror with scores raised by one. -/
def revObj (A : S.F) : (Obj (S.X A))ᵒᵈ ≃o Obj (S.rev.X A) where
  toFun u := ⟨_, (S.isInd_revX (ind (ofDual u))).mpr (ofDual u).good⟩
  invFun v := toDual ⟨S.revX.symm (shift (ind v) (-1)), by
    rw [← isInd_revX, Equiv.apply_symm_apply, shift_shift, neg_add_cancel, shift_zero]
    exact v.good⟩
  left_inv u := by
    apply ofDual.injective
    apply ind_inj.mp
    change S.revX.symm (shift (shift (S.revX _) _) _) = _
    rw [shift_shift, add_neg_cancel, shift_zero, Equiv.symm_apply_apply]
  right_inv v := by
    refine (ind_inj (V := v)).mp ?_
    change shift (S.revX (S.revX.symm (shift _ _))) _ = _
    rw [Equiv.apply_symm_apply, shift_shift, neg_add_cancel, shift_zero]
  map_rel_iff' := by
    intro x y
    rw [← ind_le_ind_iff]
    change shift (S.revX _) _ ≤ shift (S.revX _) _ ↔ _
    rw [shift_le_shift_iff]
    exact ind_le_ind_iff (U := ofDual y)

lemma ind_revObj (u : Obj (S.X A)) :
    ind (S.revObj A (toDual u)) = shift (S.revX (ind u)) 1 := rfl

lemma len_revObj (u : Obj (S.X A)) :
    len (S.revObj A (toDual u)) = 1 - len u := by
  rw [← len_ind, ind_revObj, len_shift, len_revX, len_ind, Lat.rate_one]
  ring

lemma h_revObj (u : Obj (S.X A)) :
    S.rev.h (ind (S.revObj A (toDual u))) = S.h (ind u) := by
  rw [ind_revObj, h_shift, h_revX]

lemma spec_revObj (v : P) {d : ℝ} (hd : 0 ≤ d) (u : Obj (S.X A)) :
    S.rev.R v (dil d (ind (S.revObj A (toDual u)))) =
    shift (S.revY v (S.R v (dil d (ind u)))) d := by
  rw [ind_revObj, dil_shift hd, mul_one, Bare.R_shift]
  rfl

lemma overlap_revObj (v : P) {d : ℝ} (hd : 0 ≤ d) (u w : Obj (S.X A)) :
    d - len (S.rev.R v (dil d (ind (S.revObj A (toDual u)))) ⊔
             S.rev.R v (dil d (ind (S.revObj A (toDual w))))) =
    len (S.R v (dil d (ind u)) ⊓ S.R v (dil d (ind w))) := by
  rw [spec_revObj _ _ hd, spec_revObj _ _ hd, ← shift_sup, ← revY_inf,
    len_shift, len_revY, Lat.rate_one]
  ring

lemma revObj_act (g : A ⟶ᵍ B) (u : Obj (S.X A)) :
    S.revObj _ (toDual (objAct g u)) = objAct g (S.revObj _ (toDual u)) := by
  apply ind_inj.mp
  rw [ind_revObj, ind_objAct, ind_objAct, ind_revObj, Lat.act_shift]
  rfl

lemma revObj_cylR (u : Obj (S.X A)) (B : S.F) :
    S.revObj _ (toDual (cylR u B)) = cylR (S.revObj _ (toDual u)) B := by
  apply ind_inj.mp
  rw [ind_revObj, ind_cylR, ind_cylR, ind_revObj, Lat.shift_ten]
  rfl

lemma revObj_cylL (A : S.F) (v : Obj (S.X B)) :
    S.revObj _ (toDual (cylL A v)) = cylL A (S.revObj _ (toDual v)) := by
  apply ind_inj.mp
  rw [ind_revObj, ind_cylL, ind_cylL, ind_revObj, ten_shift]
  rfl

lemma revObj_stack (I : Slots) (x : I → Obj (S.X A)) :
    S.revObj _ (toDual (objStack I x)) = objStack I (fun i => S.revObj _ (toDual (x i))) := by
  apply ind_inj.mp
  rw [ind_revObj, ind_objStack, ind_objStack]
  simp only [ind_revObj]
  rw [Blocks.stack_shift]
  rfl

lemma revObj_mix (I : Slots) (g : I.GLQ) (x : Obj (S.X (S.F.copy I ▣ A))) :
    S.revObj _ (toDual (objMix I g x)) = objMix I (contra I g) (S.revObj _ (toDual x)) := by
  apply ind_inj.mp
  rw [ind_revObj, ind_objMix, ind_objMix, ind_revObj, Blocks.mix_shift]
  conv => lhs; rw [← contra_contra I g]
  rfl

end Stage

end OAI.NumberTheory.HeckeWeil.G

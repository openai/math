module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Rev
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Duality
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Defs
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Shear
import OAI.NumberTheory.HeckeWeil.G.Mix
import OAI.NumberTheory.HeckeWeil.AR.WBT

/-!
# Reversal through metric windows

`Web.rev` with copy action by contragredient, preserving windows
and the corner condition. In particular we derive full Blocks on
the reversed web assuming the window condition.

Patterned on `OAI.NumberTheory.HeckeWeil.G.Scaled`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G
open AR

variable {F : Frame} {W : Web F} {A B : F}

/-- Reversed-order web. -/
@[instance_reducible] def Web.rev (W : Web F) : Web F where
  Pt A := Rev (W A)
  act g x := ⟨g ▷ᵍ x.val⟩
  ten x y := ⟨x.val ⊗ᵍ y.val⟩
  act_id x := Rev.ext (W.act_id x.val)
  act_seq g h x := Rev.ext (W.act_seq g h x.val)
  act_par g h x y := Rev.ext (W.act_par g h x.val y.val)
  act_swap x y := Rev.ext (W.act_swap x.val y.val)
  act_assoc x y z := Rev.ext (W.act_assoc x.val y.val z.val)
  act_unitor x := Rev.ext (W.act_unitor x.val)
  act_zero g := Rev.ext (W.act_zero g)
  dist_act g x y := W.dist_act g x.val y.val
  ten_zero A B := Rev.ext (W.ten_zero A B)
  dist_ten_r x y z := W.dist_ten_r x.val y.val z.val

def revPt (x : W A) : W.rev A := ⟨x⟩

namespace Reversed

lemma val_revPt (x : W A) : (revPt x).val = x := rfl

lemma val_act (g : A ⟶ᵍ B) (x : W.rev A) :
    (g ▷ᵍ x).val = g ▷ᵍ x.val := rfl

lemma val_ten (x : W.rev A) (y : W.rev B) :
    (x ⊗ᵍ y).val = x.val ⊗ᵍ y.val := rfl

lemma val_zero : (0 : W.rev A).val = 0 := rfl

lemma dist_eq (x y : W.rev A) : dist x y = dist x.val y.val := rfl
lemma size_eq (x : W.rev A) : size x = size x.val := rfl

lemma center (x : W.rev A) : Center x ↔ Center x.val := Iff.rfl

instance [CompleteCat W] : CompleteCat W.rev where
  comparison A := inferInstanceAs (OAI.NumberTheory.Transcendence.Schanuel.CAT.Space (Rev (W A)))
  complete A := inferInstanceAs (CompleteSpace (Rev (W A)))

section
variable [Lat W]

instance : Lat W.rev where
  kit A := LatKit.of (Rev (W A))
  rate_one A := Lat.rate_one (W := W) A
  act_inf g x y := Rev.ext (Lat.act_sup g x.val y.val)
  act_shift g x s := Rev.ext (Lat.act_shift g x.val (-s))
  inf_ten x y z := Rev.ext (Lat.sup_ten x.val y.val z.val)
  sup_ten x y z := Rev.ext (Lat.inf_ten x.val y.val z.val)
  shift_ten x s y := Rev.ext (Lat.shift_ten x.val (-s) y.val)

lemma le_iff {x y : W.rev A} : x ≤ y ↔ y.val ≤ x.val := .rfl

lemma len_eq (x : W.rev A) : len x = -len x.val := rfl

lemma gap_eq (x y : W.rev A) : gap x y = gap y.val x.val := Rev.gap_eq ..

lemma val_shift (x : W.rev A) (t) : (shift x t).val = shift x.val (-t) := rfl
lemma val_anchor (t) : (anchor t : W.rev A).val = anchor (-t) := rfl
lemma val_inf (x y : W.rev A) : (x ⊓ y).val = x.val ⊔ y.val := rfl
lemma val_sup (x y : W.rev A) : (x ⊔ y).val = x.val ⊓ y.val := rfl

instance [TrivialCenter W] : TrivialCenter W.rev where
  center x h := (center x).mpr (TrivialCenter.center _ (neg_eq_zero.mp h))

instance [AllTight W] : AllTight W.rev where
  tight x := Rev.tight_iff.mpr (AllTight.tight x.val)

instance [Conic W] : Conic W.rev where
  cone A := ConeKit.of (Rev (W A))

lemma val_dil [Conic W] (x : W.rev A) (t) : (dil t x).val = dil t x.val := rfl
end

variable [Copies F]

section
variable [BlockData W]

instance : BlockData W.rev where
  stack I _ x := ⟨stack I fun i => (x i).val⟩
  mix I _ g x := ⟨mix I (I.dual g) x.val⟩

lemma val_stack (I : Slots) (x : I → W.rev A) :
    (stack I x).val = stack I (fun i => (x i).val) := rfl

lemma val_mix (I : Slots) (g : I.GLQ) (x : W.rev (F.copy I ▣ A)) :
    (mix I g x).val = mix I (I.dual g) x.val := rfl

lemma val_pairStack (x y : W.rev A) :
    (x ⊕ᵍ y).val = (x.val ⊕ᵍ y.val) := by
  unfold pairStack
  rw [val_stack]
  congr 1
  funext i
  cases i <;> rfl

lemma val_stack_only (I : Slots) (i : I) (x u : W.rev A) :
    (stack I (I.only i x u)).val = stack I (I.only i x.val u.val) := by
  rw [val_stack]
  congr 1
  funext j
  unfold Slots.only
  split <;> rfl

end
end Reversed

namespace Web

open Reversed OAI.NumberTheory.BSD.RADCOM.C02

variable [Copies F] [Lat W]

theorem Windows.rev [BlockData W] (h : W.Windows) : W.rev.Windows := by
  intro A a b hab
  exact Cell.Win.of_dual (d := W.cell A) (fun _ x => x.val) (h b.val a.val (le_iff.mp hab))
    (fun _ => Rev.val_injective)
    (fun _ => val_inf)
    (fun _ => val_sup)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
    val_mix

variable [Blocks W]

private lemma rev_baseData : W.rev.BaseData :=
  W.rev.baseData_of
    (fun I J _ e x => Rev.ext (Blocks.perm_stack I J e (fun i => (x i).val)))
    (fun I J _ x => Rev.ext (Blocks.fuse_stack I J (fun i j => (x i j).val)))
    (fun I _ x y => Rev.ext (Blocks.stack_sup I (fun i => (x i).val) (fun i => (y i).val)))
    (fun I _ x y => Rev.ext (Blocks.stack_inf I (fun i => (x i).val) (fun i => (y i).val)))

/-- Blocks for reversal. -/
abbrev revBlocks (w : W.Windows) : Blocks W.rev where
  stack_inf I _ x y := Rev.ext (Blocks.stack_sup I (fun i => (x i).val) (fun i => (y i).val))
  stack_sup I _ x y := Rev.ext (Blocks.stack_inf I (fun i => (x i).val) (fun i => (y i).val))
  stack_shift I _ x s := Rev.ext (Blocks.stack_shift I (fun i => (x i).val) (-s))
  dist_stack I _ x y := Blocks.dist_stack I (fun i => (x i).val) (fun i => (y i).val)
  stack_const I _ x := Rev.ext (Blocks.stack_const I x.val)
  stack_ten I _ _ x y := Rev.ext (Blocks.stack_ten I (fun i => (x i).val) y.val)
  ctrl_stack I _ _ g x := Rev.ext (Blocks.ctrl_stack I g (fun i => (x i).val))
  perm_stack I J _ e x := Rev.ext (Blocks.perm_stack I J e (fun i => (x i).val))
  fuse_stack I J _ x := Rev.ext (Blocks.fuse_stack I J (fun i j => (x i j).val))
  mix_id I _ x := by
    apply Rev.ext
    rw [val_mix, Slots.dual_refl, Blocks.mix_id]
  mix_trans I _ g h x := by
    apply Rev.ext
    rw [val_mix, Slots.dual_trans, Blocks.mix_trans, val_mix, val_mix]
  mix_inf I _ g x y := by exact Rev.ext (mix_sup I (I.dual g) x.val y.val)
  mix_shift I _ g x s := Rev.ext (Blocks.mix_shift I (I.dual g) x.val (-s))
  dist_mix I _ g x y := Blocks.dist_mix I (I.dual g) x.val y.val
  mix_act I _ _ g e x := Rev.ext (Blocks.mix_act I (I.dual g) e x.val)
  mix_ten I _ _ g x y := Rev.ext (Blocks.mix_ten I (I.dual g) x.val y.val)
  mix_const I _ g x := Rev.ext (Blocks.mix_const I (I.dual g) x.val)
  mix_only := by exact Windows.mix_only w.rev rev_baseData
  shear_elim := by exact Windows.shear_elim w.rev rev_baseData

/-- The cocorner property follows from corner by modularity. -/
theorem Corner.dual (c : W.Corner) {a b : ℝ} (hab : a ≤ b)
    (I : Slots) (i : I) (x : W (F.copy I ▣ A))
    (hl : stack I (I.only i (anchor a) (anchor b)) ≤ x) (hu : x ≤ anchor b) :
    ∃ y : W A, anchor a ≤ y ∧ y ≤ anchor b ∧ x = stack I (I.only i y (anchor b)) := by
  let p := I.only i (anchor b : W A) (anchor a)
  let q := I.only i (anchor a : W A) (anchor b)
  have ab : (anchor a : W A) ≤ anchor b := anchor_mono hab
  have aux (y : W A) (hy : anchor a ≤ y) :
      stack I (I.only i y (anchor a)) ⊔ stack I q = stack I (I.only i y (anchor b)) := by
    rw [← Blocks.stack_sup]
    congr 1
    funext j
    unfold q Slots.only
    split
    · exact sup_eq_left.mpr hy
    · exact sup_eq_right.mpr ab
  have hpq : stack I p ⊔ stack I q = anchor b := by
    unfold p
    rw [aux _ ab, ← stack_anchor I (W := W) (A := A) b]
    congr 1
    funext
    exact ite_self ..
  have ha : anchor a ≤ x ⊓ stack I p := by
    rw [← stack_anchor I (W := W) (A := A) a]
    apply le_inf
    · apply le_trans _ hl
      apply stack_mono
      intro j; unfold Slots.only; split <;> first | exact le_rfl | exact ab
    · apply stack_mono
      intro j; unfold p Slots.only; split <;> first | exact le_rfl | exact ab
  obtain ⟨y, ay, yb, e⟩ := c hab I i _ ha inf_le_right
  refine ⟨y, ay, yb, ?_⟩
  change stack I q ≤ x at hl
  rw [← aux y ay, ← e, inf_sup_assoc_of_le _ hl, hpq, inf_eq_left.mpr hu]

theorem Corner.rev (c : W.Corner) : W.rev.Corner := by
  intro A a b hab I i x hl hu
  rw [le_iff, val_stack_only] at hu
  obtain ⟨y, hy, hy', e⟩ := c.dual (neg_le_neg hab) I i x.val hu hl
  refine ⟨revPt y, hy', hy, Rev.ext ?_⟩
  rw [val_stack_only]
  exact e

end Web
end OAI.NumberTheory.HeckeWeil.G

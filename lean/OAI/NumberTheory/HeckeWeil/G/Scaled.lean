module
public import OAI.NumberTheory.HeckeWeil.G.Beam
public import OAI.NumberTheory.HeckeWeil.AR.Rescale

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Changing units -/

open OAI.NumberTheory.HeckeWeil.AR AR.Rescale

variable {F : Frame} {W : Web F} {A B : F} {c : ℝ}

/-- Web under a uniform change of units. -/
@[implicit_reducible] def Web.scaled (W : Web F) (c : ℝ) : Web F where
  Pt A := Rescale c (W A)
  act g x := rescale _ (g ▷ᵍ x.val)
  ten x y := rescale _ (x.val ⊗ᵍ y.val)
  act_id x := Rescale.ext (W.act_id x.val)
  act_seq g h x := Rescale.ext (W.act_seq g h x.val)
  act_par g h x y := Rescale.ext (W.act_par g h x.val y.val)
  act_swap x y := Rescale.ext (W.act_swap x.val y.val)
  act_assoc x y z := Rescale.ext (W.act_assoc x.val y.val z.val)
  act_unitor x := Rescale.ext (W.act_unitor x.val)
  act_zero g := Rescale.ext (W.act_zero g)
  dist_act g x y := congrArg (factor c * ·) (W.dist_act g x.val y.val)
  ten_zero A B := Rescale.ext (W.ten_zero A B)
  dist_ten_r x y z := congrArg (factor c * ·) (W.dist_ten_r x.val y.val z.val)

namespace Scaled

@[simp] lemma val_act (g : A ⟶ᵍ B) (x : W.scaled c A) :
    (g ▷ᵍ x).val = g ▷ᵍ x.val := rfl

@[simp] lemma val_ten (x : W.scaled c A) (y : W.scaled c B) :
    (x ⊗ᵍ y).val = x.val ⊗ᵍ y.val := rfl

lemma val_zero : (0 : W.scaled c A).val = 0 := rfl

lemma dist_eq (x y : W.scaled c A) : dist x y = factor c * dist x.val y.val := rfl
lemma size_eq (x : W.scaled c A) : size x = factor c * size x.val := rfl

lemma center (x : W.scaled c A) : Center x ↔ Center x.val := by
  unfold Center
  rw [size_eq, size_eq x, val_ten, mul_pow, mul_pow, mul_left_comm 2,
      mul_right_inj' (pow_ne_zero _ (factor_pos c).ne')]

instance [Curved W] : Curved (W.scaled c) where
  ambient A := by
    obtain ⟨X, cat, f, h⟩ := Curved.ambient (W := W) A
    exact ⟨Rescale c X, inferInstance, fun x => rescale _ (f x.val),
      Isometry.of_dist_eq fun x y => congrArg (factor c * ·) (h.dist_eq x.val y.val)⟩

instance [CompleteCat W] : CompleteCat (W.scaled c) where
  comparison A := inferInstanceAs (OAI.NumberTheory.Transcendence.Schanuel.CAT.Space (Rescale c (W A)))
  complete A := inferInstanceAs (CompleteSpace (Rescale c (W A)))

variable [Lat W]

instance : Lat (W.scaled c) where
  kit A := LatKit.of (Rescale c (W A))
  rate_one A := Lat.rate_one (W := W) A
  act_inf g x y := Rescale.ext (Lat.act_inf g x.val y.val)
  act_shift g x _ := Rescale.ext (Lat.act_shift g x.val _)
  inf_ten x y z := Rescale.ext (Lat.inf_ten x.val y.val z.val)
  sup_ten x y z := Rescale.ext (Lat.sup_ten x.val y.val z.val)
  shift_ten x _ y := Rescale.ext (Lat.shift_ten x.val _ y.val)

lemma len_eq (x : W.scaled c A) : len x = factor c * len x.val := rfl

lemma val_shift (x : W.scaled c A) (t) :
    (shift x t).val = shift x.val (t / factor c) := rfl
lemma val_anchor (t) : (anchor t : W.scaled c A).val = anchor (t / factor c) := rfl
lemma val_inf (x y : W.scaled c A) : (x ⊓ y).val = x.val ⊓ y.val := rfl
lemma val_sup (x y : W.scaled c A) : (x ⊔ y).val = x.val ⊔ y.val := rfl

instance [TrivialCenter W] : TrivialCenter (W.scaled c) where
  center _ h := (center _).mpr (TrivialCenter.center _ ((mul_eq_zero.mp h).resolve_left
    (factor_pos c).ne'))

instance [AllTight W] : AllTight (W.scaled c) where
  tight x := tight_iff.mpr (bt_tight x.val)

instance [Conic W] : Conic (W.scaled c) where
  cone A := ConeKit.of (Rescale c (W A))

lemma val_dil [Conic W] (x : W.scaled c A) (t) :
    (dil t x).val = dil t x.val := rfl

variable [Copies F] [Blocks W]

instance : BlockData (W.scaled c) where
  stack I _ x := rescale c (stack I fun i => (x i).val)
  mix I _ g x := rescale c (mix I g x.val)

@[simp] lemma val_stack (I : Slots) (x : I → W.scaled c A) :
    (stack I x).val = stack I (fun i => (x i).val) := rfl

@[simp] lemma val_mix (I : Slots) (g : I.GLQ) (x : W.scaled c (F.copy I ▣ A)) :
    (mix I g x).val = mix I g x.val := rfl

/-- The Bool stack initially uses pattern matching. -/
lemma val_pairStack (x y : W.scaled c A) :
    (x ⊕ᵍ y).val = (x.val ⊕ᵍ y.val) := by
  unfold pairStack
  rw [val_stack]
  congr 1
  funext i
  cases i <;> rfl

lemma val_stack_only (I : Slots) (i : I) (x u : W.scaled c A) :
    (stack I (I.only i x u)).val = stack I (I.only i x.val u.val) := by
  rw [val_stack]
  congr 1
  funext j
  unfold Slots.only
  split <;> rfl

instance : Blocks (W.scaled c) where
  stack_inf I _ x y := Rescale.ext (Blocks.stack_inf I (fun i => (x i).val) (fun i => (y i).val))
  stack_sup I _ x y := Rescale.ext (Blocks.stack_sup I (fun i => (x i).val) (fun i => (y i).val))
  stack_shift I _ x _ := Rescale.ext (Blocks.stack_shift I (fun i => (x i).val) _)
  dist_stack I _ x y := by
    simp only [dist_eq, val_stack, mul_pow, Blocks.dist_stack, ← Finset.mul_sum, mul_div_assoc]
  stack_const I _ x := Rescale.ext (Blocks.stack_const I x.val)
  stack_ten I _ _ x y := Rescale.ext (Blocks.stack_ten I (fun i => (x i).val) y.val)
  ctrl_stack I _ _ g x := Rescale.ext (Blocks.ctrl_stack I g (fun i => (x i).val))
  perm_stack I J _ e x := Rescale.ext (Blocks.perm_stack I J e (fun i => (x i).val))
  fuse_stack I J _ x := Rescale.ext (Blocks.fuse_stack I J (fun i j => (x i j).val))
  mix_id I _ x := Rescale.ext (Blocks.mix_id I x.val)
  mix_trans I _ g h x := Rescale.ext (Blocks.mix_trans I g h x.val)
  mix_inf I _ g x y := Rescale.ext (Blocks.mix_inf I g x.val y.val)
  mix_shift I _ g x _ := Rescale.ext (Blocks.mix_shift I g x.val _)
  dist_mix I _ g x y := congrArg (factor c * ·) (Blocks.dist_mix I g x.val y.val)
  mix_act I _ _ g e x := Rescale.ext (Blocks.mix_act I g e x.val)
  mix_ten I _ _ g x y := Rescale.ext (Blocks.mix_ten I g x.val y.val)
  mix_const I _ g x := Rescale.ext (Blocks.mix_const I g x.val)
  mix_only I _ g i j hg x u h := by
    apply Rescale.ext
    rw [val_mix, val_stack_only, val_stack_only]
    exact Blocks.mix_only I g i j hg x.val u.val h
  shear_elim x y u v h₁ h₂ h₃ h₄ := by
    have h := Blocks.shear_elim x.val y.val u.val v.val h₁ h₂ h₃ h₄
    constructor
    · apply Rescale.ext
      simpa only [val_inf, shear, val_mix, val_pairStack] using h.1
    · apply Rescale.ext
      simpa only [val_sup, shear, val_mix, val_pairStack] using h.2

end Scaled

/-- A point in the scaled web. -/
def scalePt (c : ℝ) (x : W A) : W.scaled c A := rescale _ x

@[simp] lemma val_scalePt (c : ℝ) (x : W A) : (scalePt c x).val = x := rfl

@[simp] lemma center_scalePt (c : ℝ) (x : W A) : Center (scalePt c x) ↔ Center x :=
  Scaled.center _

variable {P : Type} {ν : P → ℝ}

@[implicit_reducible] def Bare.scaled (S : Bare ν) (c : ℝ) : Bare ν where
  F := S.F
  pos := S.pos
  X := S.X.scaled c
  Y v := (S.Y v).scaled c
  R v x := scalePt c (S.R v x.val)
  solar v := {
    size x := congrArg (factor c * ·) (S.size_R v x.val)
    dist_le x y := mul_le_mul_of_nonneg_left ((S.solar v).dist_le x.val y.val) (factor_pos c).le
    shift x _ := Rescale.ext (S.R_shift v x.val _)
  }
  R_act v g x := Rescale.ext (S.R_act v g x.val)
  R_ten v x y := Rescale.ext (S.R_ten v x.val y.val)
  R_stack v I x := Rescale.ext (S.R_stack v I fun i => (x i).val)
  R_mix v I g x := Rescale.ext (S.R_mix v I g x.val)

end OAI.NumberTheory.HeckeWeil.G

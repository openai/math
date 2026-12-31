module

public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.AbelConcrete
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Opposite

/-!
# Endomorphism rings

Convention `f * g = g ≫ₐ f` (function / matrix multiplication order).
Actions on Hom on the left and right, and on elements on the left.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {X Y : C}

namespace Mor

instance : Ring (Mor X X) where
  toAddCommGroup := inferInstance
  one := aid X
  mul f g := g ≫ₐ f
  one_mul := seq_aid
  mul_one := aid_seq
  mul_assoc _ _ _ := (seq_assoc ..).symm
  mul_zero _ := zero_seq ..
  zero_mul _ := seq_zero ..
  left_distrib _ _ _ := add_seq ..
  right_distrib _ _ _ := seq_add ..
  natCast n := n • aid X
  natCast_zero := zero_nsmul _
  natCast_succ _ := succ_nsmul ..
  intCast n := n • aid X
  intCast_ofNat := natCast_zsmul _
  intCast_negSucc := by
    intro n
    change Int.negSucc n • aid X = -((n + 1) • aid X)
    rw [negSucc_zsmul]

theorem one_def : (1 : Mor X X) = aid X := rfl
theorem mul_def (f g : Mor X X) : f * g = g ≫ₐ f := rfl
theorem natCast_def (n : ℕ) : (n : Mor X X) = n • aid X := rfl
theorem intCast_def (n : ℤ) : (n : Mor X X) = n • aid X := rfl

theorem isUnit_iff (f : Mor X X) : IsUnit f ↔ f.IsIso := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.inv, u.inv_val, u.val_inv⟩
  · rintro ⟨g, h₁, h₂⟩
    exact ⟨⟨f, g, h₂, h₁⟩, rfl⟩

instance : Module (Mor Y Y) (Mor X Y) where
  smul f g := g ≫ₐ f
  mul_smul _ _ _ := (seq_assoc ..).symm
  one_smul := seq_aid
  smul_zero _ := zero_seq ..
  smul_add _ _ _ := add_seq ..
  add_smul _ _ _ := seq_add ..
  zero_smul _ := seq_zero ..

instance : Module (Mor X X)ᵐᵒᵖ (Mor X Y) where
  smul f g := f.unop ≫ₐ g
  mul_smul _ _ _ := seq_assoc ..
  one_smul := aid_seq
  smul_zero _ := seq_zero ..
  smul_add _ _ _ := seq_add ..
  add_smul _ _ _ := add_seq ..
  zero_smul _ := zero_seq ..

theorem end_smul (f : Mor Y Y) (g : Mor X Y) : f • g = g ≫ₐ f := rfl
theorem op_end_smul (f : (Mor X X)ᵐᵒᵖ) (g : Mor X Y) : f • g = f.unop ≫ₐ g := rfl

instance : SMulCommClass (Mor Y Y) (Mor X X)ᵐᵒᵖ (Mor X Y) where
  smul_comm _ _ _ := seq_assoc ..

end Mor

namespace AF

variable {D : Ac}

def endHom (F : AF C D) (X : C) : Mor X X →+* Mor (F X) (F X) where
  toFun := F.map
  map_zero' := F.map_zero ..
  map_one' := F.map_aid ..
  map_add' := F.map_add
  map_mul' _ _ := F.map_seq ..

@[simp] theorem endHom_apply (F : AF C D) (f : Mor X X) :
    F.endHom X f = F.map f := rfl

@[simp] theorem map_one (F : AF C D) (X : C) :
    F.map (1 : Mor X X) = 1 := F.map_aid ..

@[simp] theorem map_mul (F : AF C D) (f g : Mor X X) :
    F.map (f * g) = F.map f * F.map g := F.map_seq ..

end AF

instance (M : ModelA C) : Module (Mor X X) (M.El X) where
  smul f x := M.act f x
  mul_smul _ _ _ := M.act_seq ..
  one_smul := M.act_aid
  smul_zero f := (M.act f).map_zero
  smul_add f := (M.act f).map_add
  add_smul := M.act_add
  zero_smul x := by
    have h := M.act_add (0 : Mor X X) 0 x
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem ModelA.end_smul (M : ModelA C) (f : Mor X X) (x : M.El X) :
    f • x = M.act f x := rfl

variable [Abel C]

instance : Module (Mor X X) (El X) :=
  inferInstanceAs (Module (Mor X X) (Abel.model.El X))

theorem Mor.end_smul_el (f : Mor X X) (x : El X) : f • x = f x := rfl

@[simp] theorem Mor.mul_apply (f g : Mor X X) (x : El X) :
    (f * g) x = f (g x) := Mor.seq_apply ..

@[simp] theorem Mor.one_apply (x : El X) : (1 : Mor X X) x = x := Mor.aid_apply ..

end OAI.NumberTheory.Langlands

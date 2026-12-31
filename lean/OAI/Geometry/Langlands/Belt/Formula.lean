module

public import OAI.NumberTheory.Langlands.LForm.Chart.BoundedRays
public import OAI.NumberTheory.Langlands.CForm.Chip
import OAI.NumberTheory.Langlands.CForm.RayFormula
import OAI.NumberTheory.Langlands.CForm.RayRecovery

/-!
# Reading the velocity formulas on bounded lattices
-/

@[expose] public noncomputable section

namespace OAI.Geometry.Langlands.Belt

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac
open EBT Finish

universe u
variable [GenericKit.{u}] [VelocityKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q : FG C}


omit [GenericKit] [VelocityKit] in
private theorem pull_lub {α β ι : Type*} [Preorder α] [Preorder β]
    (p : α → β) (e : ∀ x y, p x ≤ p y ↔ x ≤ y)
    {s : Set ι} {x : ι → α} {a : α} {y : ι → β} {b : β}
    (h : IsLUB (y '' s) b) (ha : p a = b) (hx : ∀ i ∈ s, p (x i) = y i) :
    IsLUB (x '' s) a := by
  subst b
  constructor
  · rintro _ ⟨i,hi,rfl⟩
    exact (e _ _).mp (h.1 ⟨i,hi,(hx i hi).symm⟩)
  · intro m hm
    apply (e _ _).mp
    apply h.2
    rintro _ ⟨i,hi,rfl⟩
    rw [← hx i hi]
    exact (e _ _).mpr (hm ⟨i,hi,rfl⟩)

open CForm

variable {A : FB C}
private def ι := fun y : BL A ↦ ((LForm.baseChart A).embed y).val
local notation "X" => Finish.mk (LForm.base A)

omit [VelocityKit] in
private theorem order (x y : BL A) : ι x ≤ ι y ↔ x ≤ y := by
  exact EBT.Cell.val_le.trans (LForm.Chart.embed_le _)

omit [VelocityKit] in
private theorem term (a b : ℝ) (hab : a ≤ b) (U : Sb (gen C A)) :
    ι (shift (BL.ofSb (genRed (b-a) U)) b) = chip (eshift X a) U (b-a) := by
  unfold ι
  have e (z : BL A) : shift z b = shift z ((b-a)+a) := by rw [sub_add_cancel]
  rw [e]
  rw [← shift_shift, chip_eshift, chip_base U (sub_nonneg.mpr hab)]
  rw [LForm.Chart.embed_shift, EBT.Cell.val_shift, BL.shift_eq_move, LForm.Chart.val_embed]
  exact congrArg (fun x ↦ eshift (Finish.mk x) a) (LForm.reframe_refl _)

variable {f : ℝ → BL A} {F : Score2 (Sb (gen C A))}
variable (h : (LForm.baseChart A).HasVelocity f F) (z : f 0 = BL.base A)

include h z

private theorem at_time (t : ℝ) (ht : 0 ≤ t) : ι (f t) = advance X (F.scale t) := by
  unfold ι
  rw [h _ ht, z, LForm.velocity_ray_val, LForm.Chart.embed_base, EBT.Cell.val_zero]

/-- Each summand conventionally includes the floor lattice. -/
theorem formula {a b t : ℝ} (ab : a ≤ b) (hf : F.InRange a b) (ht : 0 ≤ t) :
    IsLUB ((fun s ↦ shift (BL.ofSb (genRed (t*s - t*a) (F.ge s))) (t*s)) '' Set.Icc a b)
      (f t) := by
  apply pull_lub ι order (ray_formula X ab hf ht) (at_time h z _ ht)
  exact fun _ hs ↦ term _ _ (mul_le_mul_of_nonneg_left hs.1 ht) _

theorem recovery (s : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    IsGLB ((fun t ↦
      (shift (f t) (-(t*s)) ⊓ BL.base A) ⊔ shift (BL.base A) (-d)) '' Set.Ici 0)
      (BL.ofSb (genRed d (F.ge s))) := by
  apply pull_lub (α := (BL A)ᵒᵈ) (β := (CForm (gen C A))ᵒᵈ)
    ι (fun x y ↦ order y x) (recover X F s hd)
  · have e := term (-d) 0 (neg_nonpos.mpr hd) (F.ge s)
    rw [show 0 - -d = d by abel, shift_zero] at e
    exact e
  · intro t ht
    have k := at_time h z t ht
    unfold ι at *
    rw [LForm.Chart.embed_sup, LForm.Chart.embed_inf, LForm.Chart.embed_shift,
      LForm.Chart.embed_shift, LForm.Chart.embed_base]
    rw [Cell.val_sup, Cell.val_inf, Cell.val_shift, Cell.val_shift, k]
    rfl

end OAI.Geometry.Langlands.Belt

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.StripTensor
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Window cylinders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Place

open CategoryTheory.Langlands

variable (v : R.Place)

theorem map_shift_tensor_hom (b : ℝ) (A B : R.Bundle) :
    ((A.tensor B).shift v b).map (A.tensor (B.shift v b))
      (tAssoc A.obj B.obj (v.line b)).hom = aid _ := by
  unfold Bundle.shift
  rw [Bundle.map_from_reframe]
  rw [show (tAssoc A.obj B.obj (v.line b)).hom =
    (tAssoc ..).hom ≫ₐ aid A.obj ⊗ₐ aid _ by simp]
  rw (transparency := .instances) [Bundle.map_seq _ (A.tensor (B.tensor (v.lineBundle b))),
    Bundle.map_tAssoc_hom, Bundle.map_tensor, Bundle.map_to_reframe,
    Bundle.map_aid, Bundle.map_aid, Mor.aid_seq, tAssoc_tRUnit, IsoA.inv_hom]
  rfl

theorem map_shift_tensor_inv (b : ℝ) (A B : R.Bundle) :
    (A.tensor (B.shift v b)).map ((A.tensor B).shift v b)
      (tAssoc A.obj B.obj (v.line b)).inv = aid _ :=
  Bundle.map_inv_of_hom ((A.tensor B).shift v b) (A.tensor (B.shift v b))
    (f := tAssoc ..) (g := .refl _) (v.map_shift_tensor_hom b A B)

theorem Lat.part_zero_tensor {v : R.Place} (A : R.Bundle) {B : R.Bundle} {y : v.Lat B}
    {b : ℝ} (hy : y ≤ v.scalarLat B b) :
    ((0 : v.Lat A).tensor y).part b =
      (tAssoc A.obj B.obj (v.line b)).inv.push ((tLeft A.obj).sub (y.part b)) := by
  have h := le_scalarLat_iff.mp hy
  have h' : A.form.tensor y.form ≤ (A.tensor (B.shift v b)).form := by
    rw [← Bundle.tensor_form]
    exact Form.tensor_mono le_rfl h
  have p := (A.tensor (B.shift v b)).push_shadow h' ((A.tensor B).shift v b) (.refl _) _
    (v.map_shift_tensor_inv b A B)
  rw [Form.reframe_refl, Bundle.shadow_tensor _ _ le_rfl h, Bundle.shadow_self, Sb.top_tensor] at p
  exact p.symm

theorem scalarLat_zero (A : R.Bundle) : v.scalarLat A 0 = 0 :=
  Lat.form_injective (Form.shift_zero ..)

theorem zero_tensor_grow (a b : ℝ) (A B : R.Bundle) (X : Sb (v.reduce a b B.obj)) :
    (0 : v.Lat A).tensor (v.grow a b B X) = v.grow a b (A.tensor B)
      ((tAssoc A.obj B.obj (v.window a b)).inv.push ((tLeft A.obj).sub X)) := by
  have h := v.grow_upper a b B X
  have k := Lat.tensor_upper (le_refl (v.scalarLat A 0)) h
  rw [zero_add, scalarLat_zero] at k
  apply (Lat.part_inj k (v.grow_upper a b _ _)).mp
  rw [Lat.part_zero_tensor A h, part_grow, part_grow, ← IsoA.pull_eq_push,
    ← IsoA.pull_eq_push, (R.exact_left A.obj).sub_pull, ← Mor.seq_pull, ← Mor.seq_pull]
  exact congrArg (fun f => Mor.pull f ((tLeft A.obj).sub X))
    (tAssoc_nat₃ A.obj B.obj (v.windowProj a b)).symm

theorem grow_injective (a b : ℝ) (A : R.Bundle) : Function.Injective (v.grow a b A) := by
  intro X Y
  simp only [le_antisymm_iff, grow_le_grow]
  exact id

end Place

namespace Specialization

open Place

variable {v : R.Place} (s : Specialization v) [s.Good]

theorem sp_top_tensor (a b : ℝ) (A B : R.Bundle) (Y : B.Cut) :
    s.sp a b (A.tensor B) ((⊤ : A.Cut).tensor Y) =
      (tAssoc A.obj B.obj (v.window a b)).inv.push ((tLeft A.obj).sub (s.sp a b B Y)) := by
  apply v.grow_injective a b (A.tensor B)
  rw [← zero_tensor_grow]
  have h := s.scalar_tensor_strip a b 0 A B Y
  rw [add_zero, add_zero, scalarLat_zero] at h
  exact h.symm

end Specialization
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

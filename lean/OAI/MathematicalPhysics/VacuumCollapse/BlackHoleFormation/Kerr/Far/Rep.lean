module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Deriv

/-!
# Arithmetic with rotation derivatives
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Rep

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped ContDiff Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (σ : Rep E) (τ : Rep F) (a : Axis) (w : Word) (f g : Jet d.zone E)

theorem Y_add :
    σ.Y a (f + g) = σ.Y a f + σ.Y a g := by
  apply Jet.ext; intro i z
  rw [run_Y, Jet.Z, Jet.D_add, Jet.run_add, Jet.run_add, Jet.run_add, map_add,
    run_Y, run_Y, add_sub_add_comm]

theorem Y_real_smul (c : ℝ) :
    σ.Y a (c • f) = c • σ.Y a f := by
  apply Jet.ext; intro i z
  rw [run_Y, Jet.Z, Jet.D_real_smul, Jet.run_real_smul, Jet.run_real_smul, Jet.run_real_smul,
    map_smul, run_Y, smul_sub]

private def lin : Jet d.zone E →ₗ[ℝ] Jet d.zone E where
  toFun := σ.Y a
  map_add' := σ.Y_add a
  map_smul' c f := σ.Y_real_smul a f c

theorem Y_zero : σ.Y a (0 : Jet d.zone E) = 0 :=
  map_zero (lin σ a)

theorem Y_neg : σ.Y a (-f) = -σ.Y a f :=
  map_neg (lin σ a) _

theorem Y_sub : σ.Y a (f - g) = σ.Y a f - σ.Y a g :=
  map_sub (lin σ a) _ _

theorem Y_sum {α : Type*} (s : Finset α) (f : α → Jet d.zone E) :
    σ.Y a (∑ i ∈ s, f i) = ∑ i ∈ s, σ.Y a (f i) :=
  map_sum (lin σ a) _ _

theorem Y_smul (u : Jet d.zone ℝ) :
    σ.Y a (u • f) = u.Z a • f + u • σ.Y a f := by
  apply Jet.ext; intro i z
  rw [run_Y, Jet.Z, Jet.D_smul]
  simp only [Jet.run_add, Jet.run_smul, map_smul, run_Y, smul_sub, ← add_sub_assoc]

theorem Y_ap (L : Jet d.zone (E →L[ℝ] F)) :
    τ.Y a (L.ap f) = ((σ.hom τ).Y a L).ap f + L.ap (σ.Y a f) := by
  apply Jet.ext; intro i z
  rw [run_Y, Jet.Z, Jet.D_ap]
  simp only [Jet.run_add, Jet.run_ap, run_Y, sub_apply, hom_op_apply, map_sub]
  abel

theorem Ys_zero : σ.Ys w (0 : Jet d.zone E) = 0 := by
  induction w with
  | nil => rfl
  | cons a _ ih => rw [Ys_cons, ih, Y_zero]

theorem Ys_neg : σ.Ys w (-f) = -σ.Ys w f := by
  induction w with
  | nil => rfl
  | cons a _ ih => rw [Ys_cons, ih, Y_neg]; rfl

theorem Ys_add : σ.Ys w (f + g) = σ.Ys w f + σ.Ys w g := by
  induction w with
  | nil => rfl
  | cons a _ ih => rw [Ys_cons, ih, Y_add]; rfl

theorem Ys_sub : σ.Ys w (f - g) = σ.Ys w f - σ.Ys w g := by
  induction w with
  | nil => rfl
  | cons a _ ih => rw [Ys_cons, ih, Y_sub]; rfl

theorem Ys_real_smul (c : ℝ) : σ.Ys w (c • f) = c • σ.Ys w f := by
  induction w with
  | nil => rfl
  | cons a _ ih => rw [Ys_cons, ih, Y_real_smul]; rfl

theorem Ys_sum {α : Type*} (s : Finset α) (f : α → Jet d.zone E) :
    σ.Ys w (∑ i ∈ s, f i) = ∑ i ∈ s, σ.Ys w (f i) := by
  induction w with
  | nil => rfl
  | cons a _ ih => rw [Ys_cons, ih, Y_sum]; rfl

theorem Ys_ap_parallel (L : Jet d.zone (E →L[ℝ] F))
    (h : ∀ a, (σ.hom τ).Y a L = 0) :
    τ.Ys w (L.ap f) = L.ap (σ.Ys w f) := by
  induction w with
  | nil => rfl
  | cons a _ ih =>
    rw [Ys_cons, ih, Y_ap σ τ, h]
    exact Jet.ext fun _ => zero_add _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Rep

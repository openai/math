module

public import OAI.NumberTheory.BSD.C05.Energy.MatrixDegree

@[expose] public noncomputable section
open OAI.NumberTheory.HeckeWeil.AR
open scoped Matrix

namespace OAI.NumberTheory.BSD.Paints

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] (β : Set.Ioc (0:ℝ) 1)
section
variable (M : Matrix ι κ ℝ)

/-- Test pushforward along a rectangular matrix. -/
def monoPush :
    (Paint.mono κ β).Swatch →ₗ[ℝ] (Paint.mono ι β).Swatch where
  toFun X _ := (X ()).push M
  map_add' X Y := funext fun _ => Herm.mat_injective (by
    simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := funext fun _ => Herm.mat_injective (by simp)

lemma monoPush_apply (X) : monoPush β M X () = (X ()).push M := rfl

lemma monoPush_probe (x) :
    monoPush β M ((Paint.mono κ β).probe () x) =
      (Paint.mono ι β).probe () (M *ᵥ x) := by
  funext ⟨⟩
  apply Herm.mat_injective
  rw [monoPush_apply, Herm.mat_push, Paint.probe_self, Paint.probe_self, Herm.mat_outer,
    Herm.mat_outer, star_trivial, star_trivial, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.vecMul_transpose]

lemma monoPush_mix (x y) :
    monoPush β M ((Paint.mono κ β).mix () x y) =
      (Paint.mono ι β).mix () (M *ᵥ x) (M *ᵥ y) := by
  simp only [Paint.mix, map_smul, map_sub, monoPush_probe, Matrix.mulVec_add]

lemma monoPush_nonneg {X} (h : (0 : (Paint.mono κ β).Swatch) ≤ X) :
    0 ≤ monoPush β M X := by
  rintro ⟨⟩
  change (0 : Herm _ ℝ) ≤ _
  rw [monoPush_apply, Herm.nonneg_iff, Herm.mat_push]
  exact (Herm.nonneg_iff.mp (h ())).mul_mul_conjTranspose_same M

lemma monoPush_mono : Monotone (monoPush β M) := by
  intro X Y h
  rw [← sub_nonneg, ← map_sub]
  exact monoPush_nonneg β M (sub_nonneg.mpr h)

lemma monoPush_pd (hM : Function.Injective (· ᵥ* M))
    {X} (h : (Paint.mono κ β).PD X) :
    (Paint.mono ι β).PD (monoPush β M X) := by
  rintro ⟨⟩
  rw [monoPush_apply, Herm.pd_iff, Herm.mat_push]
  exact (Herm.pd_iff.mp (h ())).mul_mul_conjTranspose_same hM

lemma dot_monoPush (X Y) :
    X ⬝ₘ monoPush β Mᵀ Y = monoPush β M X ⬝ₘ Y := by
  rw [Paint.dot, Paint.dot, Fintype.sum_unique, Fintype.sum_unique]
  change ((X ()).mat * (monoPush β Mᵀ Y ()).mat).trace = ((monoPush β M X ()).mat * (Y ()).mat).trace
  simp only [monoPush_apply, Herm.mat_push, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma monoPush_one [DecidableEq ι] (X) :
    monoPush β (1 : Matrix ι ι ℝ) X = X := by
  funext ⟨⟩
  apply Herm.mat_injective
  simp [monoPush_apply]

lemma monoPush_mul (N : Matrix κ τ ℝ) (X) :
    monoPush β (M * N) X = monoPush β M (monoPush β N X) := by
  funext ⟨⟩
  apply Herm.mat_injective
  simp only [monoPush_apply, Herm.mat_push, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end

namespace MatrixDegree

variable {L : Type*} [RankLat L]
variable {β} (D : MatrixDegree (Paint.mono ι β) L) (M : Matrix ι κ ℝ)

/-- Substitute probe x ↦ M x. -/
def rebase (M : Matrix ι κ ℝ) : MatrixDegree (Paint.mono κ β) L :=
  D.map (monoPush β Mᵀ) (monoPush_mono β Mᵀ)

@[simp] lemma reg_rebase : (D.rebase M).reg = D.reg := rfl

lemma d_rebase (x) : (D.rebase M).d x = monoPush β Mᵀ (D.d x) := rfl

lemma view_rebase {X} (h : 0 ≤ X) :
    (D.rebase M).view X = D.view (monoPush β M X) := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) fun x _ => ?_
  rw [d_view _ h, d_view _ (monoPush_nonneg _ _ h), d_rebase, dot_monoPush]

lemma view_rebase_probe (x) :
    (D.rebase M).view ((Paint.mono κ β).probe () x) =
      D.view ((Paint.mono ι β).probe () (M *ᵥ x)) := by
  rw [view_rebase _ _ (Paint.probe_nonneg _ _ _), monoPush_probe]

lemma rebase_one [DecidableEq ι] :
    D.rebase (1 : Matrix ι ι ℝ) = D := by
  refine MatrixDegree.ext _ _ (fun _ => Iff.rfl) fun x _ => ?_
  rw [d_rebase, Matrix.transpose_one, monoPush_one]

lemma rebase_mul (N : Matrix κ τ ℝ) :
    D.rebase (M * N) = (D.rebase M).rebase N := by
  refine MatrixDegree.ext _ _ (fun _ => Iff.rfl) fun x _ => ?_
  rw [d_rebase, Matrix.transpose_mul, monoPush_mul, d_rebase, d_rebase]

end MatrixDegree

end OAI.NumberTheory.BSD.Paints

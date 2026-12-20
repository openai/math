module
public import OAI.NumberTheory.BSD.C11.B.Realify
public import OAI.NumberTheory.BSD.C11.B.Biform
public import OAI.NumberTheory.BSD.C11.B.QDegree
public import OAI.NumberTheory.BSD.C05.Energy.MatrixDegree

/-!
# Dye: passing quaternionic data into the real matrix-degree formalism

Use a single paint, the underlying real space. Forms become swatches
by realification; swatch tests return by adjunction.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD

open Paints

abbrev qPaint (ι : Type) [Fintype ι] (β : Set.Ioc (0:ℝ) 1) : Paint :=
  Paint.mono (ι × Fin 4) β

variable {ι : Type} [Fintype ι] {β : Set.Ioc (0:ℝ) 1}

namespace QHerm

def dye (β : Set.Ioc (0:ℝ) 1) : QHerm ι →ₗ[ℝ] (qPaint ι β).Swatch where
  toFun A _ := realify A
  map_add' _ _ := funext fun _ => map_add realify _ _
  map_smul' _ _ := funext fun _ => map_smul realify _ _

lemma dye_apply (A : QHerm ι) (i) : dye β A i = realify A := rfl

lemma dye_le_iff {A B : QHerm ι} : dye β A ≤ dye β B ↔ A ≤ B :=
  ⟨fun h => realify_le_iff.mp (h ()), fun h _ => realify_le_iff.mpr h⟩

lemma dye_mono : Monotone (dye (ι := ι) β) := fun _ _ h => dye_le_iff.mpr h

def wash : (qPaint ι β).Swatch →ₗ[ℝ] QHerm ι where
  toFun X := quatify (X ())
  map_add' _ _ := map_add quatify _ _
  map_smul' _ _ := map_smul quatify _ _

lemma wash_apply (X : (qPaint ι β).Swatch) : wash X = quatify (X ()) := rfl

lemma wash_mono : Monotone (wash (ι := ι) (β := β)) := fun _ _ h => quatify_mono (h ())

lemma wash_nonneg {X : (qPaint ι β).Swatch} (h : 0 ≤ X) : 0 ≤ wash X :=
  quatify_nonneg (h ())

lemma wash_pd {X : (qPaint ι β).Swatch} (h : (qPaint ι β).PD X) : (wash X).PD :=
  quatify_pd (h ())

lemma wash_inner (X : (qPaint ι β).Swatch) (A : QHerm ι) :
    ⟪wash X,A⟫ = X ⬝ₘ dye β A := by
  rw [wash_apply, quatify_inner_trace, Paint.dot, Fintype.sum_unique]
  rfl

lemma wash_probe (β : Set.Ioc (0:ℝ) 1) (u : ι × Fin 4 → ℝ) :
    wash ((qPaint ι β).probe () u) = rankOne (QCol.realEquiv.symm u) := by
  rw [wash_apply, Paint.probe_self, quatify_outer]

lemma wash_dye (β : Set.Ioc (0:ℝ) 1) (A : QHerm ι) :
    wash (dye β A) = (4 : ℝ) • A :=
  quatify_realify _

end QHerm

open QHerm

namespace Biform

variable (e : Biform ι)

def real (β : Set.Ioc (0:ℝ) 1) :
    (qPaint ι β).Swatch →ₗ[ℝ] (qPaint ι β).Swatch →ₗ[ℝ] ℝ :=
  e.compl₁₂ wash wash

lemma real_apply (X Y : (qPaint ι β).Swatch) :
    e.real β X Y = e (wash X) (wash Y) := rfl

end Biform

namespace QDegree

open HeckeWeil.AR

variable {L : Type*} [RankLat L] (D : QDegree ι L)

/-- Associated one-block real matrix degree. -/
def real (β : Set.Ioc (0:ℝ) 1) : MatrixDegree (qPaint ι β) L where
  reg := D.reg
  d u := dye β (D.d u)
  reg_bot := D.reg_bot
  reg_top := D.reg_top
  reg_inf := D.reg_inf
  reg_sup := D.reg_sup
  d_bot := by simp
  supermod hx hy := by
    rw [← map_add, ← map_add]
    exact dye_mono (D.supermod hx hy)
  bdd := by
    obtain ⟨C, hC⟩ := D.bdd
    exact ⟨_, fun u hu => dye_mono (hC u hu)⟩
  d_eq_zero hx := by rw [D.d_eq_zero hx, map_zero]

@[simp] lemma reg_real (β : Set.Ioc (0:ℝ) 1) : (D.real β).reg = D.reg := rfl

@[simp] lemma d_real (β : Set.Ioc (0:ℝ) 1) (u) :
    (D.real β).d u = dye β (D.d u) := rfl

lemma view_real {X : (qPaint ι β).Swatch} (h : 0 ≤ X) :
    (D.real β).view X = D.scalar (wash X) (wash_nonneg h) := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) (fun u _ => ?_)
  rw [MatrixDegree.d_view _ h, d_real, d_scalar, real_inner_comm, wash_inner]

lemma view_real_probe (β : Set.Ioc (0:ℝ) 1) (u : ι × Fin 4 → ℝ) :
    (D.real β).view ((qPaint ι β).probe () u) = D.probe (QCol.realEquiv.symm u) := by
  simp only [view_real D ((qPaint ι β).probe_nonneg () u), wash_probe, scalar_rankOne]

end QDegree
end OAI.NumberTheory.BSD

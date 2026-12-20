module

public import OAI.NumberTheory.BSD.C11.B.Dye
public import OAI.NumberTheory.BSD.C05.Energy.PaintNorm

/-!
# Passing back from realifications
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open Paints Filter Topology
open scoped Matrix Matrix.Norms.Frobenius Quaternion

variable {ι : Type} [Fintype ι] (β : Set.Ioc (0:ℝ) 1)

namespace QHerm

/-- View a quaternionic test as a real swatch test. -/
def rinse : QHerm ι →ₗ[ℝ] (qPaint ι β).Swatch :=
  (4:ℝ)⁻¹ • dye β

lemma rinse_apply (X : QHerm ι) : rinse β X = dye β ((4:ℝ)⁻¹ • X) := by
  rw [map_smul]
  rfl

lemma wash_rinse (X : QHerm ι) : wash (rinse β X) = X := by
  rw [rinse_apply, wash_dye, smul_inv_smul₀ (by norm_num)]

lemma rinse_nonneg {X : QHerm ι} (h : 0 ≤ X) : 0 ≤ rinse β X := by
  rw [rinse_apply, ← map_zero (dye β), dye_le_iff]
  exact smul_nonneg (by norm_num) h


lemma rinse_pd {X : QHerm ι} (h : X.PD) : (qPaint ι β).PD (rinse β X) := by
  rw [rinse_apply]
  intro i
  rw [dye_apply, realify_pd_iff]
  intro z hz
  rw [eval_smul]
  exact mul_pos (by norm_num) (h z hz)

/-- Project an arbitrary real swatch onto quaternionic values.
Left inverse of dye and adjoint of rinse. -/
def liftDye : (qPaint ι β).Swatch →ₗ[ℝ] QHerm ι :=
  (4:ℝ)⁻¹ • wash

lemma liftDye_apply (X : (qPaint ι β).Swatch) : liftDye β X = (4:ℝ)⁻¹ • wash X := rfl

lemma liftDye_dye (A : QHerm ι) : liftDye β (dye β A) = A := by
  rw [liftDye_apply, wash_dye, inv_smul_smul₀ (by norm_num)]

lemma liftDye_mono : Monotone (liftDye (ι := ι) β) := by
  intro A B h
  rw [liftDye_apply, liftDye_apply]
  exact smul_le_smul_of_nonneg_left (wash_mono h) (by norm_num)

lemma tendsto_rinse {κ : Type*} {l : Filter κ} {f : κ → QHerm ι} {X}
    (h : Tendsto f l (𝓝 X)) :
    Tendsto (fun i => rinse β (f i)) l (𝓝 (rinse β X)) :=
  ((rinse β).continuous_of_finiteDimensional.tendsto X).comp h

lemma tendsto_dye {κ : Type*} {l : Filter κ} {f : κ → QHerm ι} {X}
    (h : Tendsto f l (𝓝 X)) :
    Tendsto (fun i => dye β (f i)) l (𝓝 (dye β X)) :=
  ((dye β).continuous_of_finiteDimensional.tendsto X).comp h

lemma tendsto_liftDye {κ : Type*} {l : Filter κ} {f : κ → (qPaint ι β).Swatch} {X}
    (h : Tendsto f l (𝓝 X)) :
    Tendsto (fun i => liftDye β (f i)) l (𝓝 (liftDye β X)) :=
  ((liftDye β).continuous_of_finiteDimensional.tendsto X).comp h

lemma tendsto_dye_iff {κ : Type*} {l : Filter κ} {f : κ → QHerm ι} {X} :
    Tendsto (fun i => dye β (f i)) l (𝓝 (dye β X)) ↔ Tendsto f l (𝓝 X) :=
  ⟨fun h => by simpa only [liftDye_dye] using tendsto_liftDye β h, tendsto_dye β⟩

end QHerm

open QHerm HeckeWeil.AR

variable {L : Type*} [RankLat L]

namespace QDegree

lemma view_real_rinse (D : QDegree ι L) (β : Set.Ioc (0:ℝ) 1)
    {X : QHerm ι} (h : 0 ≤ X) :
    (D.real β).view (rinse β X) = D.scalar X h := by
  simp only [view_real D (rinse_nonneg β h), wash_rinse]

lemma real_injective : Function.Injective (fun D : QDegree ι L => D.real β) := by
  intro D E (h : D.real β = E.real β)
  refine D.ext E ?_ ?_
  · intro x
    rw [← D.reg_real β, ← E.reg_real β, h]
  intro x _
  rw [← liftDye_dye β (D.d x), ← d_real, h, d_real, liftDye_dye]

end QDegree

namespace Paints.MatrixDegree

variable {β} (D : MatrixDegree (qPaint ι β) L)

/-- Quaternionic projection of any real matrix degree on one-block qPaint. -/
def undye : QDegree ι L where
  reg := D.reg
  d x := liftDye β (D.d x)
  reg_bot := D.reg_bot
  reg_top := D.reg_top
  reg_inf := D.reg_inf
  reg_sup := D.reg_sup
  d_bot := by rw [D.d_bot, map_zero]
  supermod hx hy := by
    rw [← map_add, ← map_add]
    exact liftDye_mono β (D.supermod hx hy)
  bdd := by
    obtain ⟨C,hC⟩ := D.bdd
    exact ⟨_, fun _ hx => liftDye_mono β (hC _ hx)⟩
  d_eq_zero hx := by rw [D.d_eq_zero hx, map_zero]

@[simp] lemma reg_undye : D.undye.reg = D.reg := rfl
@[simp] lemma d_undye (x : L) : D.undye.d x = liftDye β (D.d x) := rfl

end Paints.MatrixDegree

lemma QDegree.undye_real (D : QDegree ι L) (β : Set.Ioc (0:ℝ) 1) :
    (D.real β).undye = D :=
  ext _ _ (fun _ => Iff.rfl) fun _ _ => liftDye_dye β _

end OAI.NumberTheory.BSD

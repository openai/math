module

public import OAI.Probability.Langlands.Cov.Smooth
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Smooth ink -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Ink

open Probability.Langlands

open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius Topology ComplexOrder
open Filter

variable {ι κ ξ : Type} [Fintype ι] [Fintype κ] [Fintype ξ]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

abbrev Mat (ι : Type) := Matrix ι ι ℂ
abbrev Cg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) (f : E → F) :=
  ContDiffAt ℝ 1 f x
abbrev InkAt (x : E) (f : E → Cov.Point ι) := Cg x (fun y => (f y).val)

theorem mm {a : E → Matrix ι κ ℂ} {b : E → Matrix κ ξ ℂ} (ha : Cg x a) (hb : Cg x b) :
    Cg x (fun y => a y * b y) := by
  let m := LinearMap.mk₂ ℝ (fun I : Matrix ι κ ℂ => fun J : Matrix κ ξ ℂ => I * J)
    Matrix.add_mul Matrix.smul_mul Matrix.mul_add (fun _ _ _ => Matrix.mul_smul ..)
  let p := (LinearMap.toContinuousLinearMap.toLinearMap.comp m).toContinuousLinearMap
  exact (p.contDiff.contDiffAt.comp x ha).clm_apply hb

theorem ct {a : E → Matrix ι κ ℂ} (ha : Cg x a) :
    Cg x (fun y => (a y)ᴴ) := by
  let p : Matrix ι κ ℂ →ₗ[ℝ] Matrix κ ι ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := by intros; simp }
  exact p.toContinuousLinearMap.contDiff.contDiffAt.comp x ha

theorem block {a : E → Mat ι} {d : E → Mat κ} {b : E → Matrix ι κ ℂ}
    {c : E → Matrix κ ι ℂ} (ha : Cg x a) (hb : Cg x b) (hc : Cg x c) (hd : Cg x d) :
    Cg x (fun y => Matrix.fromBlocks (a y) (b y) (c y) (d y)) := by
  let p : Mat ι × Matrix ι κ ℂ × Matrix κ ι ℂ × Mat κ →ₗ[ℝ] Mat (ι ⊕ κ) :=
    { toFun := fun m => Matrix.fromBlocks m.1 m.2.1 m.2.2.1 m.2.2.2
      map_add' := fun _ _ => (Matrix.fromBlocks_add ..).symm
      map_smul' := fun _ _ => (Matrix.fromBlocks_smul ..).symm }
  exact p.toContinuousLinearMap.contDiff.contDiffAt.comp x
    (ha.prodMk (hb.prodMk (hc.prodMk hd)))

variable [DecidableEq ι]

theorem inv {a : E → Mat ι} (ha : Cg x a) (h : IsUnit (a x)) :
    Cg x (fun y => (a y)⁻¹) := by
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℝ h.unit).comp x ha

def even (A : Mat ι) : Herm ι :=
  .mk ((2⁻¹ : ℝ) • (A + Aᴴ)) (by
    unfold Matrix.IsHermitian
    simp [add_comm])

omit [Fintype ι] [DecidableEq ι] in
theorem val_even {A : Mat ι} (h : A.IsHermitian) : (even A).val = A := by
  unfold even
  rw [Herm.val_mk, h.eq, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

omit [DecidableEq ι] in
private theorem even_smooth (A : Mat ι) : Cg A even := by
  have h : Cg A (fun _ => (2⁻¹:ℝ)) := contDiffAt_const
  exact Cov.contDiffAt_herm_iff.mpr (h.smul (contDiffAt_id.add (ct contDiffAt_id)))

/-- Smooth retraction near any positive matrix. -/
def point (A : Mat ι) : Cov.Point ι :=
  Cov.exp (Cov.logH (even A))

theorem point_val {A : Mat ι} (h : A.PosDef) : (point A).val = A := by
  let P : Cov.Point ι := ⟨A,h⟩
  rw [point, show even A = P.herm from Herm.ext (val_even h.isHermitian), Cov.logH_herm,
    Cov.exp_log]

theorem point_smooth {a : E → Mat ι} (ha : Cg x a) (h : (a x).PosDef) :
    InkAt x (fun y => point (a y)) := by
  let P : Cov.Point ι := ⟨_,h⟩
  have k : Cg (even (a x)) Cov.logH := by
    rw [show even (a x) = P.herm from Herm.ext (val_even h.isHermitian)]
    exact Cov.contDiffAt_logH P
  exact Cov.contDiffAt_exp (k.comp x ((even_smooth _).comp x ha))

theorem eventually_posDef {F : Type} [TopologicalSpace F] {x : F}
    {a : F → Mat ι} (ha : ContinuousAt a x) (h : (a x).PosDef) :
    ∀ᶠ y in 𝓝 x, (a y).IsHermitian → (a y).PosDef := by
  let P : Cov.Point ι := ⟨_,h⟩
  have j : Tendsto (fun y => even (a y)) (𝓝 x) (𝓝 P.herm) := by
    rw [← show even (a x) = P.herm from Herm.ext (val_even h.isHermitian)]
    exact (even_smooth _).continuousAt.tendsto.comp ha
  filter_upwards [j.eventually (Cov.eventually_expH_logH P)] with y e hy
  rw [← val_even hy, ← e]
  exact (point _).posDef

end OAI.NumberTheory.Langlands.BlochKato.SR.Ink

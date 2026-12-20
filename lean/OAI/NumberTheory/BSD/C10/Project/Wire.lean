module
public import OAI.NumberTheory.BSD.C10.Stage.Region
import OAI.NumberTheory.BSD.C09.Quaternion.Schur
import OAI.NumberTheory.BSD.C09.Quaternion.Push

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Project

open scoped Matrix Matrix.Norms.Frobenius Quaternion
open QHerm

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι]

def wire (H : QHerm κ) (f : ι → κ) (D : Matrix ι η ℍ) : Matrix κ η ℍ :=
  H.off id f * ((H.submatrix f)⁻¹.m * D)

variable {H : QHerm κ} [Fintype κ] {f : ι → κ}

private theorem wire_qpush (H : QHerm κ) (f : ι → κ) (D : Matrix ι η ℍ) :
    wire H f D = H.m * (qpush f * ((H.submatrix f)⁻¹.m * D)) := by
  rw [← Matrix.mul_assoc, mul_qpush]
  rfl

theorem wire_restrict (h : (H.submatrix f).PD) (D : Matrix ι η ℍ) :
    (wire H f D).submatrix f id = D := by
  rw [← qpushH_mul, wire_qpush, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← submatrix_eq_qpush, ← Matrix.mul_assoc, ← submatrix_m, h.mul_inv, Matrix.one_mul]

theorem cong_wire [DecidableEq κ] (hH : H.PD) (h : (H.submatrix f).PD) (D : Matrix ι η ℍ) :
    H⁻¹.cong (wire H f D)ᴴ = (H.submatrix f)⁻¹.cong Dᴴ := by
  have e : H⁻¹.m * wire H f D = qpush f * ((H.submatrix f)⁻¹.m * D) := by
    rw [wire_qpush, ← Matrix.mul_assoc, hH.inv_mul, Matrix.one_mul]
  apply ext
  rw [cong_m, cong_m, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, e, ← Matrix.mul_assoc, mul_qpush, ← Matrix.conjTranspose_submatrix,
    wire_restrict h, Matrix.mul_assoc]

variable [Fintype η]

theorem pd_block_wire (hH : H.PD) (h : (H.submatrix f).PD) (D : Matrix ι η ℍ)
    (Q : QHerm η) :
    (H.block (wire H f D) Q).PD ↔ ((H.submatrix f).block D Q).PD := by
  classical
  rw [block_pd_iff_left, block_pd_iff_left, and_iff_right hH, and_iff_right h,
    cong_wire hH h]

theorem pd_sub_wire [DecidableEq η] (hH : H.PD) (h : (H.submatrix f).PD)
    (D : Matrix ι η ℍ) :
    (H - (1 : QHerm η).cong (wire H f D)).PD ↔
      (H.submatrix f - (1 : QHerm η).cong D).PD := by
  have e := pd_block_wire hH h D (1 : QHerm η)⁻¹
  rw [block_pd_iff_right, block_pd_iff_right, and_iff_right pd_one.inv, and_iff_right pd_one.inv,
    pd_one.inv_inv] at e
  exact e

omit [Fintype η] in
theorem continuous_wire {X : Type*} [TopologicalSpace X] {H : X → QHerm κ}
    (hH : Continuous H) (h : ∀ x, ((H x).submatrix f).PD)
    {D : X → Matrix ι η ℍ} (hD : Continuous D) :
    Continuous (fun x => wire (H x) f (D x)) := by
  have hm : Continuous (fun x => (H x).submatrix f) := by fun_prop
  have hi : Continuous (fun x => ((H x).submatrix f)⁻¹) :=
    continuous_iff_continuousAt.mpr fun x => (h x).continuousAt_inv.comp
      (f := fun x => (H x).submatrix f) hm.continuousAt
  have him : Continuous (fun x => ((H x).submatrix f)⁻¹.m) := continuous_m.comp hi
  unfold wire
  exact ((continuous_off _ _).comp hH).matrix_mul (him.matrix_mul hD)

omit [Fintype κ] [Fintype η] in
theorem split_wire {Ω : Sample} {I : Idx} {R : Region I Ω}
    {r : κ → R.Index} {s : η → R.Index} {H : Ω → QHerm κ}
    (hH : R.Herm r H) (h : ∀ x, ((H x).submatrix f).PD)
    {D : Ω → Matrix ι η ℍ} (hD : R.Mat (r ∘ f) s D) :
    R.Mat r s (fun x => wire (H x) f (D x)) :=
  (hH.off id f).mul (((hH.submatrix f).inv fun x => (h x).isUnit).mat.mul hD)

end OAI.NumberTheory.BSD.C10.Project

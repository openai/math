module

public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Topology: basic constructions

For determinant use `Matrix.GeneralLinearGroup.continuous_det`; for entrywise
maps use `Continuous.generalLinearGroup_map`.
-/

public section

open Topology

namespace OAI.NumberTheory.Langlands

lemma continuous_unitsHom {G M : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
    [Monoid M] [TopologicalSpace M] {f : G →* Mˣ}
    (hf : Continuous fun x => (f x).val) : Continuous f := by
  refine Units.continuous_iff.mpr ⟨hf, ?_⟩
  simp_rw [← map_inv]
  exact hf.comp continuous_inv

namespace MGL

variable {n : ℕ} {R : Type} [CommRing R] [TopologicalSpace R]

lemma continuous_entry (i j : Fin n) :
    Continuous fun g : MGL n R => g.val i j :=
  Units.continuous_val.matrix_elem i j

variable [IsTopologicalRing R]

@[fun_prop]
lemma continuous_diag : Continuous (diag (n := n) (R := R)) := by
  apply continuous_unitsHom
  simp_rw [val_diag]
  exact (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)).matrix_diagonal

-- Scalar allows general index types as the hom itself does.
@[fun_prop]
lemma continuous_scalar {ι : Type*} [DecidableEq ι] [Fintype ι] :
    Continuous (scalar ι (R := R)) := by
  apply continuous_unitsHom
  exact (continuous_pi fun _ => Units.continuous_val).matrix_diagonal

omit [IsTopologicalRing R] in
@[fun_prop]
lemma continuous_transpose : Continuous (transpose (n := n) (R := R)) :=
  Units.continuous_iff.mpr
    ⟨Units.continuous_val.matrix_transpose, Units.continuous_coe_inv.matrix_transpose⟩

@[fun_prop]
lemma continuous_contragredient : Continuous (contragredient (n := n) (R := R)) :=
  continuous_transpose.comp continuous_inv

/-- Bundled contragredient. -/
@[expose]
def contragredientHomeomorph : MGL n R ≃ₜ MGL n R where
  toEquiv := contragredient.toEquiv
  continuous_toFun := continuous_contragredient
  continuous_invFun := continuous_contragredient

@[fun_prop]
lemma continuous_lastRow : Continuous (lastRow (n := n) (R := R)) :=
  continuous_const.matrix_vecMul Units.continuous_val

lemma isClosed_mirab [T2Space R] :
    IsClosed (mirab n R : Set (MGL n R)) :=
  isClosed_eq continuous_lastRow continuous_const

instance [T2Space R] [LocallyCompactSpace (MGL n R)] : LocallyCompactSpace (mirab n R) :=
  isClosed_mirab.locallyCompactSpace

variable {i j : Fin n} (h : i ≠ j)

@[fun_prop]
lemma continuous_root : Continuous (root (R := R) h) := by
  have hv : Continuous fun x : R => (root h x).val := by
    refine continuous_matrix fun k l => ?_
    simp [Matrix.transvection, Matrix.single]
    split <;> fun_prop
  exact Units.continuous_iff.mpr ⟨hv, hv.comp continuous_neg⟩

lemma isClosedEmbedding_root [T2Space R] : IsClosedEmbedding (root (R := R) h) :=
  Function.LeftInverse.isClosedEmbedding
    (fun x => by simp [Matrix.transvection, h])
    (continuous_entry i j) (continuous_root h)

end MGL
end OAI.NumberTheory.Langlands

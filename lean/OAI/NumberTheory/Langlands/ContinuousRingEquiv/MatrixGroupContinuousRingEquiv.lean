module

public import OAI.NumberTheory.Langlands.ContinuousRingEquiv.LanglandsContinuousRingEquiv
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupDefs
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# GL under isomorphism of topological rings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ContinuousRingEquiv

variable {n : ℕ}
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [TopologicalSpace R] [TopologicalSpace S] [TopologicalSpace T]
variable (e : ContinuousRingEquiv R S)

/-- Induced equivalence on matrix groups. -/
def mgl : MGL n R ≃ₜ* MGL n S where
  toFun := MGL.map e.toRingHom
  invFun := MGL.map e.symm.toRingHom
  left_inv _ := Matrix.GeneralLinearGroup.ext fun _ _ => e.symm_apply_apply _
  right_inv _ := Matrix.GeneralLinearGroup.ext fun _ _ => e.apply_symm_apply _
  map_mul' _ _ := map_mul _ _ _
  continuous_toFun := Continuous.generalLinearGroup_map e.continuous
  continuous_invFun := Continuous.generalLinearGroup_map e.symm.continuous

lemma mgl_apply (g : MGL n R) : e.mgl g = MGL.map e.toRingHom g := rfl

@[simp] lemma mgl_entry (g : MGL n R) (i j : Fin n) :
    (e.mgl g).val i j = e (g.val i j) := rfl

@[simp] lemma det_mgl (g : MGL n R) :
    MGL.det (e.mgl g) = e.units (MGL.det g) :=
  Matrix.GeneralLinearGroup.map_det e.toRingHom g

@[simp] lemma mgl_scalar (a : Rˣ) :
    e.mgl (MGL.scalar (Fin n) a) = MGL.scalar (Fin n) (e.units a) :=
  Matrix.GeneralLinearGroup.map_scalar e.toRingHom a

@[simp] lemma symm_mgl : (e.mgl (n := n)).symm = e.symm.mgl := rfl

@[simp] lemma mgl_refl_apply (g : MGL n R) : (refl R).mgl g = g := rfl

@[simp] lemma mgl_trans_apply (f : ContinuousRingEquiv S T) (g : MGL n R) :
    (e.trans f).mgl g = f.mgl (e.mgl g) := rfl

@[simp] lemma mgl_symm_mgl (g : MGL n R) : e.symm.mgl (e.mgl g) = g := e.mgl.left_inv g

@[simp] lemma mgl_mgl_symm (g : MGL n S) : e.mgl (e.symm.mgl g) = g := e.mgl.right_inv g

end OAI.NumberTheory.Langlands.ContinuousRingEquiv

module

public import OAI.NumberTheory.BSD.Central.Arith.Projects
import OAI.NumberTheory.BSD.C03.LocalStage
import OAI.NumberTheory.BSD.C03.Place.Spec

/-!
# Compatibility between specializations on visible cuts
-/

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.AC
variable {A : AC} [A.Tensor]

private theorem continuous_image (v : A.Place) (t : ℝ) (B : A.Bundle) {X : A.C.Obj}
    (hx : X.vol = 0) (f : v.R t B ⟶ₒ X) :
    Continuous fun U => A.torSlice.wrapCut hx (f.map (v.spec t B U)) := by
  apply LipschitzWith.continuous (K := ⟨max t 0 * v.n,
    mul_nonneg (le_max_right ..) v.n_pos.le⟩)
  apply LipschitzWith.of_dist_le_mul
  intro U V
  rw [Slice.dist_wrapCut]
  refine (A.torSlice.d1_map_le (v.isLocal_R t B).vol _ _ _).trans ?_
  rw [torSlice_d1]
  have h := v.ord_d1_spec_le t B U V
  rw [v.ord_d1 (v.isLocal_R t B), div_le_iff₀ v.n_pos, mul_right_comm] at h
  exact h

public theorem Place.down_spec_visible (v x : A.Place) (h : v.Each x) (t : ℝ) (B : A.Bundle)
    (U : B.Cut) (hu : U ∈ closure {V | B.Good V}) :
    (v.down x t B.obj).map (v.spec t B U) = x.spec t B U := by
  have hx := (x.isLocal_R t B).vol
  apply (A.torSlice.wrapCut hx).injective
  rw [← Obj.Hom.id_map (x.spec t B U)]
  apply (isClosed_eq (continuous_image v t B hx _) (continuous_image x t B hx _)).closure_subset
  apply closure_mono _ hu
  intro V (hv : B.Good V)
  simp only [Set.mem_ofPred, v.spec_eq_sp t hv, x.spec_eq_sp t hv, h.down_sp, Obj.Hom.id_map]

public theorem Place.projects [A.Dense] (v x : A.Place) (h : v.Each x) :
    v.Projects x :=
  ⟨h, fun t B U => v.down_spec_visible x h t B U (Dense.dense B U)⟩

end OAI.NumberTheory.BSD.AC

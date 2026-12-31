module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanOps

/-!
# API for the stationary model

`rawVac` and `exact_raw` use the contract `Solution` (verified separately).
We also give the explicit frame-Weyl formula and connection linearity.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false
noncomputable section

open SmoothBranching
open scoped SmoothBranching.PolyFamily

open SmoothBranching.CEFE
open scoped Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {p z : V 4}

lemma exact_raw [Solution] (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    Exact (raw p) 0 z 0 :=
  ⟨det_raw hp hz, dot_I_self (band_lt hz), Solution.unsplit hp hz⟩

lemma rawVac [Solution] (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    RawVac (raw p) z :=
  ⟨(contDiffAt_raw hp hz).differentiableAt (by simp), det_raw hp hz,
    Solution.unsplit hp hz, dot_I_self (band_lt hz)⟩

section
variable (p z : V 4)

lemma E_linear : IsLinearMap ℝ (E p z) := ⟨E_add p z, E_smul p z⟩

lemma psi_linear : IsLinearMap ℝ (psi p z) := by poly_fam

lemma curvature_flip (u w : V 4) :
    curvature p z u w = -curvature p z w u := by
  unfold curvature
  rw [skew_flip, (psi_linear p z).map_neg]

lemma get_rForm (i j : Fin 4) :
    (rForm p z).get i j = curvature p z (e4 i) (e4 j) := by
  apply get_two
  exact fun i j => curvature_flip ..

lemma on₂_rForm (u w : V 4) :
    on₂ (rForm p z) u w = curvature p z u w := by
  revert u
  refine eq_of_e4 (by poly_fam) (by poly_fam [E]; exact E_linear ..) fun i => ?_
  revert w
  refine eq_of_e4 (by poly_fam) (by poly_fam [E]; exact E_linear ..) fun j => ?_
  rw [on₂_e4, get_rForm]

end

lemma on₂_weyl_raw (hp : ‖p‖ < 1/100) (hz : x z ∈ band) (u w : V 4) :
    on₂ (weyl (raw p z)) u w = psi p z (skew u w) := by
  rw [weyl, on₂_pull, raw_r, on₂_rForm, curvature,
    ← cof_raw_mulVec, ← cof_raw_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_raw hp hz)),
    Matrix.one_mulVec, Matrix.one_mulVec]

lemma weyl_raw (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    weyl (raw p z) = two (fun i j => psi p z (skew (e4 i) (e4 j))) := by
  refine (Two.two_get _).symm.trans (congrArg two ?_)
  funext i j
  rw [← on₂_e4, on₂_weyl_raw hp hz]

section
variable (p z : V 4)

lemma α_linear : IsLinearMap ℝ (α p z) := ⟨α_add p z, α_smul p z⟩
lemma β_linear : IsLinearMap ℝ (β p z) := ⟨β_add p z, β_smul p z⟩
lemma γ_linear : IsLinearMap ℝ (γ p z) := ⟨γ_add p z, γ_smul p z⟩
lemma θ_linear : IsLinearMap ℝ (θ p z) := ⟨θ_add p z, θ_smul p z⟩

lemma gammaLC_linear : IsLinearMap ℝ (gammaLC p z) := by
  unfold gammaLC
  simp only [X, Y, τ, J, ← cross_eq]
  poly_fam [α, β, γ, θ, DFunLike.coe]
  · exact α_linear ..
  · exact β_linear ..
  · exact γ_linear ..
  · exact θ_linear ..
  · exact (fderiv ℝ ang z).isLinear

lemma schoutenLC_linear : IsLinearMap ℝ (schoutenLC p z) := by
  poly_fam [α, β, γ]
  · exact α_linear ..
  · exact γ_linear ..
  · exact β_linear ..

lemma conn_linear : IsLinearMap ℝ (conn p z) := by
  poly_fam [gammaLC, schoutenLC, E, DFunLike.coe]
  · exact E_linear ..
  · exact schoutenLC_linear ..
  · exact (fderiv ℝ (shift p) z).isLinear
  · exact gammaLC_linear ..

lemma conn_add (u w : V 4) : conn p z (u+w) = conn p z u + conn p z w :=
  (conn_linear p z).map_add u w

lemma conn_smul (r : ℝ) (u : V 4) : conn p z (r • u) = r • conn p z u :=
  (conn_linear p z).map_smul r u

lemma conn_expand (u : V 4) : conn p z u = ∑ i, u i • (raw p z).A i :=
  expand (conn p z) (conn_add p z) (conn_smul p z) u

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

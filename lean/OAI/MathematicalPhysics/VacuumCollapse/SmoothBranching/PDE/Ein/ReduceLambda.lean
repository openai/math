module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Einstein wave reduction with cosmological constant

Generalization of Ha2.1; see Gc2.1 and ADk1 for this use. A cosmological constant
adds a zeroth order term. `ricci_sub_eq` gives the modified Ricci identity.
`box_CΛ` states that gauge propagation is unchanged: the same `Q` applies
when using the new wave residual `FΛ` instead of `F`. Algebraically, `Q`
kills the correction (the metric is covariantly constant).

In addition to the residual operator, we define `PΛ` as corresponding lower
order part, and record regularity and basic identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

sb_fix_matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open Filter

local notation "Ix" => Fin 4
local notation "Vec" => V 4
local notation "M" => Mat 4 4

variable (Λ : ℝ)

/-- Reduced wave residual for cosmological constant Λ. -/
def FΛ (S : Vec → Settings) (g : Vec → M) (x : Vec) : M :=
  F S g x + (2 * Λ) • symmMat (g x)

def PΛ (s : Settings) (ds : Ix → Settings) (g : M) (dg : Ix → M) : M :=
  P s ds g dg - (2 * Λ) • symmMat g

theorem FΛ_zero : FΛ 0 = F := by
  funext S g x
  rw [FΛ, mul_zero, zero_smul, add_zero]

theorem PΛ_zero : PΛ 0 = P := by
  funext s ds g dg
  rw [PΛ, mul_zero, zero_smul, sub_zero]

theorem FΛ_wave (S : Vec → Settings) (g : Vec → M) (x : Vec) :
    FΛ Λ S g x = wavePrincipal (g x)⁻¹ g x - PΛ Λ (S x) (grad S x) (g x) (grad g x) := by
  rw [FΛ, F, PΛ, sub_sub_eq_add_sub, add_sub_right_comm]

theorem FΛ_congr {S S' : Vec → Settings} {g g' : Vec → M} {x : Vec}
    (hS : S =ᶠ[𝓝 x] S') (hg : g =ᶠ[𝓝 x] g') :
    FΛ Λ S g x = FΛ Λ S' g' x := by
  rw [FΛ, FΛ, F_congr hS hg, hg.eq_of_nhds]

theorem FΛ_translate (S : Vec → Settings) (g : Vec → M) (c x : Vec) :
    FΛ Λ (fun y => S (y + c)) (fun y => g (y + c)) x = FΛ Λ S g (x + c) := by
  rw [FΛ, FΛ, F_translate]

theorem PΛ_symm (s : Settings) (ds : Ix → Settings) (g : M) (dg : Ix → M) :
    (PΛ Λ s ds g dg).IsSymm :=
  (P_symm ..).sub ((isSymm_symmMat _).smul _)

variable {k : ℕ∞ω}

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {s : X → Settings} {ds : X → Ix → Settings}
  {g : X → M} {dg : X → Ix → M}

private theorem cd_cosmo {L : X → ℝ} (hL : ContDiffAt ℝ k L x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => (2 * L y) • symmMat (g y)) x :=
  (contDiffAt_const.mul hL).smul (symmMat.contDiff.contDiffAt.fun_comp x hg)

theorem PΛ_cd_var {L : X → ℝ} (hL : ContDiffAt ℝ k L x)
    (hs : ContDiffAt ℝ k s x) (hds : ContDiffAt ℝ k ds x)
    (hg : ContDiffAt ℝ k g x) (hdg : ContDiffAt ℝ k dg x) (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => PΛ (L y) (s y) (ds y) (g y) (dg y)) x :=
  (P_cd hs hds hg hdg hdet).sub (cd_cosmo hL hg)

theorem PΛ_cd (hs : ContDiffAt ℝ k s x) (hds : ContDiffAt ℝ k ds x)
    (hg : ContDiffAt ℝ k g x) (hdg : ContDiffAt ℝ k dg x) (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => PΛ Λ (s y) (ds y) (g y) (dg y)) x :=
  PΛ_cd_var contDiffAt_const hs hds hg hdg hdet

end

variable {S : Vec → Settings} {g : Vec → M} {x : Vec}

theorem FΛ_symm (S : Vec → Settings) (hs : ∀ᶠ y in 𝓝 x, (g y).IsSymm) :
    (FΛ Λ S g x).IsSymm :=
  (F_symm S hs).add ((isSymm_symmMat _).smul _)

theorem FΛ_regular (hS : ContDiffAt ℝ (k + 1) S x)
    (hg : ContDiffAt ℝ (k + 2) g x) (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (FΛ Λ S g) x :=
  (F_regular hS hg hdet).add (cd_cosmo contDiffAt_const (hg.of_le le_self_add))

/-! ### Reduction identities -/

theorem ricci_sub_eq [Reduction] (hS : ContDiffAt ℝ 1 S x)
    (hg : Coord.IsMetricAt 2 g x) :
    Coord.ricci g x - Λ • g x =
      ricExpr (S x) (g x) (C S g x) (grad (C S g) x) (FΛ Λ S g x) := by
  rw [Reduction.ricci_eq hS hg, ricExpr, ricExpr, FΛ, symmMat_of_isSymm hg.isSymm, smul_add,
    smul_smul, ← mul_assoc, one_div, inv_mul_cancel₀ two_ne_zero, one_mul, sub_sub]

theorem ricci_iff [Reduction] (hS : ContDiffAt ℝ 1 S x)
    (hg : Coord.IsMetricAt 2 g x) (hc : ∀ᶠ y in 𝓝 x, C S g y = 0) :
    Coord.ricci g x = Λ • g x ↔ FΛ Λ S g x = 0 := by
  have hgc : grad (C S g) x = 0 := (grad_congr (v := fun _ => 0) hc).trans (grad_const _ _)
  rw [← sub_eq_zero, ricci_sub_eq Λ hS hg, ricExpr, hgc, hc.self_of_nhds,
    symGrad_linear.map_zero, feed_zero, sub_zero, zero_sub, neg_eq_zero]
  exact smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)

theorem Q_metric (s : Settings) (ds : Ix → Settings) {m : M}
    (hs : m.IsSymm) (hd : m.det ≠ 0) (dm : Ix → M) :
    Q s ds m dm ((0, 0), (m, dm)) = 0 := by
  have hz : dFeed s ds m dm 0 0 = 0 := by
    funext i
    simp only [dFeed, Pi.zero_apply, feed_zero, zero_smul, Finset.sum_const_zero, add_zero]
  simp only [Q_apply, Qfun, hz, zero_add, ricExpr, symGrad_linear.map_zero, feed_zero,
    sub_zero, zero_sub]
  rw [Matrix.neg_mulVec, Matrix.smul_mulVec, (gaugePrincipal_linear m).map_smul,
    gaugePrincipal_mulVec hs hd, neg_add_cancel, smul_zero]

theorem box_CΛ [Reduction] (hS : ContDiffAt ℝ 2 S x) (hg : Coord.IsMetricAt 3 g x) :
    wavePrincipal (g x)⁻¹ (C S g) x =
      Q (S x) (grad S x) (g x) (grad g x)
        ((C S g x, grad (C S g) x), (FΛ Λ S g x, grad (FΛ Λ S g) x)) := by
  have h : FΛ Λ S g =ᶠ[𝓝 x] fun y => F S g y + (2 * Λ) • g y := by
    filter_upwards [hg.eventually_isSymm] with y hy
    rw [FΛ, symmMat_of_isSymm hy]
  have hdiff : DifferentiableAt ℝ (F S g) x :=
    (F_regular (k := 1) hS hg.contDiffAt hg.det_ne).differentiableAt one_ne_zero
  have hcorr : DifferentiableAt ℝ (fun y => (2 * Λ) • g y) x :=
    (hg.contDiffAt.differentiableAt (by decide)).const_smul (2 * Λ)
  rw [h.eq_of_nhds, grad_congr h, grad_add hdiff hcorr, grad_const_smul, Reduction.box_C hS hg]
  have shift (c) (f : M) (df) (r : ℝ) :
      ((c, f + r • g x, df + r • grad g x) : SourceVars) =
        (c, f, df) + r • ((0, 0), g x, grad g x) :=
    Prod.ext (show c = c + r • (0 : Vec × (Ix → Vec)) by rw [smul_zero, add_zero]) rfl
  rw [shift, map_add, map_smul, Q_metric _ _ hg.isSymm hg.det_ne, smul_zero, add_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein

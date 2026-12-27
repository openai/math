module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Thetas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism.Formula

/-!
# Norms of theta; changing the smoothing
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
variable [Palette] {u v a : Gauss ℤ} {K : Type} [Field K] [Algebra ℚ K] [IsAlgClosed K]

/-- Product over a fiber of `a`. -/
public theorem theta_norm
    (hK : Nonempty (K →ₐ[ℚ] ℂ)) (j : Qa →ₐ[ℚ] K)
    (hu : Mild u) (ha : a ≠ 0) (hc : (gNorm u).Coprime (gNorm a))
    {P : refE.pts K} (h : Safe u P) :
    ∏ᶠ Q : {Q // cmEt j a Q = P}, theta u j Q.val = theta u j P := by
  exact Prism.norm_impl hK j hu ha hc h

public theorem theta_norm_nat
    (hK : Nonempty (K →ₐ[ℚ] ℂ)) (j : Qa →ₐ[ℚ] K)
    (hu : Mild u) {n : ℕ} (hn : n ≠ 0) (hc : (gNorm u).Coprime n)
    {P : refE.pts K} (h : Safe u P) :
    ∏ᶠ Q : {Q // n • Q = P}, theta u j Q.val = theta u j P := by
  have e := theta_norm hK j hu (a := n) (by simpa) (by simpa) h
  rw [map_natCast] at e
  rw [show (⇑(n : Module.End ℤ (refE.pts K))) = (fun Q => n • Q) from
    funext (Module.End.natCast_apply n)] at e
  exact e

public theorem theta_normQ
    (hu : Mild u) (ha : a ≠ 0) (hc : (gNorm u).Coprime (gNorm a))
    {P : refE.pts Qa} (h : Safe u P) :
    ∏ᶠ Q : {Q // cm a Q = P}, thetaQ u Q.val = thetaQ u P :=
  theta_norm ⟨qbarComplex⟩ (.id ..) hu ha hc h

public theorem theta_smooth (hu : Mild u) (hv : Mild v)
    {P : refE.pts Qa} (h : Safe (u*v) P) :
    thetaQ u P ^ gNorm v / thetaQ u (cm v P) =
    thetaQ v P ^ gNorm u / thetaQ v (cm u P) := by
  exact Prism.smooth_impl hu hv h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Compatible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AVEuler


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

variable {K : Type} [Field K] [NumberField K] [Places K]

namespace AV

variable (A : AV K)

theorem eulerCompatible : A.EulerCompatible (-1/2) := by
  exact AVEulerImpl.compatible A

/-- The local factor at the center, via the identity component
of the special fiber of the Néron model. -/
theorem euler_eval_one (v : FPlace K) :
    (A.euler v).eval 1 =
      (Nat.card ((A.locAV v).special.neutral.pts (LocalRes v.Completion)) : ℂ) /
        (v.q : ℂ) ^ A.dim := by
  exact AVEulerImpl.count A v

theorem euler_degree (v : FPlace K) :
    (A.euler v).natDegree ≤ 2 * A.dim := by
  exact AVEulerImpl.degree A v

theorem weight_good (v : FPlace K) (hv : A.GoodAt v)
    {x : ℂ} (hx : x ∈ (A.euler v).roots) :
    ‖x‖ = (Real.sqrt v.q)⁻¹ := by
  exact AVEulerImpl.weight_good A v hv hx

theorem unram_ρT (v : FPlace K) (hv : A.GoodAt v) (ℓ : Nat.Primes) (hℓ : ℓ ≠ v.p) :
    v.inertia ≤ (A.ρT ℓ).ker := by
  exact AVEulerImpl.unram A v hv ℓ hℓ

end AV

namespace GS

open Polynomial

theorem eulerCompatible_Gm : (Gm K).EulerCompatible (-1) := by
  exact GmEulerImpl.compatible

theorem euler_Gm (v : FPlace K) :
    (Gm K).euler v = X - C ((v.q : ℂ)⁻¹) := by
  exact GmEulerImpl.euler v

theorem unram_ρT_Gm (v : FPlace K) (ℓ : Nat.Primes) (hℓ : ℓ ≠ v.p) :
    v.inertia ≤ ((Gm K).ρT ℓ).ker := by
  exact GmEulerImpl.unram v ℓ hℓ

end GS

private theorem ker_baseChange {Γ V k : Type*} [Group Γ] [AddCommGroup V]
    [CommRing k] [Module k V] (ρ : Representation k Γ V)
    (R : Type*) [CommRing R] [Algebra k R] :
    ρ.ker ≤ (ρ.baseChange R).ker := by
  intro g hg
  rw [MonoidHom.mem_ker] at *
  rw [Representation.baseChange_apply, hg, LinearMap.baseChange_one]

theorem AV.unram_ρV (A : AV K) (v : FPlace K) (hv : A.GoodAt v)
    (ℓ : Nat.Primes) (hℓ : ℓ ≠ v.p) :
    v.inertia ≤ (A.ρV ℓ).ker :=
  (A.unram_ρT v hv ℓ hℓ).trans (ker_baseChange _ _)

theorem AV.unram_ρVC (A : AV K) (v : FPlace K) (hv : A.GoodAt v)
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (hℓ : ℓ ≠ v.p) :
    v.inertia ≤ (A.ρVC ℓ).ker :=
  (A.unram_ρV v hv ℓ hℓ).trans (ker_baseChange _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

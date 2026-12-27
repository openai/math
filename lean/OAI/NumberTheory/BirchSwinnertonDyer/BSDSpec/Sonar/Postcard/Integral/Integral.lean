module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Statements
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Good
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reduction

/-!
# Integral realization of H¹ for modular tests

Inverse transpose on the Tate module; check compatibility with H¹ by
pairing, and with the division points.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace BSD BSD.Common

open Filter
open scoped Topology Matrix

namespace Integral

variable {K : Type} [Field K] [NumberField K] [Places K]

public structure MatrixOK (A : Points K) {g : ℕ} {ℓ : Nat.Primes}
    (r : Galois K →* Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[ℓ]) : Prop where
  h1 [Algebra ℚ_[ℓ] ℂ] (H : H1 A ℓ) (σ) :
    (r σ).charpoly.map ((algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])) =
      (H.ρ σ).charpoly ∧ (r σ = 1 → H.ρ σ = 1)
  unram (v : FPlace K) (hv : A.Good v.toPrime) (hne : ℓ ≠ v.p) : v.inertia ≤ r.ker
  lc (b : ℕ) (h : ℕ) (hb : b = ℓ.val ^ h) (ψ : ℤ_[ℓ] →+* ZMod b) :
    IsLocallyConstant (fun σ ↦ ψ.mapMatrix (r σ))
  fix (σ) (h : PadicInt.toZMod.mapMatrix (r σ) = 1) (x : A.geom) (hx : ℓ.val • x = 0) :
    A.act σ x = x

section Coord

variable {ℓ : Nat.Primes} {I : Type} [Fintype I] [DecidableEq I]
    (A : AV K) (B : Module.Basis I ℤ_[ℓ] (A.Tp ℓ))

def r : Galois K →* Matrix I I ℤ_[ℓ] where
  toFun σ := (LinearMap.toMatrix B B (A.ρT ℓ σ⁻¹))ᵀ
  map_one' := by simp
  map_mul' := by intros; rw [mul_inv_rev, map_mul, LinearMap.toMatrix_mul, Matrix.transpose_mul]

theorem unram (v : FPlace K) (hv : A.spec.Good v.toPrime) (hne : ℓ ≠ v.p) :
    v.inertia ≤ (r A B).ker := by
  intro σ hσ
  have h : A.ρT ℓ σ⁻¹ = 1 :=
    A.unram_ρT v ((good_spec A v).mp hv) ℓ hne (v.inertia.inv_mem hσ)
  change (LinearMap.toMatrix B B (A.ρT ℓ σ⁻¹))ᵀ = 1
  rw [h]
  simp

omit [Places K]

theorem fix (σ) (h : PadicInt.toZMod.mapMatrix (r A B σ) = 1)
    (x : A.spec.geom) (hx : ℓ.val • x = 0) : A.spec.act σ x = x := by
  have ht : PadicInt.toZMod.mapMatrix (r A B σ⁻¹) = 1 := by
    have e := congrArg (fun g ↦ PadicInt.toZMod.mapMatrix (r A B g)) (inv_mul_cancel σ)
    rwa [map_mul, map_mul, h, mul_one, map_one, map_one] at e
  change PadicInt.toZMod.mapMatrix (LinearMap.toMatrix B B (A.ρT ℓ _))ᵀ = 1 at ht
  rw [inv_inv] at ht
  have e : (A.ρₙ ℓ σ).toLinearMap = 1 := by
    apply (LinearMap.toMatrix (A.basisShort ℓ B) (A.basisShort ℓ B)).injective
    rw [← A.basisShort_ρₙ, LinearMap.toMatrix_one]
    apply Matrix.transpose_injective
    rw [Matrix.transpose_one]
    exact ht
  exact congrArg Subtype.val (LinearMap.congr_fun e ⟨x, hx⟩)

omit [NumberField K] in
theorem lc (b : ℕ) (h : ℕ) (hb : b = ℓ.val ^ h) (ψ : ℤ_[ℓ] →+* ZMod b) :
    IsLocallyConstant (fun σ ↦ ψ.mapMatrix (r A B σ)) := by
  subst b
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have he : Tendsto (fun τ : Galois K ↦ σ * τ⁻¹) (𝓝 σ) (𝓝 1) := by
    have c : Continuous (fun τ : Galois K ↦ σ * τ⁻¹) := by fun_prop
    simpa using c.tendsto σ
  filter_upwards [he.eventually (eventually_all.mpr fun i ↦ A.gal_eventually_smul (B i h))]
    with τ hτ
  ext i j
  change ψ ((LinearMap.toMatrix B B (A.ρT ℓ τ⁻¹)) j i) =
    ψ ((LinearMap.toMatrix B B (A.ρT ℓ σ⁻¹)) j i)
  have hs : (A.ρT ℓ τ⁻¹ (B i) - A.ρT ℓ σ⁻¹ (B i)) h = 0 := by
    change τ⁻¹ • B i h - σ⁻¹ • B i h = 0
    exact sub_eq_zero.mpr (eq_inv_smul_iff.mpr (by rw [← mul_smul]; exact hτ i))
  obtain ⟨x, hx⟩ := (Tate.apply_eq_zero_iff _ h).mp hs
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change ψ (B.coord j _) = ψ (B.coord j _)
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hx, map_nsmul, map_nsmul]
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem h1 [Algebra ℚ_[ℓ] ℂ] (H : H1 A.spec ℓ) (σ) :
    (r A B σ).charpoly.map (GS.toCoeff ℓ) =
      (H.ρ σ).charpoly ∧ (r A B σ = 1 → H.ρ σ = 1) := by
  let e := (Weil.iT A.toGS ℓ).symm
  let f (v) := (H.pair v).comp e.toAddMonoidHom
  let F : H.V →ₗ[ℂ] (I → ℂ) := {
    toFun v i := f v (B i)
    map_add' x y := funext fun i ↦ DFunLike.congr_fun (H.pair.map_add x y) _
    map_smul' a x := funext fun i ↦ DFunLike.congr_fun (H.pair.map_smul a x) _
  }
  have hs v (x : A.Tp ℓ) :
      f v x = ∑ i, GS.toCoeff ℓ (B.repr x i) * F v i := by
    conv_lhs => rw [← B.sum_repr x, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ H.linear v _ _ _ fun _ ↦ rfl
  have hi : Function.Injective F := by
    intro v w h
    apply H.pair_injective
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    change f v x = f w x
    rw [hs, hs, h]
  have hd : Module.finrank ℂ H.V = Module.finrank ℂ (I → ℂ) := by
    rw [A.spec_isAV.counted.shape.dimH1, Module.finrank_fintype_fun_eq_card,
      ← Module.finrank_eq_card_basis B, A.finrank_Tp, A.spec_dim]
  let g := LinearEquiv.ofBijective F
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  have he : H.ρ σ =
      g.symm.conj (Matrix.toLin' ((GS.toCoeff ℓ).mapMatrix (r A B σ))) := by
    refine LinearMap.ext fun v ↦ ?_
    change _ = g.symm ((Matrix.toLin' _) (g v))
    apply g.injective
    rw [g.apply_symm_apply]
    funext i
    change H.pair (H.ρ σ v) (e (B i)) = _
    rw [H.galois]
    change f v (A.ρT ℓ σ⁻¹ (B i)) = _
    rw [hs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = GS.toCoeff ℓ ((LinearMap.toMatrix B B (A.ρT ℓ σ⁻¹)) j i) * _
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [he, LinearEquiv.charpoly_conj, Matrix.charpoly_toLin']
  refine ⟨(Matrix.charpoly_map _ _).symm, fun h ↦ ?_⟩
  rw [h, map_one, Matrix.toLin'_one]
  exact LinearMap.ext fun _ ↦ g.symm_apply_apply _

end Coord

public theorem exists_matrix {A : Points K} (ha : A.IsAV) {g : ℕ}
    (hd : A.dim = g) (ℓ : Nat.Primes) :
    ∃ r : Galois K →* Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[ℓ], MatrixOK A r := by
  let X := ha.av
  have hd' : Module.finrank ℤ_[ℓ] (X.Tp ℓ) = 2*g := by
    rw [X.finrank_Tp, ← X.spec_dim, ← hd]; rfl
  let B := (Module.finBasis ℤ_[ℓ] (X.Tp ℓ)).reindex (finCongr hd')
  exact ⟨r X B, ⟨h1 X B, unram X B, lc X B, fix X B⟩⟩

end Integral

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

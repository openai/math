module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Factors.Factors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Wild.Wild
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Matrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Degree one somewhere prevents CM

Linear algebra: half-trace multiplicative on the
centralizer of a nonzero nilpotent operator in dimension two.
Use it on the image of End via a local inertia element, even
over finite extensions. Half-traces are then integers (by squaring).
Now apply trace separation!
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common CategoryTheory

open LinearMap in
private lemma central {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (hd : Module.finrank k V = 2)
    {N f g : Module.End k V} (hn : IsNilpotent N) (nz : N ≠ 0)
    (hf : Commute N f) (hg : Commute N g) :
    2 * trace k V (f*g) = trace k V f * trace k V g := by
  let b := Module.finBasisOfFinrankEq _ _ hd
  have aux (u) (hu : Commute N u) : trace k V u • N = (2:k) • (N*u) := by
    have h := Modular.Mat.polar (toMatrix b b N) (toMatrix b b u)
    rw [←toMatrix_mul,←toMatrix_mul,←hu.eq,←trace_eq_matrix_trace,←trace_eq_matrix_trace,
      ←trace_eq_matrix_trace,(isNilpotent_trace_of_isNilpotent hn).eq_zero,
      (isNilpotent_trace_of_isNilpotent (hu.isNilpotent_mul_right hn)).eq_zero] at h
    apply (toMatrix b b).injective
    rw [two_smul,map_add,h,map_smul]
    simp
  apply smul_left_injective k nz
  dsimp only
  rw [mul_smul,aux _ (hf.mul_right hg),mul_smul,
    aux _ hg,smul_comm (trace k V f),←smul_mul_assoc (trace k V f),aux _ hf,
    smul_mul_assoc,mul_assoc]

open Faltings

private lemma scalar {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
    (A : GS K) [A.IsAV] (p : Nat.Primes)
    (hd : Module.finrank ℚ_[p] (A.Vp p) = 2)
    (g : GalAbs K) (hn : IsNilpotent (A.ρV p g - 1)) (hne : A.ρV p g ≠ 1)
    (f : End A) :
    ∃ n : ℤ, f = n • 1 := by
  let t (x : End A) := LinearMap.trace ℤ _ (bettiEnd A x)
  have c (x : End A) : Commute (A.ρV p g - 1) (GS.onVpEnd p x) :=
    .sub_left (GS.onVp_comm p x g).symm (.one_left _)
  have tv x : LinearMap.trace _ _ (GS.onVpEnd p x) = t x :=
    (LinearMap.trace_baseChange (x.onTp p) _).trans (by rw [trace_betti,map_intCast])
  have r (x) : 2 * t (f*x) = t f * t x := by
    have h := central hd hn (sub_ne_zero.mpr hne) (c f) (c x)
    rw [←map_mul,tv,tv,tv] at h
    exact_mod_cast h
  have h : (2:ℤ) ∣ t f := by
    have : (2:ℤ) ∣ t f * t f := ⟨_,(r f).symm⟩
    simpa using Int.prime_two.dvd_or_dvd this
  obtain ⟨m,hm⟩ := h
  refine ⟨m, sub_eq_zero.mp (trace_separates A _ fun x => ?_)⟩
  rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_zsmul,map_sub,map_zsmul,zsmul_eq_mul]
  change t (f*x) - (m:ℤ) * t x = 0
  have e := r x
  rw [hm] at e
  linarith

open EC

variable (E : EC ℚ) {q : Nat.Primes}

private lemma rational (hd : E.degree q = 1)
    (K : Type) [Field K] [NumberField K] (f : E.toGS.HomOver E.toGS K) :
    ∃ m : ℤ, f = m • 𝟙 _ := by
  let A := E.toGS.bc (algebraMap ℚ K)
  let : Algebra K ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom.toAlgebra
  obtain ⟨p,hp⟩ := exists_ne q
  have h : ¬ (ratPlace q).inertia ≤ (E.ρV p).ker := by
    rw [←Factors.full_iff E hp,hd]; decide
  obtain ⟨g,hg,ne⟩ := Set.not_subset.mp h
  change E.ρV p g ≠ 1 at ne
  have d := E.finrank_Vp_eq_two p
  have det := Wild.det_inertia E hp
  have tr := (Wild.trace_test d det).mp (by rw [←Factors.degree_eq_finrank E hp,hd]; decide)
  let i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨m,hm,_,σ,hσ⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := (GalAbs.restrict i).range) (by rw [GalAbs.index_range_restrict]; exact Module.finrank_pos.ne') g
  let e := (E.resVp p i).toLinearEquiv
  let u := e.conjAlgEquiv ℚ_[p]
  have ue : u (E.ρV p (g^m)) = A.ρV p σ := by
    rw [←hσ]
    refine LinearMap.ext fun x => ?_
    change e (E.ρV p (GalAbs.restrict i σ) (e.symm x)) = _
    exact ((E.resVp p i).comm σ _).trans
      (congrArg _ (e.apply_symm_apply x))
  apply scalar A p (e.finrank_eq.symm.trans d) σ _ _ f
  · have hx := (ratPlace q).inertia.pow_mem hg m
    simpa only [map_sub,map_one,ue] using (Wild.nil d (det _ hx) (tr _ hx)).map u
  · rw [←ue, Ne, ←map_one u, u.injective.eq_iff, map_pow]
    intro eq
    let b := Module.finBasisOfFinrankEq _ _ d
    apply ne
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_one]
    apply Modular.Mat.unip_eq (n := m)
    · rw [LinearMap.det_toMatrix]; exact det g hg
    · rw [←LinearMap.trace_eq_matrix_trace]; exact tr g hg
    · exact_mod_cast hm.ne'
    · rw [LinearMap.toMatrix_pow,eq,LinearMap.toMatrix_one]

open GS.NatHom

public theorem nonCM_of_one (hd : E.degree q = 1)
    (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (f : E.toGS.HomOver E.toGS K) :
    ∃ m : ℤ, f = m • 𝟙 _ := by
  obtain ⟨F,_,u,rfl⟩ := GS.exists_hom_finite_base f
  let : NumberField F := {}
  obtain ⟨m,hm⟩ := rational E hd F u
  refine ⟨m,?_⟩
  rw [hm]
  exact (zsmul_extendOver _ _).trans (congrArg _ id_extendOver)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

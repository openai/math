module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Counts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.TaylorConductor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalBasic

/-!
# Identification by conductor exponents
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Complex Filter Set Topology
open scoped ComplexOrder

open Elliptic BSD BSD.Common Cubic MeasureTheory
open scoped LocalNorm

private theorem max_pow (F : Type) [NontriviallyNormedField F] [LocalFld F]
    (x : LocalInt F) (i : ℕ) :
    x ∈ (IsLocalRing.maximalIdeal (LocalInt F)) ^ i ↔
      ∃ y : F, ‖y‖ < 1 ∧ ‖x‖ ≤ ‖y‖ ^ i := by
  let I := IsLocalRing.maximalIdeal (LocalInt F)
  constructor
  · intro hx
    obtain ⟨y,e⟩ := (inferInstance : I.IsPrincipal).principal
    change I = Ideal.span {y} at e
    change x ∈ I ^ i at hx
    rw [e,Ideal.span_singleton_pow,Ideal.mem_span_singleton,LocalInt.dvd_iff,norm_pow] at hx
    have : y ∈ I := by rw [e]; exact Ideal.mem_span_singleton_self _
    exact ⟨y,LocalInt.mem_maximalIdeal_iff.mp this,hx⟩
  · rintro ⟨y,hy,hx⟩
    let z : LocalInt F := ⟨y,hy.le⟩
    have : z ∈ I := LocalInt.mem_maximalIdeal_iff.mpr hy
    have : z^i ∈ I^i := Ideal.pow_mem_pow this i
    exact Ideal.mem_of_dvd _ (LocalInt.dvd_iff.mpr (by rw [norm_pow]; exact hx)) this

variable (p : Nat.Primes)

private theorem lower_aux
    (K F : Type) [NontriviallyNormedField K] [LocalFld K]
    [NontriviallyNormedField F] [LocalFld F] [NormedAlgebra K F]
    [Algebra.IsAlgebraic K F] (i : ℕ) :
    {σ : Gal(F/K) | ∀ x : F, ‖x‖ ≤ 1 → ∃ y : F, ‖y‖ < 1 ∧ ‖σ x - x‖ ≤ ‖y‖^(i+1)} =
      localLower K F i := by
  let _ := galIntAction K F
  ext σ
  constructor
  · intro h x
    exact (max_pow F _ _).mpr (h x x.prop)
  · intro h x hx
    exact (max_pow F _ _).mp (h ⟨x,hx⟩)
private theorem lower_eq
    (F : FiniteGaloisIntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) (i : ℕ) :
    lower p F i = SetLike.coe (localLower ℚ_[p] F i) := by
  exact lower_aux ℚ_[p] F i

private theorem upper_eq (u : ℝ) : upper p u = localUpper ℚ_[p] u := by
  ext σ
  rw [SetLike.mem_coe,mem_localUpper]
  simp_rw [upper,lower_eq]
  rfl

open scoped TensorProduct nonZeroDivisors
open Module

set_option maxHeartbeats 35000

private theorem invariant_finrank (ℓ : Nat.Primes) {G M : Type} [Group G]
    [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M]
    (ρ : Representation ℤ_[ℓ] G M) :
    finrank ℤ_[ℓ] ρ.invariants = finrank ℚ_[ℓ] (ρ.baseChange ℚ_[ℓ]).invariants := by
  refine (Module.finrank_baseChange (R := ℚ_[ℓ])).symm.trans
    (LinearEquiv.ofBijective (ρ.baseChangeInvariantsMap ℚ_[ℓ]) ?_).finrank_eq
  constructor
  · intro x y h
    exact Module.Flat.lTensor_preserves_injective_linearMap _
      ρ.invariants.injective_subtype (congrArg Subtype.val h)
  rintro ⟨x,hx⟩
  let i := TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] M 1
  obtain ⟨⟨m,s⟩,e⟩ := IsLocalizedModule.surj ℤ_[ℓ]⁰ i x
  have e' : algebraMap ℤ_[ℓ] ℚ_[ℓ] s • x = i m := by rw [algebraMap_smul]; exact e
  have hm : m ∈ ρ.invariants := by
    intro g
    have h : i (ρ g m) = i m := by
      change ρ.baseChange ℚ_[ℓ] g (i m) = _
      rw [← e',map_smul,hx]
    obtain ⟨t,h⟩ := IsLocalizedModule.exists_of_eq (S := ℤ_[ℓ]⁰) h
    exact smul_right_injective _ (nonZeroDivisors.ne_zero t.prop) h
  let t := algebraMap ℤ_[ℓ] ℚ_[ℓ] s
  refine ⟨t⁻¹ • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] (⟨m,hm⟩ : ρ.invariants)),?_⟩
  rw [map_smul]
  apply Subtype.ext
  change t⁻¹ • i m = x
  have t0 : t ≠ 0 := (IsLocalization.map_units ℚ_[ℓ] s).ne_zero
  rw [←e',inv_smul_smul₀ t0]

private theorem card_fixed
    (ℓ : Nat.Primes) {K : Type} [Field K] [CharZero K] (A : AV K)
    (H : Subgroup (GalAbs K))
    {X : Type} [AddCommGroup X] (e : X ≃+ A.pts (AlgebraicClosure K)) :
    Nat.card {x : X | ∃ y : ℕ → X, y 0 = 0 ∧ y 1 = x ∧ ∀ n,
      ℓ.val • y (n+1) = y n ∧ ∀ σ ∈ H, σ • e (y n) = e (y n)} =
    ℓ.val ^ finrank ℚ_[ℓ] (inertiaSpace (A.ρV ℓ) H) := by
  let T := inertiaSpace (A.ρT ℓ) H
  have r : finrank ℤ_[ℓ] T = finrank ℚ_[ℓ] (inertiaSpace (A.ρV ℓ) H) :=
    invariant_finrank ℓ ((A.ρT ℓ).comp H.subtype)
  let f : T →+ X :=
    e.symm.toAddMonoidHom.comp ((Tate.eval 1).comp T.subtype.toAddMonoidHom)
  rw [←r]
  suffices w : {x : X | ∃ y : ℕ → X, y 0 = 0 ∧ y 1 = x ∧ ∀ n,
      ℓ.val • y (n+1) = y n ∧ ∀ σ ∈ H, σ • e (y n) = e (y n)} = f.range by
    rw [w]
    refine (Tate.card_of_kernel (p := ℓ) 1 f.rangeRestrict f.rangeRestrict_surjective ?_).trans (by simp)
    intro t
    rw [Subtype.ext_iff,pow_one]
    change e.symm (t.1 1) = 0 ↔ _
    rw [AddEquiv.map_eq_zero_iff]
    constructor
    · intro h
      let y : A.Tp ℓ := ⟨fun n => t.1 (n+1),h,fun n => t.1.step (n+1)⟩
      have ym : y ∈ T := fun σ => Tate.ext fun n => DFunLike.congr_fun (t.2 σ) (n+1)
      exact ⟨⟨y,ym⟩,Subtype.ext (Tate.ext fun n => t.1.step n)⟩
    · rintro ⟨y,rfl⟩
      exact (y.1.step 0).trans y.1.apply_zero
  ext x
  constructor
  · rintro ⟨y,y0,rfl,hy⟩
    let t : A.Tp ℓ := ⟨fun n => e (y n),by simp [y0],fun n => by rw [←map_nsmul,(hy n).1]⟩
    have tm : t ∈ T := fun σ => Tate.ext fun n => (hy n).2 _ σ.prop
    exact ⟨⟨t,tm⟩,e.symm_apply_apply _⟩
  · rintro ⟨t,rfl⟩
    refine ⟨fun n => e.symm (t.1 n),by simp,rfl,fun n => ⟨by rw [←map_nsmul,Tate.step],?_⟩⟩
    intro σ hσ
    rw [e.apply_symm_apply]
    exact DFunLike.congr_fun (t.2 ⟨σ,hσ⟩) n

open scoped Classical
variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

private theorem card_geom
    (K : Type) [Field K] [CharZero K] (ℓ : Nat.Primes)
    (H : Subgroup (GalAbs K)) (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) :
    Nat.card {x : Points E (AlgebraicClosure K) | ∃ y : ℕ → _, y 0 = 0 ∧ y 1 = x ∧ ∀ n : ℕ,
      ℓ.val • y (n+1) = y n ∧ ∀ σ ∈ H, act K σ (y n) = y n} =
    ℓ.val ^ finrank ℚ_[ℓ] (inertiaSpace ((ec E).ρV ℓ)
      (H.map (GalAbs.restrict i).toMonoidHom)) := by
  let A := (ec E).toAV.bc (algebraMap ℚ K)
  let e : Points E (AlgebraicClosure K) ≃+ A.pts (AlgebraicClosure K) :=
    ofPt E (algebraMap ℚ (AlgebraicClosure K))
  have square (σ : GalAbs K) (x) : σ • e x = e (act K σ x) :=
    map_ofPt E (σ.toAlgHom.restrictScalars ℚ) x
  have c := card_fixed ℓ A H e
  simp_rw [square,e.injective.eq_iff] at c
  rw [c]
  congr 1
  refine (inertiaEquiv ((ec E).resVp ℓ i) H).toLinearEquiv.finrank_eq.symm.trans ?_
  refine congrArg (fun S : Submodule ℚ_[ℓ] ((ec E).Vp ℓ) => finrank ℚ_[ℓ] S) ?_
  ext x
  rw [mem_inertiaSpace,mem_inertiaSpace]
  constructor
  · rintro h _ ⟨σ,hσ,rfl⟩
    exact h _ hσ
  · exact fun h _ hσ => h _ ⟨_,hσ,rfl⟩

private theorem card_lift (ℓ : Nat.Primes) (u : ℝ) :
    Nat.card (liftable E p ℓ u) =
    ℓ.val ^ finrank ℚ_[ℓ] (inertiaSpace ((ec E).ρV ℓ)
      ((ratPlace p).absUpper u)) := by
  simp_rw [liftable,upper_eq]
  exact card_geom E ℚ_[p] ℓ (localUpper ℚ_[p] u) (ratPlace p).prolong

theorem Records.conductor {E : WeierstrassCurve ℚ} {P : Page} (h : Records E P) :
    Conductor E P.N := by
  let _ := h.elliptic
  rw [h.page,EC.page_N]
  refine ⟨(ec E).conductor_pos,fun q => ?_⟩
  let L := auxPrime (ratPlace q)
  refine ⟨fun u => finrank ℚ_[L] (inertiaSpace ((ec E).ρV L) ((ratPlace q).absUpper u)),
    ?_,(ec E).codim_integrableOn ..,(ec E).factorization_conductor q⟩
  intro ℓ hℓ u hu
  rw [card_lift]
  congr 1
  have e := (ec E).codim_eq hℓ hu
  rw [EC.codim,EC.codimAux] at e
  exact_mod_cast sub_right_inj.mp e.symm

theorem inertia_dimension (m : Minimal E) (W : WeierstrassCurve ℤ)
    (w : W.baseChange ℚ = E) (p ℓ : Nat.Primes) (hℓ : ℓ ≠ p) :
    Nat.card (liftable E p ℓ 0) = ℓ.val ^ (pointPolynomial W p).natDegree := by
  rw [card_lift,FPlace.absUpper,localUpper_nonpos _ le_rfl,
    degree_pointPolynomial E m W w,EC.degree_eq_finrank _ hℓ]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor

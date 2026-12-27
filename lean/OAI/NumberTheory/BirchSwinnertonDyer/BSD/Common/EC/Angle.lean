module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Exception
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Choice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Mist
import Mathlib.RingTheory.LocalRing.Module

/-!
# The only rational quotient

The Tate-line argument excluding eigenfunctionals at the "wrong" character.
We use nonsplitting in Tate coordinates.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand _root_.CategoryTheory CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology _root_.Matrix

open Hodge Function
open scoped TensorProduct

section

variable {G k V K : Type*} [Field k] [Field K] [Algebra k K]
    (χ κ s : G → k)
    (sq : ∀ g, χ g * χ g = 1)
    (nz : ∀ g, κ g ≠ 0)

local notation "i" => algebraMap k K

/-- Local eigenvector, in Tate coordinates: the two coordinates in K
describe a vector fixed after inverse twist. -/
private def Beam (η : G → K) (x y : K) :=
  (x ≠ 0 ∨ y ≠ 0) ∧ ∀ g,
    i (χ g) * (i (κ g) * x + i (s g) * y) = η g * x ∧
    i (χ g) * y = η g * y

include sq
include nz in
private theorem beam [AddCommGroup V] [Module k V]
    (ρ : G → V →ₗ[k] V) (b : Module.Basis (Fin 2) k V)
    (low : ∀ g, ρ g (b 0) = (χ g * κ g) • b 0)
    (high : ∀ g, ρ g (b 1) = χ g • (b 1 + s g • b 0))
    (η : G → K) (l : V →ₗ[k] K) (ne : ∃ y, l y ≠ 0)
    (hl : ∀ g w, η g * l (ρ g w) = i (κ g) * l w) :
    Beam χ κ s η (l (b 1)) (-l (b 0)) := by
  constructor
  · obtain ⟨w,h⟩ := ne
    contrapose! h
    rw [← b.sum_repr w,Fin.sum_univ_two]
    simp [h.1,neg_eq_zero.mp h.2]
  intro g
  have ht : i (χ g) * i (χ g) = 1 := by rw [← map_mul,sq,map_one]
  have bot : η g * (i (χ g) * l (b 0)) = l (b 0) := by
    have h := hl g (b 0)
    rw [low,map_smul,Algebra.smul_def,map_mul] at h
    apply mul_left_cancel₀ ((map_ne_zero i).mpr (nz g))
    linear_combination h
  constructor
  · have h := hl g (b 1)
    rw [high,map_smul,map_add,map_smul,Algebra.smul_def,Algebra.smul_def] at h
    linear_combination -(i (χ g)) * h + i (χ g) * i (s g) * bot + η g * l (b 1) * ht
  · linear_combination i (χ g) * bot - η g * l (b 0) * ht

private theorem only
    (non : ∀ c, ¬∀ g, s g = c - κ g * c)
    (η : G → K) {x y : K} (h : Beam χ κ s η x y)
    (g : G) : η g = i (χ g) * i (κ g) := by
  have : y = 0 := by
    by_contra hy
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one k hy
    apply non (f x)
    intro a
    obtain ⟨hx,ha⟩ := h.2 a
    rw [← mul_right_cancel₀ hy ha] at hx
    have e : κ a • x + s a • y = x := by
      rw [Algebra.smul_def,Algebra.smul_def]
      exact mul_left_cancel₀ ((map_ne_zero i).mpr (left_ne_zero_of_mul_eq_one (sq a))) hx
    rw [eq_sub_iff_add_eq,add_comm]
    simpa [hf] using congrArg f e
  subst y
  have hx := h.1.resolve_right (not_not_intro rfl)
  apply mul_right_cancel₀ hx
  simpa [mul_assoc] using (h.2 g).1.symm

end

variable {E : EC ℚ} {p : Primes} {S : Finset Primes} {τ : Branch p}

private theorem lens {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (q : PrimeSpectrum R) (h : q ∈ Module.support R M) :
    ∃ f : M →ₗ[R] q.asIdeal.ResidueField, ∃ x, f x ≠ 0 := by
  let K := q.asIdeal.ResidueField
  have := (Module.mem_support_iff_nontrivial_residueField_tensorProduct q).mp h
  have : ∃ x : M, (1 : K) ⊗ₜ[R] x ≠ 0 := by
    by_contra! a
    obtain ⟨y,hy⟩ := exists_ne (0 : K ⊗[R] M)
    apply hy
    clear hy
    induction y with
    | add _ _ h k => rw [h,k,zero_add]
    | tmul r x => rw [← mul_one r,← smul_eq_mul,← TensorProduct.smul_tmul',a,smul_zero]
  obtain ⟨x,hx⟩ := this
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero K hx
  exact ⟨(f.restrictScalars R).comp (TensorProduct.mk _ _ _ 1),x,hf⟩

private theorem lens_local (hs : E.Eligible p S) (q : PrimeSpectrum (Λ p))
    (h : q ∈ Module.support (Λ p) ((hs.poise τ).toCRep.H 2)) :
    ∃ f : (E.cofShape → Λ p) →ₗ[Λ p] q.asIdeal.ResidueField, (∃ x, f x ≠ 0) ∧
      ∀ (g : GalAbs ℚ_[p]) x, f (E.gear p (wind τ) ((ratPlace p).loc g) *ᵥ x) =
        algebraMap ℤ_[p] _ (cyc _ p g) * f x := by
  let M := (hs.poise τ).toCRep
  obtain ⟨e⟩ := Length.local_fog M p
  obtain ⟨l,x,hx⟩ := lens q (e.support_eq ▸ h)
  obtain ⟨x,rfl⟩ := (M.fog p).mkQ_surjective x
  let f := l.comp (M.fog p).mkQ
  refine ⟨f,⟨x,hx⟩,fun g y => ?_⟩
  change f (M.ρ g y) = _ * f y
  rw [IsScalarTower.algebraMap_apply _ (Λ p),← Algebra.smul_def,← map_smul,
    ← sub_eq_zero,← map_sub]
  rw [LinearMap.comp_apply,show (M.fog p).mkQ _ = 0 from
    (Submodule.Quotient.mk_eq_zero _).mpr (M.mem_fog p g y),map_zero]


private theorem lens_cross {R S K ι : Type} [CommRing R] [CommRing S] [Field K]
    [Algebra R K] [Algebra S K] [Fintype ι] [DecidableEq ι]
    (f : (ι → R) →ₗ[R] K) (h : ∃ x, f x ≠ 0) :
    ∃ l : (ι → S) →ₗ[S] K, (∃ y, l y ≠ 0) ∧
      ∀ (A : Matrix ι ι R) (B : Matrix ι ι S) (c : K),
        (∀ i j, algebraMap R K (A i j) = algebraMap S K (B i j)) →
        (∀ x, f (A *ᵥ x) = c * f x) →
        ∀ y, l (B *ᵥ y) = c * l y := by
  let w (i : ι) := f (Pi.single i 1)
  have fx (x) : f x = ∑ i, x i • w i := by
    simp only [w,← map_smul,← map_sum]
    congr 1
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  let l : (ι → S) →ₗ[S] K :=
    { toFun := fun y => ∑ i, y i • w i
      map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' _ _ := by simp [mul_smul,Finset.smul_sum] }
  have ly (y) : l y = ∑ i, y i • w i := rfl
  have ls (i) : l (Pi.single i 1) = w i := by simp [ly,Pi.single_apply]
  refine ⟨l,?_,fun A B c eqv Aeq y => ?_⟩
  · contrapose! h
    intro x
    simp [fx,← ls,h]
  have single (i) : l (B *ᵥ Pi.single i 1) = c * l (Pi.single i 1) := by
    rw [ls,show w i = _ from rfl,← Aeq,fx,ly]
    simp [Matrix.mulVec_single,Matrix.col, Algebra.smul_def,eqv]
  rw [show y = ∑ i, y i • Pi.single i (1 : S) by
    ext i; simp [Finset.sum_apply,Pi.single_apply]]
  simp only [map_sum,map_smul,Matrix.mulVec_sum,Matrix.mulVec_smul,single,Finset.mul_sum, mul_smul_comm]

public theorem Eligible.pole_inj (q : Ideal (Λ p)) [q.IsPrime]
    (hp : (p.val:Λ p) ∉ q) :
    Injective (algebraMap ℤ_[p] q.ResidueField) := by
  have pne : (p.val:q.ResidueField) ≠ 0 := by
    rw [← map_natCast (algebraMap (Λ p) _),Ne,Ideal.algebraMap_residueField_eq_zero]
    exact hp
  rw [injective_iff_map_eq_zero]
  intro x
  contrapose
  intro h
  rw [PadicInt.unitCoeff_spec h,map_mul,map_pow,map_natCast]
  exact mul_ne_zero ((Units.isUnit _).map _).ne_zero (pow_ne_zero _ pne)

public theorem Eligible.Except.only_wind {hs : E.Eligible p S} {q : Ideal (Λ p)} [q.IsPrime]
    (h : hs.Except τ q) (hp : (p.val:Λ p) ∉ q) :
    ∃ χ : GalAbs ℚ_[p] →ₜ* ℤ, ∀ g : GalAbs ℚ_[p],
      algebraMap (Λ p) q.ResidueField (wind τ ((ratPlace p).loc g)) =
        (χ g : q.ResidueField) * algebraMap ℤ_[p] _ (cyc _ p g) := by
  rcases h with ⟨⟨ℓ,hne,hℓ⟩,_,supp⟩
  obtain d|⟨C,_⟩ := E.pg_or_capstan p
  · exact (hℓ (d.smooth ℓ hne)).elim
  let K := q.ResidueField
  let : Algebra ℚ_[p] K := (IsFractionRing.lift (pole_inj q hp)).toAlgebra
  let η (g : GalAbs ℚ_[p]) := algebraMap (Λ p) K (wind τ ((ratPlace p).loc g))
  have nz (g) : η g ≠ 0 := (((Group.isUnit _).map (wind τ)).map _).ne_zero
  let ν (g) := algebraMap ℤ_[p] K (cyc _ p g) / η g
  obtain ⟨f,nf,hf⟩ := lens_local hs _ supp
  obtain ⟨l,nl,hl⟩ := lens_cross (S := ℚ_[p]) f nf
  let V := (E.cof.atPrime p p).V
  have act (g : GalAbs ℚ_[p]) : ∀ y, l (V.ρ g y) = ν g * l y := by
    let δ := E.cof.act p ((ratPlace p).loc g)
    apply hl (δ.map (algebraMap _ (Λ p))) (δ.map (algebraMap _ ℚ_[p]))
    · intro i j
      rw [Matrix.map_apply,Matrix.map_apply,← IsScalarTower.algebraMap_apply]
      exact (IsFractionRing.lift_algebraMap (pole_inj q hp) _).symm
    · intro x
      have t := hf g x
      rw [gear_apply,Matrix.smul_mulVec,map_smul,Algebra.smul_def] at t
      apply mul_left_cancel₀ (nz g)
      rw [← mul_assoc (η g) (ν g), show η g * ν g = _ from mul_div_cancel₀ _ (nz g)]
      exact t
  let κ (g : GalAbs ℚ_[p]) : ℚ_[p] := algebraMap ℤ_[p] _ (cyc _ p g)
  let χ (g : GalAbs ℚ_[p]) : ℚ_[p] := C.χ g
  have sq (g) : χ g * χ g = 1 := by
    unfold χ
    rcases Int.isUnit_iff.mp ((Group.isUnit g).map C.χ) with h|h <;> simp [h]
  have eq (g) : algebraMap ℚ_[p] K (κ g) = algebraMap ℤ_[p] _ (cyc _ p g) :=
    IsFractionRing.lift_algebraMap (pole_inj q hp) _
  obtain ⟨b,s,low,high,ns⟩ := C.basis p
  have bh : Beam χ κ s η (l (b 1)) (-l (b 0)) := by
    refine beam χ κ s sq (fun g => ((cyc _ p g).isUnit.map _).ne_zero) V.ρ b low high η l nl ?_
    intro g y
    erw [eq, act g y, ← mul_assoc, show η g * ν g = _ from mul_div_cancel₀ _ (nz g)]
    rfl
  refine ⟨C.χ, fun g => ?_⟩
  change η g = _
  rw [only χ κ s sq (fun c h => ns c (Filter.Eventually.of_forall (fun i => h i))) η bh, eq]
  rw [← map_intCast (algebraMap ℚ_[p] K)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

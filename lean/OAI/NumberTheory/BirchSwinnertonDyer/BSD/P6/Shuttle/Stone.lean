module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Orbit
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Integral primitive evaluation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle

/-!
## The wild coefficient ring

For a positive exponent j, build ℤp[ζ] for ζ primitive of order p^j
as a tight DVR. If maximal, the ideal contains p and so ζ−1;
and mod ζ−1 our ring is just 𝔽p. Thus tight with principal maximal ideal.
Factorization using its separated powers gives domain and DVR.
-/

section

open Module Polynomial Patch

variable (p : Nat.Primes) (j : ℕ)
local notation "Z" => ℤ_[p.val]
local notation "q" => p.val ^ j

structure Halo {O : Type} [CommRing O] [Algebra ℤ_[p.val] O] (ζ : O) : Prop where
  prim : IsPrimitiveRoot ζ (p.val ^ j)
  basis : ∃ b : Basis (Fin (Nat.totient (p.val ^ j))) ℤ_[p.val] O, ∀ i, b i = ζ ^ i.val

variable {O : Type} [CommRing O] [Algebra ℤ_[p.val] O]

omit [Algebra ℤ_[p.val] O] in
private lemma pi_dvd (hj : 0 < j) (ζ : O) (root : (cyclotomic (q) O).IsRoot ζ) :
    ζ - 1 ∣ (p.val : O) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [← eval_one_cyclotomic_prime_pow j]
  obtain ⟨f,h⟩ := dvd_iff_isRoot.mpr root
  change cyclotomic (p.val ^ (j + 1)) O = _ at h
  rw [h, eval_mul, eval_sub, eval_X, eval_C, ← neg_sub ζ 1]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr dvd_rfl) _

private lemma max_pi [Module.Finite ℤ_[p.val] O] (hj : 0 < j)
    (ζ : O) (root : (cyclotomic (q) O).IsRoot ζ)
    {n} (b : Basis (Fin n) Z O) (hb : ∀ i, b i = ζ ^ i.val)
    (I : Ideal O) [I.IsMaximal] :
    I = Ideal.span {ζ - 1} := by
  have under : I.under Z = Ideal.span {(p.val : Z)} :=
    (IsLocalRing.eq_maximalIdeal inferInstance).trans PadicInt.maximalIdeal_eq_span_p
  let f := algebraMap Z O
  have hp : (p.val : O) ∈ I := by
    rw [← map_natCast f]
    change (p.val : Z) ∈ I.under Z
    rw [under]
    exact Ideal.subset_span (Set.mem_singleton _)
  let red := Ideal.Quotient.mk I
  have : CharP (O ⧸ I) p.val :=
    (CharP.charP_iff_prime_eq_zero p.prop).mpr (by
      rw [← map_natCast red]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  have hz : ζ - 1 ∈ I := by
    have live : red (ζ - 1) ^ (p.val ^ j) = 0 := by
      rw [map_sub, map_one, sub_pow_char_pow, ← map_pow,
        isRoot_of_unity_of_root_cyclotomic (Nat.mem_divisors.mpr ⟨dvd_rfl, pow_ne_zero _ p.prop.ne_zero⟩) root,
        map_one, one_pow, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by_contra fun h => pow_ne_zero _ h live)
  have le : Ideal.span {ζ - 1} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)
  refine le_antisymm (fun x hx => Ideal.mem_span_singleton.mpr ?_) le
  let c : Z := ∑ i, b.repr x i
  have d : ζ - 1 ∣ x - f c := by
    conv_rhs => lhs; rw [← b.sum_repr x]
    unfold c
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun i _ => ?_)
    rw [Algebra.smul_def, hb, ← mul_sub_one]
    exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one _ _) _
  have dc : (p.val : Z) ∣ c := by
    have sub : x - f c ∈ I := le (Ideal.mem_span_singleton.mpr d)
    have : f c ∈ I := sub_sub_cancel x (f c) ▸ I.sub_mem hx sub
    change c ∈ I.under Z at this
    rw [under] at this
    exact Ideal.mem_span_singleton.mp this
  have d' : (p.val : O) ∣ f c := map_natCast f p.val ▸ map_dvd f dc
  exact sub_add_cancel x (f c) ▸ dvd_add d ((pi_dvd p j hj ζ root).trans d')

open IsLocalRing

private lemma tight_dvr {R : Type} [CommRing R] [TopologicalSpace R] [Tight R]
    (π : R) (h : maximalIdeal R = Ideal.span {π}) (nz : ∀ n : ℕ, π ^ n ≠ 0) :
    ∃ _ : IsDomain R, IsDiscreteValuationRing R := by
  have fac (x : R) (hx : x ≠ 0) : ∃ (n : ℕ) (u : Rˣ), x = π ^ n * u := by
    have fin : FiniteMultiplicity π x := by
      by_contra hfin
      exact hx (Tight.zero_of_mem R R (fun n => by
        rw [Tight.layer_self, h, Ideal.span_singleton_pow]
        exact Ideal.mem_span_singleton.mpr (by_contra fun hn => hfin ⟨n, fun h' =>
          hn ((pow_dvd_pow π n.le_succ).trans h')⟩)))
    obtain ⟨c,eq,hc⟩ := fin.exists_eq_pow_mul_and_not_dvd
    have hu : IsUnit c := by
      by_contra hn
      change c ∈ maximalIdeal R at hn
      rw [h] at hn
      exact hc (Ideal.mem_span_singleton.mp hn)
    exact ⟨_, hu.unit, eq⟩
  have : NoZeroDivisors R := by
    constructor
    intro a b he
    by_contra! hn
    obtain ⟨i,u,rfl⟩ := fac a hn.1
    obtain ⟨k,v,rfl⟩ := fac b hn.2
    rw [mul_mul_mul_comm, ← pow_add, ← Units.val_mul] at he
    apply nz (i+k)
    apply (u*v).isUnit.mul_right_cancel
    rw [he, zero_mul]
  have : IsDomain R := NoZeroDivisors.to_isDomain _
  refine ⟨this, IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ?_⟩
  refine ⟨π, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal π (by simpa using nz 1) h, ?_⟩
  intro x hx
  obtain ⟨k,u,eq⟩ := fac x hx
  exact ⟨k,u,eq.symm⟩

private lemma seal_halo [TopologicalSpace O] [IsModuleTopology ℤ_[p.val] O]
    [CharZero O] [Module.Finite ℤ_[p.val] O]
    (hj : 0 < j) (ζ : O) (root : (cyclotomic (q) O).IsRoot ζ)
    (b : Basis (Fin (Nat.totient (q))) Z O) (hb : ∀ i, b i = ζ ^ i.val) :
    ∃ _ : IsDomain O, Tight O ∧ IsDiscreteValuationRing O ∧ Halo p j ζ := by
  have : IsLocalRing O := by
    obtain ⟨I,hI⟩ := Ideal.exists_maximal O
    exact .of_unique_max_ideal ⟨I, hI, fun J hJ =>
      (max_pi p j hj ζ root b hb J).trans (max_pi p j hj ζ root b hb I).symm⟩
  have : Tight O := Tight.of_finite Z O
  have nz (n : ℕ) : (ζ - 1) ^ n ≠ 0 := by
    intro hz
    have := pow_dvd_pow_of_dvd (pi_dvd p j hj ζ root) n
    rw [hz, ← Nat.cast_pow, zero_dvd_iff] at this
    exact Nat.cast_ne_zero.mpr (pow_ne_zero n p.prop.ne_zero) this
  obtain ⟨domain,dvr⟩ := tight_dvr _ (max_pi p j hj ζ root b hb _) nz
  exact ⟨domain, this, dvr, (isRoot_cyclotomic_iff_charZero
    (pow_pos p.prop.pos j)).mp root, b, hb⟩

/-- The monogenic ℤp-order as a tight DVR. -/
theorem exists_halo (hj : 0 < j) :
    ∃ (O : Type) (_ : CommRing O) (_ : Algebra Z O) (_ : TopologicalSpace O) (_ : IsDomain O)
      (_ : Tight O) (_ : IsDiscreteValuationRing O)
      (_ : Module.Finite Z O) (_ : Module.Free Z O) (_ : CharZero O)
      (ζ : O), Halo p j ζ := by
  let g := cyclotomic (q) Z
  let O := AdjoinRoot g
  have deg : g.natDegree = Nat.totient (q) := natDegree_cyclotomic _ _
  have pos : 0 < g.degree := by
    rw [← natDegree_pos_iff_degree_pos, deg]
    exact Nat.totient_pos.mpr (pow_pos p.prop.pos j)
  let pb := AdjoinRoot.powerBasis' (cyclotomic.monic (q) Z)
  let ζ : O := AdjoinRoot.root g
  let b : Basis (Fin (Nat.totient (q))) Z O :=
    pb.basis.reindex (finCongr deg)
  have hb (i) : b i = ζ ^ i.val := by
    unfold b
    rw [Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  have : CharZero O := by
    constructor
    intro x y h
    apply Nat.cast_injective (R := Z)
    apply AdjoinRoot.of.injective_of_degree_ne_zero pos.ne'
    simpa only [map_natCast]
  have hr : (cyclotomic (q) O).IsRoot ζ := by
    have e := AdjoinRoot.eval₂_root (cyclotomic (q) Z)
    rw [eval₂_eq_eval_map, map_cyclotomic] at e
    exact e
  let := moduleTopology Z O
  have := Module.Finite.of_basis b
  obtain ⟨hd, ht, hv, halo⟩ := seal_halo p j hj ζ hr b hb
  exact ⟨O, _, _, _, hd, ht, hv, this, Module.Free.of_basis b, inferInstance, _, halo⟩

end

/-!
## Evaluation at a primitive wild root
-/

section

open Nat (Primes)
open Patch Brand
open scoped PowerSeries.WithPiTopology
open PowerSeries (X)

variable (p : Primes) (j : ℕ)

local notation "Z" => ℤ_[p]
local notation "U" => (1 + X)

/-- A cyclotomic integer ring with evaluation from Λ. -/
def Stone {O : Type} [CommRing O] [Algebra ℤ_[p] O] (f : Λ p →ₐ[ℤ_[p]] O) : Prop :=
  Halo p j (f U)

theorem exists_stone (hj : 0 < j) :
    ∃ (O : Type) (_ : CommRing O) (_ : Algebra Z O) (_ : TopologicalSpace O) (_ : IsDomain O)
      (_ : Tight O) (_ : IsDiscreteValuationRing O)
      (_ : Module.Finite Z O) (_ : Module.Free Z O) (_ : CharZero O)
      (f : Λ p →ₐ[Z] O), Stone p j f := by
  obtain ⟨O,r,a,t,d,u,v,F,l,c0,ζ,h⟩ := exists_halo p j hj
  obtain ⟨g,c,hg⟩ := orbit_exists p (algebraMap Z O) ζ h.prim.pow_eq_one
  exact ⟨O,r,a,t,d,u,v,F,l,c0, ⟨g,c⟩,
    show Halo _ _ (g _) from hg.symm ▸ h⟩

variable {p j} {O : Type} [CommRing O] [Algebra ℤ_[p] O] {f : Λ p →ₐ[ℤ_[p]] O}

lemma Stone.halo (h : Stone p j f) : Halo p j (f U) := h

lemma Stone.prim (h : Stone p j f) : IsPrimitiveRoot (f U) (p.val ^ j) := h.halo.prim

lemma Stone.finrank (h : Stone p j f) : Module.finrank Z O = Nat.totient (p.val ^ j) := by
  obtain ⟨b,_⟩ := h.halo.basis
  simpa using Module.finrank_eq_card_basis b

end

/-! ## Wild conjugation -/

open Module Polynomial
variable {p : Nat.Primes} {j : ℕ} {O : Type} [CommRing O] [Algebra ℤ_[p] O]
  [IsDomain O] {ζ : O}
local notation "Z" => ℤ_[p]
local notation "q" => p.val ^ j

lemma Halo.lift (h : Halo p j ζ)
    {A : Type} [CommRing A] [Algebra Z A] [IsDomain A]
    (y : A) (hy : IsPrimitiveRoot y (q)) :
    ∃ g : O →ₐ[Z] A, g ζ = y := by
  obtain ⟨b,hb⟩ := h.basis
  let pb : PowerBasis Z O := ⟨ζ,_,b,hb⟩
  have := Free.of_basis b
  have pos := pow_pos p.prop.pos j
  have root {B : Type} [CommRing B] [Algebra Z B] [IsDomain B] {x : B} (hx : IsPrimitiveRoot x (q)) :
      aeval x (cyclotomic (q) Z) = 0 := by
    rw [← eval_map_algebraMap,map_cyclotomic]
    exact hx.isRoot_cyclotomic pos
  have mp : cyclotomic (q) Z = minpoly Z pb.gen := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic pb.isIntegral_gen)
      (cyclotomic.monic _ _) (minpoly.isIntegrallyClosed_dvd pb.isIntegral_gen (root h.prim)) ?_
    rw [natDegree_cyclotomic,pb.natDegree_minpoly]
  exact ⟨pb.lift y (mp ▸ root hy),pb.lift_gen ..⟩

lemma Halo.conjugation (h : Halo p j ζ) : ∃ σ : O ≃ₐ[Z] O, ζ * σ ζ = 1 := by
  obtain ⟨b,hb⟩ := h.basis
  let pb : PowerBasis Z O := ⟨ζ,_,b,hb⟩
  have pos := pow_pos p.prop.pos j
  let u := (h.prim.isUnit pos.ne').unit
  have hu : IsPrimitiveRoot u (q) := IsPrimitiveRoot.coe_units_iff.mp h.prim
  obtain ⟨g,hg⟩ := h.lift u⁻¹.val (IsPrimitiveRoot.coe_units_iff.mpr hu.inv)
  have gx : ζ * g ζ = 1 := by
    rw [hg]
    exact u.mul_inv
  have gg : g.comp g = AlgHom.id Z O := by
    refine pb.algHom_ext ?_
    change g (g ζ) = ζ
    exact left_inv_eq_right_inv (by rw [mul_comm,← map_mul,gx,map_one])
      (by rw [mul_comm,gx])
  exact ⟨AlgEquiv.ofAlgHom g g gg gg,gx⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle

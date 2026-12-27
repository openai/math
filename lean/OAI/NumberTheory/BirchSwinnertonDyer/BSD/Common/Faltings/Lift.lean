module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TateCoeff
public import Mathlib.RepresentationTheory.Semisimple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Orbit

/-!
# Lift through the Tate lattice

Lift the density inclusion to the p-adic integers by Nakayama;
then to complex coefficients. The same double-commutant argument works
in characteristic zero.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings

open Function Filter

private def DenseOver (R : Type*) {A D G : Type*} [CommRing R] [Ring A] [Algebra R A]
    (t : D → A) (r : G → A) : Prop :=
  ∀ f : A, (∀ d, Commute f (t d)) → f ∈ Submodule.span R (Set.range r)

section
variable {R A B D G : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

private lemma dense_transport {t : D → A} {r : G → A} (h : DenseOver R t r)
    {t' : D → B} {r' : G → B} (e : A ≃ₐ[R] B)
    (ht : ∀ d, e (t d) = t' d) (hr : ∀ g, e (r g) = r' g) : DenseOver R t' r' := by
  intro f hf
  obtain ⟨f, rfl⟩ := e.surjective f
  exact Submodule.mapsTo_span (f := e.toLinearMap) (t := Set.range r')
    (by rintro _ ⟨g, rfl⟩; exact ⟨g, (hr _).symm⟩)
    (h f (fun d => Commute.of_map e.injective (by rw [ht]; exact hf _)))

end

variable {n : Type*} [Fintype n] [DecidableEq n] {D G : Type*}

local notation "M" => Matrix n n

private def mapped {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) :
    M R →ₛₗ[i] M S where
  __ := i.mapMatrix
  map_smul' a x := Matrix.ext fun r s => map_mul i a (x r s)

section
variable (p : Nat.Primes)

private lemma integral (t : D → M ℤ_[p]) (r : G → M ℤ_[p])
    (comm : ∀ d g, Commute (r g) (t d))
    (res : DenseOver (ZMod p) (PadicInt.toZMod.mapMatrix ∘ t) (PadicInt.toZMod.mapMatrix ∘ r)) :
    DenseOver ℤ_[p] t r := by
  let C : Submodule ℤ_[p] (M ℤ_[p]) :=
    { carrier := {f | ∀ d, Commute f (t d)}
      zero_mem' := fun _ => Commute.zero_left _
      add_mem' := fun hf hg d => (hf d).add_left (hg d)
      smul_mem' := fun a _ hf d => (hf d).smul_left a }
  let S := Submodule.span ℤ_[p] (Set.range r)
  have sc : S ≤ C := Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact fun d => comm d g)
  suffices C ≤ S from fun _ hx => this hx
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (IsLocalRing.maximalIdeal_le_jacobson _)
  intro x hx
  have : RingHomSurjective (PadicInt.toZMod (p := p)) :=
    ⟨fun y => ⟨y.val, by rw [map_natCast, ZMod.natCast_zmod_val]⟩⟩
  let m : M ℤ_[p] →ₛₗ[PadicInt.toZMod] M (ZMod p) := mapped _
  obtain ⟨y, hy, eq⟩ : m x ∈ S.map m := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact res _ (fun d => (hx d).map PadicInt.toZMod.mapMatrix)
  let l : ℤ_[p] := p.val
  have hd (i j) : l ∣ (x-y) i j := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero]
    exact congrArg (· i j) eq.symm
  choose q hq using hd
  have e : x-y = l • Matrix.of q := Matrix.ext hq
  rw [← add_sub_cancel y x]
  have hl : l ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  rw [e]
  refine Submodule.add_mem_sup hy (Submodule.smul_mem_smul hl (fun d => ?_))
  refine (smul_right_inj (show l ≠ 0 from NeZero.ne _)).mp ?_
  rw [← smul_mul_assoc, ← mul_smul_comm, ← e]
  exact C.sub_mem hx (sc hy) d

end

section
variable {R k : Type*} [CommRing R] [Field k] [Algebra R k]
  [IsDomain R] [IsPrincipalIdealRing R] [Module.IsTorsionFree R k]

-- Any matrix over k is a linear combination with R-independent coefficients.
private lemma decompose (f : M k) :
    ∃ (m : ℕ) (c : Fin m → k), LinearIndependent R c ∧ ∃ g : Fin m → M R,
      f = ∑ i, c i • (algebraMap R k).mapMatrix (g i) := by
  let L := Submodule.span R (Set.range (fun ij : n × n => f ij.1 ij.2))
  have : Module.Finite R L := Module.Finite.span_of_finite _ (Set.finite_range _)
  let b := Module.finBasis R L
  let x i j : L := ⟨f i j, Submodule.subset_span ⟨(i,j), rfl⟩⟩
  refine ⟨_, _, b.linearIndependent.map' L.subtype (by simp),
    fun a => Matrix.of fun i j => b.repr (x i j) a, Matrix.ext fun i j => ?_⟩
  change L.subtype (x i j) = _
  conv_lhs => rw [← b.sum_repr (x i j), map_sum]
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, Algebra.smul_def, mul_comm]
  rfl

private lemma extend (t : D → M R) (r : G → M R) (h : DenseOver R t r) :
    DenseOver k ((algebraMap R k).mapMatrix ∘ t) ((algebraMap R k).mapMatrix ∘ r) := by
  intro f hf
  obtain ⟨m, c, hc, g, rfl⟩ := decompose (R := R) f
  refine Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ ?_)
  refine Submodule.mapsTo_span (f := mapped (algebraMap R k))
    (s := Set.range r) (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
    (h _ (fun d => ?_))
  have eq := sub_eq_zero.mpr (hf d).eq
  simp only [Function.comp_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← map_mul, ← Finset.sum_sub_distrib, ← smul_sub, ← map_sub] at eq
  refine sub_eq_zero.mp (Matrix.ext fun i j =>
    Fintype.linearIndependent_iff.mp hc (fun b => (g b * t d - t d * g b) i j) ?_ a)
  have eq' := congrArg (· i j) eq
  rw [Matrix.sum_apply] at eq'
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) eq'
  rw [Algebra.smul_def, mul_comm]
  rfl

end

open CategoryTheory
open scoped TensorProduct

variable {K : Type} [Field K] [NumberField K] (A : GS K) [A.IsAV]

private lemma lift_density (p : Nat.Primes)
    (res : Density (fun d : End A => d.short p) (fun σ => (A.ρₙ p σ).toLinearMap))
    [Algebra ℚ_[p] ℂ] :
    Density (fun d : End A => d.onVpC p) (A.ρVC p) := by
  let b := Module.finBasis ℤ_[p] (A.Tp p)
  let a := A.basisShort p b
  let z := A.basisVC p b
  let t (d : End A) := LinearMap.toMatrix b b (d.onTp p)
  let r σ := LinearMap.toMatrix b b (A.ρT p σ)
  have h : DenseOver ℤ_[p] t r := by
    refine integral p t r (fun d σ => ?_) ?_
    · have c : Commute (d.onTp p) (A.ρT p σ) := GS.onTp_comm p d σ
      exact c.symm.map (LinearMap.toMatrixAlgEquiv b)
    · exact dense_transport res (LinearMap.toMatrixAlgEquiv a)
        (fun d => (A.basisShort_short p b d).symm)
        (fun σ => (A.basisShort_ρₙ p b σ).symm)
  let := (GS.toCoeff p).toAlgebra
  have : FaithfulSMul ℤ_[p] ℂ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (GS.toCoeff_injective p)
  let e := LinearMap.toMatrixAlgEquiv z
  exact dense_transport (extend (k := ℂ) _ _ h) e.symm
    (fun d => e.symm_apply_eq.mpr (A.basisVC_onVpC p b d))
    (fun σ => e.symm_apply_eq.mpr (A.basisVC_ρVC p b σ))

private lemma semisimple {k V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    {t : D → Module.End k V} (ht : Split t) {r : Representation k G V}
    (h : Density t r) (c : ∀ d g x, t d (r g x) = r g (t d x)) :
    r.IsSemisimpleRepresentation := by
  refine ⟨fun H => ?_⟩
  let S := H.toSubmodule
  obtain ⟨d, hd, he⟩ := ht.projector S (fun f hf x hx => by
    have := h f hf
    clear hf
    induction this using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨g, rfl⟩ := hm
      exact H.apply_mem_toSubmodule g hx
    | zero => exact S.zero_mem
    | add _ _ _ _ h₁ h₂ => exact S.add_mem h₁ h₂
    | smul a _ _ h₁ => exact S.smul_mem a h₁)
  let J : Subrepresentation r := ⟨(t d).ker, fun g x hx => by
    change t d x = 0 at hx; exact show t d (r g x) = 0 by rw [c, hx, map_zero]⟩
  refine ⟨J, disjoint_iff_inf_le.mpr (fun x hx => (he x hx.1).symm.trans hx.2),
    codisjoint_iff_le_sup.mpr (fun x _ => ?_)⟩
  refine Submodule.mem_sup.mpr ⟨_, hd x, _, ?_, add_sub_cancel _ _⟩
  change t d _ = 0
  rw [map_sub, he _ (hd x), sub_self]

public lemma faithful (p : Nat.Primes) [Algebra ℚ_[p] ℂ] :
    Injective (A.actVpC p) := by
  let i : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact (split_C A i.toRingHom p).1

public lemma large :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ [Algebra ℚ_[p] ℂ],
      Representation.IsSemisimpleRepresentation (A.ρVC p) ∧
      ∀ f : Module.End ℂ (A.VpC p), (∀ σ x, f (A.ρVC p σ x) = A.ρVC p σ (f x)) →
        ∃ e, A.actVpC p e = f := by
  filter_upwards [density A] with p hp inst
  let i : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have sp := (split_C A i.toRingHom p).2
  have den : Density (A.actVpC p) (A.ρVC p) := fun f hf =>
    lift_density A p hp f fun d => by
      simpa only [GS.actVpC_tmul, one_smul] using hf (1 ⊗ₜ d)
  exact ⟨semisimple sp den (GS.actVpC_comm p),
    fun f h => sp.double f (den.switch f fun σ => LinearMap.ext (h σ))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings

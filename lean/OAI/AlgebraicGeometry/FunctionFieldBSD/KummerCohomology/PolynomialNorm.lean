module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.MvPolynomial.Expand

/-!
# Norm of polynomials from an algebraic closure
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Desc

open Function Filter

variable {k Ω S : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]

abbrev act (σ : Gal(Ω/k)) : MvPolynomial S Ω →+* MvPolynomial S Ω :=
  MvPolynomial.map (σ : Ω →+* Ω)


variable (k)
lemma orbit (f : MvPolynomial S Ω) : (Set.range fun σ : Gal(Ω/k) => act σ f).Finite := by
  induction f using MvPolynomial.induction_on with
  | C x =>
    let E := IntermediateField.adjoin k {x}
    have : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral x)
    let y : E := ⟨x, IntermediateField.subset_adjoin k _ rfl⟩
    refine (Set.finite_range (fun τ : E →ₐ[k] Ω =>
      MvPolynomial.C (τ y) : (E →ₐ[k] Ω) → MvPolynomial S Ω)).subset ?_
    rintro _ ⟨σ,rfl⟩
    exact ⟨σ.toAlgHom.comp E.val, (MvPolynomial.map_C (σ : Ω →+* Ω) x).symm⟩
  | add f g h k =>
    refine (h.image2 (· + ·) k).subset ?_
    rintro _ ⟨σ,rfl⟩
    exact ⟨_,⟨σ,rfl⟩,_,⟨σ,rfl⟩,(map_add ..).symm⟩
  | mul_X f i h =>
    refine (h.image (· * MvPolynomial.X i)).subset ?_
    rintro _ ⟨σ,rfl⟩
    exact ⟨_,⟨σ,rfl⟩,by simp [act]⟩


section
variable (p : ℕ) [Fact p.Prime] [CharP k p]

lemma scalar_down {x : Ω} (h : ∀ σ : Gal(Ω/k), σ x = x) :
    ∀ᶠ n : ℕ in atTop, x ^ p ^ n ∈ (algebraMap k Ω).range := by
  let P := perfectClosure k Ω
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  have : CharP Ω p := charP_of_injective_algebraMap' k p
  have : CharP P p := charP_of_injective_algebraMap' k p
  have : PerfectField P := PerfectRing.toPerfectField _ p
  have : IsGalois P Ω := .mk
  obtain ⟨y,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ↥P) x).mpr
    (fun σ => h (σ.restrictScalars k))
  obtain ⟨n,g⟩ := (mem_perfectClosure_iff_pow_mem p).mp y.property
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_mul]
  exact pow_mem g _


lemma down {f : MvPolynomial S Ω} (h : ∀ σ : Gal(Ω/k), act σ f = f) :
    ∀ᶠ n : ℕ in atTop, f ^ p ^ n ∈ Set.range (MvPolynomial.map (algebraMap k Ω)) := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap' k p
  have g : ∀ᶠ n : ℕ in atTop, ∀ x ∈ f.coeffs,
      x ^ p ^ n ∈ (algebraMap k Ω).range := by
    refine (eventually_all_finset _).mpr fun x hx => scalar_down k p fun σ => ?_
    obtain ⟨m,_,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
    have e := congrArg (fun g : MvPolynomial S Ω => g.coeff m) (h σ)
    rw [act,MvPolynomial.coeff_map] at e
    exact e
  filter_upwards [g] with n gn
  have e : MvPolynomial.map (iterateFrobenius Ω p n) f ∈
      Set.range (MvPolynomial.map (algebraMap k Ω)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (MvPolynomial.coeffs_map _ _ hx)
    rw [iterateFrobenius_def]
    exact gn _ hy
  obtain ⟨q,hq⟩ := e
  rw [← MvPolynomial.map_iterateFrobenius_expand,MvPolynomial.map_expand,← hq,
    ← MvPolynomial.map_expand]
  exact Set.mem_range_self _


end

/-- Given a finite tuple of polynomials over Ω, multiply each over a common
nonempty list of conjugates. Up to a positive power these products can be
made defined over k. -/
public lemma norms {I : Type} [Finite I] (f : I → MvPolynomial S Ω)
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (s : A → Gal(Ω/k)) (d : ℕ),
      0 < d ∧ ∀ i,
        (∏ a, MvPolynomial.map (s a : Ω →+* Ω) (f i)) ^ d ∈
          Set.range (MvPolynomial.map (algebraMap k Ω)) := by
  let F (σ : Gal(Ω/k)) (i : I) := act σ (f i)
  let A := Set.range F
  have : Fintype A := (show A.Finite from
    (Set.Finite.pi' (fun i => orbit k (f i))).subset (by rintro _ ⟨σ,rfl⟩ i; exact ⟨σ,rfl⟩)).fintype
  choose s hs using (fun a : A => a.property : ∀ a : A, ∃ σ, F σ = a.val)
  have fixed (i) (τ : Gal(Ω/k)) : act τ (∏ a, F (s a) i) = ∏ a, F (s a) i := by
    let g (a : A) : A := ⟨F (τ * s a), _,rfl⟩
    have eq (a) (j) : (g a).val j = act τ (F (s a) j) :=
      (MvPolynomial.map_map (s a : Ω →+* Ω) (τ : Ω →+* Ω) (f j)).symm

    have bij : Bijective g := by
      refine Finite.injective_iff_bijective.mp fun a b he => Subtype.ext ?_
      rw [← hs a,← hs b]
      funext j
      exact MvPolynomial.map_injective (τ : Ω →+* Ω) τ.injective
        ((eq a j).symm.trans (he.symm ▸ eq b j))
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.ofBijective g bij) _ _ fun a => ?_
    rw [← eq,hs]
    rfl
  obtain ⟨n,hn⟩ := (eventually_all.mpr (fun i => down k p (fixed i))).exists
  exact ⟨A,inferInstance,⟨⟨F 1,1,rfl⟩⟩,s,p^n,
    pow_pos (Fact.out (p := p.Prime)).pos _,hn⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu.Desc

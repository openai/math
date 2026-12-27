module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Monogenic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Product on embedding fibers

If $L$ is Galois containing $K$, with primitive integers $b$, $a$ resp.,
the product of the $b-gb$ over $g$ carrying $i$ to $j$ is associated
to $i(a)-j(a)$.

* Write $i(a)=f(b)$. Each $gb$ is then a root of $f-j(a)$.
* Conversely the fiber-polynomial with roots $gb$ is congruent mod
  $i(a)-j(a)$ to the one for $i$ to $i$, by monogeneity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}


namespace Fiber

open Polynomial Finset
open scoped LocalIntAlgebra
open scoped Classical

variable {K L : Base p} (i j : K →ₐ[ℚ_[p]] L)

private abbrev over : Finset Gal(L/ℚ_[p]) :=
  {g | g.toAlgHom.comp i = j}

private abbrev root (g : Gal(L/ℚ_[p])) : LocalInt L :=
  pour g.toAlgHom (seed L)

private def poly : (LocalInt L)[X] :=
  ∏ g ∈ over i j, (X - C (root g))

private lemma dvd {f : (LocalInt L)[X]} (s : Finset Gal(L/ℚ_[p]))
    (h : ∀ g ∈ s, f.eval (root g) = 0) :
    (∏ g ∈ s, (X - C (root g))) ∣ f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert g s hg ih =>
    obtain ⟨f,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot f (root g) from h _ (mem_insert_self ..))
    rw [prod_insert hg]
    refine mul_dvd_mul_left _ (ih (fun k hk => ?_))
    have H := h k (mem_insert_of_mem hk)
    rw [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at H
    refine H.resolve_left (fun e => hg ((?_ : k = g) ▸ hk))
    exact AlgEquiv.coe_toAlgHom_injective (seed_inj (congrArg Subtype.val e))

private theorem divides : (poly i j).eval (seed L) ∣ pour i (seed K) - pour j (seed K) := by
  obtain ⟨f,hf⟩ := seed_poly L (pour i (seed K))
  let F := f.map (algebraMap _ (LocalInt L)) - C (pour j (seed K))
  have hF (x) : F.eval x = aeval x f - pour j (seed K) := by
    rw [eval_sub, eval_map_algebraMap, eval_C]
  have h : poly i j ∣ F := by
    apply dvd
    rintro g hg
    rw [hF, sub_eq_zero, aeval_algHom_apply, hf, ← (mem_filter.mp hg).2]
    rfl
  rw [← hf, ← hF]
  exact map_dvd (evalRingHom _) h

private theorem coeff (τ : Gal(L/ℚ_[p])) (h : ∀ x, τ (i x) = j x) (n : ℕ) :
    pour τ.toAlgHom ((poly i i).coeff n) = (poly i j).coeff n := by
  let f := (pour τ.toAlgHom).toRingHom
  have hp : (poly i i).map f = poly i j := by
    unfold poly
    rw [Polynomial.map_prod]
    refine prod_equiv (Equiv.mulLeft τ) (fun g => ?_) (fun g _ => ?_)
    · simp only [over, mem_filter, mem_univ, true_and, DFunLike.ext_iff]
      change (∀ x, g (i x) = i x) ↔ ∀ x, τ (g (i x)) = j x
      simp [← h]
    · rw [Polynomial.map_sub, map_X, map_C]; rfl
  rw [← hp, coeff_map]; rfl

variable [IsGalois ℚ_[p] L]

private theorem descend (n : ℕ) :
    ∃ z : LocalInt K, (poly i i).coeff n = pour i z := by
  let x := (poly i i).coeff n
  have : (x : L) ∈ i.fieldRange := by
    rw [← IsGalois.fixedField_fixingSubgroup i.fieldRange, IntermediateField.mem_fixedField_iff]
    intro τ hτ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
    exact congrArg Subtype.val (coeff i i τ (fun y => hτ _ ⟨y,rfl⟩) n)
  obtain ⟨z,hz⟩ := this
  change i z = _ at hz
  have hz' : ‖z‖ ≤ 1 := by rw [← norm_algHom i, hz]; exact x.property
  exact ⟨⟨_,hz'⟩,Subtype.ext hz.symm⟩

private theorem divided : pour i (seed K) - pour j (seed K) ∣ (poly i j).eval (seed L) := by
  obtain ⟨τ,hτ⟩ := exists_gal_postcomp i j
  have h : C (pour i (seed K) - pour j (seed K)) ∣ poly i i - poly i j := by
    rw [C_dvd_iff_dvd_coeff]
    intro n
    obtain ⟨z,hz⟩ := descend i n
    rw [coeff_sub, ← coeff i j τ hτ, hz,
      show pour τ.toAlgHom (pour i z) = pour j z from Subtype.ext (hτ z)]
    exact seed_dvd i j z
  have hz : (poly i i).eval (seed L) = 0 := by
    rw [poly, eval_prod]
    exact prod_eq_zero (mem_filter.mpr ⟨mem_univ 1,rfl⟩)
      (by rw [eval_sub, eval_X, eval_C]; exact sub_self _)
  simpa [hz] using map_dvd (evalRingHom (seed L)) h

theorem product :
    LocalFld.val L (i (seed K) - j (seed K)) =
      ∏ g : Gal(L/ℚ_[p]) with g.toAlgHom.comp i = j,
        LocalFld.val L ((seed L : L) - g (seed L)) := by
  have he : ‖pour i (seed K) - pour j (seed K)‖ = ‖(poly i j).eval (seed L)‖ :=
    le_antisymm (LocalInt.dvd_iff.mp (divides i j)) (LocalInt.dvd_iff.mp (divided i j))
  have h : LocalFld.val L (i (seed K) - j (seed K)) =
      LocalFld.val L ((poly i j).eval (seed L) : LocalInt L) :=
    (LocalFld.val_eq_val _).mpr he
  rw [h, poly, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  change LocalFld.val L (algebraMap (LocalInt L) _ (∏ x ∈ over i j, (seed L - root x))) = _
  rw [map_prod, map_prod]
  rfl

end Fiber
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

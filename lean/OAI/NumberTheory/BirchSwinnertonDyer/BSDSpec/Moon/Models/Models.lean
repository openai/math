module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadPulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NormalLoc

/-!
# Existence of models and common dense opens
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSDSpec.Moon

open scoped nonZeroDivisors

variable {k : Type} [Field k] {U V : Scheme.{0}}
  {η : Spec (.of k) ⟶ U} {η' : Spec (.of k) ⟶ V}

namespace Models

variable {A B : Type} [CommRing A] [CommRing B]

lemma base (h : Fg k) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra A k),
      IsDomain A ∧ Algebra.FiniteType ℤ A ∧ IsFractionRing A k := by
  obtain ⟨s, fs, hs⟩ := h
  refine ⟨Algebra.adjoin ℤ s, _, inferInstance, inferInstance, ?_, ?_⟩
  · convert! (Subalgebra.fg_iff_finiteType (Algebra.adjoin ℤ s)).mp ?_ using 1
    exact ⟨fs.toFinset, by rw [fs.coe_toFinset]⟩
  · rw [Algebra.adjoin_int]
    apply IsFractionRing.of_field
    intro z
    obtain ⟨x, hx, y, hy, e⟩ :=
      Subfield.mem_closure_iff.mp (show z ∈ Subfield.closure s from hs ▸ trivial)
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, e.symm⟩

lemma ft [h : Algebra.FiniteType ℤ A] (s : A) :
    @Algebra.FiniteType ℤ (Localization.Away s) _ _ (Ring.toIntAlgebra _) := by
  have t : Algebra.FiniteType ℤ (Localization.Away s) := h.trans inferInstance
  convert! t
  exact Subsingleton.elim _ _

lemma frac_away [IsDomain A] [Algebra A k] [IsFractionRing A k]
    {s : A} {f : Localization.Away s →+* k}
    (h : f.comp (algebraMap A _) = algebraMap A k) :
    letI := f.toAlgebra
    IsFractionRing (Localization.Away s) k := by
  let := f.toAlgebra
  have : IsScalarTower A (Localization.Away s) k :=
    IsScalarTower.of_algebraMap_eq' h.symm
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers s) _ _

lemma exists_model (h : Fg k) : ∃ (U : Scheme.{0}) (η : Spec (.of k) ⟶ U), Model η := by
  obtain ⟨A, _, _, _, _, _⟩ := base h
  obtain ⟨s, hs, ic⟩ := BSD.Common.normal_loc A
  have u : IsUnit (algebraMap A k s) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A k)).mpr hs)
  obtain ⟨f, e⟩ : ∃ f : Localization.Away s →+* k,
      f.comp (algebraMap A _) = algebraMap A k :=
    ⟨_, IsLocalization.Away.lift_comp _ u⟩
  let := f.toAlgebra
  have := frac_away e
  have := ft s
  have := IsLocalization.Away.isDomain (Localization.Away s) hs
  exact ⟨_, _, Model.spec (Localization.Away s) k⟩

/-! Common open. -/

open BSD.Common.RingNet

attribute [local instance high] Ring.toIntAlgebra

lemma inside_away (A : Type) [CommRing A] [IsDomain A] [Algebra A k] [IsFractionRing A k]
    [t : Algebra.FiniteType ℤ B] (g : B →+* k) :
    ∃ (s : A) (f : Localization.Away s →+* k) (z : B →+* Localization.Away s),
      f.comp (algebraMap A _) = algebraMap A k ∧ f.comp z = g ∧ Function.Injective f := by
  obtain ⟨s, hs⟩ := t.out
  obtain ⟨i, hi⟩ := ((locNet k A⁰).eventually_subset_range (s.finite_toSet.image g)).exists
  let f : Localization.Away i.val →+* k := (locNet k A⁰).ι i
  have hf : f.comp (algebraMap A _) = algebraMap A k := (locBase k A⁰).ι_of i
  let := f.toAlgebra
  have := frac_away hf
  have inj : Function.Injective f := IsFractionRing.injective _ k
  have l : ⊤ ≤ f.toIntAlgHom.range.comap g.toIntAlgHom := by
    rw [← hs]
    exact Algebra.adjoin_le fun _ hx => hi ⟨_, hx, rfl⟩
  let e := AlgEquiv.ofInjective f.toIntAlgHom inj
  let p := g.codRestrict f.toIntAlgHom.range fun x => l Algebra.mem_top
  exact ⟨i.val, f, e.symm.toAlgHom.toRingHom.comp p, hf,
    RingHom.ext fun x => congrArg Subtype.val (e.apply_symm_apply (p x)), inj⟩

lemma open_intermediate {s : A} (f : A →+* B) (g : B →+* Localization.Away s)
    (e : g.comp f = algebraMap A _) (i : Function.Injective g) :
    IsOpenImmersion (spm g) := by
  let := g.toAlgebra
  have : IsLocalization.Away (f s) (Localization.Away s) := by
    apply IsLocalization.Away.mk
    · change IsUnit ((g.comp f) s)
      rw [e]
      exact IsLocalization.Away.algebraMap_isUnit s
    · intro x
      obtain ⟨n, a, h⟩ := IsLocalization.Away.surj s x
      refine ⟨n, f a, ?_⟩
      rw [← e] at h
      exact h
    · intro a b h
      obtain rfl := i h
      exact ⟨0, rfl⟩
  exact IsOpenImmersion.of_isLocalization (S := Localization.Away s) (f s)

lemma common (h : Model η) (h' : Model η') :
    ∃ (W : Scheme.{0}) (ζ : Spec (.of k) ⟶ W), Submodel ζ η ∧ Submodel ζ η' := by
  obtain ⟨A, _, _, i, _, -, ei, _, _, _, _⟩ := h.exists_chart (η default)
  obtain ⟨B, _, _, j, _, -, ej, _, _, _, _⟩ := h'.exists_chart (η' default)
  -- B ⊆ A[1/s] ⊆ B[1/t]
  obtain ⟨s, f, z, hf, hz, fi⟩ := inside_away A (algebraMap B k)
  have := ft s
  obtain ⟨t, g, w, hg, hw, gi⟩ := inside_away B f
  have : IsOpenImmersion (spm w) := by
    apply open_intermediate z
    · rw [← RingHom.cancel_left gi, ← RingHom.comp_assoc, hw, hz, hg]
    · rw [← hw] at fi
      exact Function.Injective.of_comp fi
  have : IsOpenImmersion (spm (algebraMap B (Localization.Away t))) :=
    IsOpenImmersion.of_isLocalization t
  have : IsOpenImmersion (spm (algebraMap A (Localization.Away s))) :=
    IsOpenImmersion.of_isLocalization s
  have c₁ : spm g ≫ spm w ≫ spm (algebraMap A _) ≫ i = η := by
    rwa [← Category.assoc, ← spm_comp, hw, ← Category.assoc, ← spm_comp, hf]
  have c₂ : spm g ≫ spm (algebraMap B _) ≫ j = η' := by
    rwa [← Category.assoc, ← spm_comp, hg]
  exact ⟨_, _, ⟨h.of_open _ c₁, _, inferInstance, c₁⟩, h'.of_open _ c₂, _, inferInstance, c₂⟩

end Models

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer

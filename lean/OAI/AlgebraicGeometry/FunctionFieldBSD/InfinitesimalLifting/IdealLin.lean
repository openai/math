module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Gen
public import Mathlib.RingTheory.Localization.Algebra

/-! # Extension of linear functionals on ideals under localization -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open _root_.AlgebraicGeometry.Scheme IsLocalRing

lemma genLoc (X : Scheme.{0}) {x y : X} (h : y ⤳ x) :
    ∃ M : Submonoid (X.Os x),
      letI := (X.generizationOs h).toAlgebra
      IsLocalization M (X.Os y) := by
  let P := Ideal.comap (X.generizationOs h) (maximalIdeal _)
  obtain ⟨z, g, hg⟩ := X.exists_generizationOs_prime P
  refine ⟨P.primeCompl, ?_⟩
  suffices z = y by subst z; exact hg
  rw [← pt.support_ptOs z, ← X.ptOs_map_generizationOs g,
    ← pt.support_ptOs y, ← X.ptOs_map_generizationOs h]
  change (X.ptOs x).hom (Sp.map _ (closedPoint _)) = (X.ptOs x).hom (Sp.map _ (closedPoint _))
  congr 1
  let := (X.generizationOs g).toAlgebra
  have : IsLocalization.AtPrime (X.Os z) P := hg
  exact PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal (X.Os z) P inferInstance)

lemma ideal_extend {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (I : Ideal A) (J : Ideal B) (f : A →+* B)
    (loc : ∃ M : Submonoid A, letI := f.toAlgebra; IsLocalization M B)
    (e : I.map f = J) (g : B →+* C) (v : I →ₛₗ[g.comp f] C) :
    ∃ w : J →ₛₗ[g] C, ∀ a : I, w ⟨f a, e ▸ Ideal.mem_map_of_mem f a.2⟩ = v a := by
  subst J
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨M, h⟩ := loc
  have : IsLocalization M B := h
  have bc := IsLocalizedModule.isBaseChange M B (Algebra.idealMap B I)
  let v' : I →ₗ[A] C := ⟨v.toAddHom, v.map_smul'⟩
  let w := bc.lift v'
  exact ⟨⟨w.toAddHom, w.map_smul'⟩, bc.lift_eq v'⟩

lemma ideal_lin_ext {A B : Type} [CommRing A] [CommRing B] {I : Ideal A}
    {f : A →+* B} {v w : I →ₛₗ[f] B} {s : Set A} (gen : Ideal.span s = I)
    (h : ∀ (a : I), (a : A) ∈ s → v a = w a) : v = w := by
  subst I
  apply LinearMap.ext_on (s := Subtype.val ⁻¹' s) _ (fun a => h a)
  apply Submodule.span_span_coe_preimage

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.Density

/-!
# Killing colors approximately

For any open subgroup of `Color`, pass to high enough number field.
More precisely do this for any neighborhood.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Route

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves.Paths _root_.AlgebraicGeometry CategoryTheory Filter Fieldlet

lemma factors_aff {A : Type} [CommRing A] (g : Sp A ⟶ Sp ℚ) [IsFinite g]
    (z : (Sp A).pt ℂ) :
    ∀ᶠ k : Fieldlet in atTop, ∃ h : Sp k.E ⟶ Sp A, h.pt k.pin = z := by
  let := (Sp.pre g).toAlgebra
  have : IsFinite (Sp.map (Sp.pre g)) := by rw [Sp.map_pre]; infer_instance
  have : Module.Finite ℚ A := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp this)
  let f : A →ₐ[ℚ] ℂ := ⟨z.toRingHom,
    DFunLike.congr_fun (Subsingleton.elim (z.toRingHom.comp (algebraMap ℚ A)) (algebraMap ℚ ℂ))⟩
  have : FiniteDimensional ℚ f.range := Module.Finite.of_surjective f.rangeRestrict.toLinearMap
    f.rangeRestrict_surjective
  let E := f.range.toIntermediateField (fun _ => Algebra.IsIntegral.inv_mem)
  filter_upwards [eventually_ge_atTop (⟨E,this⟩ : Fieldlet)] with k hk
  refine ⟨Sp.map ((f.codRestrict k.E.toSubalgebra (fun x => hk ⟨x,rfl⟩)).toRingHom), ?_⟩
  rw [pin, Sp.map_pt, Sp.toRingHom_pt]
  exact Sp.pt_toRingHom z

public lemma factors {Z : Scheme.{0}} (g : Z ⟶ Sp ℚ) [IsFinite g] (z : Z.pt ℂ) :
    ∀ᶠ k : Fieldlet in atTop, ∃ h : Sp k.E ⟶ Z, h.pt k.pin = z := by
  have := isAffine_of_isAffineHom g
  let e : Z ≅ Sp Γ(Z, ⊤) := Z.isoSpec
  filter_upwards [factors_aff (e.inv ≫ g) (e.hom.pt z)] with k hk
  obtain ⟨h, hh⟩ := hk
  exact ⟨h ≫ e.inv, by rw [Scheme.pt.pt_comp, hh, ← Scheme.pt.pt_comp, e.hom_inv_id]; simp⟩

public lemma shrink_color {N : Set Color} (hN : N ∈ nhds 1) :
    ∀ᶠ k : Fieldlet in atTop, ∀ r : ComplexEtalePath k.pin k.pin, color k.base r ∈ N := by
  obtain ⟨Z,g,_,_,z,hz,h⟩ := basis 1 hN
  filter_upwards [factors g z] with k hk
  obtain ⟨u,rfl⟩ := hk
  intro r
  apply h
  rw [arrival_one]
  exact arrival_section _ _ _ (Subsingleton.elim ..) ..

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Route

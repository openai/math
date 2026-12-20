module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank

/-! A bound for fibers of a finite flat map by its local rank. -/

open _root_.AlgebraicGeometry CategoryTheory Limits
open scoped ENat

namespace AlgebraicGeometry.Scheme.Hom

universe u

private lemma card_le_of_field {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Sp k) [IsFinite f] (i : Sp k) :
    (Set.univ : Set X).encard ≤ f.finrank i := by
  have := f.finite_of_isFinite_field
  let := Fintype.ofFinite X
  rw [f.finrank_field]
  calc
    _ = ∑ _x : X, (1 : ℕ∞) := by simp
    _ ≤ _ := Finset.sum_le_sum fun _ _ => Order.one_le_iff_pos.mpr Module.length_pos

private lemma point (Y : Scheme.{u}) (y : Y) :
    ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (g : Sp k ⟶ Y),
      ∀ i, g i = y :=
  ⟨AlgebraicClosure (Y.residueField y), inferInstance, inferInstance,
    Sp.map (algebraMap (Y.residueField y) _) ≫ Y.fromSpecResidueField y,
    fun _ => by rw [comp_apply, Scheme.fromSpecResidueField_apply]⟩

public lemma encard_fiber_le_finrank {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] (y : Y) :
    (f ⁻¹' {y}).encard ≤ f.finrank y := by
  obtain ⟨k, _, _, g, hg⟩ := point Y y
  obtain ⟨i⟩ := show Nonempty (Sp k) from inferInstance
  have hi : g i = y := hg i
  have S : Set.SurjOn (pullback.fst f g) Set.univ (f ⁻¹' {y}) := by
    intro x (hx : f x = y)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x i (hx.trans hi.symm)
    exact ⟨z, trivial, hz⟩
  have h := card_le_of_field (pullback.snd f g) i
  rw [finrank_pullback_snd, hi] at h
  exact (Set.encard_le_encard S).trans ((Set.encard_image_le ..).trans h)

end AlgebraicGeometry.Scheme.Hom

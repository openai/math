module

public import OAI.NumberTheory.Langlands.Fpqc
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Lift two scalars subject to tw=r
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Bend

variable {k : Type} [Field k] {A B : CommAlgCat.{0} k}

open Polynomial

abbrev flat (φ : A ⟶ B) := φ.hom.toRingHom.Flat

lemma flex (φ : A ⟶ B) (x : B) :
    ∃ (D : CommAlgCat k) (i : A ⟶ D) (j : D ⟶ B) (y : D),
      flat i ∧ i ≫ j = φ ∧ IsRegular y ∧ j y = x := by
  refine ⟨CommAlgCat.of k A[X], CommAlgCat.ofHom (IsScalarTower.toAlgHom k A A[X]),
    CommAlgCat.ofHom (Polynomial.aevalTower φ.hom x), X, ?_, ?_, ?_, ?_⟩
  · exact RingHom.flat_algebraMap_iff.mpr inferInstance
  · ext a
    exact Polynomial.aevalTower_C ..
  · exact Polynomial.isRegular_X
  · exact Polynomial.aevalTower_X ..

private lemma step (φ : A ⟶ B) (t w : B) (d r : A)
    (e : w + φ d = t) (h : t * w = φ r) :
    ∃ (D : CommAlgCat k) (i : A ⟶ D) (j : D ⟶ B) (x y : D),
      flat i ∧ i ≫ j = φ ∧ j x = t ∧ j y = w ∧ x * y = i r := by
  let f : A[X] := (X + C d) * X - C r
  have hf : f.Monic := by
    dsimp [f]
    rw [add_mul, ← sq, add_sub_assoc]
    refine monic_X_pow_add ((degree_sub_le ..).trans_lt (max_lt ?_ ?_))
    · exact (degree_C_mul_X_le _).trans_lt (by decide)
    · exact degree_C_le.trans_lt (by decide)
  have ep : f.eval₂ φ.hom w = 0 := by
    simp only [f, eval₂_sub, eval₂_mul, eval₂_add, eval₂_X, eval₂_C, sub_eq_zero]
    exact e.symm ▸ h
  let j := AdjoinRoot.liftAlgHom f φ.hom w ep
  refine ⟨CommAlgCat.of k (AdjoinRoot f),
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (AdjoinRoot f)),
    CommAlgCat.ofHom j, AdjoinRoot.root f + AdjoinRoot.of f d,
    AdjoinRoot.root f, ?_, ?_, ?_, AdjoinRoot.liftAlgHom_root .., ?_⟩
  · have := hf.free_adjoinRoot
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  · ext a
    exact AdjoinRoot.liftAlgHom_of f _ _ ep _
  · change j _ = t
    rw [map_add, AdjoinRoot.liftAlgHom_root, AdjoinRoot.liftAlgHom_of]
    exact e
  · have hh : AdjoinRoot.mk f ((X + C d) * X - C r) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr (dvd_refl f)
    rw [map_sub, map_mul, map_add, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
      AdjoinRoot.mk_C, sub_eq_zero] at hh
    exact hh

lemma flexible (φ : A ⟶ B) (t w : B) (r : A) (h : t * w = φ r) :
    ∃ (D : CommAlgCat k) (i : A ⟶ D) (j : D ⟶ B) (x y : D),
      flat i ∧ i ≫ j = φ ∧ j x = t ∧ j y = w ∧ x * y = i r := by
  obtain ⟨C, a, b, d, ha, rfl, -, e⟩ := flex φ (t - w)
  obtain ⟨D, i, j, x, y, hi, rfl, p⟩ := step b t w d (a r)
    (by rw [e, add_sub_cancel]) h
  exact ⟨D, a ≫ i, j, x, y, ha.comp hi, rfl, p⟩

end Bend
end OAI.NumberTheory.Langlands.AG

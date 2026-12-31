module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Chern
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Residue
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.GmZero
public import OAI.NumberTheory.Langlands.AG.QC.Spec

/-! # H¹ vanishing in the trivial Pic case -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu

open NumberTheory.Langlands

open _root_.CategoryTheory AG Function

variable {X : Spc} {n : ℕ} [NeZero n] {R : Type} [CommRing R]

private lemma trivial {A : CommAlgCat.{0} ℤ} (L : QC.Line (Spec A))
    (e : L.sheaf.obj (𝟙 A) ≃ₗ[A] A) : L.cls = 0 :=
  L.cls_eq_zero_iff.mpr ⟨(QC.specEv A).preimageIso e.toModuleIso⟩

lemma no_pic_spec
    (h : ∀ (M : Type) [AddCommGroup M] [Module R M], HasRank R M 1 → Nonempty (M ≃ₗ[R] R))
    (x : Pic (spec R)) : x = 0 := by
  induction x with | cls L =>
  obtain ⟨e⟩ := h _ (L.isLine (𝟙 (aff R)))
  exact trivial _ e

lemma vanish_residue (b : Basis X n) (h : Subsingleton ((Mu X n).H 1)) :
    Subsingleton ((Sh.residue etale X n).H 1) :=
  ⟨fun _ _ => (b.bijective_from.H 1).injective (Subsingleton.elim ..)⟩

variable [Concrete] [PicDescent]

lemma vanish (h : Gm.Framed etale X) (hn : InvertibleOn X n)
    (root : ∀ r : Gm.Section X, ∃ s, n • s = r)
    (pic : ∀ x : Pic X, x = 0) :
    Subsingleton ((Mu X n).H 1) := by
  have v (a : (Gm X).H etale 1) : a = 0 := by
    obtain ⟨x, rfl⟩ := (PicDescent.bijective h).surjective a
    rw [pic x, map_zero]
  constructor
  intro a b
  obtain ⟨y, hy⟩ : ∃ y, δ hn 0 y = a - b := ((ses hn).R.exact_left 0 (a - b)).mp (v _)
  apply sub_eq_zero.mp
  rw [← hy, δ_eq_zero]
  obtain ⟨r, rfl⟩ := Gm.enter_bijective.surjective y
  obtain ⟨s, hs⟩ := root r
  exact ⟨(Gm X).enter etale s, by rw [← map_nsmul]; exact congrArg _ hs⟩

lemma vanish_spec (hn : InvertibleOn (spec R) n)
    (root : ∀ r : Rˣ, ∃ s, s ^ n = (r : R))
    (free : ∀ (M : Type) [AddCommGroup M] [Module R M], HasRank R M 1 → Nonempty (M ≃ₗ[R] R)) :
    Subsingleton ((Mu (spec R) n).H 1) := by
  apply vanish (Gm.framedEt _) hn _ (no_pic_spec free)
  intro r
  obtain ⟨s, hs⟩ := root (Gm.test (𝟙 _) r).toMul
  have u : IsUnit s := (isUnit_pow_iff (NeZero.ne n)).mp <| by rw [hs]; exact Units.isUnit _
  obtain ⟨t, ht⟩ := (Gm.test_id_bijective R).surjective (.ofMul u.unit)
  refine ⟨t, (Gm.test_id_bijective R).injective ?_⟩
  rw [map_nsmul, ht]
  exact Additive.toMul.injective (Units.ext hs)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu

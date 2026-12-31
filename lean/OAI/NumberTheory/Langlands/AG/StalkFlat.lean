module

public import OAI.NumberTheory.Langlands.AG.StalkBasic
public import OAI.NumberTheory.Langlands.AG.FlatDefs
import OAI.NumberTheory.Langlands.AG.Diagonal
import OAI.NumberTheory.Langlands.AG.Locally

/-!
# Flatness and stalks
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} [IsScheme X] [IsScheme Y]
    {A B : CommAlgCat.{0} k} {f : X ⟶ Y}
    {s : X B} {t : Y A} {φ : A ⟶ B}

lemma chart_stalk_square (hs : IsChart s) (ht : IsChart t)
    (e : Y.map φ t = f.app s) (p : PrimeSpectrum B)
    (h : ptMap f (point s p) ≤ point t (primeMap φ p)) :
    stalkMap f _ _ h ≫ (hs.stalkIso p).hom =
      (ht.stalkIso _).hom ≫ CommAlgCat.ofHom (Localization.localAlgHom _ _ φ.hom rfl) := by
  have sq : toAt (primeMap φ p) ≫
      CommAlgCat.ofHom (Localization.localAlgHom _ _ φ.hom rfl) = φ ≫ toAt p := by
    ext a
    exact Localization.localRingHom_to_map _ _ φ.hom.toRingHom rfl a
  apply stalk_ext
  rw [map_comp, map_comp, map_stalkMap, ← f.naturality, hs.map_stalkIso_hom,
    ht.map_stalkIso_hom, ← Y.map_comp, sq, Y.map_comp, e, f.naturality]

private lemma flat_iso {A B A' B' : CommAlgCat.{0} k} {a : A ⟶ B} {b : A' ⟶ B'}
    {i : A ≅ A'} {j : B ≅ B'} (sq : a ≫ j.hom = i.hom ≫ b) :
    a.hom.toRingHom.Flat → b.hom.toRingHom.Flat := by
  change RingProperty.holds RingHom.Flat a → RingProperty.holds RingHom.Flat b
  intro h
  rw [← i.inv_hom_id_assoc b, ← sq]
  exact RingProperty.comp _ (RingProperty.of_isIso ..)
    (RingProperty.comp _ h (RingProperty.of_isIso ..))

lemma flat_ofStalk (x : X.Pt) : Flat (ofStalk x) := by
  obtain ⟨A, s, hs, p, rfl⟩ := IsScheme.exists_chart x
  have ht : Flat (Spec.map (toAt p)) :=
    locally_spec.mpr (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (atAlg p) p.asIdeal.primeCompl))
  have e : ofStalk (point s p) =
      Spec.map (hs.stalkIso p).inv ≫ Spec.map (toAt p) ≫ ofPoint s := by
    rw [← ofPoint_map, ← ofPoint_map, ← hs.map_stalkIso_hom, ← X.map_comp,
      Iso.hom_inv_id, map_id]
    rfl
  rw [e]
  exact Locally.comp (locally_spec.mpr (RingProperty.of_isIso ..)) (ht.comp (hs.locally _))

lemma Flat.stalk (hf : Flat f) (x : X.Pt) (y : Y.Pt) (h : ptMap f x ≤ y) :
    (stalkMap f x y h).hom.toRingHom.Flat := by
  have h0 : Flat (Spec.map (stalkMap f x y h) ≫ ofStalk y) := by
    rw [ofStalk_map]
    exact (flat_ofStalk x).comp hf
  exact (Diag.cancel Flat h0 (BaseStable.of_iso Flat _)).spec

lemma flat_iff_stalk (f : X ⟶ Y) :
    Flat f ↔ ∀ x, (stalkMap f x _ le_rfl).hom.toRingHom.Flat := by
  refine ⟨fun h x => h.stalk .., fun h => ?_⟩
  have h' x y (e : ptMap f x = y) : (stalkMap f x y e.le).hom.toRingHom.Flat := by
    subst y
    exact h x
  apply Locally.of_chart
  intro A B s t hs ht φ e
  apply RingHom.Flat.ofLocalizationPrime
  intro J hJ
  let p : PrimeSpectrum B := ⟨J, hJ⟩
  have e' : ptMap f (point s p) = point t (primeMap φ p) := by
    rw [ptMap_point, ← e, point_map]
  exact flat_iso (chart_stalk_square hs ht e p e'.le) (h' _ _ e')

end OAI.NumberTheory.Langlands.AG

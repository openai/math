module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Global
public import Mathlib.AlgebraicGeometry.Noetherian
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-! # Evaluating global functions -/

@[expose] public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence Polynomial

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S]

def pt.readO (x : X.pt R) : X.𝒪.Sections →+* R :=
  (X.toSpSections.pt x).toRingHom

lemma pt.readO_sp (x : X.pt R) (f : X ⟶ Sp S) (s : S) :
    x.readO (f.spSections s) = (f.pt x).toRingHom s := by
  conv_rhs => rw [← f.factor_toSpSections]
  rw [pt_comp,Sp.map_pt,Sp.toRingHom_pt]
  rfl

lemma pt.readO_map (x : X.pt R) (φ : R →+* S) (a : X.𝒪.Sections) :
    (x.map φ).readO a = φ (x.readO a) := by
  unfold readO
  rw [pt.pt_map,Sp.toRingHom_map]
  rfl

lemma pt.readO_pull (x : X.pt R) (f : X ⟶ Y) (a : Y.𝒪.Sections) :
    x.readO (f.map𝒪.sections a) = (f.pt x).readO a := by
  have h := x.readO_sp (f ≫ Y.toSpSections) a
  rw [Hom.comp_spSections,toSpSections_spSections,RingHom.comp_id,pt.pt_comp] at h
  exact h

lemma readO_ptOs (x : X) (a : X.𝒪.Sections) :
    (X.ptOs x).readO a = a x () := by
  unfold pt.readO
  rw [← Hom.spCoord_apply,← Hom.spStalk_apply, ← Hom.spSections_apply _ _ _ (),
      toSpSections_spSections]
  rfl

private def ga (r : R) : (Sp (Polynomial ℤ)).pt R :=
  Sp.pt (eval₂RingHom (Int.castRingHom R) r)

private lemma ga_nat (r : R) (φ : R →+* S) : ga (φ r) = (ga r).map φ := by
  unfold ga
  apply Sp.ptEquiv.injective
  change pt.toRingHom _ = pt.toRingHom _
  rw [Sp.toRingHom_pt,Sp.toRingHom_map,Sp.toRingHom_pt]
  apply ringHom_ext <;> simp

lemma exists_section_of_pt
    (u : ∀ {R : Type} [CommRing R], X.pt R → R)
    (nat : ∀ {R S : Type} [CommRing R] [CommRing S] (x : X.pt R) (φ : R →+* S),
      u (x.map φ) = φ (u x)) :
    ∃ a, ∀ {R : Type} [CommRing R] (x : X.pt R), u x = x.readO a := by
  obtain ⟨f,h⟩ := exists_hom_of_pt (fun x => ga (u x)) (by intros; rw [nat,ga_nat])
  exact ⟨f.spSections Polynomial.X, fun x => by simp [pt.readO_sp,h,ga]⟩

lemma exists_section_of_local [IsLocallyNoetherian X]
    (u : ∀ {R : Type} [CommRing R] [IsLocalRing R], X.pt R → R)
    (nat : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      (x : X.pt R) (φ : R →+* S), u (x.map φ) = φ (u x)) :
    ∃ a, ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R), u x = x.readO a := by
  let t := Sp.map (algebraMap ℤ (Polynomial ℤ))
  have : LocallyOfFiniteType t :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨f,h⟩ := exists_hom_of_localPt (fun x => ga (u x)) (by intros; rw [nat,ga_nat])
    (Sp.adj.symm (Int.castRingHom _)) t (fun _ => Sp.ptEquiv.injective (Subsingleton.elim ..))
  exact ⟨f.spSections Polynomial.X, fun x => by simp [pt.readO_sp,h,ga]⟩

end AlgebraicGeometry.Scheme

module

public import OAI.NumberTheory.Langlands.AG.StalkBasic

/-!
# Residue fields

Maps from spectra of reduced rings sending all points to x factor uniquely
through the residue field there.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {A B : CommAlgCat.{0} k}

/-- Canonical morphism from the spectrum of the residue field. -/
def ofResidue (x : X.Pt) : Spec (residue x) ⟶ X :=
  ofPoint (residuePoint x)

@[simp] lemma ptMap_ofResidue (x : X.Pt) (p) :
    ptMap (ofResidue x) p = x := by
  rw [ofResidue, ptMap_ofPoint, point_residuePoint]

lemma ofResidue_fac (x : X.Pt) :
    ofResidue x = Spec.map (special x) ≫ ofStalk x := by
  ext A φ
  exact (X.map_comp (special x) φ _).symm

instance (x : X.Pt) : Epi (special x) where
  left_cancellation g h e := by
    ext b
    obtain ⟨a, rfl⟩ := special_surjective x b
    exact ConcreteCategory.congr_hom e a

section
variable [IsScheme X]

instance (x : X.Pt) : Mono (ofResidue x) := by
  have := mono_Spec_map (special x)
  rw [ofResidue_fac]; infer_instance

lemma residue_ext {x : X.Pt} {φ ψ : residue x ⟶ A}
    (h : X.map φ (residuePoint x) = X.map ψ (residuePoint x)) : φ = ψ :=
  app_injective (ofResidue x) h

lemma residue_lift [IsReduced A] (x : X.Pt) (s : X A) (h : ∀ p, point s p = x) :
    ∃ φ, X.map φ (residuePoint x) = s := by
  obtain ⟨ψ, e⟩ := (isStalk x).lift s (fun p => (h p).le)
  have hp (p : PrimeSpectrum A) :
      primeMap ψ p = IsLocalRing.closedPoint _ :=
    (isStalk x).embedding.injective
      (by rw [← point_map, e, h, point_stalkPoint_closed])
  have hk : RingHom.ker (special x).hom.toRingHom ≤ RingHom.ker ψ.hom.toRingHom := by
    intro a ha
    apply IsReduced.eq_zero (ψ a)
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro I hI
    change a ∈ (primeMap ψ ⟨I, hI⟩).asIdeal
    rw [hp]
    exact (special_eq_zero x a).mp ha
  let φ : residue x ⟶ A := CommAlgCat.ofHom
    ((special x).hom.liftOfSurjective (special_surjective x) ψ.hom hk)
  have : special x ≫ φ = ψ := by
    ext a
    exact AlgHom.liftOfSurjective_apply _ (special_surjective x) _ hk a
  exact ⟨φ, by rw [residuePoint, ← X.map_comp, this, e]⟩

/-- Lift an affine point to the spectrum of the residue field. -/
def residueLift [IsReduced A] (x : X.Pt) (s : X A) (h : ∀ p, point s p = x) :
    residue x ⟶ A :=
  (residue_lift x s h).choose

@[simp]
lemma map_residueLift [IsReduced A] (x : X.Pt) (s : X A) (h) :
    X.map (residueLift x s h) (residuePoint x) = s :=
  (residue_lift x s h).choose_spec

end

section
variable [IsScheme Y]

/-- The map on residue fields. -/
def residueMap (f : X ⟶ Y) (x : X.Pt) (y : Y.Pt) (h : ptMap f x = y) :
    residue y ⟶ residue x :=
  residueLift y (f.app (residuePoint x))
    (fun p => by rw [← ptMap_point, point_residuePoint, h])

@[simp]
lemma map_residueMap (f : X ⟶ Y) (x : X.Pt) (y : Y.Pt) (h) :
    Y.map (residueMap f x y h) (residuePoint y) = f.app (residuePoint x) := by
  rw [residueMap, map_residueLift]

set_option backward.isDefEq.respectTransparency.types false in
lemma ofResidue_map (f : X ⟶ Y) (x : X.Pt) (y : Y.Pt) (h) :
    Spec.map (residueMap f x y h) ≫ ofResidue y = ofResidue x ≫ f := by
  ext A φ
  change Y.map (_ ≫ φ) (residuePoint y) = f.app (X.map φ _)
  rw [map_comp, map_residueMap, f.naturality]

@[simp]
lemma residueMap_id (y : Y.Pt) :
    residueMap (𝟙 Y) y y (by simp) = 𝟙 _ := by
  apply residue_ext; simp

lemma residueMap_comp [IsScheme Z] (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X.Pt) (y : Y.Pt) (z : Z.Pt) (h₁ h₂) :
    residueMap g y z h₂ ≫ residueMap f x y h₁ =
    residueMap (f ≫ g) x z (by rw [ptMap_comp, h₁, h₂]) := by
  apply residue_ext
  rw [map_comp, map_residueMap, map_residueMap, ← g.naturality, map_residueMap]
  rfl

lemma special_naturality (f : X ⟶ Y) (x : X.Pt) (y : Y.Pt) (h) :
    special y ≫ residueMap f x y h = stalkMap f x y h.le ≫ special x := by
  apply stalk_ext
  rw [map_comp, ← residuePoint, map_residueMap, map_comp, map_stalkMap,
    ← f.naturality, ← residuePoint]

end

open scoped TensorProduct in
lemma iso_of_epi_field (φ : A ⟶ B) [Epi φ] (h : IsField A) [Nontrivial B] : IsIso φ := by
  let := h.toField
  let := φ.hom.toRingHom.toAlgebra
  let : IsScalarTower k A B := .of_algebraMap_eq fun r => (φ.hom.commutes r).symm
  let i : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeLeft
  let j : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeRight
  let I : B ⟶ CommAlgCat.of k (B ⊗[A] B) := CommAlgCat.ofHom (i.restrictScalars k)
  let J : B ⟶ CommAlgCat.of k (B ⊗[A] B) := CommAlgCat.ofHom (j.restrictScalars k)
  have e : I = J :=
    (cancel_epi φ).mp <| CommAlgCat.hom_ext (AlgHom.ext fun a =>
      (i.commutes a).trans (j.commutes a).symm)
  obtain ⟨l, hl⟩ := (Algebra.linearMap A B).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap A B).injective)
  have h1 : l 1 = 1 := by simpa using LinearMap.congr_fun hl 1
  have s : Function.Surjective φ.hom := by
    intro b
    have e' : 1 ⊗ₜ[A] b = b ⊗ₜ[A] 1 :=
      ConcreteCategory.congr_hom e.symm b
    use l b
    change algebraMap A B (l b) = b
    have := congrArg (TensorProduct.rid A B) (congrArg (l.lTensor B) e')
    simpa [h1, Algebra.smul_def] using this
  exact (CommAlgCat.isoMk (AlgEquiv.ofBijective _ ⟨φ.hom.injective, s⟩)).isIso_hom

lemma residueLift_iso [IsScheme X] [IsReduced A] [Nontrivial A] (x : X.Pt) (s : X A)
    (h : ∀ p, point s p = x) [Mono (ofPoint s)] :
    IsIso (residueLift x s h) := by
  have : Epi (residueLift x s h) := by
    constructor
    intro B φ ψ e
    apply app_injective (ofPoint s)
    simpa using congrArg (fun u => X.map u (residuePoint x)) e
  exact iso_of_epi_field _ (Field.toIsField _)

lemma residueMap_iso [IsScheme X] [IsScheme Y] (f : X ⟶ Y) [Mono f]
    (x : X.Pt) (y : Y.Pt) (h) :
    IsIso (residueMap f x y h) := by
  have e : ofPoint (f.app (residuePoint x)) = ofResidue x ≫ f := by
    ext A φ
    exact (f.naturality φ _).symm
  have : Mono (ofPoint (f.app (residuePoint x))) := by rw [e]; infer_instance
  exact residueLift_iso ..

lemma mono_residue_chart {s : X A} (h : Mono (ofPoint s)) (p : PrimeSpectrum A) :
    Mono (ofPoint (X.map (toResidue p) s)) := by
  have e : ofPoint (X.map (toResidue p) s) = Spec.map (toResidue p) ≫ ofPoint s := by
    ext B φ
    exact (X.map_comp (toResidue p) φ _).symm
  have := mono_Spec_map (toResidue p)
  rw [e]
  infer_instance

variable [IsScheme X]

/-- Chart identification on residue fields. -/
def IsChart.residueIso {s : X A} (h : IsChart s) (p : PrimeSpectrum A) :
    residue (point s p) ≅ residueAlg p :=
  let φ := residueLift (point s p) (X.map (toResidue p) s) (by simp)
  letI := mono_residue_chart h.mono p
  have : IsIso φ := residueLift_iso ..
  asIso φ

lemma IsChart.map_residueIso_hom {s : X A} (h : IsChart s) (p : PrimeSpectrum A) :
    X.map (h.residueIso p).hom (residuePoint _) = X.map (toResidue p) s :=
  map_residueLift _ _ (by simp)

end OAI.NumberTheory.Langlands.AG

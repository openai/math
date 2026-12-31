module

public import OAI.NumberTheory.Langlands.AG.StalkChart
public import OAI.NumberTheory.Langlands.AG.SpaceOpen
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
public import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-!
# Local rings of schemes

The stalk at x represents the locus of its generizations.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {A B : CommAlgCat.{0} k}

lemma IsStalk.openImm {x : X.Pt} {s : X A} (hs : IsStalk x s)
    {f : X ⟶ Y} (hf : OpenImm f) :
    IsStalk (ptMap f x) (f.app s) :=
  hs.of_openImm hf hf.pt.isEmbedding

lemma IsStalk.mono {x : X.Pt} {s : X A} (hs : IsStalk x s) :
    Mono (ofPoint s) :=
  (Space.mono_iff_injective _).mpr (fun _ φ ψ => hs.uniq φ ψ)

lemma IsStalk.isIso {x : X.Pt} {s : X A} (hs : IsStalk x s)
    {t : X B} (ht : IsStalk x t) (φ : A ⟶ B) (h : X.map φ s = t) :
    IsIso φ := by
  obtain ⟨ψ, e⟩ := ht.lift s hs.le
  exact ⟨ψ, hs.uniq _ _ (by simp [h, e]), ht.uniq _ _ (by simp [h, e])⟩

/-- Canonical morphism from the spectrum of the stalk. -/
def ofStalk (x : X.Pt) : Spec (stalk x) ⟶ X :=
  ofPoint (stalkPoint x)

lemma point_stalkPoint_le (x : X.Pt) (p : PrimeSpectrum (stalk x)) :
    point (stalkPoint x) p ≤ x :=
  (point_le_closed _ p).trans_eq (point_stalkPoint_closed x)

lemma ptMap_ofStalk (x : X.Pt) (p) :
    ptMap (ofStalk x) p = point (stalkPoint x) (ptSpec _ p) :=
  ptMap_ofPoint _ _

lemma ptMap_ofStalk_le (x : X.Pt) (p) :
    ptMap (ofStalk x) p ≤ x := by
  rw [ptMap_ofStalk]; exact point_stalkPoint_le ..

section
variable [IsScheme X]

lemma isStalk (x : X.Pt) : IsStalk x (stalkPoint x) := by
  obtain ⟨A, y, h, e⟩ := IsScheme.exists_chart x
  exact isStalk_of_chart h h.pt.isEmbedding e

instance (x : X.Pt) : Mono (ofStalk x) := (isStalk x).mono

lemma stalk_ext {x : X.Pt} {φ ψ : stalk x ⟶ A}
    (h : X.map φ (stalkPoint x) = X.map ψ (stalkPoint x)) :
    φ = ψ := (isStalk x).uniq φ ψ h

/-- Lift an affine point to the spectrum of the stalk. -/
def stalkLift (x : X.Pt) (s : X A) (h : ∀ p, point s p ≤ x) :
    stalk x ⟶ A :=
  ((isStalk x).lift s h).choose

@[simp]
lemma map_stalkLift (x : X.Pt) (s : X A) (h) :
    X.map (stalkLift x s h) (stalkPoint x) = s :=
  ((isStalk x).lift s h).choose_spec

lemma stalkLift_isIso {x : X.Pt} {s : X A} (h : IsStalk x s) :
    IsIso (stalkLift x s h.le) :=
  (isStalk x).isIso h _ (map_stalkLift ..)

lemma localHom_stalk_iff [IsLocalRing A] (x : X.Pt) (φ : stalk x ⟶ A) :
    IsLocalHom φ.hom.toRingHom ↔
      point (X.map φ (stalkPoint x)) (IsLocalRing.closedPoint _) = x := by
  have : IsLocalHom φ.hom.toRingHom ↔
      primeMap φ (IsLocalRing.closedPoint _) = IsLocalRing.closedPoint _ :=
    ((IsLocalRing.local_hom_TFAE φ.hom.toRingHom).out 1 5).trans
      ⟨PrimeSpectrum.ext, congrArg _⟩
  rw [this, point_map]
  exact ⟨fun h => by rw [h, point_stalkPoint_closed],
    fun h => (isStalk x).embedding.injective (by rwa [point_stalkPoint_closed])⟩

lemma exists_lift_ofStalk (x : X.Pt) (f : Y ⟶ X) (h : ∀ q, ptMap f q ≤ x) :
    ∃ g, g ≫ ofStalk x = f :=
  exists_lift_of_mono _ _ fun y => (isStalk x).lift _ fun p => h (point y p)

lemma ofStalk_embedding (x : X.Pt) :
    Topology.IsEmbedding (ptMap (ofStalk x)) := by
  have e : ptMap (ofStalk x) = point (stalkPoint x) ∘ ptSpec _ :=
    funext (ptMap_ofStalk x)
  rw [e]
  exact (isStalk x).embedding.comp (ptSpec _).isEmbedding

lemma range_stalkPoint (x : X.Pt) : Set.range (point (stalkPoint x)) = Set.Iic x := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩; exact point_stalkPoint_le x p
  · intro h
    obtain ⟨φ, e⟩ := (isStalk x).lift (stalkPoint y) fun p =>
      (point_stalkPoint_le y p).trans h
    exact ⟨primeMap φ (IsLocalRing.closedPoint _),
      by rw [← point_map, e, point_stalkPoint_closed]⟩

lemma range_ptMap_ofStalk (x : X.Pt) : Set.range (ptMap (ofStalk x)) = Set.Iic x :=
  (range_ptMap_ofPoint _).trans (range_stalkPoint x)

omit [IsScheme X] in
lemma IsChart.isStalk {y : X A} (h : IsChart y) (p : PrimeSpectrum A) :
    IsStalk (point y p) (X.map (toAt p) y) :=
  isStalk_open h h.pt.isEmbedding p

/-- Chart identification. -/
def IsChart.stalkIso {y : X A} (h : IsChart y) (p : PrimeSpectrum A) :
    stalk (point y p) ≅ atAlg p :=
  letI := stalkLift_isIso (h.isStalk p)
  asIso (stalkLift _ _ (h.isStalk p).le)

lemma IsChart.map_stalkIso_hom {y : X A} (h : IsChart y) (p : PrimeSpectrum A) :
    X.map (h.stalkIso p).hom (stalkPoint _) = X.map (toAt p) y :=
  map_stalkLift _ _ (h.isStalk p).le

end

variable [IsScheme Y]

/-- Stalk morphism. Also allows specialization. -/
def stalkMap (f : X ⟶ Y) (x : X.Pt) (y : Y.Pt) (h : ptMap f x ≤ y) :
    stalk y ⟶ stalk x :=
  stalkLift y (f.app (stalkPoint x))
    (fun p => (ptMap_mono f (point_stalkPoint_le x p)).trans h)

@[simp]
lemma map_stalkMap (f : X ⟶ Y) (x : X.Pt) (y : Y.Pt) (h) :
    Y.map (stalkMap f x y h) (stalkPoint y) = f.app (stalkPoint x) := by
  erw [stalkMap, map_stalkLift]

lemma ofStalk_map (f : X ⟶ Y) (x : X.Pt) (y : Y.Pt) (h) :
    Spec.map (stalkMap f x y h) ≫ ofStalk y = ofStalk x ≫ f := by
  ext A φ
  change Y.map (_ ≫ φ) (stalkPoint y) = f.app (X.map φ _)
  erw [map_comp, map_stalkMap, f.naturality]

lemma stalkMap_local (f : X ⟶ Y) (x : X.Pt) (y : Y.Pt) (h) :
    IsLocalHom (stalkMap f x y h).hom.toRingHom ↔ ptMap f x = y := by
  rw [localHom_stalk_iff, map_stalkMap, ← ptMap_point, point_stalkPoint_closed]

lemma OpenImm.stalkMap_isIso [IsScheme X] {f : X ⟶ Y} (hf : OpenImm f)
    (x : X.Pt) (y : Y.Pt) (h : ptMap f x = y) :
    IsIso (stalkMap f x y h.le) := by
  subst y
  exact (isStalk _).isIso ((isStalk x).openImm hf) _ (map_stalkMap ..)

@[simp]
lemma stalkMap_id (y : Y.Pt) :
    stalkMap (𝟙 Y) y y (by simp) = 𝟙 _ := by
  apply stalk_ext; simp

lemma stalkMap_comp [IsScheme Z] (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X.Pt) (y : Y.Pt) (z : Z.Pt) (h₁ h₂) :
    stalkMap g y z h₂ ≫ stalkMap f x y h₁ =
    stalkMap (f ≫ g) x z (by rw [ptMap_comp]; exact (ptMap_mono g h₁).trans h₂) := by
  apply stalk_ext
  rw [map_comp, map_stalkMap, map_stalkMap, ← g.naturality, map_stalkMap]
  rfl

end OAI.NumberTheory.Langlands.AG

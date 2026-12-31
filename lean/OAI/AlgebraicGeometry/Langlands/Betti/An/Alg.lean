module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.AnLocal

/-!
# Conveniences for affine spaces over ℂ
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space
open Topology Filter

variable {X Y : Over (spec ℂ)}

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

abbrev ofAlg (A : Type) [CommRing A] [Algebra ℂ A] : Over (spec ℂ) :=
  Over.mk (sp (algebraMap ℂ A))

abbrev spAlg (φ : A →ₐ[ℂ] B) : ofAlg B ⟶ ofAlg A :=
  Over.homMk (sp φ.toRingHom) <| by
    change _ ≫ sp _ = sp _
    rw [← sp_comp]
    exact congrArg sp (RingHom.ext φ.commutes)

def value (x : An (ofAlg A)) : A →ₐ[ℂ] ℂ :=
  let z : .of ℤ A ⟶ complexTest := x.val
  ⟨z.hom.toRingHom, fun a ↦ congrArg (fun f : complexTest ⟶ complexTest ↦ f a) x.over⟩

lemma value_map (φ : A →ₐ[ℂ] B) (x : An (ofAlg B)) :
    (map (spAlg φ) x).value = x.value.comp φ := rfl

def values (A : Type) [CommRing A] [Algebra ℂ A] :
    An (ofAlg A) ≃ (A →ₐ[ℂ] ℂ) where
  toFun := value
  invFun v := ⟨CommAlgCat.ofHom v.toRingHom.toIntAlgHom, by
    change (_ : complexTest ⟶ complexTest) = _
    ext a
    exact v.commutes a⟩
  left_inv x := rfl
  right_inv v := rfl

lemma exists_sp {C D : Type} [CommRing C] [CommRing D] (f : spec D ⟶ spec C) :
    ∃ φ, sp φ = f :=
  ⟨(CommAlgCat.Hom.hom (f.app (𝟙 _))).toRingHom, ext_spec rfl⟩

lemma spAlg_surjective (f : ofAlg B ⟶ ofAlg A) :
    ∃ φ, spAlg φ = f := by
  obtain ⟨φ, h⟩ := exists_sp f.left
  have w := Over.w f
  rw [← h] at w
  exact ⟨⟨φ, fun a ↦ congrArg (fun f ↦ CommAlgCat.Hom.hom (f.app (𝟙 _)) a) w⟩,
    Over.OverMorphism.ext h⟩

lemma exists_spec (C : CommAlgCat.{0} ℤ) :
    ∃ (A : Type) (_ : CommRing A), Spec C = spec A := by
  have : C = @CommAlgCat.of ℤ _ C _ (Ring.toIntAlgebra C) := by
    rw [Subsingleton.elim (Ring.toIntAlgebra C) (inferInstance : Algebra ℤ C)]
    rfl
  exact ⟨_, _, congrArg Spec this⟩

lemma exists_ofAlg {C : CommAlgCat.{0} ℤ} (u : Spec C ⟶ spec ℂ) :
    ∃ A : CommAlgCat.{0} ℂ, Over.mk u = ofAlg A := by
  obtain ⟨A, _, e⟩ := exists_spec C
  revert u
  rw [e]
  intro u
  obtain ⟨φ, rfl⟩ := exists_sp u
  let := φ.toAlgebra
  exact ⟨.of ℂ A, rfl⟩

lemma through_pt (h : IsScheme X.left) (x : X.left.Pt) :
    ∃ (A : CommAlgCat.{0} ℂ) (f : ofAlg A ⟶ X),
      OpenImm f.left ∧ x ∈ Set.range (ptMap f.left) := by
  obtain ⟨c, hx⟩ := Chart.cover x
  obtain ⟨A, e⟩ := exists_ofAlg (c.ι ≫ X.hom)
  refine ⟨A, ?_⟩
  rw [← e]
  rw [← c.range_ptMap] at hx
  exact ⟨Over.homMk c.ι rfl, c.openImm, hx⟩

lemma through (h : IsScheme X.left) (x : An X) :
    ∃ (A : CommAlgCat.{0} ℂ) (f : ofAlg A ⟶ X),
      OpenImm f.left ∧ x ∈ Set.range (map f) := by
  obtain ⟨A, f, hf, e⟩ := through_pt h x.pt
  refine ⟨A, f, hf, ?_⟩
  rw [range_map_open hf]
  exact e

abbrev toSpec (A : Type) [CommRing A] [Algebra ℂ A] :
    (ofAlg A).left.Pt ≃ₜ PrimeSpectrum A :=
  ptSpec _

lemma mem_pt (x : An (ofAlg A)) (a : A) :
    a ∈ ((toSpec A) x.pt).asIdeal ↔ x.value a = 0 := Iff.rfl

lemma continuous_value (a : A) :
    Continuous (fun x : An (ofAlg A) ↦ x.value a) :=
  continuous_coord _

lemma tendsto_value {I : Type*} {l : Filter I} {f : I → An (ofAlg A)} {x} :
    Tendsto f l (𝓝 x) ↔ ∀ a, Tendsto (fun i ↦ (f i).value a) l (𝓝 (x.value a)) :=
  (isEmbedding_spec _).tendsto_nhds_iff.trans tendsto_pi_nhds

def vector {I : Type*} (a : I → A) (x : An (ofAlg A)) : I → ℂ :=
  x.value ∘ a

lemma continuous_vector {I : Type*} (a : I → A) : Continuous (vector a) :=
  continuous_pi fun _ ↦ continuous_value _

end OAI.AlgebraicGeometry.Langlands.Betti.An

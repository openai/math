module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.Principal
public import Mathlib.RingTheory.Etale.StandardEtale
import OAI.NumberTheory.Langlands.AG.Smooth
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Reducing étale to the affine standard case
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space
open Topology Filter

variable {X Y : Over (spec ℂ)}

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

lemma chart_etale {f : X ⟶ Y} (h : Etale f.left)
    {i : ofAlg A ⟶ Y} (o : OpenImm i.left)
    {j : ofAlg B ⟶ X} (p : OpenImm j.left)
    (φ : A →ₐ[ℂ] B) (w : spAlg φ ≫ i = j ≫ f) :
    φ.toRingHom.Etale := by
  let u := CommAlgCat.ofHom φ.toRingHom.toIntAlgHom
  have hi : IsChart (i.left.app (𝟙 _)) := by
    rw [IsChart, ofPoint_app_id]; exact o
  have hj : IsChart (j.left.app (𝟙 _)) := by
    rw [IsChart, ofPoint_app_id]; exact p
  exact h.chart hj hi (φ := u) <|
    (i.left.naturality u (𝟙 _)).symm.trans
      (congrArg (fun g ↦ g.left.app (𝟙 _)) w)

@[expose] public def Single (φ : A →ₐ[ℂ] B) : Prop :=
  letI := φ.toRingHom.toAlgebra
  Algebra.IsStandardEtale A B

lemma toSingle {φ : A →ₐ[ℂ] B} (h : φ.toRingHom.Etale)
    (x : An (ofAlg B)) :
    ∃ b : B, x ∈ Set.range (map (shrink b)) ∧ Single ((aw b).comp φ) := by
  let := φ.toRingHom.toAlgebra
  have : Algebra.Etale A B := h
  obtain ⟨b, hb, e⟩ := Algebra.IsEtaleAt.exists_isStandardEtale
    (R := A) (Q := (toSpec B x.pt).asIdeal)
  refine ⟨b, (shrink_iff ..).mpr hb, ?_⟩
  have w : ((aw b).comp φ).toRingHom = algebraMap A (Away b) :=
    (IsScalarTower.algebraMap_eq A B (Away b)).symm
  rw [Single, w, toAlgebra_algebraMap]
  exact e

public lemma presentation (s : IsScheme Y.left) {f : X ⟶ Y} (h : Etale f.left)
    (x : An X) :
    ∃ (A B : CommAlgCat.{0} ℂ) (i : ofAlg A ⟶ Y) (j : ofAlg B ⟶ X)
      (φ : A →ₐ[ℂ] B),
      OpenImm i.left ∧ OpenImm j.left ∧ spAlg φ ≫ i = j ≫ f ∧
      x ∈ Set.range (map j) ∧ Single φ := by
  obtain ⟨B, j, p, z, rfl⟩ := through h.representable.scheme x
  obtain ⟨A, i, o, m⟩ := through_pt s (ptMap (j ≫ f).left z.pt)
  obtain ⟨a, k, M, w⟩ := shrink_factor _ o m
  obtain ⟨φ, rfl⟩ := spAlg_surjective k
  rw [← Category.assoc] at w
  obtain ⟨v, rfl⟩ : z ∈ Set.range (map (shrink a)) := by
    rw [range_map_open (shrink_open _)]; exact M
  have P : OpenImm (shrink a ≫ j).left := (shrink_open _).comp p
  obtain ⟨b, ⟨r, rfl⟩, t⟩ := toSingle (chart_etale h o P φ w) v
  refine ⟨A, .of ℂ (Away b), i, shrink b ≫ (shrink a ≫ j), _, o, (shrink_open _).comp P, ?_,
    ⟨r, rfl⟩, t⟩
  exact congrArg (shrink b ≫ ·) w

end OAI.AlgebraicGeometry.Langlands.Betti.An

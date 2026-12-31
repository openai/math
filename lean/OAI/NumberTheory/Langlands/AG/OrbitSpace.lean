module

public import OAI.NumberTheory.Langlands.AG.Gr.Basic
public import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts

/-! # Orbits and stabilizers -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y G : Space k} [Gr G] {A B : CommAlgCat.{0} k}

/-- Ground-field points. -/
abbrev Space.BasePts (X : Space k) := X (CommAlgCat.of k k)

def ground (A : CommAlgCat.{0} k) : CommAlgCat.of k k ⟶ A :=
  CommAlgCat.ofHom (Algebra.ofId k A)

@[simp] lemma ground_id : ground (CommAlgCat.of k k) = 𝟙 _ := rfl

lemma ground_comp (φ : A ⟶ B) : ground A ≫ φ = ground B :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => φ.hom.commutes x)

@[simp] lemma map_ground (φ : A ⟶ B) (x : X.BasePts) :
    X.map φ (X.map (ground A) x) = X.map (ground B) x := by
  rw [← X.map_comp, ground_comp]

variable (Y) in
def baseConst (x : X.BasePts) : Y ⟶ X where
  app _ := X.map (ground _) x
  naturality _ _ := (map_ground ..).symm

@[simp] lemma baseConst_base (x : X.BasePts) (y : Y.BasePts) :
    (baseConst Y x).app y = x := X.map_id x


namespace Gr.Ac
variable (a : Ac G X) (x : X.BasePts)

def orbitMap : G ⟶ X :=
  Space.prod.lift (𝟙 _) (baseConst G x) ≫ a.mor

@[simp] lemma orbitMap_base (g : G.BasePts) :
    (a.orbitMap x).app g = a.act g x :=
  congrArg _ (baseConst_base x g)

/-- Orbit as a subset of the space of points of X. -/
def orbitSet : Set X.Pt := Set.range (ptMap (a.orbitMap x))

/-- Stabilizer as a subset of the space of points of G. -/
def stabilizerSet : Set G.Pt := ptMap (a.orbitMap x) ⁻¹' {ratPt x}

lemma base_mem_orbitSet (g : G.BasePts) :
    ratPt (a.act g x) ∈ a.orbitSet x :=
  ⟨ratPt g, by rw [ptMap_ratPt, orbitMap_base]⟩

lemma base_mem_stabilizerSet [IsScheme X] (g : G.BasePts) :
    ratPt g ∈ a.stabilizerSet x ↔ a.act g x = x := by
  simp only [stabilizerSet, Set.mem_preimage, Set.mem_singleton_iff, ptMap_ratPt,
    orbitMap_base, (ratPt_injective X).eq_iff]

lemma stabilizerSet_closed [IsScheme X] : IsClosed (a.stabilizerSet x) :=
  (isClosed_ratPt x).preimage (continuous_ptMap _)

/-- Act by a ground-field point. -/
def translate (g : G.BasePts) : X ⟶ X :=
  Space.prod.lift (baseConst X g) (𝟙 _) ≫ a.mor

lemma translate_app (g : G.BasePts) (y : X A) :
    (a.translate g).app y = a.act (G.map (ground A) g) y := rfl

@[simp] lemma translate_base (g : G.BasePts) (y : X.BasePts) :
    (a.translate g).app y = a.act g y := by rw [translate_app, ground_id, G.map_id]

@[simp] lemma translate_one : a.translate 1 = 𝟙 X :=
  hom_ext fun _ y => by rw [translate_app, Gr.base_one, one_act]; rfl

lemma translate_mul (g h : G.BasePts) :
    a.translate (g*h) = a.translate h ≫ a.translate g :=
  hom_ext fun _ y => by rw [translate_app, Gr.base_mul, mul_act]; rfl

def translateIso (g : G.BasePts) : X ≅ X where
  hom := a.translate g
  inv := a.translate g⁻¹
  hom_inv_id := by rw [← translate_mul, inv_mul_cancel, translate_one]
  inv_hom_id := by rw [← translate_mul, mul_inv_cancel, translate_one]

lemma orbitMap_translate (g : G.BasePts) :
    a.orbitMap x ≫ a.translate g = (regular G).translate g ≫ a.orbitMap x :=
  hom_ext fun _ _ => (a.mul_act ..).symm

lemma translate_mem (g : G.BasePts) {y : X.Pt} (h : y ∈ a.orbitSet x) :
    ptMap (a.translate g) y ∈ a.orbitSet x := by
  obtain ⟨z,rfl⟩ := h
  rw [← ptMap_comp, orbitMap_translate, ptMap_comp]
  exact ⟨_,rfl⟩

end Gr.Ac
end OAI.NumberTheory.Langlands.AG

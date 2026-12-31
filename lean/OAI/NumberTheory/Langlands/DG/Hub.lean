module

public import OAI.NumberTheory.Langlands.DG.Whisk

/-!
# Multi-pullback properties

For families of functors Fᵢ : A → Cᵢ and Gᵢ : Bᵢ → Cᵢ. We use a weak
universal property: fullness and essential surjectivity onto tuples,
and conservativity. Not faithfulness; in stable enhancements one expects
an additional kernel.

An enhanced hub satisfies this property at the root and for every shape
of diagrams. Its gluing isomorphisms agree under evaluation and restriction
(in particular precomposition).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

section

variable {I : Type} {A D : Type} {B C : I → Type}
    [Category.{0} A] [Category.{0} D] [∀ i, Category.{0} (B i)] [∀ i, Category.{0} (C i)]

structure IsHub (F : ∀ i, A ⥤ C i) (G : ∀ i, B i ⥤ C i)
    (p : D ⥤ A) (q : ∀ i, D ⥤ B i)
    (glue : ∀ i X, (F i).obj (p.obj X) ≅ (G i).obj ((q i).obj X)) : Prop where
  natural (i) {X Y} (f : X ⟶ Y) :
    (F i).map (p.map f) ≫ (glue i Y).hom = (glue i X).hom ≫ (G i).map ((q i).map f)
  essSurj (x : A) (y : ∀ i, B i) (e : ∀ i, (F i).obj x ≅ (G i).obj (y i)) :
    ∃ (X : D) (a : p.obj X ≅ x) (b : ∀ i, (q i).obj X ≅ y i),
      ∀ i, (F i).map a.hom ≫ (e i).hom = (glue i X).hom ≫ (G i).map (b i).hom
  full {X Y} (a : p.obj X ⟶ p.obj Y) (b : ∀ i, (q i).obj X ⟶ (q i).obj Y)
    (comm : ∀ i, (F i).map a ≫ (glue i Y).hom = (glue i X).hom ≫ (G i).map (b i)) :
    ∃ f : X ⟶ Y, p.map f = a ∧ ∀ i, (q i).map f = b i
  iso {X Y} (f : X ⟶ Y) :
    IsIso (p.map f) → (∀ i, IsIso ((q i).map f)) → IsIso f

end

variable {I : Type} {A : DGCat.{0}} {B C : I → DGCat.{0}}

structure Hub (F : ∀ i, Enh A (C i)) (G : ∀ i, Enh (B i) (C i)) where
  cat : DGCat.{0}
  [stable : Stable cat]
  p : Enh cat A
  q : ∀ i, Enh cat (B i)
  glue (i) (X) : (F i).ob (p.ob X) ≅ (G i).ob ((q i).ob X)
  root : IsHub (fun i => (F i).h) (fun i => (G i).h) p.h (fun i => (q i).h) glue
  link (K : Shape) (i) (X : Diag K cat) :
    (F i).comp (p.comp X) ≅ (G i).comp ((q i).comp X)
  post (K) : IsHub (fun i => ((F i).post K).h) (fun i => ((G i).post K).h)
    (p.post K).h (fun i => ((q i).post K).h) (link K)
  vertex (K i X j) : atV (link K i X).hom j = (glue i (X.ob j)).hom
  pull {K L : Shape} (r : K.Hom L) (i) (X : Diag L cat) :
    Aligned (link K i ((r.pull _).obj X)).hom ((r.pull _).h.map (link L i X).hom)

attribute [instance] Hub.stable

variable {F : ∀ i, Enh A (C i)} {G : ∀ i, Enh (B i) (C i)}

lemma Hub.pre (H : Hub F G) {R : DGCat.{0}} {K : Shape}
    (i) (u : Diag K R) (X : Enh R H.cat) :
    Aligned (H.link K i (X.comp u)).hom (preMap u (H.link _ i X).hom) :=
  (H.pull u.barMap i X).trans (preMap_aligned ..).symm

end OAI.NumberTheory.Langlands.DG

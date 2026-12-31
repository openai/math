module

public import OAI.NumberTheory.Langlands.DG.VertexLin
public import OAI.NumberTheory.Langlands.DG.Arity.Finite
public import OAI.NumberTheory.Langlands.DG.Weak
import Mathlib.RingTheory.Finiteness.Cardinality

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace lin

open CategoryTheory Limits Arity
open Module (Basis)

variable {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
variable {i : A} {D : DGCat} {F : Enh (lin A) D} {X : D.Obj}
variable {u : X ⟶ F.ob i} {v : F.ob i ⟶ X}

def leg (F : Enh (lin A) D) (u : X ⟶ F.ob i) {j : A} (f : i ⟶ j) : X ⟶ F.ob j :=
  u ≫ F.h.map ((ι A).map f)

def coleg (F : Enh (lin A) D) (v : F.ob i ⟶ X) {j : A} (f : j ⟶ i) : F.ob j ⟶ X :=
  F.h.map ((ι A).map f) ≫ v

theorem free_iff_sums :
    Free F i X u ↔ ∀ (j : A) {I : Type} (b : Basis I ℚ (i ⟶ j)),
      Sums (fun a => leg F u (b a)) := by
  simp only [Free,Sums,leg,Category.assoc]
  rfl

theorem cofree_iff_prods :
    Cofree F i X v ↔ ∀ (j : A) {I : Type} (b : Basis I ℚ (j ⟶ i)),
      Prods (fun a => coleg F v (b a)) := Iff.rfl

variable {E : DGCat}

private theorem post_map (G : Strict D E) {i j} (f : i ⟶ j) :
    ((G.post _).obj F).h.map f = G.h.map (F.h.map f) := by
  obtain ⟨f,rfl⟩ := (lin A).π_surjective f
  rfl

theorem post_leg (G : Strict D E) (u : X ⟶ F.ob i) {j} (f : i ⟶ j) :
    leg ((G.post _).obj F) (G.h.map u) f = G.h.map (leg F u f) := by
  erw [leg, post_map, leg, G.h.map_comp]

theorem post_coleg (G : Strict D E) (v : F.ob i ⟶ X) {j} (f : j ⟶ i) :
    coleg ((G.post _).obj F) (G.h.map v) f = G.h.map (coleg F v f) := by
  erw [coleg, post_map, coleg, G.h.map_comp]
  rfl

theorem Proper.finite_basis (h : Proper A) {j : A} {I : Type} (b : Basis I ℚ (i ⟶ j)) :
    Finite I :=
  have := h i j
  Module.Finite.finite_basis b

theorem Free.post (t : Free F i X u) (h : Proper A) (G : Strict D E) :
    Free ((G.post _).obj F) i (G.obj X) (G.h.map u) := by
  rw [free_iff_sums]
  intro j I b
  have := h.finite_basis b
  simp_rw [post_leg]
  exact (free_iff_sums.mp t j b).map_finite G.h

theorem Cofree.post (t : Cofree F i X v) (h : Proper A) (G : Strict D E) :
    Cofree ((G.post _).obj F) i (G.obj X) (G.h.map v) := by
  rw [cofree_iff_prods]
  intro j I b
  have := h.finite_basis b
  simp_rw [post_coleg]
  exact (cofree_iff_prods.mp t j b).map_finite G.h

theorem Free.of_post (G : Strict D E) (q : G.QFF)
    (t : Free ((G.post (lin A).bar).obj F) i (G.obj X) (G.h.map u)) : Free F i X u := by
  have := q.full; have := q.faithful
  rw [free_iff_sums]
  intro j I b
  have s := free_iff_sums.mp t j b
  simp_rw [post_leg] at s
  exact sums_of_map G.h s

theorem Cofree.of_post (G : Strict D E) (q : G.QFF)
    (t : Cofree ((G.post (lin A).bar).obj F) i (G.obj X) (G.h.map v)) : Cofree F i X v := by
  have := q.full; have := q.faithful
  rw [cofree_iff_prods]
  intro j I b
  have s := cofree_iff_prods.mp t j b
  simp_rw [post_coleg] at s
  exact prods_of_map G.h s

variable {G : Enh (lin A) D} {u' : X ⟶ G.ob i} {v' : G.ob i ⟶ X}

theorem Free.iso_vert (h : Free F i X u) (h' : Free G i X u')
    (f : F ⟶ G) (e : u ≫ atV f i = u') (j : A) : IsIso (atV f j) := by
  let b := Module.Free.chooseBasis ℚ (i ⟶ j)
  have s := free_iff_sums.mp h j b
  obtain ⟨d,hd⟩ := s.iso (free_iff_sums.mp h' j b)
  have g : atV f j = d.hom := s.ext (fun a => by
    erw [hd,leg,leg,Category.assoc,atV_nat,← Category.assoc,e])
  rw [g]
  infer_instance

theorem Cofree.iso_vert (h : Cofree F i X v) (h' : Cofree G i X v')
    (f : F ⟶ G) (e : atV f i ≫ v' = v) (j : A) : IsIso (atV f j) := by
  let b := Module.Free.chooseBasis ℚ (j ⟶ i)
  have s := cofree_iff_prods.mp h' j b
  obtain ⟨d,hd⟩ := (cofree_iff_prods.mp h j b).iso s
  have g : atV f j = d.hom := s.ext (fun a => by
    erw [hd,coleg,coleg,← Category.assoc,← atV_nat, Category.assoc]
    erw [e])
  rw [g]
  infer_instance

end lin
end OAI.NumberTheory.Langlands.DG

module

public import OAI.NumberTheory.Langlands.DG.HubSlice.HubSliceLayer
public import OAI.NumberTheory.Langlands.DG.Comma.CommaDiag
import OAI.NumberTheory.Langlands.DG.Comma.CommaStable
import OAI.NumberTheory.Langlands.DG.FullStable
import OAI.NumberTheory.Langlands.DG.Pointwise
import OAI.NumberTheory.Langlands.DG.Strict.PostMapBijective
import OAI.NumberTheory.Langlands.DG.Cofiber

/-!
# Binary pullbacks by restricting comma objects to isomorphisms
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.HubSlice

open CategoryTheory Comma

-- The projections here transport through multiple reindexings of dg
-- categories. Unfolding declared constants earlier reduces elaboration cost.
set_option backward.isDefEq.lazyProjDelta false

variable {A B C D : DGCat.{0}}

private lemma binary {f : Strict A C} {g : Strict B C}
    {p : Strict D A} {q : Strict D B} {r : ∀ X, f.obj (p.obj X) ⟶ g.obj (q.obj X)}
    (h : IsComma f g p q r)
    {S : DGCat.{0}} (i : Strict S D)
    (ff : i.QFF)
    (b : ∀ X, IsIso (r (i.obj X)))
    (reach : ∀ X, IsIso (r X) → ∃ Y, i.obj Y = X) :
    Binary f.h g.h (i.h ⋙ p.h) (i.h ⋙ q.h)
      (fun X => @asIso _ _ _ _ (r (i.obj X)) (b X)) where
  natural l := (h.natural (i.h.map l)).symm
  full _ _ w := by
    obtain ⟨l,x,y⟩ := h.full _ _ w.symm
    obtain ⟨l,rfl⟩ := (ff.bijective ..).surjective l
    exact ⟨l,x,y⟩
  iso l x y := by
    have := ff.full
    have := ff.faithful
    have := h.iso (i.h.map l) x y
    exact isIso_of_reflects_iso l i.h
  essSurj e := by
    obtain ⟨X,a,c,w⟩ := h.essSurj e.hom
    have : IsIso (r X) := by
      have : IsIso (r X ≫ g.h.map c.hom) := by rw [w]; infer_instance
      exact IsIso.of_isIso_comp_right _ (g.h.map c.hom)
    obtain ⟨Y,rfl⟩ := reach X this
    exact ⟨Y,a,c,w.symm⟩

private lemma restrict {f : Strict A C} {g : Strict B C}
    {p : Strict D A} {q : Strict D B}
    (r : ∀ k X, (s f k).obj ((s p k).obj X) ⟶ (s g k).obj ((s q k).obj X))
    (co : Coherent _ _ r)
    (h : IsComma f g p q (r none))
    (hd : ∀ K, IsComma (f.post K) (g.post K) (p.post K) (q.post K) (r (some K)))
    [Stable D]
    (st : D.triCat.Stable (fun X => IsIso (r none X))) :
    ∃ (S : DGCat.{0}) (_ : Stable S) (P : Strict S A) (Q : Strict S B),
      Pair (s f) (s g) (s P) (s Q) := by
  let good := fun X => IsIso (r none X)
  let S := D.full good
  let i := D.ι good
  have v (K) (X : Diag K D) j :
      atV (r (some K) X) j = r none (X.ob j) :=
    (co _ _ (.vertex j) X).symm.eq
  have b (k) (X : (layer S k).Obj) : IsIso (r k ((s i k).obj X)) := by
    cases k with
    | none => exact X.property
    | some K =>
      exact isIso_of_atV _ (fun j => by rw [v]; exact (X.ob j).property)
  refine ⟨S,D.stable_full st,p.comp i,q.comp i,?_⟩
  rw [s_comp,s_comp]
  refine ⟨fun k X => @asIso _ _ _ _ (r k ((s i k).obj X)) (b k X),fun k => ?_,co.pre i⟩
  cases k with
  | none => exact binary h i (D.ι_qff good) (b none) (fun X z => ⟨⟨X,z⟩,rfl⟩)
  | some K =>
    exact binary (hd K) (i.post K)
      (i.post_qff_of_bijective K (fun _ _ => Function.bijective_id))
      (b (some K))
      (fun X _ => Diag.factor_full good X (fun j => by
        change IsIso _
        rw [← v K X j]; infer_instance))

private lemma aligned {a b : Diag arrow C} {x y x' y'} {f : x ⟶ y} {g : x' ⟶ y'}
    (l : ReadsEdge a f) (r : ReadsEdge b g) (h : a = b) : Aligned f g := by
  cases h; cases l.src; cases l.tgt; cases r.src; cases r.tgt
  exact .of_eq (l.eq r)

private lemma iso {a : Diag arrow C} {x y} {f : x ⟶ y}
    (l : ReadsEdge a f) : IsIso a.arr ↔ IsIso f := by
  obtain ⟨rfl,rfl,h⟩ := l
  cases eq_of_heq h
  rfl

variable (f : Strict A C) (g : Strict B C)

@[expose] public def commaEdge :
    ∀ k X, (s f k).obj ((s (p f g) k).obj X) ⟶ (s g k).obj ((s (q f g) k).obj X)
  | none => arr f g
  | some K => arrPost f g K

public lemma commaCoherent : Coherent _ _ (commaEdge f g) := by
  intro k l t X
  cases t with
  | vertex i => exact .of_eq (atV_arrPost f g _ X i).symm
  | @pull K L r =>
    exact aligned (reads_arrPost f g K ((r.pull _).obj X)) ((reads_arrPost f g L X).map (r.pull C))
      (by rw [← Strict.comp_obj, edge_pull]; rfl)

public theorem binary_exists [Stable A] [Stable B] [Stable C] :
    ∃ (S : DGCat.{0}) (_ : Stable S) (P : Strict S A) (Q : Strict S B),
      Pair (s f) (s g) (s P) (s Q) := by
  refine restrict (commaEdge f g) (commaCoherent f g) (isComma ..) (isComma_post f g) ?_
  let j := ((Collage.fold f g).post arrow).comp (inc f g)
  let H := (arrow.cofiber C).comp j
  exact (C.triCat.stable_zero.comap H.exact).congr (fun X =>
    (arrow.cofiber_tri (j.obj X)).iso₁_iff.symm.trans (iso (reads_arr f g X)))

end OAI.NumberTheory.Langlands.DG.HubSlice

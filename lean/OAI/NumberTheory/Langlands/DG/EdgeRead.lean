module

public import OAI.NumberTheory.Langlands.DG.ArrowDiag
public import OAI.NumberTheory.Langlands.DG.Strict.DGStrict
public import OAI.NumberTheory.Langlands.DG.Restrict

/-!
# Reading edges with changed endpoint functors

Bookkeeping tool when the endpoints of an arrow diagram are only
propositionally equal to the expected values.
-/

public section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory
-- Through multiple strict compositions.
set_option backward.isDefEq.lazyProjDelta false

variable {D : DGCat} {T : DGCat}

/-- A given arrow diagram carries the claimed edge. -/
structure ReadsEdge (u : Diag arrow D) {x y : D.Obj} (f : x ⟶ y) : Prop where
  src : u.ob false = x
  tgt : u.ob true = y
  heq : u.arr ≍ f

lemma reads_edge_mk {x y : D.Obj} (f : x ⟶ y) : ReadsEdge (arrow.mk f) f :=
  ⟨rfl, rfl, heq_of_eq (arrow.mk_arr _)⟩

lemma ReadsEdge.map {u : Diag arrow D} {x y} {f : x ⟶ y} (h : ReadsEdge u f)
    (F : Strict D T) : ReadsEdge ((F.post arrow).obj u) (F.h.map f) := by
  obtain ⟨rfl,rfl,h⟩ := h
  cases eq_of_heq h
  exact ⟨rfl,rfl,heq_of_eq (F.post_arm ..)⟩

lemma ReadsEdge.eq {u : Diag arrow D} {x y} {f g : x ⟶ y} (h : ReadsEdge u f)
    (k : ReadsEdge u g) : f = g :=
  eq_of_heq (h.heq.symm.trans k.heq)

variable (R : Strict T (arrow ⤇ D)) (A B : Strict T D)

structure EdgeRead (a : ∀ X, A.obj X ⟶ B.obj X) : Prop where
  src : (vert _ false).comp R = A
  tgt : (vert _ true).comp R = B
  reads (X) : ReadsEdge (R.obj X) (a X)

lemma EdgeRead.exists_edge (l : (vert _ false).comp R = A)
    (r : (vert _ true).comp R = B) : ∃ a, EdgeRead R A B a := by
  cases l; cases r
  exact ⟨fun X => (R.obj X).arr, rfl, rfl, fun _ => ⟨rfl,rfl,.refl _⟩⟩

namespace EdgeRead

variable {R A B} {a} (h : EdgeRead R A B a)
include h

private lemma elim {P : (A B : Strict T D) → (∀ X, A.obj X ⟶ B.obj X) → Prop}
    (p : P ((vert _ false).comp R) ((vert _ true).comp R) (fun X => (R.obj X).arr)) :
    P A B a := by
  obtain ⟨rfl,rfl,k⟩ := h
  have : a = fun X => (R.obj X).arr := funext fun X => eq_of_heq (k X).heq.symm
  cases this; exact p

lemma natural {X Y} (f : X ⟶ Y) : a X ≫ B.h.map f = A.h.map f ≫ a Y := by
  refine h.elim (P := fun A B a => a X ≫ B.h.map f = A.h.map f ≫ a Y) ?_
  rw [Strict.comp_h_map,Strict.comp_h_map]
  exact arrow.naturality _

lemma full [R.h.Full] {X Y} : ∀ (s : A.obj X ⟶ A.obj Y) (t : B.obj X ⟶ B.obj Y),
    a X ≫ t = s ≫ a Y → ∃ f, A.h.map f = s ∧ B.h.map f = t := by
  refine h.elim (P := fun A B a => ∀ s t, a X ≫ t = s ≫ a Y →
    ∃ f, A.h.map f = s ∧ B.h.map f = t) ?_
  intro s t w
  obtain ⟨f,l,r⟩ := arrow.full _ _ s t w
  refine ⟨R.h.preimage f, ?_, ?_⟩
  · rw [Strict.comp_h_map,R.h.map_preimage]; exact l
  · rw [Strict.comp_h_map,R.h.map_preimage]; exact r

lemma iso [R.h.ReflectsIsomorphisms] {X Y} (f : X ⟶ Y) :
    IsIso (A.h.map f) → IsIso (B.h.map f) → IsIso f := by
  rw [← h.src,← h.tgt,Strict.comp_h_map,Strict.comp_h_map]
  intro l r
  have := arrow.isIso (f := R.h.map f) l r
  exact isIso_of_reflects_iso f R.h

end EdgeRead

end OAI.NumberTheory.Langlands.DG

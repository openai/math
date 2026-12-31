module

public import OAI.NumberTheory.Langlands.AG.Wrap
public import OAI.NumberTheory.Langlands.AG.GD.Action.Span
import OAI.NumberTheory.Langlands.AG.Recolor
import OAI.NumberTheory.Langlands.AG.GD.Action.Span.SpanPick
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Semantics

/-!
# Palette map for a span
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD.Action.Span

open Langlands

open Set _root_.CategoryTheory Langlands.AG Space palette

variable {k : Type} [Field k] {X Y Z W : Space k} {G : GD X} {H : GD Y}
  {p : Z ⟶ X} {q : W ⟶ Y} {f : Y ⟶ X}
  {P : G.Action p} {Q : H.Action q} {m : GD.Map H G f} (s : Span P Q m)
variable {α β : Type}

/-- Palette map backward along a span. -/
structure Ferries (c : β → Option α) (u : palette q β ⟶ palette p α) : Prop where
  over : u ≫ palette.proj p α = palette.proj q β ≫ f
  picked {A : CommAlgCat.{0} k} : IsField A → ∀ (y : palette q β A) z i,
    Picked (u.app y) z i ↔ ∃ x j,
      Picked y (s.hi.app x) j ∧ s.lo.app x = z ∧ c j = some i

namespace Ferries

variable {s} {c : β → Option α} {u v : palette q β ⟶ palette p α}
  (h : s.Ferries c u)

lemma unique (h : s.Ferries c u) (h' : s.Ferries c v) : u = v :=
  hom_ext_picked (h.over.trans h'.over.symm)
    fun _ hA y z i => (h.picked hA y z i).trans (h'.picked hA y z i).symm

include h

lemma sub : ptMap u ⁻¹' cap p α ⊆ cap q β := by
  refine preimage_cap_subset _ fun _ hA y z i hy => ?_
  obtain ⟨_,_,t,_⟩ := (h.picked hA ..).mp hy
  exact t.cap

lemma equivariant :
    (palette.action Q β).Equivariant (palette.action P α) m u := by
  apply equivariant_of_picked
  · intro A x; rw [←comp_app,h.over]; rfl
  · intro A hA n y z i e e' hy
    obtain ⟨x,j,t,rfl,ej⟩ := (h.picked hA ..).mp hy
    have ex : H.src.app n = s.proj.app x := by
      rw [e,t.over,←comp_app,s.hi_proj]
    refine (h.picked hA ..).mpr
      ⟨_,j,?_,s.lo_equivariant.act n x ex,ej⟩
    rw [s.hi_equivariant.act]
    exact t.act Q n e _

end Ferries

lemma exists_unit (v : s.Valid) (a : Wrap p) (b : Wrap q) :
    ∃ u, s.Ferries (α := Unit) some u ∧
      IsPullback s.lo (s.hi ≫ b.mark) a.mark u := by
  obtain ⟨u,hu,r⟩ := s.envelope a.classifier.toIsEnvelope b.classifier.diagonal b.comm
    b.classifier.closedImm v
  refine ⟨u,⟨hu,?_⟩,r⟩
  intro A _ y z _
  constructor
  · intro h
    obtain ⟨x,rfl,rfl⟩ := r.exists_app _ _ (h.ext (a.picked _)).symm
    exact ⟨x,(),b.picked _,rfl,rfl⟩
  · rintro ⟨x,_,h,rfl,_⟩
    rw [h.ext (b.picked _), ←comp_app (f := s.hi),← r.w_app]
    exact a.picked _

lemma Ferries.pb (v : s.Valid) (a : Wrap p) (b : Wrap q) {u}
    (h : s.Ferries (α := Unit) some u) :
    IsPullback s.lo (s.hi ≫ b.mark) a.mark u := by
  obtain ⟨_,h',pb⟩ := s.exists_unit v a b
  rwa [h.unique h']

lemma exists_ferry [WrapAPI k] (v : s.Valid) (hp : Branch p) (hq : Branch q)
    [Finite α] (c : β → Option α) :
    ∃ u, s.Ferries c u := by
  classical
  obtain ⟨t,ht,_⟩ := s.exists_unit v (Classical.choice (WrapAPI.wrap hp))
    (Classical.choice (WrapAPI.wrap hq))
  have cq := WrapAPI.colorable hq
  let h (i : α) (j : β) := if c j = some i then some () else none
  let a i := recolor cq (h i) ≫ t
  have over i : a i ≫ palette.proj p Unit = palette.proj q β ≫ f := by
    unfold a
    rw [Category.assoc,ht.over,←Category.assoc,recolor_proj]
  have picks {A : CommAlgCat.{0} k} (hA : IsField A) i (y : palette q β A) z :
      Picked ((a i).app y) z () ↔ ∃ x j,
        Picked y (s.hi.app x) j ∧ s.lo.app x = z ∧ c j = some i := by
    rw [comp_app,ht.picked hA]
    simp only [picked_recolor _ _ hA,h]
    constructor
    · rintro ⟨x,_,⟨j,hj,e⟩,hx,_⟩
      exact ⟨x,j,hj,hx,by split at e; assumption; cases e⟩
    · rintro ⟨x,j,hj,hx,e⟩
      exact ⟨x,(),⟨j,hj,ite_eq_left e⟩,hx,True.intro⟩
  refine Exists.elim (exists_mix (WrapAPI.colorable hp) _ (fun _ => 𝟙 _) (fun _ => rfl) a over ?_) ?_
  · intro A hA y z z' i j hi hj
    obtain ⟨x,i',hx,rfl,ex⟩ := (picks hA ..).mp hi
    obtain ⟨x',j',hx',rfl,ex'⟩ := (picks hA ..).mp hj
    obtain ⟨e,rfl⟩ := hx.unique hA hx'
    have := v.closedImm.mono
    exact ⟨congrArg _ (app_injective _ e),Option.some.inj (ex.symm.trans ex')⟩
  · rintro u ⟨hu,hp⟩
    exact ⟨u,hu,fun hA y z i => (hp hA y z i).trans (picks hA ..)⟩

end OAI.NumberTheory.Langlands.AG.GD.Action.Span

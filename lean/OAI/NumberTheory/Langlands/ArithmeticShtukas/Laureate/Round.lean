module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Basis.Follow

/-!
# Transport a synchronized action along a path
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG

attribute [local irreducible] DGCat.instCategoryObj
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications DG.Brand
variable {A B : DGCat.{0}} [Stable A] [Stable B]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat}
  {v : G.Rep A.Obj} {w : G.Rep B.Obj}
variable {D : Enh A B} {t : G.Obj → Brand B.Obj}

/-- One action on both sides. -/
structure Round (G : Graph) (A B : DGCat.{0}) where
  home : Enh A A
  away : Enh B B
  next : G.Obj → G.Obj
  left : G.Obj → Brand A.Obj
  right : G.Obj → Brand B.Obj

namespace Round

variable (r : Round G A B)

structure Good (v : G.Rep A.Obj) (w : G.Rep B.Obj) : Prop where
  here (i) : Fits (r.left i) (r.home.ob (v.obj i)) (v.obj (r.next i))
  there (i) : Fits (r.right i) (r.away.ob (w.obj i)) (w.obj (r.next i))
  synced {i j} (e : G.edge i j) :
    ∃ h : G.edge (r.next i) (r.next j),
      Across (r.left i) (r.left j) (r.home.h.map (v.map e)) (v.map h) ∧
      Across (r.right i) (r.right j) (r.away.h.map (w.map e)) (w.map h)

abbrev route (D : Enh A B) (t : G.Obj → Brand B.Obj) (i) :=
  push D (r.left i) * (t (r.next i) * (r.right i)⁻¹) * push r.away (t i)⁻¹

structure Passage (v : G.Rep A.Obj) (D : Enh A B) (t : G.Obj → Brand B.Obj)
    (z : Brand (Enh A B)) : Prop where
  fits : Fits z (D.comp r.home) (r.away.comp D)
  key (i) : vertex (v.obj i) z = r.route D t i

variable {r} (d : Path (v.post D.h) w t)
include d


omit [Stable A] [Stable B] in
lemma Good.path (a : r.Good v w) :
    Path (v.post (D.comp r.home).h) (v.post (r.away.comp D).h) (r.route D t) := by
  rw [nest,nest]
  refine ⟨fun i => (((a.here i).push D).trans
    ((d.fits _).trans (a.there i).symm)).trans ((d.fits i).symm.push r.away), ?_⟩
  intro i j e
  obtain ⟨h,l,r'⟩ := a.synced e
  exact ((l.push D).trans ((d.natural h).trans r'.symm)).trans
    ((d.natural e).symm.push r.away)

lemma Good.opening (a : r.Good v w) (b : Basis m p v) (c : Rich m q) (e : Speed p q 1 D)
    {k l} (f : Speed p p k r.home) (g : Speed q q l r.away) :
    ∃ z, r.Passage v D t z := by
  have s := a.path d
  obtain ⟨z,x,y⟩ := b.word c (f.post e) (e.pre g) _ s.fits (fun _ _ h => s.natural h)
  exact ⟨z,x,y⟩


lemma Passage.follow {s : Round G A B} {x y}
    (a : r.Passage v D t x) (a' : s.Passage v D t y)
    (b : Basis m p v) (c : Rich m q) (e : Speed p q 1 D)
    {k l} (f : Speed q q k r.away) (f' : Speed q q l s.away)
    {α : r.home ⟶ s.home} {β : r.away ⟶ s.away}
    (sync : ∀ i, ∃ h : G.edge (r.next i) (s.next i),
      Across (r.left i) (s.left i) (atV α (v.obj i)) (v.map h) ∧
      Across (r.right i) (s.right i) (atV β (w.obj i)) (w.map h))
    (X : A.Obj) :
    Across (vertex X x) (vertex X y)
      (D.h.map (atV α X)) (atV β (D.ob X)) := by
  suffices Across x y (postMap D α) (preMap D β) by
    have z := this.vertex X
    rwa [atV_postMap,atV_preMap] at z
  apply b.follow c (e.pre f) (e.pre f') a.fits a'.fits
  intro i
  rw [a.key,a'.key,atV_postMap,atV_preMap]
  obtain ⟨h,l,r'⟩ := sync i
  exact ((l.push D).trans ((d.natural h).trans r'.symm)).trans
    (natural_vertex β (d.fits i).symm)

end Round

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

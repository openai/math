module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Cochains tied to earlier cohomology

Horizontal comparison core, TP.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open DC Function


variable {R : Type} [Ring R] {X Y : DC R}

/-- The differential of cochain y, seen through f, is paid at source by
a cycle of class a. Neither cochain need be homogeneous. -/
def Lien (f : X ⟶d Y) (y : Y) (a : X.H 1) : Prop :=
  ∃ x, X.d x = 0 ∧ Y.d y = f.f x ∧ X.cls 1 x = a

namespace Lien

variable {f : X ⟶d Y} {y y' : Y} {a a' : X.H 1}

lemma cycle (h : Y.d y = 0) : Lien f y 0 :=
  ⟨0,map_zero _,by rw [h,map_zero],cls_zero ..⟩

lemma add (h : Lien f y a) (h' : Lien f y' a') : Lien f (y+y') (a+a') := by
  obtain ⟨x,u,e,rfl⟩ := h
  obtain ⟨z,v,g,rfl⟩ := h'
  exact ⟨x+z, by simp [u,v], by simp [e,g], cls_add _ _ u v⟩

lemma sub (h : Lien f y a) (h' : Lien f y' a') : Lien f (y-y') (a-a') := by
  obtain ⟨x,u,e,rfl⟩ := h
  obtain ⟨z,v,g,rfl⟩ := h'
  exact ⟨x-z, by simp [u,v], by simp [e,g], cls_sub _ _ u v⟩

lemma sum {ι : Type*} {b : ι → X.H 1} {z : ι → Y} (h : ∀ i, Lien f (z i) (b i))
    (s : Finset ι) : Lien f (∑ i ∈ s, z i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact cycle (map_zero _)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

lemma release (h : Lien f y a) (hf : Injective f.f) (hy : y ∈ Set.range f.f) :
    a = 0 := by
  obtain ⟨x,-,e,rfl⟩ := h
  obtain ⟨v,rfl⟩ := hy
  rw [f.d_f] at e
  rw [← hf e, cls_d]

lemma map {X' Y' : DC R} {f' : X' ⟶d Y'} (h : Lien f y a)
    (p : X ⟶d X') (q : Y ⟶d Y')
    (e : ∀ x, f'.f (p.f x) = q.f (f.f x)) :
    Lien f' (q.f y) (p.H 1 a) := by
  obtain ⟨x,u,g,rfl⟩ := h
  exact ⟨p.f x, p.cycle u, by rw [q.d_f,g,e], (p.H_cls _ u).symm⟩

lemma pay {X' : DC R} {f' : X' ⟶d Y} (h : Lien f y a)
    (p : X ⟶d X') (e : ∀ x, f'.f (p.f x) = f.f x) :
    Lien f' y (p.H 1 a) := h.map p Y.id e

lemma after {Y' : DC R} {f' : X ⟶d Y'} (h : Lien f y a) (q : Y ⟶d Y')
    (e : ∀ x, f'.f x = q.f (f.f x)) :
    Lien f' (q.f y) a := by simpa using h.map X.id q e

lemma of_SES {Z : DC R} {g : Y ⟶d Z}
    (k : SES f.f g.f) (s : Short f g) (hy : Z.d (g.f y) = 0) :
    Lien f y (s.δ 0 1 rfl (Z.cls 0 (g.f y))) := by
  obtain ⟨x,e⟩ := (k.ex (Y.d y)).mp ((g.d_f y).symm.trans hy)
  have u : X.d x = 0 := k.inj (by rw [← f.d_f, e, Y.dd, map_zero])
  exact ⟨x,u,e.symm,(s.δ_cls' _ _ _ u hy e).symm⟩

end Lien

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

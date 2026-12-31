module

public import OAI.GroupTheory.Langlands.GC.Cx.Pi
public import OAI.GroupTheory.Langlands.GC.Cx.Rel
public import Mathlib.Algebra.FiveLemma

/-! # Quasi-isomorphisms for GC complexes -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open Function

open GroupTheory.Langlands.GC (Cx)

lemma quasi_piMap {I : Type} {A B : I → Cx} (f : ∀ v, Cx.Hom (A v) (B v)) (i : ℕ)
    (h : ∀ v, Bijective ((f v).h i)) : Bijective ((Cx.Hom.piMap f).h i) := by
  constructor
  · intro x y e
    apply (Cx.piH A i).injective
    funext v
    apply (h v).1
    rw [← Cx.Hom.piMap_h, ← Cx.Hom.piMap_h, e]
  · intro y
    choose x hx using fun v ↦ (h v).2 (Cx.piH B i y v)
    obtain ⟨x,rfl⟩ := (Cx.piH A i).surjective x
    exact ⟨x,(Cx.piH B i).injective (funext fun v ↦ (Cx.Hom.piMap_h f x v).trans (hx v))⟩

lemma quasi_rel {A B C D : Cx} (f : Cx.Hom A B) (g : Cx.Hom C D)
    (a : Cx.Hom A C) (b : Cx.Hom B D)
    (ha : ∀ i, Bijective (a.h i)) (hb : ∀ i, Bijective (b.h i))
    (h : ∀ i x, g.f i (a.f i x) = b.f i (f.f i x)) (i : ℕ) :
    Bijective ((f.relMap g a b h).h i) := by
  let m := f.relMap g a b h
  have hh (i) : (g.h i).comp (a.h i) = (b.h i).comp (f.h i) := by
    ext x
    exact (a.h_comp g (b.comp f) (h i) x).trans (b.comp_h ..)
  have fst (i) : (g.relFst.h i).comp (m.h i) = (a.h i).comp (f.relFst.h i) := by
    ext x
    exact (m.h_comp _ (a.comp _) (fun _ ↦ rfl) x).trans (a.comp_h ..)
  have bd (i) : (g.bd i).comp (b.h i) = (m.h (i+1)).comp (f.bd i) := by
    ext x
    obtain ⟨x,hx,rfl⟩ := B.exists_cls x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, b.h_cls hx,
      g.bd_cls (b.cycle hx), f.bd_cls hx, m.h_cls (f.cycle_relIn hx)]
    unfold m
    rw [f.relMap_apply, f.relIn_apply, map_zero]
    rfl
  cases i with
  | zero =>
    exact AddMonoidHom.bijective_of_bijective_of_injective_of_left_exact _ _ _ _ _ _ _
      (fst _) (hh _) (f.rel_exact _) (g.rel_exact _) (ha _) (hb _).1
      f.relFst_inj_zero g.relFst_inj_zero
  | succ i =>
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      _ _ _ _ _ _ _ _ _ _ _ _ _
      (hh i) (bd _) (fst _) (hh _)
      (f.rel_exact_bd _) (f.rel_exact_fst _) (f.rel_exact _)
      (g.rel_exact_bd _) (g.rel_exact_fst _) (g.rel_exact _)
      (ha _).2 (hb _) (ha _) (hb _).1

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

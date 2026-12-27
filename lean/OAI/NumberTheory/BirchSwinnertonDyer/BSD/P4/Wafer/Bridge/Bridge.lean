module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Test
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# After splitting the last differential

Stabilize instead of naming a summand: use the arrow
`g : X₁ ⊕ X₄ → X₂ ⊕ X₃`, where on the right we use the last differential and
its section to split off a copy of `X₄`. Thus on `X₁` we are testing against the
complement by the first differential; on `X₄` we are simply testing the identity.

A universal square test for a natural transformation `α : F ⟶ G` implies factorization
through `g`, on both sides.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open CategoryTheory Limits SharedCat


namespace Bridge
open Preadditive

variable {C D : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  [Category* D] [Preadditive D]

variable (s : Square C) [IsSplitEpi s.f₃₄]

abbrev A := s.X₁ ⊞ s.X₄
abbrev B := s.X₂ ⊞ s.X₃

def g : A s ⟶ B s :=
  biprod.lift (biprod.fst ≫ s.f₁₂)
    (biprod.fst ≫ s.f₁₃ + biprod.snd ≫ section_ s.f₃₄)

def d : B s ⟶ s.X₄ := biprod.snd ≫ s.f₃₄ - biprod.fst ≫ s.f₂₄

def v : B s ⟶ s.X₃ := biprod.snd - d s ≫ section_ s.f₃₄

lemma gfst : g s ≫ biprod.fst = biprod.fst ≫ s.f₁₂ := biprod.lift_fst ..

lemma gd : g s ≫ d s = biprod.snd := by
  unfold d g
  rw [comp_sub, biprod.lift_snd_assoc, biprod.lift_fst_assoc, add_comp]
  simp [s.fac]

lemma gv : g s ≫ v s = biprod.fst ≫ s.f₁₃ := by
  unfold v
  rw [comp_sub, ← Category.assoc, gd, g, biprod.lift_snd, add_sub_cancel_right]

lemma w : (biprod.fst : B s ⟶ _) ≫ s.f₂₄ = v s ≫ s.f₃₄ := by
  rw [v, sub_comp, Category.assoc]; simp [d]

variable (F : C ⥤ D) [F.Additive] {X Y : C} {Z : D}

lemma pair (x : Z ⟶ F.obj X) (y : Z ⟶ F.obj Y) :
    ∃ a : Z ⟶ F.obj (X ⊞ Y), a ≫ F.map biprod.fst = x ∧ a ≫ F.map biprod.snd = y :=
  ⟨x ≫ F.map biprod.inl + y ≫ F.map biprod.inr,
    by simp [add_comp,← F.map_comp], by simp [add_comp,← F.map_comp]⟩

lemma uniq {a b : Z ⟶ F.obj (X ⊞ Y)}
    (h : a ≫ F.map biprod.fst = b ≫ F.map biprod.fst)
    (k : a ≫ F.map biprod.snd = b ≫ F.map biprod.snd) :
    a = b := by
  rw [← Category.comp_id a, ← Category.comp_id b,
    ← F.map_id, ← biprod.total, F.map_add, comp_add, comp_add, F.map_comp, F.map_comp]
  simp only [← Category.assoc, h, k]

lemma ext {a b : Z ⟶ F.obj (B s)}
    (h : a ≫ F.map biprod.fst = b ≫ F.map biprod.fst)
    (k : a ≫ F.map (v s) = b ≫ F.map (v s))
    (m : a ≫ F.map (d s) = b ≫ F.map (d s)) :
    a = b := by
  apply uniq F h
  rw [v,F.map_sub,F.map_comp, comp_sub, comp_sub, ← Category.assoc, ← Category.assoc,
    m,sub_left_inj] at k
  exact k

lemma criterion (a : Z ⟶ F.obj (A s)) (b : Z ⟶ F.obj (B s)) :
    a ≫ F.map (g s) = b ↔
    (a ≫ F.map biprod.fst) ≫ F.map s.f₁₂ = b ≫ F.map biprod.fst ∧
    (a ≫ F.map biprod.fst) ≫ F.map s.f₁₃ = b ≫ F.map (v s) ∧
    a ≫ F.map biprod.snd = b ≫ F.map (d s) := by
  rw [Category.assoc,Category.assoc,
      ← F.map_comp, ← F.map_comp, ← gfst, ← gv, ← gd s,F.map_comp,F.map_comp,F.map_comp]
  simp only [← Category.assoc]
  exact ⟨fun h => by rw [h]; simp, fun ⟨h,k,l⟩ => ext s F h k l⟩

lemma record (x : Z ⟶ F.obj s.X₂) (y : Z ⟶ F.obj s.X₃)
    (h : x ≫ F.map s.f₂₄ = y ≫ F.map s.f₃₄) :
    ∃ b : Z ⟶ F.obj (B s),
      b ≫ F.map biprod.fst = x ∧
      b ≫ F.map (v s) = y ∧ b ≫ F.map (d s) = 0 := by
  obtain ⟨b,p,q⟩ := pair F x y
  have r : b ≫ F.map (d s) = 0 := by
    rw [d,F.map_sub,F.map_comp,F.map_comp,comp_sub,
      ← Category.assoc,← Category.assoc,p,q,h,sub_self]
  refine ⟨b,p,?_,r⟩
  rw [v,F.map_sub,F.map_comp,comp_sub,← Category.assoc,r,q,zero_comp,sub_zero]

lemma pull [IsIso (F.map (g s))] :
    IsPullback (F.map s.f₁₂) (F.map s.f₁₃) (F.map s.f₂₄) (F.map s.f₃₄) := by
  refine .mk' (by rw [← F.map_comp, ← F.map_comp,s.fac]) ?_ ?_
  · intro Z x y p q
    obtain ⟨a,ax,za⟩ := pair (Y := s.X₄) F x 0
    obtain ⟨b,by',zb⟩ := pair (Y := s.X₄) F y 0
    have k := (criterion s F b _).mp rfl
    have e : a = b := by
      rw [← cancel_mono (F.map (g s)), criterion, ax, p,q, za]
      rwa [by',zb] at k
    rw [← ax,e,by']
  · intro Z x y h
    obtain ⟨b,rfl,rfl,_⟩ := record s F x y h
    obtain ⟨p,q,_⟩ := (criterion s F (b ≫ inv (F.map (g s))) b).mp (by simp)
    exact ⟨_,p,q⟩

variable {F} {G : C ⥤ D} [G.Additive]
  {α : F ⟶ G} (test : Test (α.mapSquare.app s))
include test
omit [F.Additive]

set_option backward.isDefEq.respectTransparency false in
lemma left : ∃ l, F.map (g s) ≫ l = α.app (A s) := by
  obtain ⟨b,hb⟩ := test.factor (F.map (g s)) (F.map biprod.fst)
    ⟨F.map biprod.fst, by rw [← F.map_comp,gfst,F.map_comp]; rfl⟩
    ⟨F.map (v s), by rw [← F.map_comp,gv,F.map_comp]; rfl⟩
  obtain ⟨l,p,q⟩ := pair G b (F.map (d s) ≫ α.app s.X₄)
  refine ⟨l, uniq G ?_ ?_⟩
  · rw [Category.assoc,p,hb, ← α.naturality]; rfl
  · rw [Category.assoc,q, ← Category.assoc, ← F.map_comp,gd,α.naturality]

set_option backward.isDefEq.respectTransparency false in
lemma right : ∃ r, r ≫ G.map (g s) = α.app (B s) := by
  obtain ⟨z,i,j,p,q⟩ := test.cover (0 : _ ⟶ F.obj s.X₄)
    (F.map biprod.fst) (F.map (v s))
    ⟨0, by
      change 0 ≫ _ = F.map biprod.fst ≫ F.map s.f₂₄ - F.map (v s) ≫ F.map s.f₃₄
      rw [zero_comp, ← F.map_comp, ← F.map_comp,w,sub_self]⟩
  obtain ⟨r,u,w⟩ := pair G z (α.app (B s) ≫ G.map (d s))
  refine ⟨r, (criterion s G _ _).mpr ⟨?_,?_,w⟩⟩
  · rw [u, ← α.naturality]
    exact (sub_eq_zero.mp (p.symm.trans (zero_comp ..))).symm
  · rw [u, ← α.naturality]
    exact (sub_eq_zero.mp (q.symm.trans (zero_comp ..))).symm

end Bridge

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

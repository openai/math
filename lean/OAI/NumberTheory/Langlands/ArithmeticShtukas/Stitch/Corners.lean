module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Duet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Housing

/-!
# Matching corners
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open _root_.CategoryTheory LatticeModifications Sweep Bill

variable {C : Type} [Category.{0} C] {a b c d e f : C}
  {v : a ⟶ b} {w : c ⟶ d} {x : e ⟶ f}

lemma turns (i : IsoArrow v w) : IsoArrow w v := by
  obtain ⟨i,j,h⟩ := i
  exact ⟨i.symm,j.symm,(Iso.eq_inv_comp _).mpr (by
    rw [← Category.assoc, ← h, Category.assoc]; simp)⟩

lemma joins (i : IsoArrow v w) (j : IsoArrow w x) : IsoArrow v x := by
  obtain ⟨i,r,h⟩ := i
  obtain ⟨j,s,k⟩ := j
  refine ⟨i ≪≫ j,r ≪≫ s,?_⟩
  rw [Iso.trans_hom,Iso.trans_hom,← Category.assoc,h,Category.assoc,k,Category.assoc]

variable {X Y : TriCat.{0}} {A : Bow X} {B : Bow Y} {F : X ⥤ Y}

lemma act_id (A : Bow X) (u : X) : A.act (𝟙 u) = A.β.app u := by
  simp [Bow.act]

lemma corner_act (h : Sync A B F) {u v : X} (g : u ⟶ v) :
    IsoArrow (F.map (A.act g)) (B.act (F.map g)) := by
  obtain ⟨i,j,h⟩ := h
  refine ⟨i.app u,j.app v,?_⟩
  rw [Bow.act, F.map_comp, Category.assoc]
  change _ ≫ F.map _ ≫ j.hom.app v = _
  rw [h]
  exact i.hom.naturality_assoc g (B.β.app (F.obj v))

lemma corner_app (h : Sync A B F) (v : X) :
    IsoArrow (F.map (A.β.app v)) (B.β.app (F.obj v)) := by
  obtain ⟨i,j,h⟩ := h; exact ⟨i.app v,j.app v,h v⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

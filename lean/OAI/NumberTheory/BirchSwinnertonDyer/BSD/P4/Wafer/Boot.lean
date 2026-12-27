module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Damps
public import Mathlib.CategoryTheory.Square

/-!
# Reducing a square to an arrow along horizontal kernels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : Type*} [Category* C] [Abelian C]

structure Shoe (s : Square C) where
  X : C
  Y : C
  i : X ⟶ s.X₁
  j : Y ⟶ s.X₃
  top : IsSES i s.f₁₂
  bot : IsSES j s.f₃₄
  d : X ⟶ Y
  comm : i ≫ s.f₁₃ = d ≫ j

variable {s t : Square C}

def Boots (f : s ⟶ t) : Prop :=
  ∃ (k : Shoe s) (l : Shoe t) (p : k.X ⟶ l.X) (q : k.Y ⟶ l.Y),
    k.i ≫ f.τ₁ = p ≫ l.i ∧
    k.j ≫ f.τ₃ = q ≫ l.j ∧
    Damps k.d l.d p q

variable {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def Shoe.map (k : Shoe s) : Shoe (F.mapSquare.obj s) where
  X := _
  Y := _
  i := F.map k.i
  j := F.map k.j
  top := k.top.map F
  bot := k.bot.map F
  d := F.map k.d
  comm := (F.map_comp _ _).symm.trans ((congrArg F.map k.comm).trans (F.map_comp _ _))

lemma Boots.map {f : s ⟶ t} (h : Boots f) : Boots (F.mapSquare.map f) := by
  obtain ⟨k,l,p,q,i,j,d⟩ := h
  exact ⟨k.map F, l.map F, _, _, (CommSq.mk i |>.map F).w, (CommSq.mk j |>.map F).w, d.map F⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

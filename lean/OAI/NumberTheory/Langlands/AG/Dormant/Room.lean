module

public import OAI.NumberTheory.Langlands.AG.GD.Floor
public import OAI.NumberTheory.Langlands.AG.GD.Stable

/-! # Rooms

A cap for support and a filter of dense opens, phrased via allowed thin
closed sets to remove. The floor conditions are convenient for applications;
not all needed here.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

structure Room (k : Type) [Field k] where
  space : Space k
  gd : GD space
  floor : gd.Floor
  cap : Set space.Pt
  closed : IsClosed cap
  stable : gd.Stable cap
  Haze : Set space.Pt → Prop
  empty : Haze ∅
  union {s t} : Haze s → Haze t → Haze (s ∪ t)
  hazy {s} : Haze s → IsClosed s
  thin {s} : Haze s → Dense sᶜ

variable {k : Type} [Field k]

structure Arrow (X Y : Room k) where
  f : X.space ⟶ Y.space
  gd : GD.Map X.gd Y.gd f
  cap : ptMap f ⁻¹' Y.cap ⊆ X.cap
  haze {s} : Y.Haze s → X.Haze (ptMap f ⁻¹' s)

namespace Arrow

def refl (X : Room k) : Arrow X X where
  f := 𝟙 _
  gd := GD.refl _
  cap _ h := by simpa using h
  haze {s} h := by
    have e : ptMap (𝟙 X.space) ⁻¹' s = s := Set.ext fun _ => by simp
    rwa [e]

variable {X Y Z : Room k}

def trans (u : Arrow X Y) (v : Arrow Y Z) : Arrow X Z where
  f := u.f ≫ v.f
  gd := u.gd.trans v.gd
  cap _ h := u.cap (v.cap (by simpa using h))
  haze {s} h := by
    have e : ptMap (u.f ≫ v.f) ⁻¹' s = ptMap u.f ⁻¹' ptMap v.f ⁻¹' s :=
      Set.ext fun _ => by simp
    rw [e]
    exact u.haze (v.haze h)

end Arrow
end OAI.NumberTheory.Langlands.AG.Dormant

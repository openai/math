module

public import OAI.GroupTheory.Langlands.GC.GMod.Pair.Cup

/-!
# Adjunction with respect to cup
-/

public section

namespace OAI.GroupTheory.Langlands.GC.GMod.Pair

variable {G : Type} [Group G] [TopologicalSpace G] {A B A' B' D : GMod G}
  (p : Pair A B D) (q : Pair A' B' D) (f : Hom A A') (g : Hom B' B)
  {i j k : ℕ}

theorem mul_adj (comm : ∀ x y, q.mul (f.f x) y = p.mul x (g.f y))
    (h : i+j=k) (x y) :
    q.cxPair.mul h (f.map.f i x) y = p.cxPair.mul h x (g.map.f j y) := by
  apply Subtype.ext
  funext t
  rw [cxPair_val, cxPair_val]
  exact comm _ _

theorem cup_adj (comm : ∀ x y, q.mul (f.f x) y = p.mul x (g.f y))
    (h : i+j=k) (x y) :
    q.cup h (f.H i x) y = p.cup h x (g.H j y) := by
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  obtain ⟨y,hy,rfl⟩ := B'.cx.exists_cls y
  unfold cup Hom.H
  rw [f.map.h_cls hx, g.map.h_cls hy, q.cxPair.cup_cls h (f.map.cycle hx) hy,
    p.cxPair.cup_cls h hx (g.map.cycle hy), p.mul_adj q f g comm]

end OAI.GroupTheory.Langlands.GC.GMod.Pair

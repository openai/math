module

public import OAI.GroupTheory.Langlands.GC.Pair
public import OAI.GroupTheory.Langlands.GC.Cx.Exact

/-!
# Connecting homomorphisms in adjoint short exact sequences
-/

public section

namespace OAI.GroupTheory.Langlands.GC.Cx

variable {A B C A' B' : Cx} {i j k : ℕ}

/-- A relation of adjunction with respect to a pair of pairings of complexes. -/
@[expose] def Adj (p : Pair A B' C) (q : Pair A' B C) (f : Hom A A') (g : Hom B B') : Prop :=
  ∀ {i j k} (h : i+j=k) x y, q.mul h (f.f i x) y = p.mul h x (g.f j y)

theorem Adj.cup {p : Pair A B' C} {q : Pair A' B C} {f : Hom A A'} {g : Hom B B'}
    (ha : Adj p q f g) (h : i+j=k) (x y) :
    q.cup h (f.h i x) y = p.cup h x (g.h j y) := by
  obtain ⟨x,hx,rfl⟩ := A.exists_cls x
  obtain ⟨y,hy,rfl⟩ := B.exists_cls y
  rw [f.h_cls hx, g.h_cls hy,
    q.cup_cls h (f.cycle hx) hy, p.cup_cls h hx (g.cycle hy), ha h]

variable {A₁ A₂ A₃ B₁ B₂ B₃ : Cx}
  {p : Pair A₁ B₃ C} {q : Pair A₂ B₂ C} {r : Pair A₃ B₁ C}
  {f : Hom A₁ A₂} {g : Hom A₂ A₃} {u : Hom B₁ B₂} {v : Hom B₂ B₃}

theorem Exact.cup_δ (e : Exact f g) (d : Exact u v)
    (ha : Adj p q f v) (hb : Adj q r g u)
    (hl : (i+1)+j=k) (hr : i+(j+1)=k) (x y) :
    p.cup hl (e.δ i x) y + sign i (r.cup hr x (d.δ j y)) = 0 := by
  obtain rfl : k = i+j+1 := by omega
  obtain ⟨x,hx,rfl⟩ := A₃.exists_cls x
  obtain ⟨y,hy,rfl⟩ := B₃.exists_cls y
  obtain ⟨a,dx,rfl,hdx⟩ := e.exists_boundary_pair hx
  obtain ⟨b,dy,rfl,hdy⟩ := d.exists_boundary_pair hy
  have h₁ := e.cycle_left hdx
  have h₂ := d.cycle_left hdy
  rw [e.δ_cls hx a dx rfl hdx, d.δ_cls hy b dy rfl hdy,
    p.cup_cls hl h₁ hy, r.cup_cls hr hx h₂, ← cls_sign _ (r.cycle hr hx h₂),
    ← C.cls_add (p.cycle hl h₁ hy)]
  · rw [← ha hl, hb hr, ← hdx, ← hdy, ← q.leibniz (show i+j=i+j by rfl), cls_d]
  · rw [map_sign, r.cycle hr hx h₂, map_zero]

end OAI.GroupTheory.Langlands.GC.Cx

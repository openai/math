module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet.Window
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Leaf.TurnIntegral

/-! # Changing coordinates in a two-sheet system -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet

open CategoryTheory NumberTheory.Langlands.AG Space Polynomial

variable {U : Spc} {R K : Type} [CommRing R] [Field K]
  {s t : Sheet U}

structure Slide (f : U ⟶ spec R) (a : Leaf R) (l : Link s t)
    (x : s.A) (y : t.A) : Prop where
  basic : Basic s t (s.eval f x a.p)
  eqn : l.hom (s.eval f x a.q) = y * l.hom (s.eval f x a.p)

lemma Slide.exists_integral [Nontrivial R] {f : U ⟶ spec R}
    (a : Leaf R) {x : s.A} (h : (s.eval f x).IsIntegral) :
    ∃ t, ∃ l : Link s t, ∃ y, Slide f a l x y ∧ (t.eval f y).IsIntegral := by
  obtain ⟨t,l,w⟩ := exists_window s (s.eval f x a.p)
  obtain ⟨y,e⟩ := (w.unit.dvd (a := l.hom (s.eval f x a.q)))
  rw [mul_comm] at e
  let := l.hom.toAlgebra
  have : IsLocalization.Away (a.p.eval₂ (s.base f) x) t.A := w
  refine ⟨t,l,y,⟨w.basic,e⟩,?_⟩
  rw [eval,← l.base]
  exact a.integral _ _ h _ e

/-- Through the sheet with given coordinate. -/
def At (s : Sheet U) (x : s.A) (p : spec K ⟶ U) (k : K) : Prop :=
  ∃ g, sp g ≫ s.u = p ∧ g x = k

lemma Through.at_val {p : spec K ⟶ U} (h : s.Through p) (x : s.A) :
    ∃ k, s.At x p k :=
  let ⟨g,r⟩ := h; ⟨_,g,r,rfl⟩

section
variable {p : spec K ⟶ U} {x : s.A} {y : t.A} {k v : K}

lemma Biar.inverse (h : Biar s t x y)
    (a : s.At x p k) (b : t.At y p v) :
    k * v = 1 := by
  obtain ⟨_,rfl,rfl⟩ := a
  obtain ⟨_,e,rfl⟩ := b
  exact h.inv _ _ e.symm

lemma Biar.next (h : Biar s t x y)
    (a : s.At x p k) (nz : k ≠ 0) :
    ∃ v, t.At y p v ∧ k*v = 1 := by
  have : t.Through p := by
    obtain ⟨_,rfl,rfl⟩ := a
    exact h.left _ nz
  obtain ⟨v,b⟩ := this.at_val y
  exact ⟨v,b,h.inverse a b⟩

variable {f : U ⟶ spec R} {a : Leaf R} {l : Link s t}

lemma field_eval (g : s.A →+* K) (e : sp g ≫ s.u = p) (P) :
    g (s.eval f x P) = P.eval₂ (ringOfSpec (p ≫ f)) (g x) := by
  subst p
  rw [Category.assoc, ringOfSpec_comp, ringOfSpec_sp]
  exact hom_eval₂ ..

lemma Slide.contains (h : Slide f a l x y) (z : s.At x p k) :
    t.Through p ↔ a.p.eval₂ (ringOfSpec (p ≫ f)) k ≠ 0 := by
  obtain ⟨_,rfl,rfl⟩ := z
  rw [h.basic,field_eval _ rfl]

lemma Slide.back (h : Slide f a l x y) (z : t.At y p v) :
    ∃ k, s.At x p k ∧
      a.p.eval₂ (ringOfSpec (p ≫ f)) k ≠ 0 ∧
      a.q.eval₂ (ringOfSpec (p ≫ f)) k =
        v * a.p.eval₂ (ringOfSpec (p ≫ f)) k := by
  obtain ⟨g,e,rfl⟩ := z
  have z' : s.At x p ((g.comp l.hom) x) := ⟨_,(l.field g).trans e,rfl⟩
  refine ⟨_,z',(h.contains z').mp ⟨g,e⟩,?_⟩
  rw [← field_eval _ ((l.field g).trans e), ← field_eval _ ((l.field g).trans e),
    RingHom.comp_apply,RingHom.comp_apply,h.eqn,_root_.map_mul]

end

namespace Biar

variable {p : spec K ⟶ U} {f : U ⟶ spec R}
  {s' t' : Sheet U} {i : Link s s'} {j : Link t t'}
  {x : s.A} {y : t.A} {x' : s'.A} {y' : t'.A}
  {a b : Leaf R}

private lemma step (h : Biar s t x y) (ab : a.Pair b) (r : Slide f b j y y')
    {k} (z : s.At x p k)
    (n : a.q.eval₂ (ringOfSpec (p ≫ f)) k ≠ 0) :
    t'.Through p := by
  let g := ringOfSpec (p ≫ f)
  have nz : k ≠ 0 := by
    rintro rfl
    apply n
    simpa using (eval₂_at_apply (p := a.q) g 0).trans (by rw [a.q0,map_zero])
  obtain ⟨v,w,e⟩ := h.next z nz
  obtain ⟨_,rev,_⟩ := ab
  rw [rev _ _ _ e] at n
  exact (r.contains w).mpr (left_ne_zero_of_mul n)

private lemma both (h : Biar s t x y) (ab : a.Pair b)
    (l : Slide f a i x x') (r : Slide f b j y y')
    (z : s.Through p) :
    s'.Through p ∨ t'.Through p := by
  obtain ⟨k,z⟩ := z.at_val x
  by_cases n : a.q.eval₂ (ringOfSpec (p ≫ f)) k = 0
  · exact .inl ((l.contains z).mpr (a.prime _ _ n))
  · exact .inr (step h ab r z n)

private lemma step' (h : Biar s t x y) (ab : a.Pair b)
    (l : Slide f a i x x') (r : Slide f b j y y')
    (g : s'.A →+* K) (n : g x' ≠ 0) :
    t'.Through (sp g ≫ s'.u) := by
  obtain ⟨_,z,m,e⟩ := l.back ⟨g,rfl,rfl⟩
  exact step h ab r z (e.symm ▸ mul_ne_zero n m)

lemma slide (h : Biar s t x y) (ab : a.Pair b)
    (l : Slide f a i x x') (r : Slide f b j y y') :
    Biar s' t' x' y' where
  cover := fun p => (h.cover p).elim (both h ab l r)
    (fun z => (both h.swap ab.symm r l z).symm)
  left := step' h ab l r
  right := step' h.swap ab.symm r l
  inv g u e := by
    obtain ⟨N,c,d⟩ := ab
    obtain ⟨k,z,m,e1⟩ := l.back ⟨g,e,rfl⟩
    obtain ⟨v,w,n,e2⟩ := r.back ⟨u,rfl,rfl⟩
    have kv := h.inverse z w
    apply mul_right_cancel₀ (mul_ne_zero m n)
    rw [mul_mul_mul_comm,← e1,← e2,c _ _ _ kv,d _ _ _ ((mul_comm ..).trans kv),
      mul_mul_mul_comm,← mul_pow,kv,one_pow,mul_one,one_mul,mul_comm]

end Biar
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet

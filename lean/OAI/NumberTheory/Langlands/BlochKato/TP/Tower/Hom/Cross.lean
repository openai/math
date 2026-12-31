module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Hom.Double

/-!
# Lifting mod-one pullback and matching to rational points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Hom

open Function

variable {R : Type} [Ring R]
variable {p : ℕ} {W X Y Z : Tower R}

lemma mono_gap (r : W ⟶t X) (f : Y ⟶t X)
    (w : W.Flat p) (hx : X.Flat p) (hy : Y.Flat p)
    (mono : ∀ n, Injective (f.f n))
    (test : ∀ a, r.f 1 a ∈ LinearMap.range (f.f 1) → a = 0)
    (a) (ha : r.L p a ∈ LinearMap.range (f.L p)) : a = 0 := by
  let u := f.quot.comp r
  have ii : Injective (u.f 1) := (injective_iff_map_eq_zero _).2 fun a k =>
    test _ ((f.quot_exact 1 _).mp k)
  apply u.L_injective p (u.injective_of_one w (f.coker_flat hy hx mono).budget ii)
  rw [map_zero]
  unfold u
  rw [comp_L]
  exact (f.L_quot_exact p mono _).mpr ha


lemma horizontal (r : W ⟶t X) (s : W ⟶t Y)
    (f : X ⟶t X) (g : Y ⟶t Y) (a : X ⟶t Z) (b : Y ⟶t Z)
    (w : W.Flat p) (hx : X.Flat p) (hy : Y.Flat p) (hz : Z.Budget p)
    (fm : Injective (f.f 1)) (gm : Injective (g.f 1))
    (test : ∀ v, r.f 1 v ∈ LinearMap.range (f.f 1) → v = 0)
    (af : ∀ n x, a.f n (f.f n x) = 0)
    (bg : ∀ n y, b.f n (g.f n y) = 0)
    (sq : ∀ n v, a.f n (r.f n v) = b.f n (s.f n v))
    (base : ∀ x y, a.f 1 x = b.f 1 y → ∃ v,
      x - r.f 1 v ∈ LinearMap.range (f.f 1) ∧
      y - s.f 1 v ∈ LinearMap.range (g.f 1))
    (x y) (matchL : a.L p x = b.L p y) :
    ∃ v, x - r.L p v ∈ LinearMap.range (f.L p) ∧
      y - s.L p v ∈ LinearMap.range (g.L p) := by
  let pr := W.fst (X.prod Y)
  let px := (X.fst Y).comp (W.snd _)
  let py := (X.snd Y).comp (W.snd _)
  let i := (r.comp pr + f.comp px).prod (s.comp pr + g.comp py)
  let j := a.comp (X.fst Y) - b.comp (X.snd Y)
  have fi := w.prod (hx.prod hy)
  have fj := hx.prod hy

  have ii : Injective (i.f 1) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v,z,t⟩ h
    have e : r.f 1 v + f.f 1 z = 0 := congrArg Prod.fst h
    have d : s.f 1 v + g.f 1 t = 0 := congrArg Prod.snd h
    obtain rfl : v = 0 := test v ⟨-z,by rw [map_neg, ← eq_neg_of_add_eq_zero_left e]⟩
    have z0 : z = 0 := fm (by simpa using e)
    have t0 : t = 0 := gm (by simpa using d)
    subst z t
    rfl
  have ji n z : j.f n (i.f n z) = 0 := by
    change a.f n (r.f n z.1 + f.f n z.2.1) - b.f n (s.f n z.1 + g.f n z.2.2) = 0
    rw [map_add, map_add, af, bg, sq, sub_self]
  have ex : Exact (i.f 1) (j.f 1) := by
    rintro ⟨z,t⟩
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨v, ⟨c,e⟩, ⟨d,h⟩⟩ := base z t (sub_eq_zero.mp h)
      exact ⟨(v,c,d),Prod.ext (by change r.f 1 v + f.f 1 c = z; rw [e, add_sub_cancel])
        (by change s.f 1 v + g.f 1 d = t; rw [h, add_sub_cancel])⟩
    · rintro ⟨u,e⟩
      rw [← e, ji]
  have el := i.L_left_exact p j (i.injective_of_one fi fj.budget ii)
    (i.exact_of_one j ji fi fj hz ii ex)
  obtain ⟨z,h⟩ := (X.prodL Y p).surjective (x,y)
  rw [prodL_apply, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨u,rfl⟩ := (el z).mp (by simpa [j] using sub_eq_zero.mpr matchL)
  refine ⟨pr.L p u, ⟨px.L p u, ?_⟩, ⟨py.L p u, ?_⟩⟩
  · rw [← LinearMap.comp_apply _ (i.L p), ← comp_L,
        show (X.fst Y).comp i = r.comp pr + f.comp px from Hom.ext' fun _ _ => rfl]
    simp
  · rw [← LinearMap.comp_apply _ (i.L p), ← comp_L,
        show (X.snd Y).comp i = s.comp pr + g.comp py from Hom.ext' fun _ _ => rfl]
    simp

lemma L_kernel_le (a : X ⟶t Y) (b : X ⟶t Z)
    (k : ∀ n x, a.f n x = 0 → b.f n x = 0)
    (x) (h : a.L p x = 0) : b.L p x = 0 := by
  obtain ⟨m,y,rfl,hy⟩ := Ob.ker_Lmap p (f := a.lim) x h
  rw [L_frac, show b.lim y = 0 from ?_, map_zero]
  ext n
  exact k n (X.π n y) (congrArg (Y.π n) hy)

lemma L_match_of_levels (a : X ⟶t Z) (b : Y ⟶t Z)
    (c : X ⟶t W) (d : Y ⟶t W)
    (levels : ∀ n x y, c.f n x = d.f n y → a.f n x = b.f n y)
    (x y) (e : c.L p x = d.L p y) :
    a.L p x = b.L p y := by
  obtain ⟨v,h⟩ := (X.prodL Y p).surjective (x,y)
  rw [prodL_apply, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  have t := L_kernel_le (c.comp (X.fst Y)-d.comp (X.snd Y))
    (a.comp (X.fst Y)-b.comp (X.snd Y)) (fun n u h =>
      sub_eq_zero.mpr (levels n _ _ (sub_eq_zero.mp h))) v
  simpa only [sub_L, comp_L, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero, e,
    forall_const] using t


/-- Transfer a raw match modulo two operators to equality rationally,
assuming only the levelwise implication. -/
lemma L_match (a : X ⟶t Z) (b : Y ⟶t Z)
    (c : X ⟶t W) (d : Y ⟶t W) (f g : W ⟶t W)
    (levels : ∀ n x y, c.f n x - d.f n y ∈
      LinearMap.range (f.f n) ⊔ LinearMap.range (g.f n) → a.f n x = b.f n y)
    (x y) (e : c.L p x - d.L p y ∈ LinearMap.range (f.L p) ⊔ LinearMap.range (g.L p)) :
    a.L p x = b.L p y := by
  let j := f.stack g
  let q := j.quot
  apply L_match_of_levels a b (q.comp c) (q.comp d) _ x y
  · rw [comp_L, comp_L, LinearMap.comp_apply, LinearMap.comp_apply,
        ← sub_eq_zero, ← map_sub]
    rw [← stack_range_L] at e
    obtain ⟨v,h⟩ := e
    rw [← h, ← LinearMap.comp_apply, ← comp_L,
      show q.comp j = 0 from Hom.ext' j.quot_f, zero_L]
    rfl
  · intro n z t h
    apply levels
    rw [← stack_range]
    exact (j.quot_exact n _).mp (by rw [map_sub]; exact sub_eq_zero.mpr h)

end OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Hom

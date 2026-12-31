module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Stone
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Flat

/-!
## Interpolation on an edge

If a hot section on the edge is the sum of two images locally,
it is the sum globally, both at finite level and L.

Here we prove the L-version follows from finite-level via Stone,
and the latter follows from the abstract blocker argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Tower Function

section Stone

variable {E : Point}

/-- Preservation of a PP implication by L.
Need compactness only on the conclusion. -/
lemma lift_L {X Y Z W : Tower E.R} (f : X ⟶t Y) (g : X ⟶t W) (h : Z ⟶t W)
    (hz : Z.Stone) (hw : W.Stone)
    (lift : ∀ n x, f.f n x = 0 → ∃ z, h.f n z = g.f n x)
    (p : ℕ) (x : X.L p) (hx : f.L p x = 0) :
    ∃ z, h.L p z = g.L p x := by
  obtain ⟨n, x, rfl, hx'⟩ := Ob.ker_Lmap (f := f.lim) p x hx
  obtain ⟨z, hz⟩ := (h.mem_range_of_stone hz hw (g.lim x)).mpr (by
    intro k
    rw [Hom.π_lim]
    exact lift _ _ (by rw [← Hom.π_lim, hx', map_zero]))
  exact ⟨Z.lim.frac p n z, by rw [Hom.L_frac, Hom.L_frac, hz]⟩

lemma interpolate_L {A B Y A' B' Y' : Tower E.R}
    (a : A ⟶t Y) (b : B ⟶t Y) (q : Y ⟶t Y') (a' : A' ⟶t Y') (b' : B' ⟶t Y')
    (ha : A.Stone) (hb : B.Stone) (hy : Y.Stone)
    (lift : ∀ n y u v, q.f n y = a'.f n u + b'.f n v → ∃ x z, a.f n x + b.f n z = y)
    (p : ℕ) (y u v) (eq : q.L p y = a'.L p u + b'.L p v) :
    ∃ x z, a.L p x + b.L p z = y := by
  let f : Y.prod (A'.prod B') ⟶t Y' :=
    q.comp (fst _ _) -
      (a'.comp (fst _ _) + b'.comp (snd _ _)).comp (snd _ _)
  let h : A.prod B ⟶t Y := a.comp (fst _ _) + b.comp (snd _ _)
  have one (n) (t : (Y.prod (A'.prod B')).X n) (ht : f.f n t = 0) :
      ∃ z, h.f n z = (fst _ _).f n t := by
    obtain ⟨x, z, e⟩ := lift n t.1 t.2.1 t.2.2 (sub_eq_zero.mp ht)
    exact ⟨(x, z), e⟩
  obtain ⟨w, ew⟩ := (A'.prodL B' p).surjective (u, v)
  rw [prodL_apply, Prod.mk.injEq] at ew
  obtain ⟨t, et⟩ := (Y.prodL (A'.prod B') p).surjective (y, w)
  rw [prodL_apply, Prod.mk.injEq] at et
  obtain ⟨z, ez⟩ := lift_L f (fst _ _) h (ha.prod hb) hy one p t (by
    simp only [f, Hom.sub_L, Hom.add_L, Hom.comp_L, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.comp_apply, et.1, et.2, ew.1, ew.2, eq, sub_self])
  rw [et.1] at ez
  unfold h at ez
  rw [Hom.add_L, Hom.comp_L, Hom.comp_L] at ez
  exact ⟨_, _, ez⟩

end Stone

/-- **Hot interpolation.** Here:
* A B Y = sections at the two edge sides, and edge center;
* primes on these letters = caps (at p);
* a b = sides to center maps;
* q r = center, second side eval respectively.

Assume the first image reflects local membership. For the second,
we have a blocker on its cap: locally to the first image at every level,
and spanning with sections at level one. -/
lemma interpolate {R : Type} [Ring R] {A B Y A' B' Y' : Tower R}
    (a : A ⟶t Y) (b : B ⟶t Y) (q : Y ⟶t Y') (a' : A' ⟶t Y') (b' : B' ⟶t Y')
    (r : B ⟶t B')
    {p : ℕ} (hb : B.Flat p) (hb' : B'.Flat p)
    (sq : ∀ n z, q.f n (b.f n z) = b'.f n (r.f n z))
    (reflect : ∀ n y u, q.f n y = a'.f n u → ∃ x, a.f n x = y)
    (g : B' ⟶t B')
    (block : ∀ n v, b'.f n (g.f n v) ∈ LinearMap.range (a'.f n))
    (span : ∀ v, ∃ z w, r.f 1 z + g.f 1 w = v)
    (n y u v) (eq : q.f n y = a'.f n u + b'.f n v) :
    ∃ x z, a.f n x + b.f n z = y := by
  let s := r.comp (fst B B') + g.comp (snd B B')
  have one : Surjective (s.f 1) := by
    intro v
    obtain ⟨z, w, h⟩ := span v
    exact ⟨(z, w), h⟩
  obtain ⟨⟨z, w⟩, e⟩ := s.surjective_of_one (hb.prod hb') hb'.budget one n v
  change r.f n z + g.f n w = v at e
  obtain ⟨α, hα⟩ := block n w
  obtain ⟨x, hx⟩ := reflect n (y - b.f n z) (u+α) (by
    rw [map_sub, sq, eq, ← e, map_add, map_add, hα, add_comm (b'.f _ _),
      ← add_assoc, add_sub_cancel_right])
  exact ⟨x, z, eq_sub_iff_add_eq.mp hx⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN

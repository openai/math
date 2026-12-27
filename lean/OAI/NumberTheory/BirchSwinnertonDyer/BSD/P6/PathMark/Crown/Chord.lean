module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Algebra
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Adjoining to kill relative homology

In a single rank, the cone for a DGA map plays the role of
relative homology chains. We choose basis representatives (in
each degree). We show how adjoining cells along these
representatives gives a quasi-isomorphism in this rank,
as long as (still in this rank) the extended space is spanned
by old terms and new cells alone. (Multiplication of a new cell
by any letter, or by u, will increase rank.)

This part is linear; we needn't ask for algebras. The cone
cycles and boundaries are as in `D.QI`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown

open Paint

variable {α β γ : Type}

namespace D

variable (P : D β) (A : D α) (f : Free β →ₗ[ℚ] Free α)
variable (r d : ℤ)

def ConeCycle (x : Free β × Free α) : Prop :=
  P.Pure x.1 r (d - 1) ∧ A.Pure x.2 r d ∧ P.δ x.1 = 0 ∧ A.δ x.2 = f x.1

def ConeBoundary (x : Free β × Free α) : Prop :=
  ∃ w z, P.Pure w r d ∧ A.Pure z r (d + 1) ∧ P.δ w = x.1 ∧ f w + A.δ z = x.2

structure Chord where
  J : Type
  rep : Free J →ₗ[ℚ] Free β × Free α
  cycle (c) : P.ConeCycle A f r d (rep c)
  independent {c} : P.ConeBoundary A f r d (rep c) → c = 0
  span {x} : P.ConeCycle A f r d x → ∃ c, P.ConeBoundary A f r d (x - rep c)

def cone : Ringlet (Free β × Free α) where
  cy :=
    { carrier := _root_.Set.ofPred (P.ConeCycle A f r d)
      zero_mem' := ⟨.zero, .zero, map_zero _, (map_zero _).trans (map_zero _).symm⟩
      add_mem' := by
        rintro x y ⟨hx, hx', hx'', hx'''⟩ ⟨hy, hy', hy'', hy'''⟩
        exact ⟨hx.add hy, hx'.add hy', by simp [hx'', hy''], by simp [hx''', hy''']⟩
      smul_mem' := by
        rintro c x ⟨hx, hx', hx'', hx'''⟩
        exact ⟨hx.smul _, hx'.smul _, by simp [hx''], by simp [hx''']⟩ }
  ex :=
    { carrier := _root_.Set.ofPred (P.ConeBoundary A f r d)
      zero_mem' := ⟨0, 0, .zero, .zero, map_zero _, by simp⟩
      add_mem' := by
        rintro x y ⟨w, z, hw, hz, hw', hz'⟩ ⟨u, v, hu, hv, hu', hv'⟩
        refine ⟨w+u, z+v, hw.add hu, hz.add hv, by simp [hw', hu'], ?_⟩
        rw [map_add, map_add, add_add_add_comm, hz', hv']
        rfl
      smul_mem' := by
        rintro c x ⟨w, z, hw, hz, hw', hz'⟩
        refine ⟨c • w, c • z, hw.smul _, hz.smul _, by simp [hw'], ?_⟩
        rw [map_smul, map_smul, ← smul_add, hz']
        rfl }

private theorem representatives {M : Type} [AddCommGroup M] [Module ℚ M]
    (R : Ringlet M) :
    ∃ (J : Type) (rep : Free J →ₗ[ℚ] M),
      (∀ c, rep c ∈ R.cy) ∧
      (∀ c, rep c ∈ R.ex → c = 0) ∧
      ∀ x ∈ R.cy, ∃ c, x - rep c ∈ R.ex := by
  let e := (Module.Basis.ofVectorSpace ℚ R.H).repr.symm
  choose g hg using fun i => R.onto (e (dot i))
  have h (c) : R.mkH (Free.lift g c) = e c := by
    induction c using Free.ind with
    | atom => rw [Free.lift_dot, hg]
    | zero => simp
    | add _ _ a b => rw [map_add, map_add, a, b, map_add]
    | smul _ _ a => rw [map_smul, map_smul, a, map_smul]
  refine ⟨_, R.cy.subtype.comp (Free.lift g), fun c => (Free.lift g c).property, ?_, ?_⟩
  · intro c hc
    apply e.injective
    rw [map_zero, ← h, R.zero_iff]
    exact hc
  · intro x hx
    obtain ⟨c, hc⟩ := e.surjective (R.mkH ⟨x, hx⟩)
    exact ⟨c, (R.eq_iff ..).mp ((h c).trans hc).symm⟩

theorem chord : Nonempty (P.Chord A f r d) := by
  obtain ⟨J, rep, hr, hi, hs⟩ := representatives (P.cone A f r d)
  exact ⟨⟨J, rep, hr, fun {c} => hi c, fun {x} => hs x⟩⟩

variable {P A f r} {Q : D γ}
variable {i : Free β →ₗ[ℚ] Free γ} {g : Free γ →ₗ[ℚ] Free α}

/-- A rank where nothing changes. -/
theorem inherit_qi (h : P.QI A f 0 r)
    (hi : P.Maps Q i) (hinj : Function.Injective i)
    (he : ∀ w, g (i w) = f w)
    (hs : ∀ {d y}, Q.Pure y r d → ∃ w, P.Pure w r d ∧ i w = y) :
    Q.QI A g 0 r := by
  intro y x d hy hx hx' hy'
  obtain ⟨w, hw, rfl⟩ := hs hy
  have hw' : P.δ w = 0 := hinj (by rw [hi.map_δ, hy', map_zero])
  obtain ⟨v, z, hv, hz, hv', hz'⟩ := h hw hx (hx'.trans (he w)) hw'
  exact ⟨i v, z, hi.pure hv, hz, by rw [← hi.map_δ, hv'], by rw [he, hz']⟩

/-- A rank with new cells. -/
theorem adjoin_qi (C : ∀ e, P.Chord A f r e)
    (hi : P.Maps Q i) (hinj : Function.Injective i)
    (he : ∀ w, g (i w) = f w)
    (j : ∀ e, Free (C e).J →ₗ[ℚ] Free γ)
    (hj : ∀ e c, Q.Pure (j e c) r e ∧ Q.δ (j e c) = i ((C e).rep c).1 ∧
      g (j e c) = ((C e).rep c).2)
    (hs : ∀ {e y}, Q.Pure y r e → ∃ w c, P.Pure w r e ∧ i w + j e c = y) :
    Q.QI A g 0 r := by
  intro y x e hy hx hx' hy'
  rw [add_zero] at hx ⊢
  obtain ⟨w, hw, rfl⟩ : ∃ w, P.Pure w r (e-1) ∧ i w = y := by
    obtain ⟨w, c, hw, rfl⟩ := hs hy
    obtain ⟨_, h₁, h₂⟩ := hj (e-1) c
    have hc : c = 0 := (C (e-1)).independent (by
      refine ⟨-w, x, hw.neg, hx.change rfl (by omega), hinj ?_, ?_⟩
      · rw [map_neg, map_neg, hi.map_δ, ← h₁]
        exact neg_eq_of_add_eq_zero_right (by rw [← map_add, hy'])
      · rw [map_neg, hx', map_add, he, h₂, neg_add_cancel_left])
    exact ⟨w, hw, by rw [hc, map_zero, add_zero]⟩
  obtain ⟨c, v, z, hv, hz, h₁, h₂⟩ := (C e).span (x := (w, x))
    ⟨hw, hx, hinj (by rw [hi.map_δ, hy', map_zero]), hx'.trans (he w)⟩
  change P.δ v = w - _ at h₁
  change _ = x - _ at h₂
  obtain ⟨hc, h₁', h₂'⟩ := hj e c
  refine ⟨j e c + i v, z, hc.add (hi.pure hv), hz, ?_, ?_⟩
  · rw [map_add, h₁', ← hi.map_δ, h₁, map_sub, add_sub_cancel]
  · rw [map_add, h₂', he, add_assoc, h₂, add_sub_cancel]

end D

/-! ## Bottom row and rank zero -/

namespace Alg

variable {P : Alg β} {A : Alg α} {f : Free β →ₗ[ℚ] Free α}
variable {r d : ℤ}

theorem Tip.bounds (h : A.Tip) {x} (hx : A.Pure x r d) (hn : x ≠ 0) :
    0 ≤ r ∧ 0 ≤ d ∧ (r = 0 → d = 0) := by
  by_contra H
  apply hn
  apply hx.eq_zero
  rintro a ⟨rfl, rfl⟩
  exact H ⟨h.rk_nonneg a, h.deg_nonneg a, h.deg_eq_zero⟩

namespace Maps

variable (hf : P.Maps A f) (hp : P.Tip) (ha : A.Tip)
include hf hp ha

theorem cone_positive {t} (ht : P.ConeCycle A.toD f r d t) (hn : t.1 ≠ 0) :
    0 < r ∧ 1 < d := by
  rcases t with ⟨y, x⟩
  obtain ⟨hy, hx, _, h⟩ := ht
  change P.Pure y _ _ at hy
  change A.Pure x _ _ at hx
  change A.δ x = f y at h
  obtain ⟨_, _, _⟩ := hp.bounds hy hn
  by_contra H
  obtain rfl : d = 1 := by omega
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = n := ⟨r.toNat, by omega⟩
  obtain ⟨c, rfl⟩ := hp.span hy
  rw [ha.δ_one hx, map_smul, hf.map_u] at h
  have := (smul_eq_zero.mp h.symm).resolve_right (ha.u_ne_zero n)
  exact hn (by simp [this])

theorem low_boundary {t} (ht : P.ConeCycle A.toD f r d t)
    (h : r ≤ 0 ∨ d ≤ 0) : P.ConeBoundary A.toD f r d t := by
  have hy : t.1 = 0 := by
    by_contra hn
    have := hf.cone_positive hp ha ht hn
    omega
  by_cases hn : t.2 = 0
  · exact ⟨0, 0, .zero, .zero, by simp [hy], by simp [hn]⟩
  have := ha.bounds ht.2.1 hn
  obtain rfl : d = 0 := by omega
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = n := ⟨r.toNat, by omega⟩
  obtain ⟨c, hc⟩ := ha.span ht.2.1
  exact ⟨c • P.u n, 0, (P.u_pure n).smul _, .zero, by simp [hy], by simp [hc, hf.map_u]⟩

theorem initial_qi (h : r ≤ 0) : P.QI A.toD f 0 r := by
  intro y x d hy hx hx' hy'
  rw [add_zero] at hx ⊢
  exact hf.low_boundary hp ha (t := (y, x)) ⟨hy, hx, hy', hx'⟩ (.inl h)

theorem chord_pos (C : P.Chord A.toD f r d) (j : C.J) : 0 < d := by
  by_contra! h
  have := C.independent (hf.low_boundary hp ha (C.cycle (dot j)) (.inr h))
  simp [dot] at this

end Maps
end Alg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown

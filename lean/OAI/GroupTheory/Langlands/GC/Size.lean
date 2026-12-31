module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.Index

/-!
# Sizes in exact sequences
-/

public section

namespace OAI.GroupTheory.Langlands.GC

variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D]

/-- A short exact sequence. -/
structure SES (f : A →+ B) (g : B →+ C) : Prop where
  inj : Function.Injective f
  exact : Function.Exact f g
  surj : Function.Surjective g

variable {f : A →+ B} {g : B →+ C}

theorem card_fiber (f : A →+ B) :
    Nat.card A = Nat.card f.ker * Nat.card f.range := by
  rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]

theorem card_exact (h : Function.Exact f g) :
    Nat.card B = Nat.card f.range * Nat.card g.range := by
  rw [card_fiber g,h.addMonoidHom_ker_eq]

theorem card_range_inj (hf : Function.Injective f) : Nat.card f.range = Nat.card A :=
  Nat.card_congr <| (Equiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩).symm

theorem card_range_surj (hf : Function.Surjective f) : Nat.card f.range = Nat.card B :=
  Nat.card_congr <| Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective, fun x ↦ ⟨⟨x,hf x⟩,rfl⟩⟩

theorem finite_range (f : A →+ B) [Finite A] : Finite f.range :=
  Finite.of_surjective _ f.rangeRestrict_surjective

theorem finite_exact (h : Function.Exact f g) [Finite A] [Finite C] : Finite B := by
  have := finite_range f
  have hp : 0 < Nat.card B := by
    rw [card_exact h]
    exact Nat.mul_pos Finite.card_pos Finite.card_pos
  exact (Nat.card_pos_iff.mp hp).2

theorem SES.card (h : SES f g) : Nat.card B = Nat.card A * Nat.card C := by
  rw [card_exact h.exact, card_range_inj h.inj, card_range_surj h.surj]

theorem SES.quotient (N : AddSubgroup A) : SES N.subtype (QuotientAddGroup.mk' N) where
  inj := Subtype.val_injective
  exact x := by
    exact (QuotientAddGroup.eq_zero_iff x).trans ⟨fun hx ↦ ⟨⟨x,hx⟩,rfl⟩,
      by rintro ⟨y,rfl⟩; exact y.2⟩
  surj := QuotientAddGroup.mk'_surjective _

theorem exists_factor_surj (hf : Function.Surjective f) (t : A →+ D)
    (ht : ∀ x, f x = 0 → t x = 0) :
    ∃ u : B →+ D, ∀ x, u (f x) = t x := by
  obtain ⟨r,hr⟩ := hf.hasRightInverse
  let t' : {t : A →+ D // f.ker ≤ t.ker} := ⟨t,fun x ↦ ht x⟩
  exact ⟨_,f.liftOfRightInverse_comp_apply r hr t'⟩

theorem SES.comp_zero (h : SES f g) (x) : g (f x) = 0 :=
  h.exact.apply_apply_eq_zero _

theorem SES.exists_factor (h : SES f g) (t : B →+ D) (ht : ∀ x, t (f x) = 0) :
    ∃ u : C →+ D, ∀ y, u (g y) = t y :=
  exists_factor_surj h.surj _ (by
    intro y hy
    obtain ⟨x,rfl⟩ := (h.exact y).mp hy
    exact ht x)

theorem SES.transfer {A' B' C' : Type} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    {f' : A' →+ B'} {g' : B' →+ C'} (h : SES f g)
    (a : A ≃+ A') (b : B ≃+ B') (c : C ≃+ C')
    (hf : ∀ x, f' (a x) = b (f x)) (hg : ∀ y, g' (b y) = c (g y)) :
    SES f' g' where
  inj x y := by
    obtain ⟨x,rfl⟩ := a.surjective x
    obtain ⟨y,rfl⟩ := a.surjective y
    rw [hf,hf]
    exact fun e ↦ congrArg a (h.inj (b.injective e))
  exact y := by
    obtain ⟨y,rfl⟩ := b.surjective y
    rw [hg,EmbeddingLike.map_eq_zero_iff,h.exact y]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,hf x⟩
    · rintro ⟨x,hx⟩
      obtain ⟨x,rfl⟩ := a.surjective x
      exact ⟨x,b.injective ((hf x).symm.trans hx)⟩
  surj z := by
    obtain ⟨z,rfl⟩ := c.surjective z
    obtain ⟨y,rfl⟩ := h.surj z
    exact ⟨_,hg y⟩

end OAI.GroupTheory.Langlands.GC

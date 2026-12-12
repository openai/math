module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.IndexSet
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Standard

/-!
# Cardinality and products/sums

IndexWorld event proof.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix

open Function

section size

variable [M : World] [Arith M]

/-- Enumerate a standard initial segment. -/
def finIioEquiv (n : ℕ) : Fin n ≃ Set.Iio (n : ★ ℕ) :=
  Equiv.ofBijective (fun x => ⟨x.val, show (x.val : ★ ℕ) < n from Nat.cast_lt.mpr x.isLt⟩) (by
    constructor
    · intro a b h
      exact Fin.ext (Nat.cast_injective (congrArg Subtype.val h))
    rintro ⟨k, hk⟩
    replace hk : k < (n : ★ ℕ) := hk
    obtain ⟨a, rfl⟩ := (standard_natCast n).of_le hk.le
    exact ⟨⟨a, Nat.cast_lt.mp hk⟩, rfl⟩)

lemma standard_iff_finite_Iio (n : ★ ℕ) :
    Standard n ↔ (Set.Iio n).Finite := by
  constructor
  · exact fun h => h.finite_Iic.subset Set.Iio_subset_Iic_self
  intro h
  by_contra hn
  let f : ℕ → Set.Iio n := fun k => ⟨k, (standard_natCast k).lt_of_not hn⟩
  have : Finite (Set.Iio n) := h
  exact @not_finite ℕ inferInstance (Finite.of_injective f fun _ _ e =>
    Nat.cast_injective (congrArg Subtype.val e))

lemma cast_card_Iio (n : ★ ℕ) [Finite (Set.Iio n)] :
    (Nat.card (Set.Iio n) : ★ ℕ) = n := by
  obtain ⟨n, rfl⟩ := (standard_iff_finite_Iio n).mpr ‹_›
  rw [← Nat.card_congr (finIioEquiv n), Nat.card_fin]

end size

abbrev Ix.enum [M : World] (i : Ix) (x : i.E) : ★ ℕ :=
  ☆((Fintype.equivFin i.α x).val)

private theorem ofRange {α β : Type} (f : α → β) (s : Set β)
    (hf : Injective f)
    (hs : ∀ y, (∃ x, f x = y) ↔ y ∈ s) :
    ∃ e : α ≃ s, ∀ x, (e x).val = f x := by
  have : s = Set.range f := Set.ext fun y => (hs y).symm
  subst s
  exact ⟨Equiv.ofInjective f hf, fun _ => rfl⟩

theorem Ix.enumEquiv :
    ∀ᵂ M, ∀ i : Ix,
    ∃ e : i.E ≃ Set.Iio i.card, ∀ x, (e x).val = i.enum x := by
  eventually M =>
  intro i
  refine ofRange _ _ ?_ ?_
  · intro a b
    transfer
    intro h
    exact (Fintype.equivFin _).injective (Fin.ext h)
  · intro y
    rw [Set.mem_Iio]
    transfer
    exact ⟨by rintro ⟨_,rfl⟩; exact Fin.isLt _,
      fun h => ⟨(Fintype.equivFin _).symm ⟨y,h⟩, by simp⟩⟩

theorem Ix.numberEquiv :
    ∀ᵂ M, ∀ n : ★ ℕ,
    ∃ e : (Ix.number n).E ≃ Set.Iio n, ∀ x, (e x).val = Ix.value x := by
  eventually M =>
  intro n
  refine ofRange _ _ ?_ ?_
  · intro a b
    transfer
    exact Fin.ext
  · intro y
    rw [Set.mem_Iio]
    transfer
    exact ⟨by rintro ⟨_,rfl⟩; exact Fin.isLt _, fun h => ⟨⟨y,h⟩, rfl⟩⟩

private theorem prod :
    ∀ᵂ M, ∀ i j : Ix,
    ∃ e : i.E × j.E ≃ (i.prod j).E,
      ∀ x y, ☆(⬡(e (x,y)) = (x,y)) := by
  eventually M =>
  intro i j
  have h : ∀ x : i.E, ∀ y : j.E, ∃ z : (i.prod j).E, ☆(z = (x,y)) := by
    transfer
    exact fun _ _ => ⟨_, rfl⟩
  choose f hf using h
  refine ⟨Equiv.ofBijective (Function.uncurry f) ⟨?_,?_⟩, hf⟩
  · rintro ⟨x,y⟩ ⟨x',y'⟩
    rw [Prod.mk.injEq]
    change f x y = f x' y' → _
    transfer [hf x y, hf x' y']
    grind
  · intro z
    obtain ⟨x,y,h⟩ : ∃ x : i.E, ∃ y : j.E, ☆(z = (x,y)) := by
      transfer
      exact ⟨z.1, z.2, rfl⟩
    refine ⟨(x,y), show f x y = z from ?_⟩
    transfer [h, hf x y]
    grind

private theorem sum :
    ∀ᵂ M, ∀ i j : Ix,
    ∃ e : i.E ⊕ j.E ≃ (i.sum j).E,
      (∀ x, ☆(⬡(e (.inl x)) = Sum.inl x)) ∧
      ∀ y, ☆(⬡(e (.inr y)) = Sum.inr y) := by
  eventually M =>
  intro i j
  have h : (∀ x : i.E, ∃ z : (i.sum j).E, ☆(z = Sum.inl x)) ∧
      (∀ y : j.E, ∃ z : (i.sum j).E, ☆(z = Sum.inr y)) := by
    transfer
    exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  choose f hf using h.1
  choose g hg using h.2
  refine ⟨Equiv.ofBijective (Sum.elim f g) ⟨?_,?_⟩, hf, hg⟩
  · refine Sum.elim_injective.mpr ⟨?_, ?_, ?_⟩ <;> intro x y
    · transfer [hf x, hf y]; grind
    · transfer [hg x, hg y]; grind
    · transfer [hf x, hg y]; grind
  · intro z
    have : (∃ x : i.E, ☆(z = Sum.inl x)) ∨ (∃ y : j.E, ☆(z = Sum.inr y)) := by
      transfer
      cases z
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    rcases this with ⟨x,hz⟩ | ⟨y,hz⟩
    · refine ⟨.inl x, show f x = z from ?_⟩
      transfer [hz, hf x]; grind
    · exact ⟨.inr y, show g y = z by transfer [hz, hg y]; grind⟩

theorem indexWorld : ∀ᵂ M, IndexWorld M := by
  eventually M =>
  have enum := ‡Ix.enumEquiv
  constructor
  · intro i n h
    obtain ⟨e,-⟩ := enum i
    have : Finite (Set.Iio i.card) :=
      (standard_iff_finite_Iio _).mp ((standard_natCast n).of_le h)
    exact Finite.of_equiv _ e.symm
  · intro i hi
    obtain ⟨e,-⟩ := enum i
    have := Finite.of_equiv _ e
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e, cast_card_Iio]
  · constructor
    transfer
    exact Empty.elim
  · obtain ⟨x,hx⟩ : ∃ x : Ix.unit.E, ∀ y, x = y := by
      transfer
      exact ⟨(), fun _ => rfl⟩
    exact ⟨⟨fun _ => x, fun _ => (), fun _ => rfl, hx⟩⟩
  · exact ‡prod
  · exact ‡sum
  · intro n
    obtain ⟨e, he⟩ := ‡Ix.numberEquiv n
    refine ⟨(finIioEquiv n).trans e.symm, fun x => ?_⟩
    change Ix.value (e.symm _) = _
    rw [← he, e.apply_symm_apply]
    rfl

theorem IndexWorld.event : ∀ᵂ M, IndexWorld M := indexWorld

section

variable [M : World] [Arith M] [IndexWorld M]

theorem Ix.finite_iff (i : Ix) : Finite i.E ↔ Standard i.card :=
  ⟨fun _ => ⟨_, IndexWorld.card i⟩,
    fun ⟨n,hn⟩ => IndexWorld.finite i n (le_of_eq hn.symm)⟩

theorem Ix.standard (i : Ix) [Finite i.E] : Standard i.card := i.finite_iff.mp ‹_›

theorem Ix.finite {i : Ix} (hi : Standard i.card) : Finite i.E := i.finite_iff.mpr hi

end

theorem Ix.finite_fixed (i : FI) : ∀ᵂ M, Finite (Ix.E ☆i) := by
  eventually M =>
  have := ‡indexWorld
  apply Ix.finite
  have : Ix.card ☆i = ☆(Fintype.card i.α) := by transfer; rfl
  rw [this]
  exact ‡(standard_fixed (Fintype.card i.α))

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard

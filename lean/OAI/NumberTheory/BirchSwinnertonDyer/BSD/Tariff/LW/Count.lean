module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW.Local
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Counts along factorization and immersion
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW

open AlgebraicGeometry CategoryTheory Filter
open BSDSpec BSDSpec.Tariff BSDSpec.Moon BSDSpec.Trace BSDSpec.Abelian
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

open Limits
variable {Y Z : Scheme.{0}}

theorem lift (j : Y ⟶ X) [IsImmersion j] [IsReduced Z]
    (p : Z ⟶ X) (h : Set.range p ⊆ Set.range j) :
    ∃ p' : Z ⟶ Y, p' ≫ j = p := by
  have hs : Function.Surjective (pullback.snd j p) := by
    intro z
    obtain ⟨y, hy⟩ := h ⟨z, rfl⟩
    obtain ⟨w, -, hw⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback j p) y z hy
    exact ⟨w, hw⟩
  have : Surjective (pullback.snd j p) := ⟨hs⟩
  have : IsClosedImmersion (pullback.snd j p) :=
    .of_isPreimmersion _ (by rw [Set.range_eq_univ.mpr hs]; exact isClosed_univ)
  have : IsIso (pullback.snd j p) := isIso_of_isClosedImmersion_of_surjective _
  exact ⟨inv (pullback.snd j p) ≫ pullback.fst j p, by simp [pullback.condition]⟩

variable (d : ℕ)

theorem count_range (j : Y ⟶ X) [IsImmersion j] (f : X ⟶ base K) (v) :
    count d f (Set.range j) v = density d (j ≫ f) v := by
  let g (p : samples (j ≫ f) v) : hits f (Set.range j) v :=
    ⟨⟨p.1 ≫ j, by rw [Category.assoc, p.property]⟩, p.1 default, rfl⟩
  have : Function.Bijective g := by
    constructor
    · exact fun _ _ h => Subtype.ext ((cancel_mono j).mp
        (congrArg (fun p => p.1.1) h))
    · intro p
      obtain ⟨p', hp⟩ := lift j p.1.1 (by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x default]
        exact p.property)
      exact ⟨⟨p', by rw [← Category.assoc, hp, p.1.property]⟩, Subtype.ext (Subtype.ext hp)⟩
  rw [count, density, Nat.card_congr (Equiv.ofBijective g this)]

theorem density_diff [FiniteTypeZ X]
    (j : Y ⟶ X) [IsImmersion j] (f : X ⟶ base K) (v) :
    density d f v - density d (j ≫ f) v =
      count d f (Set.range j)ᶜ v := by
  have h := count_union (d := d) (f := f) (disjoint_compl_right (a := Set.range j)) v
  rw [Set.union_compl_self, show count d f Set.univ v = density d f v from by
    simpa using count_range d (𝟙 X) f v, count_range] at h
  rw [h]; ring

abbrev fiber (g : X ⟶ Y) (z : Z ⟶ Y) :=
  { x : Z ⟶ X // x ≫ g = z }

theorem count_fiber [FiniteTypeZ X]
    (g : X ⟶ Y) (f : Y ⟶ base K) (v) [Fintype (samples f v)] :
    Nat.card (samples (g ≫ f) v) = ∑ y : samples f v, Nat.card (fiber g y.1) := by
  have := finite_samples (g ≫ f) v
  let r (x : samples (g ≫ f) v) : samples f v :=
    ⟨x.1 ≫ g, by rw [Category.assoc, x.property]⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv r), Nat.card_sigma]
  refine Finset.sum_congr rfl fun y _ => Nat.card_congr ?_
  exact {
    toFun x := ⟨x.1.1, congrArg Subtype.val x.property⟩
    invFun x := ⟨⟨x.1, by rw [← Category.assoc, x.property, y.property]⟩, Subtype.ext x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW

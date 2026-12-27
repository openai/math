module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafBasic
public import Mathlib.Algebra.Exact.Basic

/-!
# Short exact sequences ending on a closed subspace
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate


namespace Sheaf

open Topology Function Filter

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {f : CMap Y X} {A B : Sheaf X} {C : Sheaf Y} {j k l : ℤ}

/-- A short exact sequence whose quotient is given as coefficients over
a closed subspace. Shifts are allowed. -/
structure ClosedSES (i : A.Hom B j) (p : B.Map f C k) : Prop where
  closed : IsClosedEmbedding f
  inj (x) : Injective (i x)
  miss (x) : x ∉ Set.range f → Surjective (i x)
  exact (y) : Exact (i (f y)) (p y)
  surj (y) : Surjective (p y)

namespace ClosedSES

variable {p : B.Map f C k}
        {D : Sheaf Z} {g : CMap X Z}

section

variable {i : A.Hom B j} (s : ClosedSES i p)
include s

lemma zero (y) (a) : p y (i (f y) a) = 0 := (s.exact y _).mpr ⟨_, rfl⟩

lemma compose_eq_zero : p.compose i = 0 := by
  ext y a
  exact s.zero y a

lemma injective : i.Injective := s.inj

lemma surjective : p.Surjective := s.surj

lemma mem_range (h : D.Map g B l) (zero : ∀ y d, p y (h (f y) d) = 0)
    (x d) : h x d ∈ Set.range (i x) := by
  by_cases hx : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hx
    exact (s.exact y _).mp (zero ..)
  · exact s.miss x hx _

end


section

variable {i : A.Hom B} (s : ClosedSES i p)
  (h : D.Map g B l) (zero : ∀ y d, p y (h (f y) d) = 0)

/-- Lift a map landing in kernel. -/
def lift : D.Map g A l where
  at_ x := (i x).lift (h x) (s.inj x) (s.mem_range h zero x)
  good' hsec := (i.good_iff s.inj).mp (by
    simp only [DG.Hom.apply_lift]
    exact h.good hsec)

@[simp]
lemma lift_apply (x d) : i x (s.lift h zero x d) = h x d :=
  (i x).apply_lift (h x) (s.inj x) (s.mem_range h zero x) d

variable {R T : Type} [CommRing R] [CommRing T]
  [∀ x, Module T (A.stalk x)] [∀ x, Module T (B.stalk x)]
  [∀ z, Module R (D.stalk z)]

lemma semilinear_lift {σ : R →+* T} (hi : i.Linear T) (hh : h.Semilinear σ) :
    (s.lift h zero).Semilinear σ := by
  intro x r d
  apply s.inj x
  rw [lift_apply, hi.map_smul, lift_apply, hh.map_smul]

end

end ClosedSES
end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

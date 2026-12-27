module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection.Gauge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio.TrioExact

/-!
# Kernel and cokernel on a principal cut
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection

open Function Length

variable {R : Type} [CommRing R]

variable (x : R) (M : Type) [AddCommGroup M] [Module R M]

abbrev mul := LinearMap.lsmul R M x
abbrev Lower : Type := LinearMap.ker (mul x M)
abbrev Upper : Type := Cok (mul x M)

variable (p : Ideal R) [p.IsPrime]

lemma lower_le : mass p (Lower x M) ≤ mass p M :=
  le_injective p (LinearMap.ker (mul x M)).injective_subtype

lemma upper_le : mass p (Upper x M) ≤ mass p M :=
  le_surjective p (Cok.onto (mul x M))

lemma killed_lower (y : Lower x M) : x • y = 0 :=
  Subtype.ext y.property

lemma killed_upper (y : Upper x M) : x • y = 0 := by
  obtain ⟨z, rfl⟩ := Cok.onto _ y
  rw [← map_smul]; exact Cok.zero _ z

lemma identity_killed (h : ∀ y : M, x • y = 0) :
    mass p (Upper x M) = mass p (Lower x M) := by
  have lo : Surjective (LinearMap.ker (mul x M)).subtype := fun y => ⟨⟨_, h y⟩, rfl⟩
  have up : Injective (Cok.mk (mul x M)) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨z, rfl⟩ := (Cok.zero_iff ..).mp hy
    exact h z
  exact ((upper_le ..).antisymm (le_injective p up)).trans
    (((lower_le ..).antisymm (le_surjective p lo)).symm)

open LocalEps

private abbrev duo : Trio R where
  X0 := M
  X1 := M
  X2 := PUnit
  d0 := mul x M
  d1 := 0
  sq _ := rfl

private lemma duo_mass : mass p (Upper x M) = mass p (duo x M).H1 := by
  let d := duo x M
  let u : M →ₗ[R] d.Z := LinearMap.codRestrict _ LinearMap.id (fun _ => rfl)
  have e : Exact (mul x M) (d.q1.comp u) := fun _ => d.q1_eq_zero
  exact gauge_equiv _ (Cok.equiv e (d.q1_surjective.comp (fun z => ⟨z.val, rfl⟩)))

variable {A : Type} [AddCommGroup A] [Module R A]
variable {B : Type} [AddCommGroup B] [Module R B]
variable {C : Type} [AddCommGroup C] [Module R C]

private def duo_map (i : A →ₗ[R] B) : Trio.Hom (duo x A) (duo x B) where
  f0 := i
  f1 := i
  f2 := 0
  comm0 y := (i.map_smul x y).symm
  comm1 _ := rfl

lemma balance {i : A →ₗ[R] B} {j : B →ₗ[R] C} (a : Injective i) (b : Exact i j) (c : Surjective j) :
    mass p (Lower x A) + mass p (Lower x C) + mass p (Upper x B) =
      mass p (Lower x B) + mass p (Upper x A) + mass p (Upper x C) := by
  have hi : Injective (duo_map x j).f2 := fun _ _ _ => rfl
  have h : Trio.Ses (duo_map x i) (duo_map x j) :=
    ⟨a,b,c,a,b,c, fun _ _ _ => rfl, fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩, fun _ => ⟨0,rfl⟩⟩
  rw [duo_mass, duo_mass, duo_mass]
  exact six p h.inj_h0 h.exact_h0 h.exact_h0_δ01 h.exact_δ01_h1 h.exact_h1
    (Trio.Map.h1_surjective (Trio.Map.z_surjective h.surj1 hi))

lemma charges {i : A →ₗ[R] B} {j : B →ₗ[R] C}
    (a : Exact (mul x A) i) (b : Exact i j) (c : Exact j (mul x C)) :
    mass p B = mass p (Upper x A) + mass p (Lower x C) := by
  have e : Exact (mul x A) i.rangeRestrict := fun y => Subtype.ext_iff.trans (a y)
  have y : mass p (Upper x A) = mass p (LinearMap.range i) :=
    gauge_equiv _ (Cok.equiv e i.surjective_rangeRestrict)
  rw [y, split p b, ← c.linearMap_ker_eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection

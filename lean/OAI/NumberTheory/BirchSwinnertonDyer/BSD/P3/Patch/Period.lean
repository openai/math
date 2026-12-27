module
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Abstract coefficient period for patching

A commutative ring A and its localization L away from one element z.
No topology is used; in application mod p^n even the scalar phase functions
may be taken simple.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch

structure Period where
  A : Type
  L : Type
  [ringA : CommRing A]
  [ringL : CommRing L]
  [alg : Algebra A L]
  z : A
  [loc : IsLocalization.Away z L]

attribute [instance] Period.ringA Period.ringL Period.alg Period.loc

namespace Period

variable (P : Period)

def incl : P.A →+* P.L := algebraMap P.A P.L

theorem unit : IsUnit (P.incl P.z) := IsLocalization.Away.algebraMap_isUnit P.z

theorem clear (x : P.L) : ∃ (n : ℕ) (y : P.A), P.incl P.z ^ n * x = P.incl y := by
  obtain ⟨n, y, h⟩ := IsLocalization.Away.surj P.z x
  exact ⟨n, y, (mul_comm ..).trans h⟩

theorem clear_eq {x y : P.A} (h : P.incl x = P.incl y) :
    ∃ n : ℕ, P.z ^ n * x = P.z ^ n * y :=
  IsLocalization.Away.exists_of_eq (S := P.L) P.z h

theorem clear_mono {x : P.L} {n m : ℕ} (hn : ∃ y, P.incl P.z ^ n * x = P.incl y)
    (h : n ≤ m) : ∃ y, P.incl P.z ^ m * x = P.incl y := by
  obtain ⟨y, hy⟩ := hn
  use P.z ^ (m-n) * y
  rw [map_mul, map_pow, ← hy, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

theorem clear_finite {ι : Type*} [Finite ι] (x : ι → P.L) :
    ∃ (n : ℕ) (y : ι → P.A), ∀ i, P.incl P.z ^ n * x i = P.incl (y i) := by
  choose n y h using fun i => P.clear (x i)
  let := Fintype.ofFinite ι
  let N := Finset.univ.sup n
  have he (i : ι) : ∃ z, P.incl P.z ^ N * x i = P.incl z :=
    P.clear_mono ⟨_, h i⟩ (Finset.le_sup (f := n) (Finset.mem_univ i))
  exact ⟨N, fun i => (he i).choose, fun i => (he i).choose_spec⟩

theorem hom_ext {R : Type*} [Semiring R] {f g : P.L →+* R}
    (h : ∀ x, f (P.incl x) = g (P.incl x)) : f = g := by
  ext x
  obtain ⟨n, y, hy⟩ := P.clear x
  apply ((P.unit.map f).pow n).mul_right_inj.mp
  conv_rhs => rw [h]
  rw [← map_pow f, ← map_pow g, ← map_mul, ← map_mul, hy, h]

end Period

namespace Loc

variable {A S R : Type*} [CommSemiring A] [CommSemiring S] [Algebra A S] [Semiring R]
variable (M : Submonoid A) [IsLocalization M S]

/-- Extend through localization, even to noncommutative target. -/
theorem exists_lift (f : A →+* R) (hf : ∀ x : M, IsUnit (f x)) :
    ∃ g : S →+* R, ∀ x : A, g (algebraMap A S x) = f x := by
  let C := Subsemiring.centralizer (Set.range f)
  let B := Subsemiring.centralizer (C : Set R)
  have hC (x) : f x ∈ C := by
    apply Subsemiring.mem_centralizer_iff.mpr
    rintro _ ⟨y, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  have hB (x) : f x ∈ B :=
    Subsemiring.mem_centralizer_iff.mpr fun y hy =>
      (Subsemiring.mem_centralizer_iff.mp (show y ∈ C from hy) _ ⟨x, rfl⟩).symm
  have hBC : B ≤ C := by
    intro b hb
    apply Subsemiring.mem_centralizer_iff.mpr
    rintro _ ⟨x, rfl⟩
    exact Subsemiring.mem_centralizer_iff.mp hb _ (hC x)
  let : CommSemiring B :=
    { (inferInstance : Semiring B) with
      mul_comm := fun x y =>
        Subtype.ext (Subsemiring.mem_centralizer_iff.mp y.prop _ (hBC x.prop)) }
  let f' : A →+* B := f.codRestrict B hB
  have hf' (x : M) : IsUnit (f' x) := by
    obtain ⟨u, hu⟩ := hf x
    have huB : (u : R) ∈ B := hu.symm ▸ hB _
    have hui : (↑(u⁻¹) : R) ∈ B :=
      Subsemiring.mem_centralizer_iff.mpr fun y hy =>
        Commute.units_inv_right (Subsemiring.mem_centralizer_iff.mp huB y hy)
    exact ⟨⟨⟨_, huB⟩, ⟨_, hui⟩, Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩, Subtype.ext hu⟩
  refine ⟨B.subtype.comp (IsLocalization.lift hf'), fun x => ?_⟩
  rw [RingHom.comp_apply, IsLocalization.lift_eq]
  rfl

/-- Noncommutative-target lift. -/
def lift (f : A →+* R) (hf : ∀ x : M, IsUnit (f x)) : S →+* R :=
  (exists_lift M f hf).choose

@[simp] theorem lift_eq (f : A →+* R) (hf : ∀ x : M, IsUnit (f x)) (x : A) :
    lift M f hf (algebraMap A S x) = f x :=
  (exists_lift M f hf).choose_spec x

end Loc

namespace Period

variable (P : Period)
variable {R : Type*} [Semiring R]

def lift (f : P.A →+* R) (h : IsUnit (f P.z)) : P.L →+* R :=
  Loc.lift (Submonoid.powers P.z) f (by
    rintro ⟨_, n, rfl⟩
    change IsUnit (f (P.z ^ n))
    rw [map_pow]
    exact h.pow n)

@[simp] theorem lift_incl (f : P.A →+* R) (h : IsUnit (f P.z)) (x : P.A) :
    P.lift f h (P.incl x) = f x :=
  Loc.lift_eq ..

end Period

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch

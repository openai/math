module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Gauss
public import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Rectangular periods
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open Complex (I)
open scoped ComplexConjugate
private theorem integral_shape (z : gaussian) (hz : IsIntegral ℤ (z:Qa)) :
    ∃ a b : ℤ, (z:Qa) = a + b * iQbar := by
  let i : gaussian := ⟨iQbar,iQbar_mem_gaussian⟩
  have hi : IsPrimitiveRoot i 4 := .of_map_of_injective iQbar_isPrimitiveRoot
    (algebraMap gaussian Qa).injective
  have h : z ∈ Algebra.adjoin ℤ ({i}:Set gaussian) := by
    have hz' := (isIntegral_algebraMap_iff (x := z) (A := gaussian) (B := Qa)).mp hz
    obtain ⟨u,rfl⟩ := (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hi).isIntegral_iff.mp hz'
    exact u.prop
  clear hz
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact ⟨0,1,by simp [show _ = i from h, i]⟩
  | algebraMap x => exact ⟨x,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,hx⟩ := hx
    obtain ⟨c,d,hy⟩ := hy
    exact ⟨a+c,b+d,by simp [hx,hy]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,hx⟩ := hx
    obtain ⟨c,d,hy⟩ := hy
    exact ⟨a*c-b*d,a*d+b*c,by simp [hx,hy]; linear_combination b*d*iQbar_sq⟩

abbrev westPlate : Plate where
  gQa := iQbar
  gA := -1
  gB := 0
  gB_cases := .inl rfl
  sq_gQa := by simp [iQbar_sq]
  im_pos := by simp
  rank := gaussian_finrank
  order x hx := by
    refine ⟨integral_shape ⟨x,hx⟩, ?_⟩
    rintro ⟨a,b,rfl⟩
    exact (isIntegral_intCast (R := ℤ) _).add ((isIntegral_intCast (R := ℤ) _).mul
      (iQbar_isPrimitiveRoot.isIntegral (by decide)))

attribute [local instance] westPlate

theorem gRoot_west : gRoot = I := qbarComplex_iQbar

attribute [local simp] gRoot_west

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [T2Space G]

/-- If conjugation fixes half-period values and periods are quarter-turn invariant,
the period lattice is square and axis-parallel. -/
theorem square_periods (e : ℂ →+ G) (he : Continuous e) (hs : Function.Surjective e)
    (hi : ∀ z, e z = 0 → e (I * z) = 0)
    (hc : ∀ z, e z + e z = 0 → e (conj z) = e z)
    (D : G) (ne : D ≠ 0) (torsion : D + D = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, e (r * z) = 0 ↔ ∃ a, gArch a = z := by
  have re (z : ℂ) (hz : e z = 0) : e z.re = 0 := by
    have h1 : e (z / 2) + e (z / 2) = 0 := by rwa [← map_add, add_halves]
    have hx : (z.re : ℂ) = z / 2 + conj (z / 2) := by
      apply Complex.ext <;> simp [map_ofNat]; ring
    rw [hx, map_add, hc _ h1, h1]
  let R := (e.comp Complex.ofRealHom.toAddMonoidHom).ker
  have polar (z : ℂ) : e z = 0 ↔ z.re ∈ R ∧ z.im ∈ R := by
    change _ ↔ e z.re = 0 ∧ e z.im = 0
    constructor
    · exact fun hz => ⟨re z hz, by simpa using re _ (hi z hz)⟩
    · rintro ⟨hx, hy⟩
      rw [← Complex.re_add_im z, map_add, hx, mul_comm, hi _ hy, add_zero]
  obtain ⟨x, hx⟩ := hs D
  have hx0 : e x ≠ 0 := hx ▸ ne
  obtain ⟨r, hr, hR⟩ : ∃ r, (0 : ℝ) ≤ r ∧ R = AddSubgroup.closure {r} := by
    rcases R.dense_or_cyclic with h | ⟨r, h⟩
    · have cl : IsClosed (R : Set ℝ) := isClosed_eq (he.comp Complex.continuous_ofReal)
        continuous_const
      have hall (u : ℝ) : u ∈ (R : Set ℝ) := cl.closure_eq ▸ h u
      exact (hx0 ((polar x).mpr ⟨hall _, hall _⟩)).elim
    rcases le_total 0 r with hr|hr
    · exact ⟨r, hr, h⟩
    exact ⟨-r, neg_nonneg.mpr hr, (AddSubgroup.closure_singleton_neg r).trans h.symm |>.symm⟩
  have nr : r ≠ 0 := by
    rintro rfl
    have y := (polar (x + x)).mp (by rw [map_add, hx, torsion])
    simp [hR, AddSubgroup.mem_closure_singleton] at y
    exact hx0 (by rw [show x = 0 from Complex.ext (by simp; linarith) (by simp; linarith),
      map_zero])
  refine ⟨r, lt_of_le_of_ne hr (Ne.symm nr), fun z => ?_⟩
  have m (t : ℝ) : r * t ∈ R ↔ ∃ n : ℤ, (n : ℝ) = t := by
    rw [hR, AddSubgroup.mem_closure_singleton, mul_comm]
    simp [mul_left_inj' nr]
  simp only [polar, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, m]
  constructor
  · rintro ⟨⟨a,ha⟩, b,hb⟩
    exact ⟨⟨a,b⟩, Complex.ext (by simpa) (by simpa)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a.re, by simp⟩, a.im, by simp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

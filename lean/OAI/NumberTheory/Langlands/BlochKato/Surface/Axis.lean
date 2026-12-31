module

public import OAI.NumberTheory.Langlands.BlochKato.Surface
public import Mathlib.Data.DFinsupp.Order
public import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Axis divisors

These are finitely supported families of masks, indexed by primes.
See `sw:S1`. We do not include slot epochs in the divisor system.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Surface

open _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (B : Surface G)

/-- Axial component. -/
def Axis := Π₀ p, Mask (B.m p)
  deriving AddCommGroup, Module ℝ, Lattice, IsOrderedAddMonoid, PosSMulMono ℝ

variable (p : Nat.Primes)

/-- Prime component of an axis divisor. -/
def depth : LHom B.Axis (Mask (B.m p)) where
  toLinearMap := DFinsupp.lapply p
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

@[ext] theorem axis_ext {x y : B.Axis}
    (h : ∀ p, B.depth p x = B.depth p y) : x = y := DFinsupp.ext h

theorem axis_le {x y : B.Axis} : x ≤ y ↔ ∀ p, B.depth p x ≤ B.depth p y := Iff.rfl

theorem axis_nonneg {x : B.Axis} : 0 ≤ x ↔ ∀ p, 0 ≤ B.depth p x := Iff.rfl

/-- Divisor at one prime. -/
def prime : LHom (Mask (B.m p)) B.Axis where
  toLinearMap := DFinsupp.lsingle (M := fun q => Mask (B.m q)) (R := ℝ) p
  map_sup' x y := by
    change DFinsupp.single (β := fun p => Mask (B.m p)) p (x ⊔ y) =
      DFinsupp.single p x ⊔ DFinsupp.single p y
    ext q : 1
    by_cases h : p = q
    · subst q; simp
    · simp [h]
  map_inf' x y := by
    change DFinsupp.single (β := fun p => Mask (B.m p)) p (x ⊓ y) =
      DFinsupp.single p x ⊓ DFinsupp.single p y
    ext q : 1
    by_cases h : p = q
    · subst q; simp
    · simp [h]

@[simp] theorem depth_prime (x) : B.depth p (B.prime p x) = x :=
  DFinsupp.single_eq_same

@[simp] theorem depth_prime_ne {p q} (h : q ≠ p) (x) :
    B.depth q (B.prime p x) = 0 := DFinsupp.single_eq_of_ne h

/-- Prime support. -/
def supp (x : B.Axis) : Finset Nat.Primes := by
  classical
  exact DFinsupp.support x

theorem mem_supp (x : B.Axis) : p ∈ B.supp x ↔ B.depth p x ≠ 0 := by
  classical
  exact DFinsupp.mem_support_iff

theorem sum_depth (x : B.Axis) : ∑ q ∈ B.supp x, B.prime q (B.depth q x) = x := by
  classical
  exact DFinsupp.sum_single (f := x)

/-- Axis degree. -/
def mass : B.Axis →ₗ[ℝ] ℝ :=
  DFinsupp.lsum ℝ fun q => Mask.int (phaseMeasure G q) (B.m_le q)

@[simp] theorem mass_prime (x : Mask (B.m p)) :
    B.mass (B.prime p x) = ∫ w, x w ∂phaseMeasure G p :=
  (DFinsupp.lsum_single ℝ (fun q => Mask.int (phaseMeasure G q) (B.m_le q)) p x).trans
    (Mask.int_def _ _)

theorem mass_nonneg {x : B.Axis} (h : 0 ≤ x) : 0 ≤ B.mass x := by
  rw [← B.sum_depth x, map_sum]
  refine Finset.sum_nonneg fun p _ => ?_
  rw [mass_prime]
  exact integral_nonneg (Mask.nonneg_iff.mp ((B.depth p).nonneg h))

theorem mass_mono : Monotone B.mass := fun _ _ h => sub_nonneg.mp <| by
  rw [← map_sub]
  exact B.mass_nonneg (sub_nonneg.mpr h)


/-- Assemble from a finitely supported family of masks. -/
def table (f : ∀ p, Mask (B.m p)) (h : {p | f p ≠ 0}.Finite) : B.Axis :=
  ∑ p ∈ h.toFinset, B.prime p (f p)

@[simp] theorem depth_table (f : ∀ p, Mask (B.m p)) (h) :
    B.depth p (B.table f h) = f p := by
  rw [table, map_sum, Finset.sum_eq_single p, depth_prime]
  · intro q _ h
    exact B.depth_prime_ne h.symm _
  · intro hp
    rw [depth_prime]
    simpa using hp

theorem fresh_axis {x : B.Axis} (hx : 0 ≤ x) {a : ℝ} (ha : 0 ≤ a) :
    ∃ y : B.Axis, 0 ≤ y ∧ x ⊓ y = 0 ∧ B.mass y = a := by
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset (B.supp x)
  rw [mem_supp, not_ne_iff] at hq
  have hn : 0 ≤ (Mask.const (a / logPrime q) : Mask (B.m q)) :=
    Mask.const.nonneg (div_nonneg ha (logPrime_pos q).le)
  refine ⟨_, (B.prime q).nonneg hn, ?_, ?_⟩
  · apply B.axis_ext
    intro p
    rw [map_inf, map_zero]
    by_cases h : p = q
    · subst p
      rw [hq, depth_prime, inf_eq_left.mpr hn]
    · rw [depth_prime_ne _ h, inf_eq_right.mpr ((B.depth p).nonneg hx)]
  · rw [mass_prime]
    simp [mul_div_cancel₀ _ (logPrime_pos q).ne']

end OAI.NumberTheory.Langlands.BlochKato.Surface

module

public import Mathlib.Data.EReal.Inv
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Weighted finite combinations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

/-- Finite sum weights. -/
structure Weight (ι : Type) where
  val : ι → ℝ
  nonneg (i) : 0 ≤ val i
  sum : ∑ᶠ i, val i = 1

namespace Weight

instance {ι} : CoeFun (Weight ι) (fun _ => ι → ℝ) := ⟨val⟩
variable {ι : Type} (w : Weight ι)
variable {M N : Type*} [AddCommMonoid M] [Module ℝ M]
  [AddCommMonoid N] [Module ℝ N]

def bary (f : ι → M) : M := ∑ᶠ i, w i • f i

/-- Weighted combination, in extended reals. -/
def ebary (f : ι → EReal) : EReal := ∑ᶠ i, (w i : EReal) * f i

variable [Finite ι]

theorem bary_const (c : M) : w.bary (fun _ => c) = c := by
  let _ := Fintype.ofFinite ι
  rw [bary, finsum_eq_sum_of_fintype, ← Finset.sum_smul,
    ← finsum_eq_sum_of_fintype, w.sum, one_smul]

theorem bary_add (f g : ι → M) :
    w.bary (fun i => f i + g i) = w.bary f + w.bary g := by
  let _ := Fintype.ofFinite ι
  simp [bary, finsum_eq_sum_of_fintype, smul_add, Finset.sum_add_distrib]

theorem bary_map (f : ι → M) (g : M →ₗ[ℝ] N) :
    g (w.bary f) = w.bary (fun i => g (f i)) := by
  let _ := Fintype.ofFinite ι
  simp [bary, finsum_eq_sum_of_fintype]

theorem bary_apply {J : Type*} (f : ι → J → M) (j : J) :
    w.bary f j = w.bary (fun i => f i j) := by
  let _ := Fintype.ofFinite ι
  simp [bary, finsum_eq_sum_of_fintype]

theorem bary_fst (f : ι → M × N) :
    (w.bary f).1 = w.bary (fun i => (f i).1) :=
  w.bary_map f (LinearMap.fst ..)

theorem bary_snd (f : ι → M × N) :
    (w.bary f).2 = w.bary (fun i => (f i).2) :=
  w.bary_map f (LinearMap.snd ..)

theorem bary_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) :
    w.bary f ≤ w.bary g := by
  let _ := Fintype.ofFinite ι
  simp only [bary, finsum_eq_sum_of_fintype, smul_eq_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)

theorem ebary_mono {f g : ι → EReal} (h : ∀ i, f i ≤ g i) :
    w.ebary f ≤ w.ebary g := by
  let _ := Fintype.ofFinite ι
  simp only [ebary, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by simpa using w.nonneg i)

theorem ebary_coe (f : ι → ℝ) :
    w.ebary (fun i => f i) = w.bary f := by
  let _ := Fintype.ofFinite ι
  let g : ℝ →+ EReal := ⟨⟨(↑), rfl⟩, fun _ _ => rfl⟩
  simp only [ebary, bary, finsum_eq_sum_of_fintype, smul_eq_mul, ← EReal.coe_mul]
  exact (map_sum g _ _).symm

theorem ebary_add (f g : ι → EReal) :
    w.ebary (fun i => f i + g i) = w.ebary f + w.ebary g := by
  let _ := Fintype.ofFinite ι
  simp only [ebary, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    EReal.left_distrib_of_nonneg_of_ne_top (by simpa using w.nonneg i) (by simp) _ _

theorem ebary_const (c : EReal) : w.ebary (fun _ => c) = c := by
  let _ := Fintype.ofFinite ι
  have h (s : Finset ι) :
      (∑ i ∈ s, (w i : EReal) * c) = (↑(∑ i ∈ s, w i) : EReal) * c := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, Finset.sum_insert hi, EReal.coe_add]
      exact (EReal.right_distrib_of_nonneg (by simpa using w.nonneg i)
        (EReal.coe_nonneg.mpr (Finset.sum_nonneg fun i _ => w.nonneg i))).symm
  rw [ebary, finsum_eq_sum_of_fintype, h, ← finsum_eq_sum_of_fintype, w.sum,
    EReal.coe_one, one_mul]

def pair (t : ℝ) (ht : t ∈ Set.Icc 0 1) : Weight Bool where
  val b := if b then t else 1 - t
  nonneg := by
    rintro (_ | _)
    · exact sub_nonneg.mpr ht.2
    · exact ht.1
  sum := by simp [finsum_eq_sum_of_fintype]

theorem pair_bary (t : ℝ) (ht : t ∈ Set.Icc 0 1) (f : Bool → M) :
    (pair t ht).bary f = (1 - t) • f false + t • f true := by
  simp [pair, bary, finsum_eq_sum_of_fintype, add_comm]

theorem pair_ebary (t : ℝ) (ht : t ∈ Set.Icc 0 1) (f : Bool → EReal) :
    (pair t ht).ebary f = ↑(1 - t) * f false + ↑t * f true := by
  simp [pair, ebary, finsum_eq_sum_of_fintype, add_comm]

end Weight
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

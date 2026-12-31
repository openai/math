module

public import OAI.NumberTheory.Langlands.BTDefs
public import Mathlib.Topology.Order.Lattice

/-! Unbased BT lattices admitting infinite relative gaps.
The emetric is d₁; we construct the d₂ BT cell at any point later.
-/

@[expose] public section
noncomputable section

open scoped ENNReal NNReal
namespace OAI.NumberTheory.Langlands

class EBT (X : Type*) [Lattice X] [EMetricSpace X] where
  egap : X → X → ℝ≥0∞
  egap_zero {x y} : egap x y = 0 ↔ x ≤ y
  egap_inf (x y) : egap x (x ⊓ y) = egap x y
  egap_sup (x y) : egap (x ⊔ y) y = egap x y
  egap_triangle (x y z) : egap x z ≤ egap x y + egap y z
  egap_chain {x y z} : x ≤ y → y ≤ z → egap z x = egap z y + egap y x
  edist_eq (x y) : edist x y = egap x y + egap y x
  mass : ℝ≥0
  eshift : X → ℝ → X
  eshift_zero (x) : eshift x 0 = x
  eshift_add (x) (s t) : eshift (eshift x s) t = eshift x (s + t)
  egap_eshift (x y) (t) : egap (eshift x t) (eshift y t) = egap x y
  egap_orbit (x) (t) : egap (eshift x t) x = mass * ENNReal.ofReal t

namespace EBT
variable {X : Type*} [Lattice X] [EMetricSpace X] [EBT X] {x y z : X}

attribute [simp] egap_inf egap_sup eshift_zero eshift_add egap_eshift

@[simp] theorem egap_self (x : X) : egap x x = 0 := egap_zero.mpr le_rfl

theorem egap_le (x y : X) : egap x y ≤ edist x y := by rw [edist_eq]; exact le_self_add

theorem edist_of_le (h : y ≤ x) : edist x y = egap x y := by
  rw [edist_eq, egap_zero.mpr h, add_zero]

theorem egap_eq_edist (x y : X) : egap x y = edist x (x ⊓ y) := by
  rw [edist_of_le inf_le_left, egap_inf]

theorem egap_mono {x' y' : X} (h : x ≤ x') (k : y' ≤ y) : egap x y ≤ egap x' y' := by
  have h₁ := egap_triangle x x' y
  have h₂ := egap_triangle x' y' y
  rw [egap_zero.mpr h, zero_add] at h₁
  rw [egap_zero.mpr k, add_zero] at h₂
  exact h₁.trans h₂

theorem egap_sup_le (x y z : X) : egap (x ⊔ z) (y ⊔ z) ≤ egap x y := by
  calc egap (x ⊔ z) (y ⊔ z) ≤ egap (x ⊔ (y ⊔ z)) (y ⊔ z) :=
         egap_mono (sup_le_sup le_rfl le_sup_right) le_rfl
       _ ≤ egap x y := by rw [egap_sup]; exact egap_mono le_rfl le_sup_left

theorem egap_inf_le (x y z : X) : egap (x ⊓ z) (y ⊓ z) ≤ egap x y := by
  refine le_trans (egap_mono le_rfl (show (x ⊓ z) ⊓ y ≤ y ⊓ z from
    le_inf inf_le_right (inf_le_left.trans inf_le_right))) ?_
  rw [egap_inf]
  exact egap_mono inf_le_left le_rfl

theorem uniform_two {X Y Z : Type*} [EMetricSpace X] [EMetricSpace Y] [EMetricSpace Z]
    {f : X → Y → Z} (h : ∀ x y a b, edist (f x y) (f a b) ≤ edist x a + edist y b) :
    UniformContinuous₂ f := by
  refine LipschitzWith.uniformContinuous (K := 2) (fun x y ↦ ?_)
  rw [ENNReal.coe_ofNat, two_mul]
  exact (h _ _ _ _).trans (add_le_add le_sup_left le_sup_right)

theorem egap_sup₂ (x y a b : X) :
    egap (x ⊔ y) (a ⊔ b) ≤ egap x a + egap y b := by
  refine (egap_triangle _ (a ⊔ y) _).trans (add_le_add (egap_sup_le ..) ?_)
  rw [sup_comm a y, sup_comm a b]
  exact egap_sup_le ..

theorem edist_sup (x y a b : X) :
    edist (x ⊔ y) (a ⊔ b) ≤ edist x a + edist y b := by
  simp only [edist_eq]
  refine (add_le_add (egap_sup₂ ..) (egap_sup₂ ..)).trans ?_
  exact (add_add_add_comm ..).le

theorem uniform_sup : UniformContinuous₂ (fun x y : X ↦ x ⊔ y) :=
  uniform_two fun _ _ _ _ ↦ edist_sup ..

theorem egap_inf₂ (x y a b : X) :
    egap (x ⊓ y) (a ⊓ b) ≤ egap x a + egap y b := by
  refine (egap_triangle _ (a ⊓ y) _).trans (add_le_add (egap_inf_le ..) ?_)
  rw [inf_comm a y, inf_comm a b]
  exact egap_inf_le ..

theorem edist_inf (x y a b : X) :
    edist (x ⊓ y) (a ⊓ b) ≤ edist x a + edist y b := by
  simp only [edist_eq]
  refine (add_le_add (egap_inf₂ ..) (egap_inf₂ ..)).trans ?_
  exact (add_add_add_comm ..).le

theorem uniform_inf : UniformContinuous₂ (fun x y : X ↦ x ⊓ y) :=
  uniform_two fun _ _ _ _ ↦ edist_inf ..

theorem topological (X : Type*) [Lattice X] [EMetricSpace X] [EBT X] :
    TopologicalLattice X where
  continuous_inf := uniform_inf.continuous
  continuous_sup := uniform_sup.continuous

@[fun_prop]
theorem continuous_egap {Y : Type*} [TopologicalSpace Y] {f g : Y → X} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun x ↦ egap (f x) (g x)) := by
  have := topological X
  simp_rw [egap_eq_edist]
  exact hf.edist (hf.inf hg)

theorem orderClosed (X : Type*) [Lattice X] [EMetricSpace X] [EBT X] :
    OrderClosedTopology X := by
  constructor
  simp_rw [← egap_zero]
  exact isClosed_eq (by fun_prop) continuous_const

theorem egap_orbit₂ (x : X) (s t : ℝ) :
    egap (eshift x s) (eshift x t) = mass X * ENNReal.ofReal (s - t) := by
  rw [← egap_eshift _ _ (-t), eshift_add, eshift_add, add_neg_cancel, eshift_zero,
    egap_orbit, sub_eq_add_neg]

theorem edist_orbit (x : X) (s t : ℝ) :
    edist (eshift x s) (eshift x t) = mass X * edist s t := by
  rw [edist_eq, egap_orbit₂, egap_orbit₂, ← mul_add]
  congr 1
  rw [edist_dist, Real.dist_eq]
  rcases le_total t s with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h),
      add_zero]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h),
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), zero_add]

@[simp] theorem eshift_le_eshift (x y : X) (t : ℝ) :
    eshift x t ≤ eshift y t ↔ x ≤ y := by simp_rw [← egap_zero, egap_eshift]

theorem eshift_mono (h : x ≤ y) {s t : ℝ} (k : s ≤ t) : eshift x s ≤ eshift y t := by
  refine le_trans ((eshift_le_eshift ..).mpr h) (egap_zero.mp ?_)
  rw [egap_orbit₂, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr k), mul_zero]

def add (t : ℝ) : X ≃o X where
  toFun x := eshift x t
  invFun x := eshift x (-t)
  left_inv _ := by simp
  right_inv _ := by simp
  map_rel_iff' := eshift_le_eshift ..

theorem eshift_inf (x y : X) (t : ℝ) : eshift (x ⊓ y) t = eshift x t ⊓ eshift y t :=
  (add t).map_inf x y

theorem eshift_sup (x y : X) (t : ℝ) : eshift (x ⊔ y) t = eshift x t ⊔ eshift y t :=
  (add t).map_sup x y

theorem isometry_eshift (t : ℝ) : Isometry (fun x : X ↦ eshift x t) := by
  intro x y
  simp [edist_eq]

theorem uniform_eshift : UniformContinuous₂ (eshift : X → ℝ → X) := by
  refine LipschitzWith.uniformContinuous (K := mass X + 1) (fun (x,s) (y,t) ↦ ?_)
  refine (edist_triangle (eshift x s) (eshift x t) (eshift y t)).trans ?_
  rw [edist_orbit, isometry_eshift t x y, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
  exact add_le_add (mul_le_mul_right le_sup_right _) le_sup_left

@[fun_prop]
theorem continuous_eshift {Y : Type*} [TopologicalSpace Y] {f : Y → X} {g : Y → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ eshift (f x) (g x)) :=
  uniform_eshift.continuous.comp (hf.prodMk hg)

theorem egap_sub (x y : X) (s t : ℝ) :
    egap (eshift x s) (eshift y t) = egap x (eshift y (t - s)) := by
  rw [← egap_eshift _ _ (-s)]
  simp [sub_eq_add_neg]

theorem egap_split (x y z : X) (s t : ℝ) :
    egap x (eshift z (s+t)) ≤ egap x (eshift y s) + egap y (eshift z t) := by
  refine (egap_triangle _ (eshift y s) _).trans ?_
  rw [egap_sub, add_sub_cancel_left]

theorem egap_eshift_inf (x y a b : X) (t : ℝ) :
    egap (x ⊓ y) (eshift (a ⊓ b) t) ≤ egap x (eshift a t) + egap y (eshift b t) := by
  rw [eshift_inf]
  exact egap_inf₂ ..

theorem egap_eshift_sup (x y a b : X) (t : ℝ) :
    egap (x ⊔ y) (eshift (a ⊔ b) t) ≤ egap x (eshift a t) + egap y (eshift b t) := by
  rw [eshift_sup]
  exact egap_sup₂ ..

end EBT
end OAI.NumberTheory.Langlands

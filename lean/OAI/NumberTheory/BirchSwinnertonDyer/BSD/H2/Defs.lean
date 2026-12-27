module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Solar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.SumCost
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.WithTop

/-!
# AR costs

One generic lattice with its solar maps to each measured place and
a height satisfying augmented submodularity.

* `IsAR wt R h` is aptitude for the AR lemmas.
* `Jsum`, `aug`, `expense`: finite sum of charges; height minus charge;
  with also one generic reference.
* `objective g`, `prox g`, `valMin g`: squared-norm penalization,
  chosen minimizer and formal minimum value.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open BSD.CAT Set _root_.Filter Filter Topology
open scoped NNReal


private theorem add_cost {ι : Type*} {l : Filter ι} {f g : ι → WithTop ℝ} {x y : WithTop ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => f i + g i) l (𝓝 (x+y)) := by
  refine tendsto_order.mpr ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨r,h₁,h₂⟩ := Cost.between hz
    obtain ⟨t,u,ht,hu,hr⟩ := Cost.coe_lt_add h₂
    filter_upwards [(tendsto_order.mp hf).1 _ ht,(tendsto_order.mp hg).1 _ hu] with i h k
    apply h₁.trans_le
    apply (WithTop.coe_le_coe.mpr hr.le).trans
    simpa using add_le_add h.le k.le
  · obtain ⟨r,h₁,h₂⟩ := Cost.between hz
    cases x with
    | top => simp at h₁
    | coe x =>
      cases y with
      | top => simp at h₁
      | coe y =>
        rw [←WithTop.coe_add,WithTop.coe_lt_coe] at h₁
        let t := (x+r-y)/2
        filter_upwards [
            (tendsto_order.mp hf).2 (↑t) (WithTop.coe_lt_coe.mpr (by dsimp [t]; linarith)),
            (tendsto_order.mp hg).2 (↑(r-t : ℝ)) (WithTop.coe_lt_coe.mpr (by dsimp [t]; linarith))]
          with i h k
        exact lt_of_le_of_lt (by simpa only [←WithTop.coe_add, add_sub_cancel] using add_le_add h.le k.le) h₂

scoped instance : ContinuousAdd (WithTop ℝ) :=
  ⟨continuous_iff_continuousAt.mpr fun _ => add_cost continuousAt_fst continuousAt_snd⟩

/-! ## Cone penalization -/

section

variable {X : Type*} [MetricSpace X] [Zero X]

/-- Penalization of a cost by distance squared over two. -/
@[expose] def objective (g : X → WithTop ℝ) (x : X) : WithTop ℝ :=
  g x + ↑(dist 0 x ^ 2 / 2 : ℝ)

/-- Chosen minimizer, or 0 if none exists. -/
def prox (g : X → WithTop ℝ) : X :=
  open Classical in
  if h : ∃ p, ∀ x, objective g p ≤ objective g x then h.choose else 0

theorem prox_le_of_exists {g : X → WithTop ℝ}
    (h : ∃ p, ∀ x, objective g p ≤ objective g x) (x : X) :
    objective g (prox g) ≤ objective g x := by
  rw [prox, _root_.dite_eq_left h]
  exact h.choose_spec x

/-- Formal minimum value (see `IsConeCost.prox_value`). -/
@[expose] def valMin (g : X → WithTop ℝ) : ℝ := -(dist 0 (prox g)^2/2)

end

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
    [CAT0 X] [IsCone X]
variable {V : Type*} {Y : V → Type*}
    [∀ v, Lattice (Y v)] [∀ v, Shifted (Y v)] [∀ v, MetricSpace (Y v)]
    [∀ v, Zero (Y v)] [∀ v, CAT0 (Y v)] [∀ v, CompleteSpace (Y v)]
variable (wt : V → ℝ) (R : ∀ v, Solar X (Y v)) (h : X → WithTop ℝ)
    (S : Finset V) (z : ∀ v, Y v)

/-- A homogeneous submodular cost affine along shifts. -/
structure IsExpense (g : X → WithTop ℝ) (slope : ℝ) : Prop where
  zero : g 0 = 0
  lsc : LowerSemicontinuous g
  map_scale {t : ℝ} : 0 ≤ t → ∀ x, g (scale t x) = t.toNNReal • g x
  map_shift (t : ℝ) (x : X) : g (shift t x) = g x + ↑(t * slope : ℝ)
  submod (x y : X) : g (x ⊓ y) + g (x ⊔ y) ≤ g x + g y

@[expose] def Jsum (x : X) : ℝ :=
  ∑ v ∈ S, wt v * (R v).J x (z v)

@[expose] def aug (x : X) : WithTop ℝ :=
  h x + ↑(-Jsum wt R S z x : ℝ)

@[expose] def expense (f x : X) : WithTop ℝ :=
  aug wt R h S z x + ↑(-pair x f : ℝ)

/-- Variant with multiple generic references. -/
@[expose] def expenses {ι : Type*} [Fintype ι] (f : ι → X) (x : X) : WithTop ℝ :=
  aug wt R h S z x + ↑((-∑ i, pair x (f i)) : ℝ)

theorem expenses_single {ι : Type*} [Fintype ι] [Unique ι] (f : ι → X) :
    expenses wt R h S z f = expense wt R h S z (f default) := by
  funext x
  simp [expenses,expense]

structure IsAR : Prop where
  wt_pos : ∀ v, 0 < wt v
  zero : h 0 = 0
  nonneg (x : X) : 0 ≤ h x
  lsc : LowerSemicontinuous h
  map_scale {t : ℝ} : 0 ≤ t → ∀ x, h (scale t x) = t.toNNReal • h x
  map_shift (t : ℝ) (x : X) : h (shift t x) = h x
  aug_submod (S : Finset V) (z : ∀ v, Y v) (x y : X) :
    aug wt R h S z (x ⊓ y) + aug wt R h S z (x ⊔ y) ≤
      aug wt R h S z x + aug wt R h S z y

/-! ## Elementary rules -/

@[simp] theorem Jsum_empty (z : ∀ v, Y v) (x : X) :
    Jsum wt R ∅ z x = 0 := Finset.sum_empty

@[simp] theorem Jsum_zero_left (z : ∀ v, Y v) :
    Jsum wt R S z 0 = 0 := by simp [Jsum]

@[simp] theorem Jsum_zero_right (x : X) :
    Jsum wt R S 0 x = 0 := by simp [Jsum]

theorem Jsum_scale {t : ℝ} (ht : 0 ≤ t) (x : X) :
    Jsum wt R S z (scale t x) = t * Jsum wt R S z x := by
  simp only [Jsum, Finset.mul_sum, Solar.J_scale _ ht]
  apply Finset.sum_congr rfl
  intros
  ring

@[fun_prop] theorem Jsum_continuous {α : Type*} [TopologicalSpace α] {f : α → X}
    {g : α → ∀ v, Y v} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => Jsum wt R S (g a) (f a)) := by unfold Jsum; fun_prop

@[simp] theorem aug_empty : aug wt R h ∅ z = h := by funext x; simp [aug]

@[simp] theorem aug_zero : aug wt R h S 0 = h := by funext x; simp [aug]

@[simp] theorem expense_zero : expense wt R h S z 0 = aug wt R h S z := by
  funext x; simp [expense]

variable [Loose X] [Based X] [∀ v, Loose (Y v)] [∀ v, Based (Y v)]

theorem Jsum_shift_left (t : ℝ) (x : X) :
    Jsum wt R S z (shift t x) =
      Jsum wt R S z x + t * ∑ v ∈ S, wt v * vol (z v) := by
  simp only [Jsum,Solar.J_shift_left,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

namespace IsAR

variable {wt R h}

theorem isExpense_aug (H : IsAR wt R h) :
    IsExpense (aug wt R h S z) (-(∑ v ∈ S, wt v * vol (z v))) where
  zero := by simp [aug,H.zero]
  lsc := by
    apply H.lsc.add
    exact (show Continuous (fun x ↦ ((-Jsum wt R S z x : ℝ) : WithTop ℝ)) from
      WithTop.continuous_coe.comp (by fun_prop)).lowerSemicontinuous
  map_scale {t} ht x := by
    unfold aug
    rw [Jsum_scale _ _ _ _ ht, H.map_scale ht, smul_add, Cost.smul_coe, Real.coe_toNNReal _ ht,
        mul_neg]
  map_shift t x := by
    unfold aug
    rw [H.map_shift, Jsum_shift_left, neg_add, mul_neg, WithTop.coe_add, add_assoc]
  submod := H.aug_submod S z

theorem isExpense (H : IsAR wt R h) : IsExpense h 0 := by
  simpa using H.isExpense_aug ∅ 0

end IsAR

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeDefs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.ModularLattice
import Mathlib.Tactic.Linarith


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.SharedCat

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]

@[simp] theorem size_bot : size (⊥ : X) = 0 := LengthLattice.isSize.bot

theorem size_strictMono : StrictMono (size : X → ℝ) := LengthLattice.isSize.strictMono

theorem size_mono : Monotone (size : X → ℝ) := size_strictMono.monotone

theorem size_nonneg (x : X) : 0 ≤ size x := (size_bot (X := X)).symm.le.trans (size_mono bot_le)

theorem size_inf_add_size_sup (x y : X) :
    size (x ⊓ y) + size (x ⊔ y) = size x + size y := LengthLattice.isSize.modular x y

theorem eq_of_le_of_size_le {x y : X} (h : x ≤ y) (hs : size y ≤ size x) : x = y := by
  by_contra ne
  exact (size_strictMono (lt_of_le_of_ne h ne)).not_ge hs

theorem eq_of_le_of_size_eq {x y : X} (h : x ≤ y) (hs : size x = size y) : x = y :=
  eq_of_le_of_size_le h hs.ge

@[simp] theorem size_eq_zero {x : X} : size x = 0 ↔ x = ⊥ :=
  ⟨fun h => (eq_of_le_of_size_eq bot_le (by rw [size_bot, h])).symm,
    fun h => h ▸ size_bot⟩

@[simp] theorem size_eq_size_top {x : X} : size x = size (⊤ : X) ↔ x = ⊤ :=
  ⟨eq_of_le_of_size_eq le_top, fun h => h ▸ rfl⟩

theorem dirDist_eq_size_sup_sub (x y : X) :
    dirDist x y = size (x ⊔ y) - size y := by
  unfold dirDist
  linarith [size_inf_add_size_sup x y]

theorem dirDist_nonneg (x y : X) : 0 ≤ dirDist x y :=
  sub_nonneg.mpr (size_mono inf_le_left)

@[simp] theorem dirDist_eq_zero {x y : X} : dirDist x y = 0 ↔ x ≤ y := by
  rw [dirDist, sub_eq_zero]
  exact ⟨fun h => inf_eq_left.mp (eq_of_le_of_size_eq inf_le_left h.symm),
    fun h => by rw [inf_eq_left.mpr h]⟩

theorem size_sub_le_dirDist (x y : X) : size x - size y ≤ dirDist x y :=
  sub_le_sub_left (size_mono inf_le_right) _

theorem dirDist_le_size (x y : X) : dirDist x y ≤ size x :=
  sub_le_self _ (size_nonneg _)

theorem dirDist_mono {x x' y y' : X} (hx : x ≤ x') (hy : y' ≤ y) :
    dirDist x y ≤ dirDist x' y' := by
  calc
    _ ≤ dirDist x y' := sub_le_sub_left (size_mono (inf_le_inf_left _ hy)) _
    _ ≤ _ := by
      rw [dirDist_eq_size_sup_sub, dirDist_eq_size_sup_sub]
      exact sub_le_sub (size_mono (sup_le_sup hx le_rfl)) le_rfl

theorem dist_eq_dirDist_add (x y : X) :
    dist x y = dirDist x y + dirDist y x := by
  rw [LengthLattice.dist_eq, dirDist_eq_size_sup_sub x y, dirDist, inf_comm y]
  linarith

theorem dirDist_le_dist (x y : X) : dirDist x y ≤ dist x y := by
  rw [dist_eq_dirDist_add]
  exact le_add_of_nonneg_right (dirDist_nonneg _ _)

theorem dirDist_inf_right_le (x y z : X) :
    dirDist (x ⊓ z) (y ⊓ z) ≤ dirDist x y := by
  calc
    _ = dirDist (x ⊓ z) y := by
      rw [dirDist, dirDist, inf_comm y, ← inf_assoc, inf_assoc x z z, inf_idem]
    _ ≤ _ := dirDist_mono inf_le_left le_rfl

theorem dirDist_triangle (x y z : X) :
    dirDist x z ≤ dirDist x y + dirDist y z := by
  calc
    _ ≤ size x - size (x ⊓ y ⊓ z) :=
      sub_le_sub_left (size_mono (inf_le_inf inf_le_left le_rfl)) _
    _ = dirDist x y + dirDist (x ⊓ y) z := by unfold dirDist; linarith
    _ ≤ _ := add_le_add le_rfl (dirDist_mono inf_le_right le_rfl)

theorem size_sub_le_dist (x y : X) : size x - size y ≤ dist x y :=
  (size_sub_le_dirDist x y).trans (dirDist_le_dist x y)

theorem dist_eq_size_sub {x y : X} (h : y ≤ x) :
    dist x y = size x - size y := by
  rw [LengthLattice.dist_eq, sup_eq_left.mpr h, inf_eq_right.mpr h]

@[simp] theorem dist_bot_eq_size (x : X) : dist x ⊥ = size x := by
  rw [dist_eq_size_sub bot_le, size_bot, sub_zero]

@[simp] theorem dist_bot_eq_size' (x : X) : dist ⊥ x = size x := by
  rw [dist_comm, dist_bot_eq_size]

theorem dist_le_size_top (x y : X) : dist x y ≤ size (⊤ : X) := by
  rw [LengthLattice.dist_eq]
  exact (sub_le_self _ (size_nonneg _)).trans (size_mono le_top)

section Dual

instance bsd_completeSpaceOrderDual {α : Type*} [UniformSpace α] [CompleteSpace α] :
    CompleteSpace αᵒᵈ := inferInstanceAs (CompleteSpace α)

/-- Size on the dual is complementary size.
As usual with `OrderDual`, keep the type synonym: size on the double dual
agrees with the original size *propositionally*, not definitionally. -/
instance : LengthLattice Xᵒᵈ where
  size x := size (⊤ : X) - size (OrderDual.ofDual x)
  isSize := {
    bot := sub_self _
    strictMono := fun _ _ h => sub_lt_sub_left (size_strictMono (X := X) h) _
    modular := fun x y => by
      let a : X := x
      let b : X := y
      change _ - size (a ⊔ b) + (_ - size (a ⊓ b)) = (_ - size a) + (_ - size b)
      linarith [size_inf_add_size_sup a b] }
  dist_eq x y := by
    let a : X := x
    let b : X := y
    change dist a b = (_ - size (a ⊓ b)) - (_ - size (a ⊔ b))
    rw [LengthLattice.dist_eq]
    linarith

theorem size_dual (x : Xᵒᵈ) :
    size x = size (⊤ : X) - size (OrderDual.ofDual x) := rfl

theorem size_toDual (x : X) :
    size (OrderDual.toDual x) = size (⊤ : X) - size x := rfl

@[simp] theorem dirDist_toDual (x y : X) :
    dirDist (OrderDual.toDual x) (OrderDual.toDual y) = dirDist y x := by
  rw [dirDist, dirDist_eq_size_sup_sub y x, sup_comm y]
  change (size (⊤ : X) - size x) - (size (⊤ : X) - size (x ⊔ y)) = _
  linarith

theorem dirDist_sup_right_le (x y z : X) :
    dirDist (x ⊔ z) (y ⊔ z) ≤ dirDist x y := by
  rw [← dirDist_toDual, ← dirDist_toDual y x]
  exact dirDist_inf_right_le (X := Xᵒᵈ) ..

end Dual

theorem dirDist_inf_left_le (x y z : X) :
    dirDist (z ⊓ x) (z ⊓ y) ≤ dirDist x y := by
  rw [inf_comm z x, inf_comm z y]
  exact dirDist_inf_right_le ..

theorem dirDist_sup_left_le (x y z : X) :
    dirDist (z ⊔ x) (z ⊔ y) ≤ dirDist x y := by
  rw [sup_comm z x, sup_comm z y]
  exact dirDist_sup_right_le ..

theorem dist_inf_right_le (x y z : X) :
    dist (x ⊓ z) (y ⊓ z) ≤ dist x y := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add x y]
  exact add_le_add (dirDist_inf_right_le ..) (dirDist_inf_right_le ..)

theorem dist_inf_left_le (x y z : X) :
    dist (z ⊓ x) (z ⊓ y) ≤ dist x y := by
  rw [inf_comm z x, inf_comm z y]
  exact dist_inf_right_le ..

theorem dist_inf_le_add (x₁ x₂ y₁ y₂ : X) :
    dist (x₁ ⊓ y₁) (x₂ ⊓ y₂) ≤ dist x₁ x₂ + dist y₁ y₂ :=
  (dist_triangle _ (x₂ ⊓ y₁) _).trans
    (add_le_add (dist_inf_right_le ..) (dist_inf_left_le ..))

theorem LengthLattice.lip_inf_right (z : X) : LipschitzWith 1 (fun x => x ⊓ z) :=
  .of_dist_le_mul fun x y => by simpa using dist_inf_right_le x y z

theorem LengthLattice.lip_inf_left (z : X) : LipschitzWith 1 (fun x => z ⊓ x) :=
  .of_dist_le_mul fun x y => by simpa using dist_inf_left_le x y z

theorem LengthLattice.lip_inf : LipschitzWith (1 + 1) (fun p : X × X => p.1 ⊓ p.2) :=
  LipschitzWith.uncurry lip_inf_right lip_inf_left

theorem dist_sup_right_le (x y z : X) :
    dist (x ⊔ z) (y ⊔ z) ≤ dist x y := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add x y]
  exact add_le_add (dirDist_sup_right_le ..) (dirDist_sup_right_le ..)

theorem dist_sup_left_le (x y z : X) :
    dist (z ⊔ x) (z ⊔ y) ≤ dist x y := by
  rw [sup_comm z x, sup_comm z y]
  exact dist_sup_right_le ..

theorem dist_sup_le_add (x₁ x₂ y₁ y₂ : X) :
    dist (x₁ ⊔ y₁) (x₂ ⊔ y₂) ≤ dist x₁ x₂ + dist y₁ y₂ :=
  (dist_triangle _ (x₂ ⊔ y₁) _).trans
    (add_le_add (dist_sup_right_le ..) (dist_sup_left_le ..))

theorem LengthLattice.lip_sup_right (z : X) : LipschitzWith 1 (fun x => x ⊔ z) :=
  .of_dist_le_mul fun x y => by simpa using dist_sup_right_le x y z

theorem LengthLattice.lip_sup_left (z : X) : LipschitzWith 1 (fun x => z ⊔ x) :=
  .of_dist_le_mul fun x y => by simpa using dist_sup_left_le x y z

theorem LengthLattice.lip_sup : LipschitzWith (1 + 1) (fun p : X × X => p.1 ⊔ p.2) :=
  LipschitzWith.uncurry lip_sup_right lip_sup_left

theorem dist_size_le (x y : X) : dist (size x) (size y) ≤ dist x y := by
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨size_sub_le_dist x y, (size_sub_le_dist y x).trans_eq (dist_comm ..)⟩

theorem lipschitzWith_size : LipschitzWith 1 (size : X → ℝ) :=
  .of_dist_le_mul fun x y => by simpa using dist_size_le x y

@[fun_prop]
theorem continuous_size : Continuous (size : X → ℝ) := lipschitzWith_size.continuous

instance (priority := 90) LengthLattice.instIsModularLattice : IsModularLattice X where
  sup_inf_le_assoc_of_le {x} y {z} h := by
    apply le_of_eq
    symm
    apply eq_of_le_of_size_eq
    · exact sup_le (le_inf le_sup_left h)
        (le_inf (inf_le_left.trans le_sup_right) inf_le_right)
    · have h₁ := size_inf_add_size_sup x (y ⊓ z)
      rw [inf_left_comm x, inf_eq_left.mpr h, inf_comm y x] at h₁
      have h₂ := size_inf_add_size_sup (x ⊔ y) z
      rw [sup_right_comm x y z, sup_eq_right.mpr h, sup_comm z] at h₂
      linarith [size_inf_add_size_sup x y, size_inf_add_size_sup y z]

instance (priority := 90) LengthLattice.instTopologicalLattice : TopologicalLattice X where
  continuous_inf := lip_inf.continuous
  continuous_sup := lip_sup.continuous

instance (priority := 90) LengthLattice.instOrderClosedTopology : OrderClosedTopology X where
  isClosed_le' := by simpa only [inf_eq_left] using (isClosed_eq
    (continuous_inf : Continuous fun p : X × X => p.1 ⊓ p.2) continuous_fst)

@[fun_prop]
theorem continuous_dirDist : Continuous (fun p : X × X => dirDist p.1 p.2) :=
  (continuous_size.comp continuous_fst).sub (continuous_size.comp continuous_inf)

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer

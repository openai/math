module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Tilt

/-!
# Tensor criterion

Input inequalities: cylinder degree ≥ expected; call of product ≤
convolution, even with tilts (tile by cylinders).

Consequences in later files: the inequalities are equalities, also on
cells cut out by two rational intervals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open BSD.SharedCat Filter Topology Set
open scoped NNReal

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
  {Y : Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
  {Z : Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]

structure FrameOps (l : X → Z) (r : Y → Z) : Prop where
  l_inf x y : l (x ⊓ y) = l x ⊓ l y
  l_sup x y : l (x ⊔ y) = l x ⊔ l y
  l_top : l ⊤ = ⊤
  r_inf x y : r (x ⊓ y) = r x ⊓ r y
  r_sup x y : r (x ⊔ y) = r x ⊔ r y
  r_top : r ⊤ = ⊤
  rect x y : size (l x ⊓ r y) = size x * size y

structure Frame (D : Degree X) (E : Degree Y) (P : Degree Z)
    (l : X → Z) (r : Y → Z) : Prop extends FrameOps l r where
  lower_l (x) : D.Rat x →
    ↑(D.val x * size (⊤ : Y) + size x * E.val ⊤) ≤ P (l x)
  lower_r (y) : E.Rat y →
    ↑(D.val ⊤ * size y + size (⊤ : X) * E.val y) ≤ P (r y)
  upper (p : Tilt X) (q : Tilt Y) (s : ℝ) :
    (P.tilt (p.via l ++ q.via r)).call s ≤ (D.tilt p).conv (E.tilt q) s

namespace FrameOps

variable {l : X → Z} {r : Y → Z} (F : FrameOps l r)
include F

theorem swap : FrameOps r l where
  l_inf := F.r_inf
  l_sup := F.r_sup
  l_top := F.r_top
  r_inf := F.l_inf
  r_sup := F.l_sup
  r_top := F.l_top
  rect y x := by rw [inf_comm, F.rect, mul_comm]

theorem l_mono : Monotone l := by
  intro x y h
  rw [← inf_eq_left, ← F.l_inf, inf_eq_left.mpr h]

theorem r_mono : Monotone r := F.swap.l_mono

theorem size_l (x : X) : size (l x) = size x * size (⊤ : Y) := by
  simpa only [F.r_top, inf_top_eq] using F.rect x ⊤

theorem size_r (y : Y) : size (r y) = size (⊤ : X) * size y := by
  rw [F.swap.size_l, mul_comm]

theorem size_top : size (⊤ : Z) = size (⊤ : X) * size (⊤ : Y) := by
  rw [← F.l_top, F.size_l]

theorem l_bot : l ⊥ = ⊥ := by rw [← size_eq_zero, F.size_l]; simp

theorem r_bot : r ⊥ = ⊥ := F.swap.l_bot

end FrameOps

namespace Frame

open MeasureTheory

variable {D : Degree X} {E : Degree Y} {P : Degree Z}
  {l : X → Z} {r : Y → Z} (F : Frame D E P l r)
include F

theorem call_le (s : ℝ) : P.call s ≤ D.conv E s := by
  simpa using F.upper [] [] s

theorem l_rat {x : X} (hx : D.Rat x) : P.Rat (l x) :=
  Degree.rat_of_le (F.lower_l x hx)

theorem r_rat {y : Y} (hy : E.Rat y) : P.Rat (r y) :=
  Degree.rat_of_le (F.lower_r y hy)

variable [CompleteSpace X] [CompleteSpace Y]

theorem swap : Frame E D P r l where
  toFrameOps := F.toFrameOps.swap
  lower_l x hx := by convert F.lower_r x hx using 2; ring
  lower_r y hy := by convert F.lower_l y hy using 2; ring
  upper q p s := by
    rw [Degree.conv_comm]
    have : P.tilt (q.via r ++ p.via l) = P.tilt (p.via l ++ q.via r) := by
      ext; rw [Degree.tilt_apply, Degree.tilt_apply, Tilt.score_append, Tilt.score_append,
        add_comm (Tilt.score _ _)]
    rw [this]
    exact F.upper p q s

omit [CompleteSpace X] in
/-- No positive slopes passes to products. -/
theorem no_pos (h : ∀ x, D x ≤ ↑(0:ℝ)) (k : ∀ y, E y ≤ ↑(0:ℝ)) :
    ∀ z, P z ≤ ↑(0:ℝ) := by
  have d : D.call 0 ≤ 0 := Degree.call_le fun x hx ↦ by simpa using hx.ge_iff.mp (h x)
  have e : E.call 0 ≤ 0 := Degree.call_le fun y hy ↦ by simpa using hy.ge_iff.mp (k y)
  have e' := (E.call_zero_iff 0).mp (e.antisymm (E.call_nonneg _))
  have c : D.conv E 0 ≤ 0 :=
    integral_nonpos_of_ae (e'.mono fun t ht ↦ (D.call_anti (sub_nonneg.mpr ht)).trans d)
  have p := (F.call_le 0).trans c
  intro z
  by_cases hz : P z = ⊥
  · rw [hz]; exact bot_le
  have hp : P.Rat z := hz
  rw [hp.ge_iff]
  simpa using (Degree.le_call hp 0).trans p

end Frame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

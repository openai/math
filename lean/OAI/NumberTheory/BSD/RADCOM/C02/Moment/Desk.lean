module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Moment

open Filter
open scoped ENNReal Topology

/-- One side of a desk (coordinates suppress the internal row register). -/
structure Plate where
  carrier : Type 1
  [order : SemilatticeSup carrier]
  /-- Origin, usually row identity. -/
  o : carrier
  /-- Shift. -/
  lift : carrier → ℝ → carrier
  lift_zero (x) : lift x 0 = x
  lift_lift (x) (t u) : lift (lift x t) u = lift x (t + u)
  lift_mono (x) : Monotone (lift x)
  lift_sup (x x' t) : lift (x ⊔ x') t = lift x t ⊔ lift x' t

instance : CoeSort Plate (Type 1) := ⟨Plate.carrier⟩
attribute [instance] Plate.order

theorem Plate.mono_lift (X : Plate) (t) : Monotone (fun x => X.lift x t) := by
  intro x x' h
  rw [← sup_eq_right, ← X.lift_sup, sup_eq_right.mpr h]

structure Desk (X Y : Plate) where
  /-- Normalized contraction at separation J. Only used at positive J. -/
  Q : X → Y → ℝ → ℝ≥0∞

namespace Desk

variable {X Y : Plate} (D : Desk X Y)

def rev : Desk Y X := ⟨fun y x => D.Q x y⟩

theorem rev_Q (x y) : D.rev.Q y x = D.Q x y := rfl
@[simp] theorem rev_rev : D.rev.rev = D := rfl

class Laws (D : Desk X Y) : Prop where
  origin {J} (hJ : 0 < J) : D.Q X.o Y.o J = 1
  lift_left {J} (hJ : 0 < J) (x y s) :
    D.Q (X.lift x s) y J = ENNReal.ofReal (Real.exp (s / J)) * D.Q x y J
  lift_right {J} (hJ : 0 < J) (x y s) :
    D.Q x (Y.lift y s) J = ENNReal.ofReal (Real.exp (s / J)) * D.Q x y J
  anti {J J'} (hJ : 0 < J) (hJJ' : J ≤ J') {x y t} :
    D.Q x y J ≤ ENNReal.ofReal (Real.exp (t / J)) →
    D.Q x y J' ≤ ENNReal.ofReal (Real.exp (t / J'))
  half {J} (hJ : 0 < J) (x y) :
    D.Q x y J ≤ max (D.Q x Y.o (J / 2)) (D.Q X.o y (J / 2))
  mono {J} (hJ : 0 < J) {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') :
    D.Q x y J ≤ D.Q x' y' J
  sub_left {J} (hJ : 0 < J) (x x' y) :
    D.Q (x ⊔ x') y J ≤ D.Q x y J + D.Q x' y J
  sub_right {J} (hJ : 0 < J) (x y y') :
    D.Q x (y ⊔ y') J ≤ D.Q x y J + D.Q x y' J
  dim_left {J} (hJ : 0 < J) {x x'} (hx : x ≤ x') (a y) :
    D.Q (x' ⊔ a) y J + D.Q x y J ≤ D.Q (x ⊔ a) y J + D.Q x' y J
  dim_right {J} (hJ : 0 < J) (x) {y y'} (hy : y ≤ y') (b) :
    D.Q x (y' ⊔ b) J + D.Q x y J ≤ D.Q x (y ⊔ b) J + D.Q x y' J
  super {J} (hJ : 0 < J) {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') :
    D.Q x y' J + D.Q x' y J ≤ D.Q x y J + D.Q x' y' J

def R (x : X) (y : Y) (J : ℝ) : ℝ := (D.Q x y J).toReal
def q (x : X) (y : Y) (J : ℝ) : ℝ := J * Real.log (D.R x y J)
def T (x : X) (y : Y) (J : ℝ) : ℝ := J * (D.R x y J - 1)

/-- First valuation. -/
def v (x : X) : ℝ := limUnder atTop (D.T x Y.o)

/-- Residual at separation J after removing first term and multiplying by J². -/
def err (x : X) (y : Y) (J : ℝ) : ℝ := J * (D.T x y J - (D.v x + D.rev.v y))

def Fair (x : X) : Prop := ∀ ⦃J⦄, 0 < J → D.Q x Y.o J ≠ ⊤

structure Align (x : X) (y : Y) : Prop where
  left : D.Fair x
  right : D.rev.Fair y
  eq_one ⦃J⦄ : 0 < J → D.Q x y J = 1

structure Good (x : X) : Prop where
  fair : D.Fair x
  lower : ∃ x₀ y, x₀ ≤ x ∧ D.Align x₀ y

structure Gen (x : X) : Prop extends D.Good x where
  bounded : ∃ C : ℝ, ∀ᶠ J in atTop, D.err x Y.o J ≤ C

/-- A quantitative version of `Good`, for estimates uniform in all setups. -/
structure Control (K : ℝ) (x : X) : Prop where
  one : 1 ≤ K
  fair : D.Fair x
  le : D.R x Y.o (1 / 2) ≤ K
  lower : ∃ x₀ y, x₀ ≤ x ∧ D.Align x₀ y ∧ D.R X.o y (1 / 2) ≤ K

theorem R_nonneg (x y J) : 0 ≤ D.R x y J := ENNReal.toReal_nonneg

theorem rev_R (x y) : D.rev.R y x = D.R x y := rfl
theorem rev_q (x y) : D.rev.q y x = D.q x y := rfl
theorem rev_T (x y) : D.rev.T y x = D.T x y := rfl

theorem rev_err (x y) : D.rev.err y x = D.err x y := by
  funext J
  unfold err
  rw [rev_T, rev_rev, add_comm (D.rev.v y)]

variable {D} {x x' : X} {y : Y} {J K : ℝ}

theorem Align.rev (h : D.Align x y) : D.rev.Align y x := ⟨h.right, h.left, h.eq_one⟩
theorem Align.good (h : D.Align x y) : D.Good x := ⟨h.left, x, y, le_rfl, h⟩
theorem Control.good (h : D.Control K x) : D.Good x := by
  obtain ⟨a, b, hax, hp, _⟩ := h.lower
  exact ⟨h.fair, a, b, hax, hp⟩

variable [D.Laws]
instance : D.rev.Laws where
  origin hJ := Laws.origin (D := D) hJ
  lift_left hJ y x s := Laws.lift_right (D := D) hJ x y s
  lift_right hJ y x s := Laws.lift_left (D := D) hJ x y s
  anti hJ h := Laws.anti (D := D) hJ h
  half hJ y x := (Laws.half (D := D) hJ x y).trans_eq (max_comm ..)
  mono hJ _ _ _ _ hy hx := Laws.mono (D := D) hJ hx hy
  sub_left hJ y y' x := Laws.sub_right (D := D) hJ x y y'
  sub_right hJ y x x' := Laws.sub_left (D := D) hJ x x' y
  dim_left hJ _ _ hy b x := Laws.dim_right (D := D) hJ x hy b
  dim_right hJ y _ _ hx a := Laws.dim_left (D := D) hJ hx a y
  super hJ _ _ _ _ hy hx := (add_comm ..).trans_le (Laws.super (D := D) hJ hx hy)

theorem fair_o (D : Desk X Y) [D.Laws] : D.Fair X.o := fun _ hJ =>
  (Laws.origin (D := D) hJ).trans_ne (by simp)

theorem align_o (D : Desk X Y) [D.Laws] : D.Align X.o Y.o :=
  ⟨D.fair_o, D.rev.fair_o, fun _ hJ => Laws.origin hJ⟩

theorem good_o (D : Desk X Y) [D.Laws] : D.Good X.o := D.align_o.good

theorem Fair.finite (hx : D.Fair x) (hy : D.rev.Fair y) (hJ : 0 < J) : D.Q x y J ≠ ⊤ :=
  ((Laws.half hJ x y).trans_lt (max_lt (lt_top_iff_ne_top.mpr (hx (half_pos hJ)))
    (lt_top_iff_ne_top.mpr (hy (half_pos hJ))))).ne

theorem Fair.down (hx : D.Fair x) (h : x' ≤ x) : D.Fair x' :=
  fun _ hJ => ne_top_of_le_ne_top (hx hJ) (Laws.mono hJ h le_rfl)

end Desk
end OAI.NumberTheory.BSD.RADCOM.Moment

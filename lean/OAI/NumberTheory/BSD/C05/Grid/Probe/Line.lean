module

public import OAI.NumberTheory.BSD.C05.Grid.Probe.Axes
import OAI.NumberTheory.BSD.C04.Herm.Schur

/-!
# Widths on one pair (probe line)
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C05.Probe


namespace Line

/-- Unit index in either color. -/
def index : ∀ b, Line b
  | false => ()
  | true => ()

local instance (b : Bool) : Unique (Line b) where
  default := index b
  uniq := by cases b <;> rintro ⟨⟩ <;> rfl

def atColor (b : Bool) (W : DWidth Line) : ℝ := W b (index b) (index b)

lemma at_add (b) (U V) : atColor b (U + V) = atColor b U + atColor b V := rfl

lemma at_one (b) : atColor b 1 = 1 := by
  classical
  rw [atColor, Pi.one_apply, Herm.one_apply, ite_eq_left rfl]

lemma at_smul (b) (r : ℝ) (U) : atColor b (r • U) = r * atColor b U := rfl

lemma pd_at (b) (W) : (W b).PD ↔ 0 < atColor b W := by
  rw [Herm.pd_iff_unique, Herm.det_of_unique]
  rfl

lemma pd (W : DWidth Line) : W.PD ↔ ∀ b, 0 < atColor b W := forall_congr' fun b => pd_at b W

lemma le {U V} (h : ∀ b, atColor b U ≤ atColor b V) : U ≤ V := by
  intro b
  have e (W : DWidth Line) : W b = Herm.diag (fun _ => atColor b W) := by
    ext i j
    rw [Subsingleton.elim i (index b), Subsingleton.elim j (index b)]
    simp [atColor]
  rw [e U, e V, Herm.diag_le_diag]
  exact fun _ => h _

lemma delta_at (b) (W : DWidth Line) : (W b).delta = max (atColor b W) 0 := by
  by_cases h : (W b).PD
  · rw [h.delta, max_eq_left ((pd_at b W).mp h).le, Herm.det_of_unique]
    rfl
  · rw [Herm.delta_of_not h, max_eq_right (not_lt.mp ((pd_at b W).not.mp h))]

lemma delta (W : DWidth Line) :
    W.delta = max (atColor false W) 0 * max (atColor true W) 0 := by
  rw [DWidth.delta, delta_at, delta_at]

lemma delta_full (W : DWidth Line) (h : ∀ b, 0 ≤ atColor b W) :
    W.delta = atColor false W * atColor true W := by
  rw [delta, max_eq_left (h _), max_eq_left (h _)]

lemma delta_smul {r : ℝ} (h : 0 ≤ r) : (r • (1 : DWidth Line)).delta = r^2 := by
  simp only [delta, at_smul, at_one, mul_one, max_eq_left h, sq]

end Line

def first : DInc Line Ax := combine.toInc.left

/-- Restriction of width to first pair. -/
def focus : DWidth Ax →ₗ[ℝ] DWidth Line where
  toFun W := W.res first
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma focus_at (W : DWidth Ax) (b) : Line.atColor b (focus W) = W b 0 0 := by
  cases b <;> rfl

end OAI.NumberTheory.BSD.C05.Probe

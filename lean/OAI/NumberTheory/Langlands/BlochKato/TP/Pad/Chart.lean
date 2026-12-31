module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Display
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Widths and two volumes

The chart specifies width of poles and a pole H of width one.
Finite stages use ordinary **absolute** contexts,
volume given by product of positive-part widths.

For global contexts we have chosen tacit reference widths. The global
volume at c uses, on each axis, the factor

  (reference width + width(c))₊ / reference width.

This is a finite product since almost all factors are 1.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

/-- An order-unit direction. -/
structure Strong {U : Type} [AddCommGroup U] [Preorder U] [Module ℝ U] (e : U) : Prop where
  nonneg : 0 ≤ e
  bound (x : U) : ∃ t : ℝ, 0 < t ∧ x ≤ t • e

/-- Reference widths on the axes.
Each arithmetic axis has an identical family of marker axes. -/
structure Widths where
  b : ℕ → ℝ
  l : ℕ → ℝ
  b_pos (i) : 0 < b i
  l_pos (j) : 0 < l j

namespace Widths

variable (w : Widths)

@[simp] def refWidth : Axis → ℝ
  | .inl i => w.b i
  | .inr q => w.l q.2

theorem pos (i : Axis) : 0 < w.refWidth i := by
  cases i
  · exact w.b_pos _
  · exact w.l_pos _

end Widths

/-- Width map of poles and a reference pole. -/
structure Chart (P : Type) [AddCommGroup P] [Lattice P] [Module ℝ P] where
  width : P →ₗ[ℝ] ℝ
  mono : Monotone width
  H : P
  width_H : width H = 1

attribute [simp] Chart.width_H

namespace Chart

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable (A : Chart P) {n : ℕ}

/-- Width on an axis (finite display). -/
def lw : Axes n → Local P n →ₗ[ℝ] ℝ
  | .inl i =>
    { toFun := fun c => A.width (c.1 i)
      map_add' := fun c d => A.width.map_add (c.1 i) (d.1 i)
      map_smul' := fun r c => A.width.map_smul r (c.1 i) }
  | .inr q =>
    { toFun := fun c => (c.2 q).1 + (c.2 q).2
      map_add' := fun c d => add_add_add_comm (c.2 q).1 (d.2 q).1 (c.2 q).2 (d.2 q).2
      map_smul' := fun r c => (mul_add r (c.2 q).1 (c.2 q).2).symm }

@[simp] theorem lw_inl (i : Fin n) (c : Local P n) :
    A.lw (.inl i) c = A.width (c.1 i) := rfl

@[simp] theorem lw_inr (q : Fin n × Fin n) (c : Local P n) :
    A.lw (.inr q) c = (c.2 q).1 + (c.2 q).2 := rfl

theorem lw_mono (i : Axes n) : Monotone (A.lw i) := by
  intro _ _ h
  rcases i with i|q
  · exact A.mono (h.1 i)
  · exact add_le_add (h.2 q).1 (h.2 q).2

/-- Variation of width on an axis (global). -/
def gw : Axis → Cost P →ₗ[ℝ] ℝ
  | .inl i =>
    { toFun := fun c => A.width (c.1 i)
      map_add' := fun c d => A.width.map_add (c.1 i) (d.1 i)
      map_smul' := fun r c => A.width.map_smul r (c.1 i) }
  | .inr q =>
    { toFun := fun c => (c.2 q).1 + (c.2 q).2
      map_add' := fun c d => add_add_add_comm (c.2 q).1 (d.2 q).1 (c.2 q).2 (d.2 q).2
      map_smul' := fun r c => (mul_add r (c.2 q).1 (c.2 q).2).symm }

@[simp] theorem gw_inl (i : ℕ) (c : Cost P) :
    A.gw (.inl i) c = A.width (c.1 i) := rfl

@[simp] theorem gw_inr (q : ℕ × ℕ) (c : Cost P) :
    A.gw (.inr q) c = (c.2 q).1 + (c.2 q).2 := rfl

theorem gw_mono (i : Axis) : Monotone (A.gw i) := by
  intro _ _ h
  rcases i with i|q
  · exact A.mono (h.1 i)
  · exact add_le_add (h.2 q).1 (h.2 q).2

theorem gw_outside {i : Axis} {c : Cost P} (hc : Supported n c)
    (hi : i ∉ display n) : A.gw i c = 0 := by
  rcases i with i|q
  · rw [gw_inl, (supported_iff.mp hc).1 i (mt inl_mem.mpr hi), map_zero]
  · rw [gw_inr, (supported_iff.mp hc).2 q (mt inr_mem.mpr hi)]
    exact add_zero _

theorem lw_restrict (i : Axes n) (c : Cost P) :
    A.lw i (restrict n c) = A.gw (ax n i) c := by cases i <;> rfl

theorem gw_poi (i : Axis) (j : ℕ) (p : P) :
    A.gw i (poi j p) = if i = .inl j then A.width p else 0 := by
  rcases i with i|q
  · rcases eq_or_ne j i with rfl|hne
    · simp
    · simp [hne.symm]
  · simp

theorem gw_mark (i : Axis) (q : ℕ × ℕ) (a : ℝ × ℝ) :
    A.gw i (mark P q a) = if i = .inr q then a.1 + a.2 else 0 := by
  rcases i with i|j
  · simp
  · rcases eq_or_ne q j with rfl|hne
    · simp
    · simp [hne.symm]

/-- Absolute-stage volume. -/
def localVol (c : Local P n) : ℝ :=
  ∏ i : Axes n, max (A.lw i c) 0

variable (w : Widths)

/-- Effective width (at frequency 1). -/
def wide (i : Axis) (c : Cost P) : ℝ :=
  w.refWidth i + A.gw i c

def factor (i : Axis) (c : Cost P) : ℝ :=
  max (A.wide w i c) 0 / w.refWidth i

/-- Global volume (tacit widths incorporated and normalized). -/
def vol (c : Cost P) : ℝ := ∏ᶠ i, A.factor w i c

theorem wide_outside {i : Axis} {c : Cost P} (hc : Supported n c)
    (hi : i ∉ display n) : A.wide w i c = w.refWidth i := by
  rw [wide, A.gw_outside hc hi, add_zero]

theorem factor_outside {i : Axis} {c : Cost P} (hc : Supported n c)
    (hi : i ∉ display n) : A.factor w i c = 1 := by
  rw [factor, A.wide_outside w hc hi, max_eq_left (w.pos i).le, div_self (w.pos i).ne']

theorem vol_display {c : Cost P} (hc : Supported n c) :
    A.vol w c = ∏ i ∈ display n, A.factor w i c :=
  finprod_eq_prod_of_mulSupport_subset _ (fun _ h => by
    by_contra hi
    exact h (A.factor_outside w hc hi))

theorem vol_axes {c : Cost P} (hc : Supported n c) :
    A.vol w c = ∏ i : Axes n, A.factor w (ax n i) c := by
  rw [A.vol_display w hc, display, Finset.prod_map]

end Chart
end OAI.NumberTheory.Langlands.BlochKato.TP.Pad

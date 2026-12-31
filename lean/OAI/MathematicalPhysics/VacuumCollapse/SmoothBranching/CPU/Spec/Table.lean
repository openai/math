module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CodeTune
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor

/-!
# Spectral normal form

Channel indices of a terminal count complex displacement components and monomials
in three transverse variables through a fixed order. A wire carries one table of
spectral operations, from four terminals to one. `play` applies this table.

This format implements Cm4. We use it even for large layouts. For example,
regardless of chain length, we aggregate all late masks into a *single*
temporal multiplier at each index of the table.

This file also fixes the notion of the leading mask shape, depending only on the
aperture. It will be specified by oscillatory integrals. See Co2–3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param Code EAlg
open scoped ContDiff

abbrev Chan := SymIx × Multiset (Fin 3)
abbrev Input := Fin 4 → Chan
abbrev Signal := Chan → Spec1
abbrev Table := Chan → Input → Powers → Mask

@[upar_def]
def order : Hy ℕ := giant 1201

def channels : Hy (Finset Chan) := Finset.univ ×ˢ Taylor.through (Fin 3) order

def inputs : Hy (Finset Input) := Fintype.piFinset (fun _ => channels)

@[simp] lemma mem_channels [UIdx] (c : Chan) : c ∈ channels ↔ c.2.card ≤ order := by
  simp [channels, Taylor.mem_through]

@[simp] lemma mem_inputs [UIdx] (c : Input) : c ∈ inputs ↔ ∀ i, c i ∈ channels := by
  simp only [inputs, Fintype.mem_piFinset]

/-- Spectral table evaluation. -/
def play : Hy (Frame → Table → (Fin 4 → Signal) → Signal) :=
  fun F m f c => ∑ i ∈ inputs, ∑ p ∈ powers order, F.term p (m c i p) fun j => f j (i j)

/-- Componentwise bounds (like `Band`, always applied to internal representatives). -/
def SignalOK [Scale] (a : Hy ℝ) (f : Hy Signal) : Prop :=
  ∀ c : Hy Chan, Ev (c ∈ channels) → Band a (f c)

/-- Mask class with order `k` for every coefficient. -/
def TableOK [Scale] (k : Hy ℕ) (a : Hy ℝ) (m : Hy Table) : Prop :=
  ∀ (c : Hy Chan), Ev (c ∈ channels) →
    ∀ (i : Hy Input), Ev (i ∈ inputs) →
    ∀ (p : Hy Powers), Ev (p ∈ powers order) →
    Shell k a (m c i p)

/-! ## Leading masks -/

class Shapes where
  shape : Hy (Aperture → Mask)
  /-- Ratio of dark first moment to clear value (Co3). -/
  ratio : Hy ℂ
export Shapes (shape ratio)

class ShapesOK [Shapes] : Prop where
  std_shape : Std 1231 shape
  std_ratio : Std 1231 ratio
  ratio_ne : Ev (ratio ≠ 0)
  fits : Ev (∀ ap, Fit (2 * apM ap) (shape ap))
  inside : Ev (∀ ap, (shape ap).1 0 = 1)
  outside : Ev (∀ ap, (shape ap).2 0 ≠ 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

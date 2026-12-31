module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Outcomes
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two

/-- Smoothness of determinant. -/
public theorem smooth_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n} :
    ContDiff ℝ n (ContinuousLinearMap.det : (E →L[ℝ] E) → ℝ) := by
  let b := Module.finBasis ℝ E
  let d : ContinuousMultilinearMap ℝ (fun _ : Fin (Module.finrank ℝ E) => E) ℝ :=
    ⟨b.det.toMultilinearMap, b.continuous_toMatrix.matrix_det⟩
  have eq : (ContinuousLinearMap.det : (E →L[ℝ] E) → ℝ) =
      d ∘ (fun g i => g (b i)) := by
    funext g
    change _ = b.det (g.toLinearMap ∘ b)
    rw [b.det_comp, b.det_self, mul_one]
  rw [eq]
  exact d.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id.clm_apply contDiff_const)

@[expose] public section
namespace Density

open Filter
open scoped Topology ContDiff

/-! ## Split coordinates -/

namespace Half

abbrev rep (d : ℕ) : Center.Rep :=
  d.casesOn ⟨ℝ⟩ fun d =>
  d.casesOn ⟨ℝ⟩ fun d =>
  d.casesOn ⟨ℝ⟩ fun _ => ⟨Pair⟩

end Half

/-- Half of center (stable or unstable variables), in dimensions 2 or 3. -/
abbrev Half (d : ℕ) := (Half.rep d).carrier

abbrev SplitCoord (d : ℕ) := Half d × Half d

/-- Linear axes (to use for alignment with stable and unstable directions). -/
abbrev Axes (d : ℕ) := SplitCoord d ≃L[ℝ] Center d

/-- Respect the reflection splitting. -/
def Aligned : (d : ℕ) → Axes d → Prop
  | 3 => fun M => ∃ E N : Pair ≃L[ℝ] Pair, ∀ s u : Pair,
      M (s, u) = (E (s.1, u.1), N (s.2, u.2))
  | _ => fun _ => True

def Planar : (d : ℕ) → Center d → Prop
  | 3 => fun x => x.2 = 0
  | _ => fun _ => True

/-! ## Probe data -/

/-- A device for detecting spin variations by long hyperbolic dwells. Coordinates
`(s, u) : SplitCoord d` at the saddle, related linearly to displacement from
`center j` (depending on spin `j`). Boundary-value maps with `n` steps:
given incoming `s` and outgoing `u`, return outgoing stable and incoming unstable values. -/
structure Probe (d : ℕ) where
  center : ℝ → Center d
  axes : Axes d
  stable : ℝ × Half d → Half d
  unstable : ℝ × Half d → Half d
  ends : ℕ → ℝ × SplitCoord d → SplitCoord d

namespace Probe

variable {d : ℕ} (P : Probe d)

def chart (j : ℝ) (x : SplitCoord d) : Center d :=
  P.center j + P.axes x

def entry (n : ℕ) (z : ℝ × SplitCoord d) : Center d :=
  P.chart z.1 (z.2.1, (P.ends n z).2)

def exit (n : ℕ) (z : ℝ × SplitCoord d) : Center d :=
  P.chart z.1 ((P.ends n z).1, z.2.2)

/-- End-to-end unstable block (backwards). -/
def across (n : ℕ) (z : ℝ × SplitCoord d) : Half d →L[ℝ] Half d :=
  fderiv ℝ (fun u => (P.ends n (z.1, z.2.1, u)).2) z.2.2

abbrev Actual (T : Setup) (F : ℝ → Cross d) (l : Filter (ℝ × Port d)) : Prop :=
  Cross.Realizes T.main T.main (fun _ => T.m) (fun _ => T.h) id 1 F l

/-- Locally near `z`, the entry and exit centers are related
by a (limiting) crossed passage at zero bindings. -/
def Runs (T : Setup) (n : ℕ) (z : ℝ × SplitCoord d) : Prop :=
  ∃ (F : ℝ → Cross d) (Fk : ℕ → ℝ → Cross d),
    (∀ᶠ t in 𝓝 z, (F t.1 (P.entry n t, 0)).1 = P.exit n t) ∧
    CConv ∞ atTop (z.1, P.entry n z, 0) (fun k t => Fk k t.1 t.2) (fun t => F t.1 t.2) ∧
    ∃ s ∈ 𝓝 (z.1, P.entry n z, 0), ∀ᶠ k in atTop, Actual T (Fk k) (𝓝ˢ s)

/-- Probe guarantees at spin `j₀`, including a limit for normalized log-volume
transmission and its derivatives. -/
structure Good (T : Setup) (j₀ : ℝ) : Prop where
  smooth_center : ∀ᶠ j in 𝓝 j₀, ContDiffAt ℝ ∞ P.center j
  planar : Planar d (P.center j₀)
  inside : ‖P.center j₀‖ < T.r
  aligned : Aligned d P.axes
  stable_smooth : ∀ᶠ z in 𝓝 (j₀, 0), ContDiffAt ℝ ∞ P.stable z
  unstable_smooth : ∀ᶠ z in 𝓝 (j₀, 0), ContDiffAt ℝ ∞ P.unstable z
  stable_zero : P.stable (j₀, 0) = 0
  unstable_zero : P.unstable (j₀, 0) = 0
  stable_tangent : HasFDerivAt (fun s => P.stable (j₀, s)) (0 : Half d →L[ℝ] Half d) 0
  unstable_tangent : HasFDerivAt (fun u => P.unstable (j₀, u)) (0 : Half d →L[ℝ] Half d) 0
  conv : CConv ∞ atTop (j₀, 0) P.ends
    (fun z => (P.unstable (z.1, z.2.2), P.stable (z.1, z.2.1)))
  det_pos : ∀ᶠ z in 𝓝 (j₀, 0), ∀ n, 0 < (P.across n z).det
  rate : ∃ f : ℝ → ℝ, deriv f j₀ < 0 ∧
    CConv 1 atTop (j₀, 0)
      (fun n z => Real.log (P.across n z).det / n) (fun z => f z.1)
  runs : ∀ᶠ z in 𝓝 (j₀, 0), ∀ n : ℕ, 0 < n → P.Runs T n z

end Probe

/-- Probe construction for the parameter detection argument. -/
def ProbeSpec : Prop :=
  ∀ T : Setup, T.Good → Saddle T → ∀ᶠ j in 𝓝 (T.spin 1),
    ∀ d : ℕ, d = 2 ∨ d = 3 → ∃ P : Probe d, P.Good T j

end Density
end
end OAI.MathematicalPhysics.NewtonianGravity.Two

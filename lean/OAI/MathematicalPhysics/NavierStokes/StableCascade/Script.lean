module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketWritingSolver
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Album
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstructionPayload
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Exhibit

/-!
# Reading the memory

At activation of the Main chamber (IV §GM.h5). Between the writing
and preparation devices there is a mask-and-coefficients specification
(`Script`). We ask for impulse samples at live sites matching an affine
function of a cue `z`. More precisely we use a localized lift
M of the vorticity — like a velocity but without divergence constraint —
and read means over cubes.

The reading condition has slack and isn't meant to identify z uniquely.
We use price balls around fields and cues in stating it. Thus the predicate
on the sharp objects is stable on these balls, a convenience when varying the wake, or
when computing responses at both actual and requested cues.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open Set _root_.MeasureTheory Analysis.AsymptoticField MemoryGeometry
open scoped FastCol FastVector

namespace PacketWriting.Spec

variable {d : Dim}

/-- Affine sample; `a` is a homogenizing coordinate. -/
def target (s : PacketWriting.Spec d) (a : ℝ) (z : d.Z → ℝ) :
    (b : Station) → d.Raw b → R3
  | .ord, i => a • s.sample _ i + ∑ j, z j • s.cue i j
  | .spec, i => a • s.sample _ i

/-- Support screen used within one period. -/
def zone (s : PacketWriting.Spec d) (x : Root) : Set R3 :=
  {y | y ∈ LayerGeneration.cube 0 x.L → ∃ b, ∃ j : d.Raw b, s.live b j = true ∧
    ∀ k, |y k - x.raw (d := d) j k| < 0.49 * x.mesh b}

end PacketWriting.Spec

namespace Activation

namespace R

variable {d : Dim}

abbrev cube (x : Root) (b : Station) (j : d.Raw b) :=
  LayerGeneration.cube (x.raw (d := d) j) (x.mesh b)

/-- Reading at one scale with charge C; quiet off-site is a separate issue. -/
structure Reads (x : Root) (s : PacketWriting.Spec d) (a : ℝ) (z : d.Z → ℝ)
    (M : R3 → R3) (C : ℝ) : Prop where
  jet : JetBoundOn memoryOrder 1 1 M univ (C * x.high 924.5)
  size (b : Station) (j : d.Raw b) (hj : s.live b j = true)
      (y : R3) (hy : y ∈ cube x b j) :
    max ‖M y‖ (x.h (x.E b) * ‖curl M y‖) ≤ C * ((x.E b) ^ 121 * x.strength b)
  mean (b : Station) (j : d.Raw b) (hj : s.live b j = true) :
    ‖(x.strength b * x.mesh b ^ 3)⁻¹ • (∫ y in cube x b j, M y) - s.target a z b j‖ ≤
      C * x.E b ^ (-0.004 : ℝ)

abbrev Cue [Width] (i : ℕ) := (Width.panel i).Z → ℝ

end R

/-- The fixed program requested of the writer. -/
class Script [Width] where
  spec (i : ℕ) : PacketWriting.Spec (Width.table i)

variable [Scale] [p : Params] [Width] [Screens] [Script]

class Script.Credited : Prop where
  zone (i : ℕ) : Screens.zone i = (spec i).zone (Root.system i)
  ok : Ev i, (spec i).Ok (Root.system i)

/-- Also called `Brush.Cue.X`. -/
abbrev Cue := DCol R.Cue

/-- Writing tolerance on cue. -/
abbrev cueTol : ℝ := Real.exp (-Expo.memOrd * 0.1)

/-- Writing tolerance on wake. -/
abbrev wakeTol : ℝ := Real.exp (-Expo.visc * p.B 924)

/-- Homogenized reading in the asymptotic model. -/
def Assay (a : ℝ) (z : Cue) (M : Wake.X) : Prop :=
  ∃ z₁ : Cue, ∃ M₁ : Wake.X, ‖z - z₁‖ ≤ cueTol ∧ ‖M - M₁‖ ≤ wakeTol ∧
    ∃ z₀ M₀, Represents z₀ z₁ ∧ Represents M₀ M₁ ∧
      Ev i, R.Reads (Root.system i) (Script.spec i) a (z₀ i) (M₀ i) 1

variable {a : ℝ} {z z' : Cue} {M M' : Wake.X} {z₀ : ∀ i, R.Cue i} {M₀ : ∀ i, R.Mesh i}

lemma Assay.of_represents (hz : Represents z₀ z) (hm : Represents M₀ M)
    (h : Ev i, R.Reads (Root.system i) (Script.spec i) a (z₀ i) (M₀ i) 1) :
    Assay a z M :=
  ⟨_, _, by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le,
    by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le, _, _, hz, hm, h⟩

lemma Assay.mono (h : Assay a z M) (hz : ‖z' - z‖ ≤ cueTol) (hm : ‖M' - M‖ ≤ wakeTol) :
    Assay a z' M' := by
  obtain ⟨z₁, M₁, hz₁, hm₁, h'⟩ := h
  exact ⟨_, _, um_trans hz hz₁, um_trans hm hm₁, h'⟩

lemma Assay.recue (h : Assay a z M) (hz : ‖z' - z‖ ≤ cueTol) : Assay a z' M :=
  h.mono hz (by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le)

lemma Assay.rewake (h : Assay a z M) (hm : ‖M' - M‖ ≤ wakeTol) : Assay a z M' :=
  h.mono (by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le) hm

/-- Reading at the base point. -/
abbrev Awake := Assay 1

/-- Reading for a variation (linear sample law). -/
abbrev Dose := Assay 0

end Activation
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes

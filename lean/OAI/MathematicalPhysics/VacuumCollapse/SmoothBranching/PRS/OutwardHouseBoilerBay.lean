module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Pan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Coast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransport

/-!
# Outward chamber damping certificate

Heat measures negative exponential growth at half-order, on the closed
disk (through every subinterval). Frequency control is a separate input.
Both are used on rougher, newly focused waves via a continuity argument.

Start with a continuous path of sufficiently regular metrics satisfying
the geometric requirements. For damping choose a sufficiently large
continuous amplitude. We get uniform heat exponent and also a uniform
toll: above this even low modes on the two auxiliary equations do not grow
fast enough to register. We can prepare the growing-emission weights
**before** solving at any of the new stations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg WJ Set Filter House Ultra Storm
open Render (VField)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Boiler

def step (k : ℕ) : ℝ := 1 / (k + 0.5 : ℝ)

structure BaseHyp (k p : ℕ) (g : Fabric) : Prop extends Surface p g where
  cd : IsCd k g
  inward (b y) : rad (sp y) ∈ Icc 0.115 0.138 →
    (Cone.ofSlice (gout b g y)).temporal (-(tx 0 (sp y)))
  freq (b) : Damping.Freq (step k) (gout b g) Damping.coreI

def Heat {I : Type} [Fintype I] [DecidableEq I]
    (L : V 4 → LC I ℝ) (v C : ℝ) : Prop :=
  ∀ s t e, s ≤ t → Bichar.Through (LC.met L) (sp ⁻¹' Damping.coreI) s e t →
    ‖LC.transportHalf L s e t‖ ≤ C * Real.exp (v * (t - s))

def Low {I : Type} [Fintype I] (P : ℝ) (L : V 4 → LC I ℝ) (β : ℝ) : Prop :=
  (mach (Ground.curry L) .off).Zero (fshop 0.12) P 32 β

/-- Input conditions for feedback stabilization of the auxiliary equation. -/
structure Prepared {I : Type} [Fintype I] [DecidableEq I]
    (P : ℝ) (L : Ground (LC I ℝ)) : Prop where
  coast : Coast false 0.13 P L
  flux : Ha.Efflux (mach L .off).g (-1) (Icc 0.115 0.13)
  cold (j) : j ∈ Icc (1 : ℝ) 40 → Icicle false 0.13 P L j 0

structure BayL (k p : ℕ) (g : Fabric) (d : VField) (β : ℝ) : Prop extends BaseHyp k p g where
  echoD : Echo p d
  cdD : IsCd k d
  one : 1 ≤ β
  heatP (b) : ∃ C, Heat (Pof b g d) (-1) C
  heatC (b) : ∃ C, Heat (Cof b g d) (-1) C
  heatX (b) : ∃ C, Heat (Xof b g d) (-1) C
  lowC (b) : Low (shift p) (Cof b g d) β
  lowX (b) : Low (shift p) (Xof b g d) β
  prepared (b) : Prepared (shift p) (Ground.curry (Cof b g d))

variable {k k' p : ℕ} {g : Fabric} {d : VField} {β : ℝ}

lemma step_anti : Antitone step := by
  intro m n h
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)

lemma BaseHyp.mono (h : BaseHyp k p g) (hk : k' ≤ k) : BaseHyp k' p g :=
  { h with
    cd := ⟨h.cd.at_zero, fun hx => (h.cd.contDiffAt hx).of_le (by exact_mod_cast hk)⟩
    freq := fun b => (h.freq b).mono (step_anti hk) }

lemma BayL.mono (h : BayL k p g d β) (hk : k' ≤ k) : BayL k' p g d β :=
  { h with
    toBaseHyp := h.toBaseHyp.mono hk
    cdD := ⟨h.cdD.at_zero, fun hx => (h.cdD.contDiffAt hx).of_le (by exact_mod_cast hk)⟩ }

lemma BayL.sample (h : BayL k p g d β) : Sample k p g d :=
  ⟨h.toSurface, h.echoD, h.cd, h.cdD⟩

class BayAPI : Prop where
  prepare {k p : ℕ} (hk : 400000 ≤ k) (g : unitInterval → Fabric)
      (hg : ∀ t, BaseHyp k p (g t))
      (hc : ∀ t, (cdGauge k).Tendsto g (𝓝 t) (g t))
      (ha : ∀ α : unitInterval → ℝ, Continuous α →
        let d := fun t => amp (g t) (α t)
        ∀ t, Echo p (d t) ∧ IsCd k (d t) ∧ (cdGauge k).Tendsto d (𝓝 t) (d t)) :
    ∃ A : ℝ, ∀ α : unitInterval → ℝ, Continuous α → (∀ t, A ≤ α t) →
      ∃ β ≥ (1 : ℝ), ∀ t, BayL k p (g t) (amp (g t) (α t)) β

end Boiler

def House.Desk.Stock (D : Desk) : Prop :=
  ∀ k, Ev (Boiler.BayL k D.p D.raw D.dRaw D.toll)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

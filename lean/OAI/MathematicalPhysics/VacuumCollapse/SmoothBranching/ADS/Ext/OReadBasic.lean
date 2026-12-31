module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid.Scope

/-!
# Rendering optical averaging

For realizing an actual exterior in the end, we provide a renderer of the
optical algorithm – a single operation on the real counterparts of the
data, correct even at multiple admissible zooms. This parallels the vacuum
renderer; one main goal is to use these two serious calculations together
to render the observations in ADS (exterior construction).

We work directly on real spaces in the renderer; RenderCost and derivative
and mean renderers are shared with the vacuum part. As there, the potentially
infinite iteration is also rendered: the convergence rate available *is*
good enough for that.

`ReadTheory` below specifies the correctness theorem. It also includes a
device renderer, using our scope primitives (Fourier multipliers).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

namespace Avg

/-- Real-space counterpart of the parameters of one step. -/
structure DeviceR (i : Type) where
  χ : OHR
  M : Fin 4 → Fin 4 → OHR
  J : OPR i → OPR i

section

variable {σ i : Type}

def traceR (M : Fin 4 → Fin 4 → OHR) (s : ℝ) (f : OHR) : OHR :=
  fun z => (8 : ℂ)⁻¹ * ∑ j, ∑ l, M j l z *
    Render.difZ s (fun y => Render.difZ s f y (0, Pi.single l 1)) z (0, Pi.single j 1)

def brR (s : ℝ) (f g : OPR i) : OPR i :=
  fun (θ, z) => ∑ j : Fin 4, (
    Render.difZ s (freeze f θ) z (0, Pi.single j 1) *
      Render.difZ s (freeze g θ) z (Pi.single j 1, 0) -
    Render.difZ s (freeze f θ) z (Pi.single j 1, 0) *
      Render.difZ s (freeze g θ) z (0, Pi.single j 1))

variable [Finite i] [Finite σ]

def meanSR (H : Series σ (OPR i)) : Series σ OHR :=
  H.map Clock.meanR

def oscSR (H : Series σ (OPR i)) : Series σ (OPR i) :=
  H.map Clock.oscR

def brSR (s : ℝ) (H G : Series σ (OPR i)) : Series σ (OPR i) :=
  ⟨fun n => ∑ e ∈ n.split, brR s (H e.1) (G e.2)⟩

def fluxR (s : ℝ) (H : Series σ (OPR i)) (G : ℕ → Series σ (OPR i)) (ℓ : ℕ) :
    Series σ OHR :=
  ((ℓ : ℂ) + 1)⁻¹ • meanSR (brSR s (oscSR H) (diff G ℓ))

def gainR (s : ℝ) (H : Series σ (OPR i)) (G : ℕ → Series σ (OPR i)) : Series σ OHR :=
  ⟨fun n => ∑ ℓ ∈ Finset.range n.size, fluxR s H G ℓ n⟩

namespace DeviceR

variable (r : DeviceR i)

def fault (s : ℝ) (H : Series σ (OPR i)) (G : ℕ → Series σ (OPR i)) (ℓ : ℕ) :
    Series σ (OPR i) :=
  brSR s ((meanSR H).map inert) (G ℓ) +
    (∑ j ∈ Finset.range ℓ, brSR s ((fluxR s H G j).map inert) (G (ℓ - 1 - j))) +
    ((if ℓ = 0 then oscSR H else 0) + oscSR (brSR s (oscSR H) (diff G ℓ))).map
      (fun f => inert r.χ * f)

def result (s : ℝ) (H : Series σ (OPR i)) (G : ℕ → Series σ (OPR i)) : Series σ OHR :=
  (1 - (gainR s H G).map (traceR r.M s)) * (meanSR H + gainR s H G)

def update (s : ℝ) (H : Series σ (OPR i)) (G : ℕ → Series σ (OPR i)) (ℓ : ℕ) :
    Series σ (OPR i) :=
  G ℓ - (r.fault s H G ℓ).map r.J

@[no_expose] def trial (s : ℝ) (H : Series σ (OPR i)) (k : ℕ) : ℕ → Series σ (OPR i) :=
  (r.update s H)^[k] 0

theorem trial_zero (s : ℝ) (H : Series σ (OPR i)) :
    r.trial s H 0 = 0 := by
  unfold trial; exact Function.iterate_zero_apply _ _

theorem trial_succ (s : ℝ) (H : Series σ (OPR i)) (k : ℕ) :
    r.trial s H (k + 1) = r.update s H (r.trial s H k) :=
  Function.iterate_succ_apply' _ _ _

def gen (c : RenderCost) (H : Series σ (OPR i)) (ℓ : ℕ) : Series σ (OPR i) :=
  ⟨fun n x => c.limit (10^10 * n.size) (fun k => r.trial c.scale H k ℓ n x)⟩

/-- Renderer for a single axis of optical averaging. -/
@[no_expose]
def turn (c : RenderCost) (H : Series σ (OPR i)) : Series σ OHR :=
  r.result c.scale H (r.gen c H)

theorem turn_eq (c : RenderCost) (H : Series σ (OPR i)) :
    r.turn c H = r.result c.scale H (r.gen c H) := by unfold turn; rfl

end DeviceR

end

/-- Preparation for real-space optical averaging. -/
structure RigR {α : Type} (ι : α → Type) where
  dev (a : α) : ClocksR ι → DeviceR (ι a)

section

variable {α : Type} {ι : α → Type} {σ : Type}
  [LinearOrder α] [Finite α] [∀ a, Finite (ι a)] [Finite σ]

def focusSR (a : α) (H : Series σ (GOR ι)) (θ : ClocksR ι) : Series σ (OPR (ι a)) :=
  ⟨fun n => Clocks.focusR a (H n) θ⟩

def RigR.step (r : RigR ι) (c : RenderCost) (a : α) (H : Series σ (GOR ι)) :
    Series σ (GOR ι) :=
  ⟨fun n (θ, z) => (r.dev a θ).turn c (focusSR a H θ) n z⟩

/-- Renderer of the Hamiltonian at a cut. -/
def RigR.cut (r : RigR ι) (c : RenderCost) (H : Series σ (GOR ι)) (s : Set α) :
    Series σ (GOR ι) :=
  Clocks.fold (r.step c) s H

end

/-! ## Correctness -/

section

variable [Zoom]

/-- A device has been rendered correctly, in particular `J` on the
admitted profiles. -/
structure Device.Runs {i : Type} [Finite i] (d : Device i) (B : Guard i)
    (Ω : Port) (r : Hy (DeviceR i)) : Prop where
  χ : ModelsOn d.χ r.χ Ω
  M (j l : Fin 4) : ModelsOn (d.M j l) (r.M j l) Ω
  J {f : OP i} {g : Hy (OPR i)} : B.Admit Ω f → ModelsOn f g (over Ω) →
    ModelsOn (d.J f) (r.J g) (over Ω)

/-- The devices for every axis have been rendered correctly. -/
def Rig.Runs {α : Type} {ι : α → Type} [Finite α] [∀ a, Finite (ι a)]
    (L : Rig ι) (B : Guards ι) (Ω : Port) (r : Hy (RigR ι)) : Prop :=
  ∀ (a : α) ⦃θ : Clocks ι⦄ ⦃Θ : Hy (ClocksR ι)⦄, Reads θ Θ →
    (L.dev a θ).Runs (B a θ) Ω (r.dev a Θ)

end

end Avg

/-- Device renderer for the multiplier device. -/
def Lucid.Scope.deviceR {i : Type} [Finite i] (scale : ℝ) (R : ClockR i → OHR)
    (χ : OHR) (M : Fin 4 → Fin 4 → OHR) : Avg.DeviceR i where
  χ := χ
  M := M
  J f := Clock.paintR scale (R * Clock.modeR f)

namespace Avg

open Lucid Lucid.Scope

/-- Correctness of the optical renderer. -/
class ReadTheory : Prop where

  /-- Rendering a cut through degree set `D`. Use sufficiently small
  parameters and provide (possibly very negative) prices on the inputs. -/
  renders_cut :
    ∀ [Zoom] {α : Type} {ι : α → Type} {β σ : Type}
      [Finite α] [LinearOrder α] [∀ a, Finite (ι a)] [Finite σ]
      {A : Frame β σ (Clocks ι)} {L B Q H} {b : β} {w : ℝ} {D : Set (MI σ)}
      {r : Hy (RigR ι)} {c : Hy RenderCost} {h : Hy (Series σ (GOR ι))} {s : Set α},
    A.Armed L B Q → A.Start Q H →
    A.w ≤ w → RenderCost.Clean c w A.ε →
    (L b).Runs (B b) (A.Ω b) r →
    MI.Down D → D ⊆ A.degrees →
    (∀ n ∈ D, n ≠ 0 → Raw.Above (A.Ω b) (((10 : ℝ)^6 - n.size * 10^9) * w) (H b n)) →
    Series.RendersOn D (H b) h (over (A.Ω b)) →
    IsLowerSet s →
    Series.RendersOn D ((L b).cut (H b) s) (r.cut c h s) (over (A.Ω b))

  /-- Rendering a multiplier device. -/
  runs_device :
    ∀ [Zoom] {i : Type} [Finite i] {S : Scope i} {Z Ω : Port}
      {scale : Hy ℝ} {w : ℝ}
      {R : Clock i → OH} {r : Hy (ClockR i → OHR)}
      {χ : OH} {χr : Hy OHR}
      {M : MatrixField} {Mr : Hy (Fin 4 → Fin 4 → OHR)},
    RenderCost.Scale scale w →
    (∀ k ∈ S.freq, CartInt k → Price (-w) k) →
    (∀ ⦃k⦄ ⦃n : Hy (i → ℤ)⦄, Clock.LatticeReads k n →
      ModelsOn (R k) (r (Clock.freqR n)) Ω) →
    ModelsOn χ χr Ω →
    (∀ j l, ModelsOn (M j l) (Mr j l) Ω) →
    (device R χ M).Runs (S.guardOn Z Ω) Ω (deviceR scale r χr Mr)

end Avg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoreActive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.InnerPressureAndFaces
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReadoutAndReference
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Wake
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReleaseEquationsAndTrialScenes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalOperators
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DerivativeRateCalculusForPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingularBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Packet ElasticDrive Ride
open scoped FastPack

variable [Scale]

namespace Template

variable [Vacuum] [Reference]

/-- Fixed area increment template, a packet on the y-slab. -/
def staticY : Block → Ypk
  | .inner => liftY origin.diY
  | .core => origin.dY .core
  | .spin => origin.dY .spin
  | .cap | .reserve | .outer => 0

/-- Fixed pressure increment template (in reduced variables). -/
def staticP : Block → Ypk
  | .inner => liftY origin.bore
  | .core => origin.p .core
  | .spin => origin.p .spin
  | .cap | .reserve | .outer => 0

end Template

/-! ## Sharp bounds under vertical transformations -/

namespace Vert

variable {u : Qpkt → Qpkt} {f : Qpkt} {cost : Cost}

private theorem beam_patch {z} (h : Vert u) (k : WOver f pWeight (ZPatch z) cost) :
    WOver (u f) pWeight (ZPatch z) cost := by
  intro y hy hs
  refine h.wAt hy fun x hx ht hz => ?_
  rw [pWeight, ← ht, ← hz]
  exact k x hx (show ZNear .narrow z (Frame.z x) from hz.symm ▸ hs)

private theorem pressure {μ} (h : Vert u) (k : PressBounds μ f) :
    PressBounds μ (u f) where
  bound z := h.beam_patch (k.bound z)
  out z hz := h.beam_patch (k.out z hz)
  up z hz := h.beam_patch (k.up z hz)

private theorem area (h : Vert u) (k : AreaBounds f) :
    AreaBounds (u f) where
  bound z := h.beam_patch (k.bound z)
  out z hz := h.beam_patch (k.out z hz)
  up z hz := h.beam_patch (k.up z hz)
  up_tt z hz := by rw [← h.dt, ← h.dt]; exact h.beam_patch (k.up_tt z hz)
  up_zt z hz := by rw [← h.dt, ← h.dz]; exact h.beam_patch (k.up_zt z hz)
  up_zz z hz := by rw [← h.dz, ← h.dz]; exact h.beam_patch (k.up_zz z hz)

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Frame Y]
  {a : Tile X} {b : Tile Y}

theorem null {u : Packet a → Packet b} {f : Packet a} {S}
    (h : Vert u) (k : Agree (Column S) f 0) : Agree (Column S) (u f) 0 := by
  intro i y hy hs
  change _ = (0 : 𝓒)
  rw [← norm_le_zero_iff]
  exact h.point f hy fun x hx _ hz =>
    norm_le_zero_iff.mpr (k i x hx (show Frame.z x ∈ S from hz.symm ▸ hs))

end Vert

namespace Template

def viewQ (u : Ypk → Ypk) (f : Qpkt) : Qpkt := liftQ (u (dipQ 0 f))

theorem view {u} (h : Vert u) : Vert (viewQ u) :=
  vert_liftQ.comp (h.comp (vert_dipQ 0))

theorem view_lift (u : Ypk → Ypk) (f : Ypk) :
    viewQ u (liftQ f) = liftQ (u f) := by rw [viewQ, dipQ_liftQ]

/-! ## Sharp face bounds via slicing -/

abbrev fee := ‖A‖ * ‖D‖ ^ 180

abbrev outside := {z : 𝓡 | ‖emissionTimescale‖ < ‖z‖}

/-- Sharp estimates on the area and pressure increments. We'll have these
for core and spin; we want them simultaneously for our whole template. -/
structure Face (a p : Ypk) : Prop where
  areaSmall : BoreBounds.Small .narrow a
  pressureSmall : BoreBounds.Small .narrow p
  decay (z) : WOver p tWeight (ZPatch z) (.const (fee * zGain z))
  aRate : a.YRate
  pRate : p.YRate
  aShort : Agree (Column outside) a 0
  pShort : Agree (Column outside) p 0
  area : AreaBounds (liftQ a)
  pressure : PressBounds false (liftQ p)

private theorem Face.slice {a p u} (k : Face a p) (h : Vert u)
    (hy : ∀ f, Ypk.YRate (u f)) : Face (u a) (u p) where
  areaSmall := ⟨h.good k.areaSmall.good, h.wOver k.areaSmall.bound⟩
  pressureSmall := ⟨h.good k.pressureSmall.good, h.wOver k.pressureSmall.bound⟩
  decay z := h.wPatch (k.decay z)
  aRate := hy _
  pRate := hy _
  aShort := h.null k.aShort
  pShort := h.null k.pShort
  area := by rw [← view_lift]; exact (view h).area k.area
  pressure := by rw [← view_lift]; exact (view h).pressure k.pressure

section Curtain
variable [Capacity] [Vacuum] [Elastic] [DirectMap] [Rectification.Solver] [Demand] [Reference]
  [ReferenceLaw]

omit [Vacuum] in
private theorem leftY : dipY 0 (origin.dY .core) = origin.diY := by
  rw [State.dY, State.diY, ReferenceLaw.feed]
  change dipY 0 (0 - (liftY _ + (liftY _ - priY _))) = 0 - _
  rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_zero,
    ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub,
    dipY_liftY, dipY_liftY, dipY_zero_priY, sub_zero, add_comm]
  rfl

private theorem leftP : dipY 0 (origin.p .core) = origin.bore := by
  rw [State.p, ReferenceLaw.feed]
  change dipY 0 (0 + liftY _ + priY _) = _
  rw [zero_add, ContinuousLinearMap.map_add, dipY_liftY, dipY_zero_priY, add_zero]

variable [ElasticDrive.Base] [GratingSpectrum] [Solver] [ActiveCore] [ElasticLaw] [BoreLaw]

theorem curtain (b) : Face (staticY b) (staticP b) := by
  have bank (j) : Face (origin.dY j) (origin.p j) := by
    have core := ReferenceLaw.core
    have k := core.trial.bore.face j
    have h := ActiveCore.regular core ReferenceLaw.feed j
    refine ⟨k.dY, k.p, fun z => ?_, h.dY_rate, h.p_rate, h.dY_short, h.p_short, k.area, k.press⟩
    simpa [maskGain, fee] using k.decay z
  -- Slicing includes taking both increments to zero.
  have zero : Face 0 0 := (bank .core).slice Vert.id.to_zero (fun _ => Rate.zero)
  cases b with
  | inner =>
    rw [staticY, staticP, ← leftY, ← leftP]
    exact (bank .core).slice (vert_liftY.comp (vert_dipY 0)) (fun _ => yrate_liftY _)
  | core => exact bank .core
  | spin => exact bank .spin
  | cap | reserve | outer => exact zero

end Curtain

/-! ## Comparison of trial increments to the templates -/

abbrev tolerance : ℝ := Real.exp (-1e6)

variable [Challenge]

private theorem lift_delta {f : Duo Skt} {f₀} (h : Fits (fun w => f w - f₀) tolerance) :
    Fits (fun w => liftY (f w) - liftY f₀) tolerance := by
  simpa only [ContinuousLinearMap.map_sub] using vert_liftY.fits h

variable [Reference] [AxisymmetricTransport] [Vacuum]

theorem delta {s : Duo Scene} (h : Scene.Bounds s)
    (k : Bounds (fun w => (s w).engine) tolerance)
    (b : Block) :
    Fits (fun w => (s w).dY b - staticY b) tolerance ∧
    (b ≠ .cap → Fits (fun w => (s w).dp b - staticP b) tolerance) := by
  have t : Real.exp (-1e10) ≤ tolerance := by tfast
  cases b with
  | cap =>
    simp only [staticY, sub_zero]
    exact ⟨(h.dY .cap).mono t, fun hb => (hb rfl).elim⟩
  | core => exact ⟨(k.dY .core).delta, fun _ => (k.p .core).delta⟩
  | spin => exact ⟨(k.dY .spin).delta, fun _ => (k.p .spin).delta⟩
  | inner => exact ⟨lift_delta k.diY.delta, fun _ => lift_delta k.bore.delta⟩
  | reserve =>
    simp only [staticY, staticP, sub_zero]
    exact ⟨(h.dY .reserve).mono t, fun _ => (h.dp .reserve).mono t⟩
  | outer =>
    simp only [staticY, staticP, sub_zero]
    exact ⟨(h.dY .outer).mono t, fun _ => (h.dp .outer).mono t⟩

end Template

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

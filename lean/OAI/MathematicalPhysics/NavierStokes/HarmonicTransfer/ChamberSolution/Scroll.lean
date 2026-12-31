module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Boundary
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Reel
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Index
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Column.Realize
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction

/-!
# Scrolls: terminal records before archiving

Paper II A14–17. A scroll records the interior solution (still virtual)
on the frozen rail, together with Air (total branches) on both sides and
the weight of the string tension. All are fields on tiles; thus convenient
for transferring between packet and physical calculations. Scalar readings
are used later to match stages that need not even use the same tile.

Scrolls don't record the exterior vacuum, which is assembled separately
from the launch exterior and successive jump responses.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField FiberEquations ThroughLayer
open scoped FastPack

abbrev Patch.ofStory {C A} (s : Story C A) (v : Trip A) : Patch A :=
  .mk s.film s.thread v

/-! ## Component indexing -/

namespace Patch

/-- Indexing all cell fields, including the velocity components. -/
inductive Var
  | cell (j : Story.CellVar)
  | r | z | ang

variable {A : Type} (p : Patch A)

def part : Var → A
  | .cell j => Story.cell (B := Unit) (p.1, default) j
  | .r => p.vel.r
  | .z => p.vel.z
  | .ang => p.vel.a

theorem cell_ofStory {C} (s : Story C A) (v) (j) :
    (ofStory s v).part (.cell j) = s.cell j := by
  cases j <;> rfl

theorem Var.all {P : Var → Prop} :
    (∀ j, P j) ↔ ((∀ j, P (.cell j)) ∧ P .r ∧ P .z ∧ P .ang) :=
  ⟨fun h => ⟨fun _ => h _, h _, h _, h _⟩, fun h =>
    Var.rec h.1 h.2.1 h.2.2.1 h.2.2.2⟩

end Patch

/-! ## The record and its readings -/

variable [Scale] (b : Tile Face) [CellCap b]

abbrev Scroll :=
  Story (TrigonometricField b) b.FVol × b.FVol × (Side → Air (TrigonometricField b.sky))

namespace FastScroll

fast_pair 𝓡 (Story (TrigonometricField b) b.FVol)
fast_pair 𝓡 (Scroll b)

end FastScroll

open scoped FastScroll

namespace Scroll

abbrev page := FiberEquations.fld b Face.et Face.ex Face.ea
abbrev column := Column.fld b Face.et Face.ex Face.ea

variable {b}
variable (p : Scroll b)

abbrev story := p.1
abbrev coeff := p.2.1
abbrev air := p.2.2

def readAir (i : Side) (n : Node) (h : 𝓡) : Air 𝓒 :=
  (p.air i).via fun f => f (n, h)

variable [EmissionCurve]

def velocity : Trip b.FVol :=
  (page b).velocity (EmissionCurve.surface b) p.story.film

/-- Pack the entries of a patch before reading it. -/
abbrev panel := Patch.ofStory p.story p.velocity

def cell (u : Block) (i : Strip) (s : Site) : Patch 𝓡 :=
  p.panel.via fun f => cre (f u i s)

abbrev drift (u : Block) (i : Strip) (y t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  (p.cell u i (.ofVec t y x)).drift

/-- One-step periodicity in both variables; real. -/
structure Poised (f : TrigonometricField b.qSlab) : Prop where
  real : star f = f
  periodic : f.ZPeriodic EmissionCurve.per
  angular : f.Periodic (((0, 2 * cpi), 0), 0)

/-- Interior-stage identities needed for archiving. The readAir
values will be separately matched to exterior data. -/
structure Sound [Params] [Skyline] (σ : 𝓡) : Prop where
  laws : (page b).Laws b.dom (EmissionCurve.surface b) p.coeff p.story
  traces (s : Side) :
    (column b).Traces (page b) b.dom (EmissionCurve.surface b) (p.story.rim s) (p.air s)
  poised : Storywise (fun _ => True) (fun f => ∀ u i, Poised (f u i)) p.story
  realAir (i) : Airwise (fun f => star f = f) (p.air i)
  height : ‖p.story.film.h‖ < ‖EmissionCurve.width‖
  rim (s : Side) : ‖(p.story.rim s).h‖ < Column.reach
  coefficient (u i) {s} : s ∈ b.qSlab.dom →
    p.coeff u i s = ↑(weight (terminalCoeff σ) u i s)
  quiet (u i) {s : Site} : s ∈ b.qSlab.dom →
    s.q ∈ qBand.rims → p.story.film.w u i s = 0
  marker (u i) {s : Site} : s ∈ b.qSlab.dom →
    Skyline.night u i s.q = 1 → Skyline.gamma u i s.q = 0 → p.story.film.w u i s = 0
  speed : ‖p.velocity‖ ≤ scalePowerNorm 10000
  density : ‖p.story.film.m‖ ≤ scalePowerNorm 10000

variable [z : Params]

def Ferries (I : Set 𝓡) : Prop :=
  ∀ u i, ∀ y ∈ yBand.dom, qBand.Ferries I (p.drift u i y) fare

/-- Size for stages without impulse. -/
abbrev Slim := ‖p.story‖ ≤ Real.exp (z.B 190)

end Scroll

/-!
## Crude layer speed

For long flight and short stage of A16. Costs a derivative for
material transport; the budgets here are very lenient.
-/

namespace Scroll
variable {b}

theorem velocity_bound [Params] [EmissionCurve] [FarApart]
    [EmissionCurve.Props] [EmissionCurve.Fits b]
    (p : Scroll b) (cap : {v | ‖v‖ ≤ scalePowerNorm (-1000)} ⊆ b.qSlab.cap)
    (small : ‖p.story‖ ≤ scalePowerNorm 1000) : ‖p.velocity‖ ≤ scalePowerNorm 10000 := by
  have field j := (p.story.norm_cell j).trans small
  -- Estimate directional derivatives by shrinking the step to fit the cap.
  have diff {f : b.FVol} (hf : ‖f‖ ≤ scalePowerNorm 1000) (a) (ha : ‖a‖ ≤ 1) :
      ‖stripMap (TrigonometricField.pd a) f‖ ≤ scalePowerNorm 2000 := by
    have hs : ‖(ns 1000)⁻¹ • a‖ ≤ scalePowerNorm (-1000) := by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans (by tfast)
    refine norm_le_of_strip fun B i => ?_
    rw [stripMap_apply]
    refine (TrigonometricField.pd_bound_of_cap _ (cpowN_pos _).ne' (cap hs) _).trans ?_
    exact (mul_le_mul_of_nonneg_left ((strip_norm_le ..).trans hf)
      (norm_nonneg _)).trans (by tfast)

  -- Material derivative of a bounded field.
  have price : scalePowerNorm 1000 * scalePowerNorm 2000 ≤ scalePowerNorm 10000 := by tfast
  have vel {f : b.FVol} (hf : ‖f‖ ≤ scalePowerNorm 1000) :
      ‖(page b).D p.story.film f‖ ≤ scalePowerNorm 10000 := by
    have adv (j) (a) (ha : ‖a‖ ≤ 1) :=
      (norm_mul_le_of_le (field j) (diff hf a ha)).trans price
    refine um_add (um_add (um_add ((diff hf _ ?_).trans (by tfast))
      (adv .u _ ?_)) (adv .v _ ?_)) (adv .w _ ?_) <;>
      simp only [Face.et, Face.ex, Face.ea, Prod.norm_def,
        norm_one, norm_zero, max_le_iff, zero_le_one, le_refl, and_self]

  -- Apply to the cylindrical coordinates.
  have h : ‖p.story.film.h‖ ≤ scalePowerNorm 1000 := field .h
  have v : ‖p.story.film.v‖ ≤ scalePowerNorm 1000 := field .v
  have lift (f) := Column.Works.page_norm_lift (column b) (p := page b) f
  have component {f g} (hf : ‖f‖ ≤ EmissionCurve.span) (hg : ‖g‖ ≤ 1) :=
    um_add ((lift _).trans (hf.trans (by tfast))) (um_mul_right h ((lift _).trans hg))
  have hr := component (EmissionCurve.norm_surface_R _) (EmissionCurve.norm_surface_nr _)
  have hz := component (EmissionCurve.norm_surface_Z _) (EmissionCurve.norm_surface_nz _)
  exact max_le (vel hr) (max_le (vel hz) ((norm_mul_le_of_le hr v).trans (by tfast)))

end Scroll

/-! ## Calibre indexed by cell components -/

abbrev floorCap (T : ℝ) : Set Site := {s | ‖s‖ ≤ scalePowerNorm (-1000) ∧ ‖s.t‖ ≤ T}

/-- Tile cap containment; time may be narrower than the spatial components. -/
theorem floor_in {τ ξ : Tile 𝓡} [CellCap ((τ.prod ξ).prod ξ)]
    {T : ℝ} (ht : {v | ‖v‖ ≤ T} ⊆ τ.cap) (hx : {v | ‖v‖ ≤ scalePowerNorm (-1000)} ⊆ ξ.cap)
    (hr : scalePowerNorm (-1000) ≤ CellCap.radius ((τ.prod ξ).prod ξ)) :
    floorCap T ⊆ ((τ.prod ξ).prod ξ).qSlab.cap := by
  rintro s ⟨hs, h⟩
  simp only [Prod.norm_def, max_le_iff] at hs
  exact ⟨⟨⟨⟨ht h, hx hs.1.1.1.2⟩, hx hs.1.1.2⟩,
    hs.1.2.trans (by tfast)⟩, hs.2.trans hr⟩

theorem norm_floor {T} (ht : T ≤ scalePowerNorm (-1000)) :
    {s | ‖s‖ ≤ T} ⊆ floorCap T := by
  intro s hs
  change ‖s‖ ≤ T at hs
  refine ⟨hs.trans ht, ?_⟩
  simp only [Prod.norm_def, max_le_iff] at hs
  exact hs.1.1.1.1

theorem floor_short {s : Segment} :
    {p | ‖p‖ ≤ scalePowerNorm (-1000)} ⊆ s.flimsy.qSlab.cap := by
  refine (norm_floor le_rfl).trans (floor_in ?_ ?_ ?_)
  · intro v hv; exact ⟨le_trans hv (by tfast)⟩
  · intro v hv; exact ⟨le_trans hv (by tfast)⟩
  · tfast

variable {b} [EmissionCurve] [z : Params]

/-- Costs for stamping. Tile cap with uniform spatial width;
tiny temporal width for everything; away from pressure we also
have wider, rate-adapted temporal width. -/
structure Scroll.Calibre (p : Scroll b) : Prop where
  floor : floorCap (Real.exp (-z.B 2000)) ⊆ b.qSlab.cap
  price (j) : ‖p.panel.part j‖ ≤ Real.exp (z.B 2000)
  light (j) : j ≠ .cell .p → ∀ u i, ∀ s ∈ b.qSlab.dom,
    JetBound (lightCap (terminalRate (Site.t s))) (p.panel.part j u i) s fare

end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes

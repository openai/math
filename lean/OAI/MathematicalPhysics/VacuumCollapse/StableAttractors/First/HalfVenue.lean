module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.HalfFrameDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfRootSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfAir -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorDensity

-- internal

/-!
# The frame at the future root

Static setting `Venue e v`: temporal metric `e` and nonzero spatial frequency `v`.
Select the future characteristic and flux-normalize the polarization (`frame`).
For algebra of the reduced symbol see `Root`.

`Spot e v`: estimates on a run when metric temporal size is controlled by
a function of bank (`InBank`), spatial frequency of magnitude exponent zero.
In particular all-order symbol estimates for the flux weight and frame.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open Root Roll Function
open scoped Accelerate
set_option synthInstance.maxSize 512 -- products of normed spaces

attribute [local instance] Run.curr

lemma Roll.Climate.banked [Run] {g : ℋ Met} (hg : Climate g) {x : ℋ (X 4)}
    (hx : Ev (x ≠ 0)) : InBank (g x) := /-impl-/ by
  obtain ⟨ht, hb⟩ := Ev.and_iff.mp ((hg.temporal.and hx).mono fun h => h.1 x h.2)
  exact ⟨ht, fun b => b ^ (0.01 : ℝ), hb⟩

namespace Beam.Path
open scoped Est

/-- Domain for the frame at the future root. -/
structure Venue (e : Mat 4) (v : X 3) : Prop where
  temp : Temporal e
  tail : v ≠ 0

namespace Venue

variable {e : Mat 4} {v : X 3} (h : Venue e v)
include h

lemma rad : 0 < Ray.radicand e 0 v := /-impl-/ (Ray.radicand_zero_pos h.temp).mpr h.tail

lemma vp : 0 < Ray.vel e 0 v 0 := /-impl-/ Ray.vel_pos h.temp h.rad

lemma fw : 0 < fluxwt e v := /-impl-/
  mul_pos (Mat.dens_pos h.temp.isMetric.det) h.vp

lemma null : Root.Char e (Ray.cov e 0 v) := /-impl-/ by
  refine ⟨h.temp, fun he => h.tail ?_, ?_⟩
  · simpa [Ray.cov] using congrArg X.tail he
  · exact (Ray.inv_bil_cov h.temp h.rad.le).trans (by simp)

lemma flux_smooth : CAt ⊤ (uncurry fluxwt) (e, v) := /-impl-/ by
  have hv := (Ray.vel_reg h.temp h.rad).chain
    (x := (e, v)) (f := fun x => (x.1, 0, x.2)) (by est)
  have hd := CAt.dens (x := (e, v)) (k := ⊤) contDiffAt_fst h.temp.isMetric.det
  exact hd.mul (CAt.Rules.apply hv)

lemma frame_smooth : CAt ⊤ (uncurry frame) (e, v) := /-impl-/ by
  have hc := (Ray.cov_reg h.temp h.rad).chain
    (x := (e, v)) (f := fun x => (x.1, 0, x.2)) (by est)
  have hp := (polar_spec.smooth h.temp h.null.tail_ne).chain (x := (e, v))
    (f := fun x => (x.1, Ray.cov x.1 0 x.2)) (contDiffAt_fst.prodMk hc)
  exact ((h.flux_smooth.sqrt h.fw.ne').inv (Real.sqrt_pos.2 h.fw).ne').smul hp

end Venue

variable [Run]

/-- Center for estimates in a root chart. -/
structure Spot (e : ℋ (Mat 4)) (v : ℋ (X 3)) : Prop extends InBank e where
  mag : N.Mag 0 v

namespace Spot
open scoped Dominance

variable {e : ℋ (Mat 4)} {v : ℋ (X 3)} (h : Spot e v)
include h

-- begin internal

private lemma adm : N.g.Adm e := ⟨h.temporal, h.cost⟩

private lemma vlo_input : N.g.Dom (1 : ℋ ℝ) ‖v‖ := by dominance only [h.mag]

-- end internal

lemma venue : Ev (Venue e v) := /-impl-/
  (h.temporal.and h.mag.2.ne_zero).mono fun hx => ⟨hx.1, hx.2⟩

lemma vlo : N.g.Dom (1 : ℋ ℝ) (Ray.vel e 0 v 0) := /-impl-/ by
  dominance only [h.adm.lo_vel v, h.mag]

lemma char : Ev (Root.Char e (Ray.cov e 0 v)) := /-impl-/ h.venue.mono Venue.null

section
variable {ι : Type} [Fintype ι] [Axes (Mat 4) ι]

lemma id_sym : N.g.Sym ⊤ (fun y => y) (e, v) 1 1 := /-impl-/
  Fresh.id (h.safe.dom.prodMk (by dominance only [h.mag]))

lemma vel_sym : N.g.Sym ⊤ (fun y => Ray.vel y.1 0 y.2) (e, v) 1 1 := /-impl-/
  (h.id_sym.fst.twin.vel h.adm h.adm h.id_sym.snd.twin h.vlo_input h.vlo_input).left

lemma cov_sym : N.g.Sym ⊤ (fun y => Ray.cov y.1 0 y.2) (e, v) 1 1 := /-impl-/
  (h.id_sym.fst.twin.cov h.adm h.adm h.id_sym.snd.twin h.vlo_input h.vlo_input).left

lemma ham_sym : N.g.Sym ⊤ (fun y => Ray.ham y.1 0 y.2) (e, v) 1 1 := /-impl-/
  (h.id_sym.fst.twin.ham h.adm h.adm h.id_sym.snd.twin h.vlo_input h.vlo_input).left

lemma flux_sym : N.g.Sym ⊤ (uncurry fluxwt) (e, v) 1 1 := /-impl-/ by
  have hs := h.safe.sym (f := Mat.dens)
    (fun e he => CAt.dens (by est : CAt ⊤ (fun y => y) e) he.isMetric.det)
  exact (Fresh.thenDo h.id_sym.fst hs).mul (h.vel_sym.apply 0)

end

section

attribute [local instance] Root.matAxes

lemma flux_pos : Ev (0 < fluxwt e v) := /-impl-/ h.venue.mono Venue.fw

lemma flux_lo : N.g.Dom (1 : ℋ ℝ) (fluxwt e v) := /-impl-/ by
  unfold fluxwt
  have hd : Ev (e.dens ^ 2 = |e.det|) := Ev.all (Mat.dens_sq _)
  have hv : N.g.Dom (1 : ℋ ℝ) e.dens := by dominance only [hd, h.det]
  simpa only [one_mul] using hv.mul h.vlo

lemma flux_mag : N.Mag 0 (fluxwt e v) := /-impl-/ by
  have h1 : N.g.Dom (fluxwt e v) 1 := h.flux_sym.val
  dominance only [h1, h.flux_lo]

lemma cov_mag : N.Mag 0 (Ray.cov e 0 v) := /-impl-/ by
  have hi : N.g.Dom (Ray.cov e 0 v) 1 := h.cov_sym.val
  have lo : Ev (‖v‖ ≤ ‖Ray.cov e 0 v‖) := by
    apply Ev.all
    intro _
    simpa [Ray.cov] using X.norm_tail_le (Ray.cov e 0 v)
  dominance only [hi, lo, h.mag]

end

variable {ι : Type} [Fintype ι] [Axes (Mat 4) ι]

lemma pol_sym :
    N.g.Sym ⊤ (fun y => pol y.1 (Ray.cov y.1 0 y.2)) (e, v) 1 1 := /-impl-/
  Fresh.thenDo (h.id_sym.fst.prodMk h.cov_sym) (h.sym_pol h.char h.cov_mag)

lemma frame_sym : N.g.Sym ⊤ (uncurry frame) (e, v) 1 1 := /-impl-/ by
  exact (Fresh.inv_sqrt h.flux_sym h.flux_mag.2 h.flux_pos).smul h.pol_sym

end Spot

end Beam.Path

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

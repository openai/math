module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotentialDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Sync
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldIntegral

/-!
# Gauges on any time span

A common gauge-integration tool, for both the through-field jump
and the simpler single-boundary case (Bulk.Final). Take the base
value from a reference potential and integrate a given rate forward
in time. Crucially, agreement with the prescribed *reduced* potential
propagates just by comparing initial values and time derivatives;
we needn't evaluate an axial inverse or commute it past this integration.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer.Span

open Analysis.AsymptoticField Set Packet ExteriorPotential
open scoped FastPack

variable [Scale] (w : Span) {p q : Sheet w.tile} {b : 𝓡} (hb : b ∈ w.tile.dom)

private def axis : Axis w.slab :=
  (Axis.base w.tile w.ordConnected
    ⟨_, fun _ h => w.bound h (le_max_left ..) (le_max_right ..)⟩
    (by rw [tile_cap]; exact fun _ hv _ ht => um_mul_left ht hv)).left zTile

/-- Time primitive from b. -/
def anti (b : 𝓡) : Sheet w.tile →L[𝓒] Sheet w.tile :=
  Pack.map (w.axis.prim b)

/-- Given a reference gauge and a rate, the gauge with the given time
derivative and agreeing with the reference at b. -/
@[expose] def gauge (b : 𝓡) (ref rate : Sheet w.tile) :=
  ref + w.anti b (rate - dt ref)

include hb

theorem anti_apply {t} (ht : t ∈ w.tile.dom) (i z) :
    w.anti b p i (t, z) = intervalIntegral b t (fun u => p i (u, z)) := by
  change w.axis.prim b (p i) (t, z) = _
  rw [w.axis.prim_apply hb _ ⟨ht, trivial⟩]
  simp [axis]

theorem ftc {t} (ht : t ∈ w.tile.dom) (i z) :
    p i (t, z) = p i (b, z) + w.anti b (dt p) i (t, z) := by
  change _ = _ + w.axis.prim b (TrigonometricField.pd w.axis.dir (p i)) (t, z)
  rw [w.axis.prim_pd hb, TrigonometricField.sub_apply,
    TrigonometricField.pull_apply _ _ (show (t, z) ∈ w.slab.dom from ⟨ht, trivial⟩)]
  simp [axis]

/-- The evolution only reads the field back to the fixed seam time:
if data on two time domains agree there and rate synchronization
holds over an interval containing the seam time, the resulting gauges
stay synchronized on that interval. -/
theorem sync_of_dt {w' : Span} {p' : Sheet w'.tile} {times : Set 𝓡}
    (hb' : b ∈ w'.tile.dom) (o : times.OrdConnected) (ht : b ∈ times)
    (init : Sync {b} p p') (h : Sync times (dt p) (dt p')) :
    Sync times p p' := by
  intro i ⟨t, z⟩ ht₁ ht₂ he
  rw [w.ftc hb ht₁.1, w'.ftc hb' ht₂.1, w.anti_apply hb ht₁.1, w'.anti_apply hb' ht₂.1]
  exact congrArg₂ _ (init _ _ ⟨hb, trivial⟩ ⟨hb', trivial⟩ rfl)
    (intervalIntegral_congr fun u hu => h i (u, z)
      ⟨w.ordConnected.uIcc_subset hb ht₁.1 hu, trivial⟩
      ⟨w'.ordConnected.uIcc_subset hb' ht₂.1 hu, trivial⟩
      (o.uIcc_subset ht he hu))

theorem eq_of_dt (init : Sync {b} p q) (h : dt p = dt q) : p = q :=
  (w.sync_of_dt hb hb ordConnected_univ trivial init (Sync.of_eq h)).eq (fun _ _ => trivial)

theorem norm_of_dt {A B : ℝ} (init : Sync {b} p q) (hq : ‖q‖ ≤ A) (ht : ‖dt p‖ ≤ B) :
    ‖p‖ ≤ max A (‖w.hi - w.lo‖ * B) :=
  Pack.norm_le fun i => TrigonometricField.norm_le fun ⟨t, z⟩ hx => by
    have hm : (b, z) ∈ w.slab.dom := ⟨hb, trivial⟩
    rw [w.ftc hb hx.1, init i _ hm hm rfl]
    have d := w.axis.norm_prim_le hb (dt p i) (fun _ h => w.norm_sub_le h hb)
    exact um_add' ((Packet.norm_at_le ..).trans hq)
      ((TrigonometricField.norm_apply_le ..).trans (d.trans
        (mul_le_mul_of_nonneg_left ((Pack.norm_apply_le ..).trans ht) (norm_nonneg _))))

variable {ref rate : Sheet w.tile}

theorem dt_gauge : dt (w.gauge b ref rate) = rate := by
  have h (p : Sheet w.tile) : dt (w.anti b p) = p :=
    Pack.ext fun _ => w.axis.pd_prim hb _
  rw [gauge, map_add, h, add_sub_cancel]

theorem start_gauge : Sync {b} (w.gauge b ref rate) ref := by
  intro i ⟨t, z⟩ _ _ (h : t = b)
  subst t
  rw [gauge, Pack.add_apply, TrigonometricField.add_apply, w.anti_apply hb hb]
  simp

theorem red_gauge (init : Sync {b} (red ref) p) (h : red rate = dt p) :
    red (w.gauge b ref rate) = p :=
  w.eq_of_dt hb ((w.start_gauge hb).red.left init)
    ((pd_red Frame.et _).trans ((congrArg red (w.dt_gauge hb)).trans h))

end HarmonicTransfer.Span

end

end OAI.MathematicalPhysics.NavierStokes

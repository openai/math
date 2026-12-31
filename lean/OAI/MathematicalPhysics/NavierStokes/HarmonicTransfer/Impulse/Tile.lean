module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Late
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketFieldsAndMoments
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Thicken

/-!
# Time tiles for the impulse

In A17, the fine changes concern times after kick through last, plus collars.
Use in terminal units the kick-to-end window with strict collars of
the same width on both sides. This gives a convenient
open tile and room to start slightly before the kick, for seamless gluing.

Use the same horizontal caps for base and layer; for vacuum operations we
will also consider the tile with base caps widened.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Impulse

open Analysis.AsymptoticField Set

variable [Scale] [p : Params]

abbrev start := Slot.term Slot.kick
abbrev width := Slot.collarWidth / ‖Slot.hStar‖

lemma width_pos : 0 < width :=
  div_pos Slot.collarWidth_pos (norm_pos_iff.mpr Slot.hStar_pos.ne')

/-- The kick-to-end interval in slot time, with strict collars on both sides. -/
def window : Set 𝓡 :=
  Slot.collar ∩ {s | Slot.kick ≤ s ∨ ‖s - Slot.kick‖ < Slot.collarWidth}

lemma kick_mem : Slot.kick ∈ window := ⟨Slot.kick_mem_collar, Or.inl le_rfl⟩

lemma start_slot : Slot.slot start ∈ window := by
  rw [start, Slot.slot_term]; exact kick_mem

lemma window_shift {s t} (hs : s ∈ window) (h : ‖t - s‖ < Slot.collarWidth) : t ∈ window :=
  ⟨Slot.collar_shift hs.1 h, Fringe.rev.mp ((Fringe.rev.mpr hs.2).trans (.ball' h))⟩

lemma window_ord : window.OrdConnected :=
  ⟨fun _ hx _ hy _ ht =>
    ⟨Slot.collar_lower hy.1 ht.2, Fringe.rev.mp ((Fringe.rev.mpr hx.2).trans_le ht.1)⟩⟩

lemma slot_shift {x y} (hx : Slot.slot x ∈ window) (h : ‖y - x‖ < width) :
    Slot.slot y ∈ window := by
  apply window_shift hx
  rw [Slot.slot_sub_slot, norm_mul]
  exact (lt_div_iff₀ (norm_pos_iff.mpr Slot.hStar_pos.ne')).mp h

abbrev timeWidth := min (Real.exp (-p.B 1500)) (width / Real.exp 1)

lemma timeWidth_pos : 0 < timeWidth :=
  lt_min (Real.exp_pos _) (div_pos width_pos (Real.exp_pos _))

def clock : Tile 𝓡 where
  dom := Slot.slot ⁻¹' window
  cap := {v | ‖v‖ ≤ timeWidth}
  cap_mem := um_box_mem_nhds timeWidth_pos
  nonempty := ⟨start, mem_preimage.mpr start_slot⟩
  step {x v} hx hv {t} ht := mem_preimage.mpr (slot_shift (mem_preimage.mp hx) (by
    rw [add_sub_cancel_left]
    exact lt_of_le_of_lt ((um_smul_left ht hv).trans (min_le_right ..))
      (div_lt_self width_pos (Real.one_lt_exp_iff.mpr zero_lt_one))))

lemma mem_clock {t} : t ∈ clock.dom ↔ Slot.slot t ∈ window := Iff.rfl

lemma start_mem : start ∈ clock.dom := mem_clock.mpr start_slot

lemma clock_ord : clock.dom.OrdConnected :=
  ⟨fun _ hx _ hy _ ht => window_ord.out hx hy ⟨Slot.slot_mono ht.1, Slot.slot_mono ht.2⟩⟩

lemma clock_shift {x y} (hx : x ∈ clock.dom) (h : ‖y - x‖ < width) :
    y ∈ clock.dom := slot_shift hx h

lemma slot_mem {t} (ht : t ∈ clock.dom) : Slot.slot t ∈ Slot.collar := ht.1

lemma term_mem {s} (hs : s ∈ Slot.collar) (h : Slot.kick ≤ s) :
    Slot.term s ∈ clock.dom := by
  rw [mem_clock, Slot.slot_term]
  exact ⟨hs, Or.inl h⟩

abbrev tile := (clock.prod physAxis).prod physAxis
-- K⁻¹ radius written as an exponential for defeq performance
-- comparing tiles with `physAxis`.
abbrev wideAxis : Tile 𝓡 := Tile.full _ (Real.exp_pos (-Ex.K))
abbrev wide := (clock.prod wideAxis).prod wideAxis

def rate (t : 𝓡) := max width⁻¹ (‖Slot.hStar‖ * Slot.rapid (Slot.slot t))

lemma rate_pos (t) : 0 < rate t :=
  (inv_pos.mpr width_pos).trans_le (le_max_left ..)

lemma mem_tile {x} : x ∈ tile.dom ↔ x.1.1 ∈ clock.dom :=
  ⟨fun h => h.1.1, fun h => ⟨⟨h, trivial⟩, trivial⟩⟩

lemma mem_wide {x} : x ∈ wide.dom ↔ x.1.1 ∈ clock.dom := mem_tile

variable [FarApart]

lemma norm_sub_le {t} (ht : t ∈ clock.dom) : ‖t - start‖ ≤ width := by
  apply (le_div_iff₀ (norm_pos_iff.mpr Slot.hStar_pos.ne')).mpr
  rw [← norm_mul, ← Slot.slot_sub_slot, start, Slot.slot_term]
  exact Or.elim ht.2 (Slot.norm_sub_kick ht.1) le_of_lt

lemma norm_start : ‖start‖ = ‖emissionTimescale‖ := by
  rw [start, Slot.kick, Slot.term_phi, norm_mul, Slot.norm_onset, one_mul]

lemma norm_clock {t} (ht : t ∈ clock.dom) : ‖t‖ ≤ ‖emissionTimescale‖ :=
  um_transfer norm_start.le (norm_sub_le ht) (by tfast)

lemma width_le : width ≤ scalePowerNorm (-0.96) := by tfast

lemma timeWidth_eq : timeWidth = Real.exp (-p.B 1500) :=
  min_eq_left (by tfast)

lemma rate_mono : Monotone rate :=
  fun _ _ h => max_le_max le_rfl (mul_le_mul_of_nonneg_left
    (Slot.rapid_mono (Slot.slot_mono h)) (norm_nonneg _))

lemma rate_after {s} (h : Slot.kick < s) :
    rate (Slot.term s) = ‖Slot.hStar‖ * Slot.rapid s := by
  rw [rate, Slot.slot_term, width, inv_div, div_eq_mul_inv]
  exact max_eq_right (mul_le_mul_of_nonneg_left (Slot.rapid_after h) (norm_nonneg _))

lemma rapid_bound (s) : Slot.rapid s ≤ Real.exp (p.B 1400) := by
  have e (m) : Slot.envelope m Slot.last = (‖Nscl‖ ^ 2) ^ m * Slot.plateau := by
    induction m with
    | zero =>
      rw [pow_zero, one_mul, Slot.envelope_zero]
      exact Slot.rhoS_late Slot.one_lt_last.le
    | succ m ih =>
      rw [Slot.envelope_after _ Slot.kick_lt_last, Slot.psi_last, ih,
        pow_succ' _ m, mul_assoc]
  refine (Slot.rapid_max s).trans ?_
  rw [Slot.rapid, e]
  tfast

lemma rate_bound (t) : rate t ≤ Real.exp (p.B 1400) := by
  unfold rate
  refine max_le (by tfast) ?_
  exact (mul_le_mul_of_nonneg_left (rapid_bound _) (norm_nonneg _)).trans (by tfast)

lemma timeWidth_le_inv_rate (t) : timeWidth ≤ (rate t)⁻¹ := by
  rw [timeWidth_eq]
  exact le_trans (by tfast) (inv_anti₀ (rate_pos t) (rate_bound t))

@[reducible] instance : CellCap tile where
  radius := ‖ns (-0.002)‖
  radius_pos := norm_pos_iff.mpr (cpowN_pos _).ne'
  radius_le := by
    change ‖ns (-0.002)‖ ≤ Real.exp (-1e26)
    rw [norm_cpowN, Real.exp_le_exp]
    norm_num [Ex.N]

instance (priority := high) : EmissionCurve.Fits tile where
  z_cap h := le_trans h.1.2 (by tfast)

instance (priority := high) : EmissionCurve.Fits wide where
  z_cap h := le_trans h.1.2 (by tfast)

end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes

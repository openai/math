module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Edge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpeedMomentLocalization
public import OAI.Analysis.AsymptoticField.Step
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Screening in the axial coordinate

A one-sided cutoff with macro packet properties. Used for the direct
Engine (when running masked), and also to truncate compact solutions
in the broad wake solve.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Set Packet HarmonicTransfer.Frame Compact
open scoped FastPack

variable [Scale]

section

/-- Single-sided cutoff, one up to r, zero from 2r. -/
def shutter (r z : 𝓡) := cstep (2 - z / r)

lemma regular_shutter (r) : Regular (shutter r) := by
  unfold Regular shutter
  simp only [div_eq_mul_inv]
  fun_prop

variable {r : 𝓡} (hr : 0 < r)
include hr

lemma shutter_left {s} (hs : s ≤ r) : shutter r s = 1 :=
  cstep_one_of_one_le (by
    rw [le_sub_comm, show (2 : 𝓡) - 1 = 1 by ring]
    exact (div_le_one hr).mpr hs)

lemma shutter_right {s} (hs : 2 * r ≤ s) : shutter r s = 0 :=
  cstep_zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hr).mpr hs))

lemma shutter_near {A z} (hA : A < ‖r‖) (hz : ¬ ZRight A z) :
    shutter r z = 1 :=
  shutter_left hr <| le_of_not_ge fun h =>
    hz ⟨hA.trans_le (norm_mono hr.le h), hr.trans_le h⟩

lemma shutter_far {A z} (hA : ‖r‖ ≤ A) (hz : ZRight A z) :
    shutter r z = 0 := by
  apply shutter_right hr
  by_contra! h
  have hh := norm_mono hz.2.le h.le
  rw [norm_mul, norm_ofNat_col, one_mul] at hh
  exact hz.1.not_ge (hh.trans hA)

lemma shutter_jet (x : 𝓡) : JetBound {v | ‖v‖ ≤ max ‖x‖ ‖r‖} (shutter r) x 1 := by
  by_cases hl : x < r
  · exact ((JetBound.const 1).mono norm_one.le).congr <|
      (gt_mem_nhds hl).mono fun _ h => shutter_left hr h.le
  by_cases hu : 2 * r < x
  · exact ((JetBound.const 0).mono (by simp)).congr <|
      (lt_mem_nhds hu).mono fun _ h => shutter_right hr h.le
  have hx : ‖x‖ ≤ ‖r‖ := by
    have := norm_mono (hr.le.trans (not_lt.mp hl)) (not_lt.mp hu)
    rwa [norm_mul, show ‖(2 : 𝓡)‖ = 1 by simp, one_mul] at this
  rw [max_eq_right hx]
  have h : JetBound {v | ‖v‖ ≤ ‖r‖} (fun y => 2 - y/r) x 1 := by
    refine ((JetBound.const 2).sub ((JetBound.id hx (fun _ h => h)).div
      (JetBound.const r) hr.ne' le_rfl)).mono ?_
    simp [hr.ne']
  exact (cjet_cstep _).comp_ball h

end

namespace Wake.Gate

/-- Axial profile, varying only on scales larger than Bs and
even more slowly at large z. -/
structure Form (r : 𝓡) (f : 𝓡 → 𝓡) : Prop where
  big : ‖Bs‖ < ‖r‖
  reg : Regular f
  jet : ∀ s, JetBound {v | ‖v‖ ≤ max ‖s‖ ‖r‖} f s 1

def packet (f : 𝓡 → 𝓡) : Qpkt := realPkt qSlab (fun x => f (z x))

namespace Form

variable {r : 𝓡} {f : 𝓡 → 𝓡} (hf : Form r f)
include hf

private theorem jet_map (x : Coord) :
    JetBound {v | ‖z v‖ ≤ max ‖z x‖ ‖r‖} (fun y => f (z y)) x 1 :=
  (hf.jet (z x)).comp (PositiveOrderJetBound.of_clm z (by simp) (fun _ h => h))

theorem fits : qSlab.RealFits {v | ‖z v‖ ≤ ‖r‖} (fun x => f (z x)) 1 :=
  .pack (fun _ hv => (Panel.z_cap hv).trans (le_trans (by tfast) hf.big.le))
    (hf.reg.comp (RegularOn.id.clm z) (mapsTo_univ ..))
    (fun x _ => (hf.jet_map x).mono_set (fun v hv => show ‖z v‖ ≤ max ‖z x‖ ‖r‖ from
      le_max_of_le_right hv))

theorem over (w) : WOver (packet f) w univ (.onlyLow 1) := by
  rw [packet, hf.fits.sole.single]
  refine WOver.embed (fun x hx _ => ?_)
  rw [hf.fits.val hx]
  exact (hf.jet _).ofReal.norm

theorem agree {R : Set Coord} (h : ∀ x ∈ R, f (z x) = 1) :
    Agree R (packet f) 1 := by
  intro i x hx hs
  obtain rfl | hi := eq_or_ne i 0
  · rw [packet, hf.fits.val hx, h x hs, map_one, Pack.one_apply, ite_eq_left rfl]
    rfl
  · rw [packet, hf.fits.sole i hi, Sole.one i hi]

theorem «macro» (w) : Macro w (packet f) := by
  apply Macro.widen
  rw [packet, hf.fits.sole.single]
  apply Macro.single_zero
  · exact hf.fits.rate (by tfast : sig ≠ 0) (by simp) 0
  · refine ⟨1, fun x hx => TrigonometricField.rateAt_of_jet hx
      (eRate_pos ..) (hf.fits.cjet hx (hf.jet_map x)) ?_⟩
    intro s hs
    change ‖z _‖ ≤ _
    rw [map_smul, norm_smul, z_ez, norm_one, mul_one]
    apply hs.trans
    unfold eRate eraRate zRate
    dsimp only [Width.zNum, Width.zFar, Width.zMax]
    split <;> cost_le [hf.big.le]

theorem compact {w} : CompactSym w (packet f) :=
  (hf.macro w).compact (hf.fits.rate (by tfast) (by simp [z_prod]))

end Form

/-! ## The masks -/

def profile (μ : Bool) (r z : 𝓡) := if μ then shutter r z else 1

def mask (μ) (r) := packet (profile μ r)

abbrev value (μ : Bool) (r z : 𝓡) : 𝓒 := profile μ r z

structure Ok (r : 𝓡) : Prop where
  pos : 0 < r
  big : ‖Bs‖ < ‖r‖

namespace Ok

variable {r : 𝓡} (hr : Ok r)
include hr

lemma form (μ) : Form r (profile μ r) := by
  cases μ
  · exact ⟨hr.big, .const 1, fun _ => (JetBound.const 1).mono norm_one.le⟩
  · exact ⟨hr.big, regular_shutter r, shutter_jet hr.pos⟩

lemma left (μ) {A z} (hA : A < ‖r‖) (hz : ¬ ZRight A z) :
    value μ r z = 1 := by
  cases μ <;> simp [value, profile, shutter_near hr.pos hA hz]

lemma right {A z} (hA : ‖r‖ ≤ A) (hz : ZRight A z) :
    value true r z = 0 := by
  simp [value, profile, shutter_far hr.pos hA hz]

lemma one {μ z} (hz : z ∈ active μ) : value μ r z = 1 := by
  cases μ
  · exact map_one _
  · exact hr.left true hr.big hz

end Ok

lemma near : Ok Bc := ⟨by tfast, by tfast⟩

end Wake.Gate

open Wake.Gate

/-- The direct-solve mask. -/
def blind (μ) := mask μ Bc

theorem blind_one (μ) : Agree (Column (active μ)) (blind μ) 1 := by
  refine (near.form μ).agree (fun x hx => ?_)
  simpa [value] using near.one (z := z x) hx

theorem front_blind (μ) : Agree (Column front) (blind μ) 1 :=
  (blind_one μ).mono (Column.mono (front_active μ))

theorem blind_off : blind false = 1 :=
  Pack.ext fun i => TrigonometricField.ext fun _ hx => blind_one false i _ hx trivial

theorem blind_zero : Agree (Column {z | ZRight ‖Bc‖ z}) (blind true) 0 := by
  intro i x hx hz
  obtain rfl | hi := eq_or_ne i 0
  · exact ((near.form true).fits.val hx).trans (near.right le_rfl hz)
  · rw [blind, mask, packet, (near.form true).fits.sole i hi]
    rfl

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

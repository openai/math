module
public import OAI.NumberTheory.EllipticRank.Bisq.Reed.Step

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits

attribute [local trop_trigger hintCast] steps_eq

@[internal] def band (t : ℕˢ) : ℤˢ :=
  ★[T:=breaths,s:=short]((min t (T+1) : ℕ) * s)

theorem band_plus {t} (h : t ≤ breaths) : band (t+1) = band t + short := by
  standardize with h
  rw [min_eq_left (by omega),min_eq_left (by omega)]
  push_cast; ring

theorem band_cast (t) : (band t : ℝˢ) = ((min t (breaths+1) : ℕˢ) : ℝˢ) * short := by
  standardize; push_cast; rfl

theorem band_nn (t) : 0 ≤ (band t : ℝˢ) := by rw [band_cast]; trop

theorem band_mono (t) : band t ≤ steps 999 := by
  have l : ((min t (breaths+1) : ℕˢ) : ℝˢ) ≤ breaths + 1 := by
    standardize; exact_mod_cast min_le_right ..
  exact_mod_cast show (band t : ℝˢ) ≤ steps 999 from by rw [band_cast]; trop

theorem band_fits (t) : band t ≤ jumbo := by
  apply le_trans (band_mono t)
  exact_mod_cast show (steps 999 : ℝˢ) ≤ jumbo from by trop

theorem band_mod (z : Archive) (t) : z.main.G.Mod (band t) := by
  have e : (band t : ℝˢ) ≤ jumbo := by exact_mod_cast band_fits t
  trop [band_nn t]

def Banded (t) (X : z.rawDeck.Flag) := X.ZOn (-(band t)) (band t)

namespace Banded

variable {t : ℕˢ} {X : z.rawDeck.Flag} (h : Banded t X)
include h

theorem low : X.ZOn (-(steps 999)) (steps 999) :=
  Flag.ZOn.mono h (neg_le_neg (band_mono t)) (band_mono t)

def dust : Dust z :=
  ⟨X, Flag.ZOn.mono h (neg_le_neg (band_fits t)) (band_fits t)⟩

omit h in
@[legal] theorem legal_dust : Legal (@dust z) := by unfold dust; legal

theorem on : X.On (net z) := h.dust.on_net

theorem blank (e : t = 0) : X = 0 := by
  subst t
  unfold Banded at h
  rw [show band 0 = 0 by standardize; simp, neg_zero] at h
  have k := h.within
  rw [hintCast_zero] at k
  ext1 u
  rw [Flag.cut_zero]; split
  · exact k.low ‹_›
  · exact k.high (not_le.mp ‹_›)

theorem add (l : t ≤ breaths) {Y} (b : Y.ZOn (-short) short) : Banded (t+1) (X+Y) := by
  rw [Banded,band_plus l,neg_add]
  exact Flag.ZOn.add h b

end Banded

def roll (t : ℕˢ) (X : z.rawDeck.Flag) : z.rawDeck.Flag :=
  (X.clip (band t) (band_mod z t)).zfloor

@[legal] theorem legal_roll : Legal (@roll z) := by unfold roll; legal

private theorem band_neg (t) : ((-band t : ℤˢ) : ℝˢ) = -(band t : ℝˢ) := by
  standardize; push_cast; rfl

theorem roll_box (t) (X : z.rawDeck.Flag) : Banded t (roll t X) := by
  apply Flag.zOn_zfloor
  rw [band_neg]
  exact Flag.clip_box (band_nn t)

theorem rolled {t} {X : z.rawDeck.Flag} (h : Banded t X) : roll t X = X := by
  unfold Banded at h
  have b := h.within
  rw [band_neg] at b
  rw [roll,Flag.box.clip b]
  ext1 u
  exact (Flag.cut_zfloor ..).trans (h.integral u)

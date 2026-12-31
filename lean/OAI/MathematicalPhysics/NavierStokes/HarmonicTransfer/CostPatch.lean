module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketCoefficientBounds
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time.Ramp
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Patches and startup costs

We often prove amplitude estimates uniformly on a patch. It is then
easy to apply derivatives using the symbol rates (and the resulting
sup-type bounds are closed properties). Here we define the patches,
record elementary facts (along with half-zones and effective lengths),
and set up the startup weights including their local constancy.
See also `Packet.WOver`.
-/

open OAI.Analysis
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open AsymptoticField

variable [Scale] {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E] [Frame E]

/-! ## Patches for local estimates -/

section

def ZPatch (z₀ : 𝓡) : Set E := {x | ZNear .narrow z₀ (Frame.z x)}

def QNear (q q' : 𝓡) : Prop := ‖q' - q‖ < ‖B‖⁻¹

def QPatch (z₀ q₀ : 𝓡) : Set (((𝓡 × 𝓡) × 𝓡) × 𝓡) :=
  ZPatch z₀ ∩ {x | QNear q₀ x.2}

abbrev blendRate (z : 𝓡) : ℝ := max (zRate .narrow z) ‖sig‖

def ZLeft (r : ℝ) (z : 𝓡) : Prop := r < ‖z‖ ∧ z < 0
def ZRight (r : ℝ) (z : 𝓡) : Prop := r < ‖z‖ ∧ 0 < z

/-- Effective length for a compact-speed retarded estimate. -/
def zSpan (z : 𝓡) : ℝ := min ‖emissionTimescale‖ (max 1 ‖z‖)

/-- Extra factor upstream in a low-label axial derivative. -/
def zGain (z : 𝓡) : ℝ := min 1 (‖B‖ / zSpan z)

variable {w : Width} {z z' q q' : 𝓡} {r r' : ℝ}

lemma mem_zPatch {x : E} :
    x ∈ ZPatch z ↔ ZNear .narrow z (Frame.z x) := Iff.rfl

lemma mem_qPatch {x} :
    x ∈ QPatch z q ↔ ZNear .narrow z (Frame.z x) ∧ QNear q x.2 := Iff.rfl

namespace QNear

lemma bound (h : QNear q q') : ‖q' - q‖ < ‖B‖⁻¹ := h

@[simp, refl] lemma refl (q) : QNear q q := by
  rw [QNear, sub_self, norm_zero]
  tfast

@[symm] lemma symm (h : QNear q q') : QNear q' q := um_symm_lt h.bound

lemma trans {q''} (h : QNear q q') (h' : QNear q' q'') : QNear q q'' :=
  um_trans_lt h'.bound h.bound

lemma shift {q₀} (h : QNear q q') (hr : ‖B‖⁻¹ ≤ r)
    (hq : ‖q - q₀‖ ≤ r) : ‖q' - q₀‖ ≤ r :=
  um_trans (h.bound.le.trans hr) hq

end QNear

@[simp] lemma mem_zPatch_self (x : E) : x ∈ ZPatch (Frame.z x) := mem_zPatch.mpr (.refl ..)

@[simp] lemma mem_qPatch_self (x) : x ∈ QPatch (Frame.z x) x.2 :=
  mem_qPatch.mpr ⟨.refl .., .refl _⟩

lemma qPatch_subset (z q) : QPatch z q ⊆ ZPatch z := Set.inter_subset_left

/-! ## Half-zones -/

lemma ZLeft.mono (h : ZLeft r z) (hr : r' ≤ r) : ZLeft r' z := ⟨hr.trans_lt h.1, h.2⟩
lemma ZRight.mono (h : ZRight r z) (hr : r' ≤ r) : ZRight r' z := ⟨hr.trans_lt h.1, h.2⟩

lemma ZLeft.norm_le (h : ZLeft r z) (hz : z' ≤ z) : ‖z‖ ≤ ‖z'‖ := by
  rw [← norm_neg z, ← norm_neg z']
  exact AsymptoticField.norm_mono (neg_nonneg.mpr h.2.le) (neg_le_neg hz)

lemma ZRight.norm_le (h : ZRight r z) (hz : z ≤ z') : ‖z‖ ≤ ‖z'‖ :=
  AsymptoticField.norm_mono h.2.le hz

lemma ZLeft.of_le (h : ZLeft r z) (hz : z' ≤ z) : ZLeft r z' :=
  ⟨h.1.trans_le (h.norm_le hz), hz.trans_lt h.2⟩

lemma ZRight.of_le (h : ZRight r z) (hz : z ≤ z') : ZRight r z' :=
  ⟨h.1.trans_le (h.norm_le hz), h.2.trans_le hz⟩

lemma z_trichotomy (hr : 0 ≤ r) (z : 𝓡) :
    ZLeft r z ∨ ‖z‖ ≤ r ∨ ZRight r z := by
  rcases lt_or_ge r ‖z‖ with h | h
  · rcases (norm_pos_iff.mp (hr.trans_lt h)).lt_or_gt with hz | hz
    · exact .inl ⟨h, hz⟩
    · exact .inr (.inr ⟨h, hz⟩)
  · exact .inr (.inl h)

lemma ZNear.norm_le (h : ZNear w z z') (hr : w.zMax⁻¹ ≤ r) (hz : ‖z‖ ≤ r) : ‖z'‖ ≤ r := by
  by_contra! g
  exact g.not_ge ((h.symm.norm (hr.trans_lt g)).ge.trans hz)

lemma ZNear.norm_lt (h : ZNear w z z') (hr : w.zMax⁻¹ < r) (hz : ‖z‖ < r) : ‖z'‖ < r := by
  by_contra! g
  exact g.not_gt ((h.symm.norm (hr.trans_le g)).ge.trans_lt hz)

lemma ZNear.pos (h : ZNear w z z') (hz : w.zMax⁻¹ < ‖z‖) (hn : 0 < z) : 0 < z' := by
  by_contra! g
  apply (h.sub_lt hz).not_ge
  rw [norm_sub_rev]
  exact AsymptoticField.norm_mono hn.le (le_add_of_nonneg_right (neg_nonneg.mpr g))

lemma ZLeft.near (h : ZLeft r z) (hr : w.zMax⁻¹ ≤ r) (g : ZNear w z z') : ZLeft r z' :=
  ⟨h.1.trans_eq (g.norm (hr.trans_lt h.1)).symm, (g.sign (hr.trans_lt h.1)).mpr h.2⟩

lemma ZRight.near (h : ZRight r z) (hr : w.zMax⁻¹ ≤ r) (g : ZNear w z z') : ZRight r z' :=
  ⟨h.1.trans_eq (g.norm (hr.trans_lt h.1)).symm, g.pos (hr.trans_lt h.1) h.2⟩

lemma ZNear.left_iff (h : ZNear w z z') (hr : w.zMax⁻¹ ≤ r) : ZLeft r z' ↔ ZLeft r z :=
  ⟨fun h' => h'.near hr h.symm, fun h' => h'.near hr h⟩

lemma ZNear.right_iff (h : ZNear w z z') (hr : w.zMax⁻¹ ≤ r) : ZRight r z' ↔ ZRight r z :=
  ⟨fun h' => h'.near hr h.symm, fun h' => h'.near hr h⟩

/-! ## Gain and span -/

lemma one_le_zSpan (z) : 1 ≤ zSpan z :=
  le_min (by tfast) (le_max_left _ _)

lemma zSpan_pos (z) : 0 < zSpan z := zero_lt_one.trans_le (one_le_zSpan z)
lemma zSpan_le (z) : zSpan z ≤ ‖emissionTimescale‖ := min_le_left _ _

lemma zSpan_le_of (h : ‖z‖ ≤ r) (hr : 1 ≤ r) : zSpan z ≤ r :=
  (min_le_right ..).trans (max_le hr h)

lemma zSpan_eq (h : 1 ≤ ‖z‖) (h' : ‖z‖ ≤ ‖emissionTimescale‖) : zSpan z = ‖z‖ := by
  rw [zSpan, max_eq_right h, min_eq_right h']

lemma zSpan_mono (h : ‖z‖ ≤ ‖z'‖) : zSpan z ≤ zSpan z' :=
  min_le_min le_rfl (max_le_max le_rfl h)

lemma ZNear.zSpan (h : ZNear w z z') (hz : w.zMax⁻¹ < ‖z‖) :
    zSpan z' = zSpan z :=
  (zSpan_mono (h.norm hz).le).antisymm (zSpan_mono (h.norm hz).ge)

lemma zGain_pos (z) : 0 < zGain z :=
  lt_min zero_lt_one (div_pos (by tfast) (zSpan_pos _))

lemma zGain_le (z) : zGain z ≤ 1 := min_le_left _ _

lemma zGain_lower (z) : ‖B‖ / ‖emissionTimescale‖ ≤ zGain z :=
  le_min (by tfast)
    (div_le_div_of_nonneg_left (norm_nonneg _) (zSpan_pos _) (zSpan_le _))

lemma zGain_le_div (z) : zGain z ≤ ‖B‖ / zSpan z := min_le_right _ _

lemma zGain_anti (h : ‖z‖ ≤ ‖z'‖) : zGain z' ≤ zGain z :=
  min_le_min le_rfl (div_le_div_of_nonneg_left (norm_nonneg _) (zSpan_pos _) (zSpan_mono h))

lemma zGain_mul_le (z) : zGain z * zSpan z ≤ ‖B‖ :=
  (le_div_iff₀ (zSpan_pos _)).mp (zGain_le_div z)

lemma zGain_eq (h : ‖z‖ ≤ ‖B‖) : zGain z = 1 :=
  min_eq_left ((one_le_div (zSpan_pos _)).mpr (zSpan_le_of h (by tfast)))

lemma ZNear.zGain (h : ZNear w z z') : zGain z' = zGain z := by
  rcases le_total ‖z‖ ‖B‖ with hz | hz
  · rw [zGain_eq (h.norm_le w.inv_zMax_lt.le hz), zGain_eq hz]
  have he := h.norm (w.inv_zMax_lt.trans_le hz)
  exact (zGain_anti he.ge).antisymm (zGain_anti he.le)

lemma ZLeft.zGain_le (h : ZLeft r z) (hz : z' ≤ z) : zGain z' ≤ zGain z :=
  zGain_anti (h.norm_le hz)

lemma zRate_le_zGain (hw : w = .narrow ∨ ¬ ZRight ‖B‖ z) :
    zRate w z ≤ zGain z := by
  have hu := (zRate_le w z).trans w.zMax_le
  rcases lt_or_ge ‖B‖ ‖z‖ with hz | hz
  · have hnum : w.zNum z = ‖B‖ := by
      cases w with
      | narrow => rfl
      | wide =>
        rw [Width.zNum, ite_eq_left]
        rcases z_trichotomy (norm_nonneg B) z with hl | hs | hr
        · exact hl.2
        · exact (hz.not_ge hs).elim
        · exact (hw.resolve_left (by decide) hr).elim
    refine le_min hu ((min_le_right ..).trans ?_)
    rw [hnum]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (zSpan_pos _)
      (min_le_min (by cases w <;> tfast) le_rfl)
  · rw [zGain_eq hz]
    exact hu

lemma zRate_narrow_le_zGain (z) : zRate .narrow z ≤ zGain z :=
  zRate_le_zGain (Or.inl rfl)

end

/-!
## Timing of charged waves

Paper II A7.3 (Order of startup). Charged waves switch on at rate
`rampWeight`. Macro fields use the time clock (`tWeight`). Particle
fields (including speed microstructures) can already have substantial
charged waves far upstream; their clock has to account for travel time
(`pWeight`). Since charges are resonant there near speed 1, we can use
fixed reference speed 1 in this definition. Downstream of the interaction
we need not propagate that weight.
-/

def rampWeight (t : 𝓡) : Wt :=
  ⟨‖Time.alphaStep t‖, norm_nonneg _, Time.alphaStep_norm _⟩

def beamWeight (t z : 𝓡) : Wt :=
  if ‖B‖ < ‖z‖ ∧ 0 < z then 1 else rampWeight (t - z)

def tWeight (x : E) := rampWeight (Frame.t x)
def pWeight (x : E) := beamWeight (Frame.t x) (Frame.z x)

lemma rampWeight_val (t) : (rampWeight t : ℝ) = ‖Time.alphaStep t‖ := rfl

lemma norm_alpha_eq {t} (ht : t ∈ timeTile.dom) : ‖Time.alpha t‖ = rampWeight t := by
  simp [Time.alpha_apply ht, rampWeight_val]

variable {w : Width} {t t' z z' d q : 𝓡}

lemma rampWeight_mono : Monotone rampWeight :=
  fun _ _ h => Time.alphaStep_norm_mono h

lemma rampWeight_eq (h : ‖t - t'‖ < ‖Time.rise‖) :
    rampWeight t = rampWeight t' :=
  Subtype.ext (Time.alphaStep_norm_eq h)

lemma rampWeight_one (h : -emissionTimescale ≤ t) : rampWeight t = 1 := by
  apply Subtype.ext
  rw [rampWeight_val, Time.alphaStep_one h, norm_one]
  rfl

lemma rampWeight_zero (h : t ≤ -emissionTimescale - Time.rise) : rampWeight t = 0 := by
  apply Subtype.ext
  rw [rampWeight_val, Time.alphaStep_zero h, norm_zero]
  rfl

lemma beamWeight_right (h : ZRight ‖B‖ z) (t) :
    beamWeight t z = 1 :=
  ite_eq_left h

lemma beamWeight_other (h : ¬ ZRight ‖B‖ z) (t) :
    beamWeight t z = rampWeight (t - z) :=
  ite_eq_right h

lemma beamWeight_small (h : ‖z‖ ≤ ‖B‖) (t) :
    beamWeight t z = rampWeight t := by
  rw [beamWeight_other (fun h' => h'.1.not_ge h)]
  symm
  apply rampWeight_eq
  rw [sub_sub_cancel]
  exact h.trans_lt (by tfast)

lemma beamWeight_far (ht : t ∈ timeTile.dom) (h : ‖emissionTimescale‖ < ‖z‖) :
    beamWeight t z = 1 := by
  rcases z_trichotomy (norm_nonneg emissionTimescale) z with hl | hs | hr
  · rw [beamWeight_other (fun h => hl.2.not_gt h.2)]
    have htz : z ≤ t :=
      le_of_not_gt (fun g => h.not_ge ((hl.norm_le g.le).trans (Time.norm_le ht)))
    exact rampWeight_one ((neg_nonpos.mpr (cpowN_pos _).le).trans (sub_nonneg.mpr htz))
  · exact (h.not_ge hs).elim
  · exact beamWeight_right (hr.mono (by tfast)) _

lemma rampWeight_le_beamWeight (t z) :
    rampWeight t ≤ beamWeight t z := by
  rcases z_trichotomy (norm_nonneg B) z with hl | hs | hr
  · rw [beamWeight_other (fun h => hl.2.not_gt h.2)]
    exact rampWeight_mono (le_add_of_nonneg_right (neg_nonneg.mpr hl.2.le))
  · rw [beamWeight_small hs]
  · rw [beamWeight_right hr]
    exact (rampWeight t).property.2

lemma beamWeight_eq_t (h : ‖t - t'‖ < ‖Time.rise‖) (z) : beamWeight t z = beamWeight t' z := by
  unfold beamWeight
  split
  · rfl
  · exact rampWeight_eq (by simpa using h)

lemma beamWeight_eq_z (ht : t ∈ timeTile.dom) (hz : ZNear w z z') :
    beamWeight t z = beamWeight t z' := by
  have hright := hz.right_iff w.inv_zMax_lt.le
  by_cases hr : ZRight ‖B‖ z
  · rw [beamWeight_right hr, beamWeight_right (hright.mpr hr)]
  rcases lt_or_ge ‖emissionTimescale‖ ‖z‖ with hf | hf
  · have h := w.inv_zMax_lt.trans ((show ‖B‖ < ‖emissionTimescale‖ by tfast).trans hf)
    rw [beamWeight_far ht hf, beamWeight_far ht (by rwa [hz.norm h])]
  rw [beamWeight_other hr, beamWeight_other (hright.not.mpr hr)]
  apply rampWeight_eq
  rw [sub_sub_sub_cancel_left]
  have hz' : ‖B‖ / ‖emissionTimescale‖ ≤ zRate w z := by
    refine le_min ?_ ?_
    · cases w <;> tfast
    · exact div_le_div₀ ((norm_nonneg _).trans (w.le_zNum z)) (w.le_zNum z)
        (lt_min (by cases w <;> tfast) (lt_of_lt_of_le zero_lt_one (le_max_left ..)))
        (min_le_of_right_le (max_le (by tfast) hf))
  exact hz.bound.trans_lt <|
    lt_of_le_of_lt ((inv_le_inv₀ (zRate_pos ..) (by tfast)).mpr hz') (by tfast)

lemma rampWeight_move {d : 𝓡} (hs : ‖d‖ ≤ ‖emissionTimescale‖)
    (h : ‖q - 1‖ < ‖Time.rise‖ / ‖emissionTimescale‖) :
    rampWeight ((t - d) - (z - d * q)) = rampWeight (t - z) := by
  apply rampWeight_eq
  rw [show (t - d) - (z - d * q) - (t - z) = d * (q - 1) by ring, norm_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    ((lt_div_iff₀' (by tfast)).mp h)

/-- A comparison for (possibly damped) retarded integrals.
At source points outside the interaction window, only speeds close to
one need to be considered due to the label resonance. Inside, the beam
weight already equals the macro weight. -/
lemma beamWeight_ret (hd : 0 ≤ d) (hs : ‖d‖ ≤ ‖emissionTimescale‖) (hq : 0 ≤ q)
    (h : ‖q - 1‖ < ‖Time.rise‖ / ‖emissionTimescale‖ ∨ ‖z - d * q‖ ≤ ‖B‖) :
    beamWeight (t - d) (z - d * q) ≤ beamWeight t z := by
  rcases h with h | h
  · by_cases hr : ZRight ‖B‖ z
    · rw [beamWeight_right hr]
      exact (beamWeight _ _).property.2
    have hr' : ¬ ZRight ‖B‖ (z - d * q) :=
      fun hp => hr (hp.of_le (sub_le_self _ (mul_nonneg hd hq)))
    rw [beamWeight_other hr', beamWeight_other hr]
    exact (rampWeight_move hs h).le
  · rw [beamWeight_small h]
    exact (rampWeight_mono (sub_le_self _ hd)).trans (rampWeight_le_beamWeight ..)

lemma tWeight_le (x : E) : tWeight x ≤ pWeight x := rampWeight_le_beamWeight ..

lemma pWeight_small {x : E} (h : ‖Frame.z x‖ ≤ ‖B‖) : pWeight x = tWeight x :=
  beamWeight_small h _

lemma pWeight_eq {x x' : E} (ht : Frame.t x ∈ timeTile.dom)
    (h : ‖Frame.t x - Frame.t x'‖ < ‖Time.rise‖) (hz : ZNear w (Frame.z x) (Frame.z x')) :
    pWeight x = pWeight x' :=
  (beamWeight_eq_z ht hz).trans (beamWeight_eq_t h _)

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

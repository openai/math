module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.ShieldRule.DisplacementShield
public import OAI.NumberTheory.Langlands.BlochKato.TP.VibratoSpray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chromatic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.DisplacementGuard.DisplacementMask

/-!
# From receipt calculus to two guard rules
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Type} [Ring R] {A : Fabric R (Paint K)}


section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

omit [GalCompact K] [MeasurableSpace K] [BorelSpace K] in
private lemma support {e : Seam K} (c : HasCompactSupport e) (a : ℝ) :
    HasCompactSupport (a • e) := by
  change HasCompactSupport ((fun _ : TimeGroup K => a) • ⇑e)
  exact c.smul_left

private lemma profile {e : Seam K} (he : 0 ≤ e) (c : HasCompactSupport e)
    {a : ℝ≥0} (ha : 0 < a) :
    a⁻¹ • ((a:ℝ) • e).profile (smul_nonneg a.coe_nonneg he)
        (Seam.exists_box (support c _)) = e.profile he (Seam.exists_box c) := by
  ext x
  change (↑(a⁻¹):ℝ) * ((a:ℝ) * e x) = _
  rw [NNReal.coe_inv, inv_mul_cancel_left₀ (by exact_mod_cast ha.ne')]
  rfl

private lemma free {s : Set (Paint K)} {x} (h : (0 : Paint K) ∈ s) (hx : 0 ≤ x) :
    A.Guard s x where
  nonneg := hx
  le d := ((guard_mem A h le_rfl).le d).trans (A.den_mono _ (by gcongr))

end

theorem Elite.shieldRule (h : A.Elite) (r : Pixel.ReceiptAPI K) : A.ShieldRule := by
  intro i j ne a b hab e f he hf ce cf dis y hy hs
  rcases eq_or_lt_of_le a.coe_nonneg with ha|ha
  · exact free (by simp [←ha]) ((tack_nonneg ..).mpr hy)
  rcases eq_or_lt_of_le b.coe_nonneg with hb|hb
  · exact free (by simp [←hb]) ((tack_nonneg ..).mpr hy)
  have dis' (z) : ((a:ℝ) • e) z = 0 ∨ ((b:ℝ) • f) z = 0 := by
    simp only [Seam.smul_apply]
    exact (dis z).imp (fun hz => by simp [hz]) (fun hz => by simp [hz])
  have ne₁ := smul_nonneg ha.le he
  have ne₂ := smul_nonneg hb.le hf
  refine h.guard (seam_nonneg ne₁) (seam_nonneg ne₂)
    (h.disjoint ne ne₁ ne₂ (support ce _) (support cf _) dis')
    (r.split ne ne₁ (Seam.exists_box (support ce _)) ne₂
      (Seam.exists_box (support cf _)) hy dis' ha hb hab ?_)
  rwa [profile he ce ha, profile hf cf hb]

theorem BasicWeft.sprayRule (h : A.BasicWeft) (r : Pixel.ReceiptAPI K) : A.SprayRule := by
  intro i j ne a b hab e he ce x y hx hy hs
  rcases eq_or_lt_of_le a.coe_nonneg with ha|ha
  · exact free (by simp [←ha]) ((tack_nonneg ..).mpr hx)
  rcases eq_or_lt_of_le b.coe_nonneg with hb|hb
  · exact free (by simp [←hb]) ((tack_nonneg ..).mpr hx)
  have ne₁ := smul_nonneg ha.le he
  have ne₂ := smul_nonneg hb.le hy
  refine h.guard (.seam_mark ne ne₁ ((Pole.pin_nonneg ..).mpr ne₂) (support ce _))
    (r.spray ne ne₁ (Seam.exists_box (support ce _)) ne₂ hx ha hb hab ?_)
  change ConeSpray _ (b⁻¹ • (b • y)) _
  rwa [profile he ce ha, inv_smul_smul₀ (show b ≠ 0 by exact_mod_cast hb.ne')]

theorem Elite.displacementGuard [ArtinContact K] (h : A.Elite) (r : Pixel.ReceiptAPI K) :
    DisplacementGuard A :=
  ShieldRule.displacementGuard (h.shieldRule r)

theorem BasicWeft.vibrato [HaveSpray] (h : A.BasicWeft) (r : Pixel.ReceiptAPI K) :
    A.Vibrato :=
  SprayRule.vibrato (h.sprayRule r)

theorem Elite.chromatic [ArtinContact K] (h : A.Elite) (r : Pixel.ReceiptAPI K) :
    A.Chromatic :=
  Fabric.chromatic (h.displacementGuard r).maskCostly
    (fun ne _ _ he hf ce cf d =>
      h.disjoint ne hf he cf ce (fun z => (d z).symm))

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

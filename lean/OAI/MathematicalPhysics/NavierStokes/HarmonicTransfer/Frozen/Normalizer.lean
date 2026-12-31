module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AffineVacuumImpedance
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IZ
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# The impedance part of the frozen multiplier (Paper II A8.6)

An affine differential operator per label, symbol `impA`. It takes a raw
K pressure discrepancy to units of height times K. We exploit the axial
envelope savings to get a unit plus a smaller correction on these labels.
So this normalization is isometric, even on time slices.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Frozen

open Analysis.AsymptoticField Packet Label
open scoped FastCol FastPack

variable [Scale]

/-- Constant coefficient of the affine differential operator. -/
@[expose] public def impBase (l : Label) : 𝓒 := impC l
/-- Coefficient of the axial derivative. -/
@[expose] public def impSlope (l : Label) : 𝓒 := (impS l : 𝓒) * (-cI)

lemma impBase_le (l : Label) : ‖impBase l‖ ≤ ‖K‖⁻¹ := by simpa [impBase] using norm_impC l
lemma impSlope_le (l : Label) : ‖impSlope l‖ ≤ ‖K‖⁻¹ := by simpa [impSlope] using norm_impS l

lemma impBase_neg (l : Label) : impBase (-l) = star (impBase l) := by simp [impBase, impC_neg]
lemma impSlope_neg (l : Label) : impSlope (-l) = star (impSlope l) := by simp [impSlope, impS_neg]

/-- Normalized affine impedance on K packets; kills all non-K labels. -/
public def impOp : Skt →L[𝓒] Skt :=
  Pack.scale impBase impBase_le + (Pack.scale impSlope impSlope_le).comp dz

/-- Operator at one label, acting on slab fields. -/
public def impAt (l : Label) : TrigonometricField slab →L[𝓒] TrigonometricField slab :=
  impBase l • ContinuousLinearMap.id 𝓒 _ + impSlope l • TrigonometricField.dz

public lemma impOp_coeff (f : Skt) (l : Label) : impOp f l = impAt l (f l) := by rfl

public lemma impAt_apply (l) (u) : impAt l u = impBase l • u +
    impSlope l • TrigonometricField.dz u := by rfl

variable {l : Label} {w : Width} {t : 𝓡} {f : Skt}

public lemma impOp_kp (f) : kp (impOp f) = impOp f := by
  refine Pack.ext fun l => ?_
  rw [kp_apply]
  split
  · rfl
  · rename_i hl
    simp [impOp_coeff, impAt_apply, impBase, impC, impSlope, impS, hl]

public lemma impOp_star (f) : impOp (star f) = star (impOp f) := by
  unfold impOp
  simp only [add_apply, ContinuousLinearMap.comp_apply, star_add]
  rw [star_scale _ _ impBase_neg, star_scale _ _ impSlope_neg, dz, pd_star]

public lemma macro_impOp (hf : Macro w f) : Macro w (impOp f) :=
  (hf.scale impBase_le).add (hf.dz.scale impSlope_le)

public lemma good_impOp (hf : Good w f) : Good w (impOp f) :=
  (hf.scale impBase_le impBase_neg).add (hf.dz.scale impSlope_le impSlope_neg)

public lemma red_impOp (f) : red (impOp f) = impOp (red f) := by
  refine Pack.ext fun l => ?_
  rw [red_apply, impOp_coeff, impOp_coeff, red_apply]
  split
  · rw [map_smul, impAt_apply, impAt_apply, map_add, map_smul, map_smul]
  · rfl

/-- Affine symbol, in terms of the two coefficients from `impAt_apply`. -/
public lemma impA_symbol (l : Label) (ξ : 𝓡) :
    (impA l ξ : 𝓒) = impBase l + impSlope l * (cI * ξ) := by
  rw [impA, map_add, map_mul, impBase, impSlope, mul_assoc, ← mul_assoc (-cI)]
  simp

/-! ## Fixed-time estimates -/

public lemma impOp_le (ht : t ∈ timeTile.dom) {r : ℝ} (h : ∀ z, ‖f l (t, z)‖ ≤ r) (z) :
    ‖impOp f l (t, z)‖ ≤ r := by
  have hd : ‖TrigonometricField.dz (f l) (t, z)‖ ≤ ‖K‖ * r :=
    TrigonometricField.dz_point ⟨ht, trivial⟩ (fun z _ _ => by rw [Frame.setZ_base]; exact h z)
  rw [impOp_coeff, impAt_apply, TrigonometricField.add_apply,
    TrigonometricField.smul_apply, TrigonometricField.smul_apply]
  trop [h z, hd, impBase_le l, impSlope_le l]

open TrigonometricField (line_iff lslice)

variable {u : TrigonometricField slab}

lemma vacuum_slice (hl : l.isK) (ht : t ∈ timeTile.dom) (hu : TrigonometricField.ZSlow w l u) :
    ‖lslice t (impAt l u) - (vacuum l : 𝓒) • lslice t u‖ ≤ ‖lslice t u‖ * ‖D‖ / ‖K‖ := by
  have he : impAt l u = (impA l (w.κ l) : 𝓒) • u +
      impSlope l • (TrigonometricField.dz u - (cI * w.κ l) • u) := by
    rw [impAt_apply, impA_symbol, add_smul, smul_sub, smul_smul, ← add_sub_assoc,
      add_right_comm (impBase l • u) _ (impSlope l • _), add_sub_cancel_right]
  rw [he, map_add, map_smul, map_smul, add_sub_right_comm, ← sub_smul, ← map_sub]
  trop [close_impA hl (w.norm_κ_sub_ω l), hu.norm_slice_dz_sub ht, w.zMax_le, impSlope_le l]

lemma iso (hl : l.isK) (ht : t ∈ timeTile.dom) (hu : TrigonometricField.ZSlow w l u) (r : ℝ) :
    (∀ z, ‖impAt l u (t, z)‖ ≤ r) ↔ ∀ z, ‖u (t, z)‖ ≤ r := by
  have e : ‖lslice t (impAt l u)‖ = ‖lslice t u‖ := by
    trop [vacuum_slice hl ht hu, norm_vacuum hl]
  rw [line_iff ht, line_iff ht, e]

public lemma impOp_approx_line (hf : ZSlow w f) (hl : l.isK) (ht : t ∈ timeTile.dom)
    {r : ℝ} (h : ∀ z, ‖f l (t, z)‖ ≤ r) (z) :
    ‖impOp f l (t, z) - vacuum l • f l (t, z)‖ ≤ r * ‖D‖ / ‖K‖ := by
  rw [← algebraMap_smul 𝓒, ← TrigonometricField.smul_apply, ← TrigonometricField.sub_apply]
  refine (line_iff ht _ _).mpr ?_ z
  rw [map_sub, map_smul, impOp_coeff]
  exact (vacuum_slice hl ht (hf l)).trans (by gcongr; exact (line_iff ht _ r).mp h)

public lemma impOp_approx (hf : ZSlow w f) (hl : l.isK) :
    ‖impOp f l - vacuum l • f l‖ ≤ ‖f l‖ * ‖D‖ / ‖K‖ :=
  TrigonometricField.norm_le fun _ hx => impOp_approx_line hf hl hx.1
    (fun _ => TrigonometricField.norm_apply_le ..) _

public lemma impOp_line (hf : ZSlow w f) (hl : l.isK) (ht : t ∈ timeTile.dom) (r : ℝ) :
    (∀ z, ‖impOp f l (t, z)‖ ≤ r) ↔ ∀ z, ‖f l (t, z)‖ ≤ r :=
  iso hl ht (hf l) r

public lemma norm_impOp (hf : ZSlow w f) (hk : kp f = f) : ‖impOp f‖ = ‖f‖ := by
  refine norm_eq_of_coeff fun l => ?_
  by_cases hl : l.isK
  · exact TrigonometricField.norm_eq_of_line fun _ ht => impOp_line hf hl ht
  · rw [kp_off (impOp_kp f) hl, kp_off hk hl]

/-- Pitch totals: the impedance operator is shift-independent
and injective on wide K envelopes, so vanishing totals pull back. -/
public lemma pitch_zero_impOp (hf : ZSlow .wide f) (hk : kp f = f)
    (j : BL) (h : ∑' q, impOp f (j, q) = 0) : ∑' q, f (j, q) = 0 := by
  by_cases hj : isK (j, 0)
  · have hz : TrigonometricField.ZSlow .wide (j, 0) (∑' q, f (j, q)) :=
      tsum_induction (p := TrigonometricField.ZSlow .wide (j, 0))
        .zero (fun _ _ => TrigonometricField.ZSlow.add)
          (TrigonometricField.isClosed_zSlow .wide (j, 0))
        -- The wide envelope rate and carrier are independent of shift q.
        (fun q => hf (j, q))
    rw [← norm_eq_zero, ← TrigonometricField.norm_eq_of_line (fun _ ht => iso hj ht hz),
      ContinuousLinearMap.map_tsum _ (f.summable.prod_factor j)]
    -- Here impAt (j, q) = impAt (j, 0) by construction.
    exact norm_eq_zero.mpr h
  · exact (tsum_congr fun q => kp_off hk (show ¬isK (j, q) from hj)).trans tsum_zero

end HarmonicTransfer.Frozen

end

end OAI.MathematicalPhysics.NavierStokes

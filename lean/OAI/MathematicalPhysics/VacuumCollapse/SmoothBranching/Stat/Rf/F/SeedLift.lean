module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.PhaseAPI

/-!
# The gravity lift of TT waves

This is the principal map from polarization to (weighted) evolved
variables on a slice. The longitudinal symbol selects the gauge part
of the wave; it acts on projected TT polarizations specified in the
internal frame.

Amplitude and Fourier conventions:
* `normal` is taken at the phase covector for the specified sign.
* The connection potential `a` has the factor i; the field `U`
  has none, and its order-raising weight here is Euclidean modulus.
* The resulting lift has degree one when the longitudinal prescription
  has degree −1.
* Columns use matrix units on the full 3×3 polarization space, with
  the TT projection built in.
* A `LongValue` argument here is the actual prescription at that covector,
  **including** a minus sign as appropriate when reversing all frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD
open CEFE.Wave

abbrev PolIndex := Fin 3 × Fin 3

def polAt (m : Mat 4 4) (σ : Bool) (ξ : V 3) : Pol → Pol :=
  tt (normal m σ ξ)

def aWave (m : Mat 4 4) (σ : Bool) (ξ : V 3) : Pol → Frm LorAlg :=
  waveA m (size m σ ξ) (normal m σ ξ)

def uWave (m : Mat 4 4) (i : Tcr) (σ : Bool) (ξ : V 3)
    (l : LongValue) (v : Pol) : Frm TAlg :=
  waveU m i (size m σ ξ) (normal m σ ξ) v (l (polAt m σ ξ v))

def fromU (u : Frm TAlg) : State := ((0,tail u,0),0)
def fromA (a : Frm LorAlg) : State := (0,(0,tail a,0))

def lifted (m : Mat 4 4) (i : Tcr) (σ : Bool) (ξ : V 3) (l : LongValue)
    (v : Pol) : CV State :=
  rad ξ • enc (fromU (uWave m i σ ξ l v)) +
  Complex.I • enc (fromA (aWave m σ ξ v))

/-- Gravity lift, in columns. -/
def Lift (m : Mat 4 4) (i : Tcr) (σ : Bool) (ξ : V 3)
    (l : LongValue) : Matrix I PolIndex ℂ :=
  Matrix.of fun j k => lifted m i σ ξ l (polUnit k) j

def signedLong (l : Long) (σ : Bool) (x ξ : V 3) : LongValue :=
  if σ then l (x,ξ) else -l (x,-ξ)

section
variable (m : Mat 4 4) (i : Tcr) (σ : Bool) (ξ : V 3) (l : LongValue)

lemma Lift_col (j : PolIndex) : (Lift m i σ ξ l).col j = lifted m i σ ξ l (polUnit j) :=
  rfl

lemma lin_fromU : Lin fromU :=
  (lin_zero.pair ((show Lin (tail (α := TAlg)) from ⟨fun _ _ => rfl, fun _ _ => rfl⟩).pair
    lin_zero)).pair lin_zero
lemma lin_fromA : Lin fromA :=
  lin_zero.pair (lin_zero.pair
    ((show Lin (tail (α := LorAlg)) from ⟨fun _ _ => rfl, fun _ _ => rfl⟩).pair lin_zero))

lemma lin_cscale {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    (c : ℂ) : Lin (fun v : E => c • v) :=
  ⟨fun _ _ => smul_add .., fun _ _ => smul_comm ..⟩

variable [LiftAPI]

lemma lin_polAt : Lin (polAt m σ ξ) := LiftAPI.linear_tt _
lemma lin_aWave : Lin (aWave m σ ξ) := LiftAPI.linear_waveA ..

lemma lin_uWave : Lin (uWave m i σ ξ l) := by
  have h := Lin.comp (LiftAPI.linear_waveU m i (size m σ ξ) (normal m σ ξ))
    (lin_id.pair (Lin.comp l.toLinearMap.isLinear (lin_polAt m σ ξ)))
  exact h

lemma lin_lifted : Lin (lifted m i σ ξ l) := by
  have h := ((lin_enc.comp (lin_fromU.comp (lin_uWave m i σ ξ l))).smul (rad ξ)).add
    ((lin_cscale Complex.I).comp (lin_enc.comp (lin_fromA.comp (lin_aWave m σ ξ))))
  exact h

variable {m σ ξ i l}

lemma polAt_idem (hm : TimeFrame m) (hξ : ξ ≠ 0) (v : Pol) :
    polAt m σ ξ (polAt m σ ξ v) = polAt m σ ξ v :=
  LiftAPI.tt_idem (normal_unit hm hξ) v

lemma aWave_pol (hm : TimeFrame m) (hξ : ξ ≠ 0) (v : Pol) :
    aWave m σ ξ (polAt m σ ξ v) = aWave m σ ξ v :=
  LiftAPI.waveA_tt _ _ (normal_unit hm hξ) v

lemma uWave_pol (hm : TimeFrame m) (hξ : ξ ≠ 0) (v : Pol) :
    uWave m i σ ξ l (polAt m σ ξ v) = uWave m i σ ξ l v := by
  rw [uWave, uWave, polAt_idem hm hξ]
  exact LiftAPI.waveU_tt _ _ _ (normal_unit hm hξ) _ _

lemma lifted_pol (hm : TimeFrame m) (hξ : ξ ≠ 0) (v : Pol) :
    lifted m i σ ξ l (polAt m σ ξ v) = lifted m i σ ξ l v := by
  rw [lifted, uWave_pol hm hξ, aWave_pol hm hξ]; rfl

end

/-! ## Scaling and reality -/

section
variable (m : Mat 4 4) (i : Tcr) (σ : Bool) (ξ : V 3) (l : LongValue)
  {r : ℝ}

lemma polAt_scale (hr : 0 < r) : polAt m σ (r • ξ) = polAt m σ ξ := by
  rw [polAt, normal_scale _ _ _ hr]; rfl

lemma aWave_scale (hr : 0 < r) (v : Pol) :
    aWave m σ (r • ξ) v = r • aWave m σ ξ v := by
  rw [aWave, normal_scale _ _ _ hr, size_scale _ _ _ hr.le, waveA_scale]; rfl

lemma uWave_scale (hr : 0 < r) (v : Pol) :
    uWave m i σ (r • ξ) (r⁻¹ • l) v = uWave m i σ ξ l v := by
  rw [uWave, normal_scale _ _ _ hr, size_scale _ _ _ hr.le, polAt_scale _ _ _ hr,
    waveU_scale, smul_apply, smul_inv_smul₀ hr.ne']; rfl

lemma lifted_scale (hr : 0 < r) (v : Pol) :
    lifted m i σ (r • ξ) (r⁻¹ • l) v = r • lifted m i σ ξ l v := by
  rw [lifted, uWave_scale m i σ ξ l hr, rad_smul, abs_of_pos hr, mul_smul,
    aWave_scale m σ ξ hr, lin_fromA.map_smul, enc_smul, smul_comm Complex.I, ← smul_add]
  rfl

lemma Lift_scale (hr : 0 < r) :
    Lift m i σ (r • ξ) (r⁻¹ • l) = r • Lift m i σ ξ l := by
  ext j k : 2
  exact congrFun (lifted_scale m i σ ξ l hr (polUnit k)) j

lemma polAt_reverse : polAt m (!σ) (-ξ) = polAt m σ ξ := by
  rw [polAt, normal_reverse]; rfl

lemma aWave_reverse (v : Pol) : aWave m (!σ) (-ξ) v = -aWave m σ ξ v := by
  rw [aWave, normal_reverse, size_reverse, ← neg_one_mul, waveA_scale, neg_one_smul]
  rfl

lemma uWave_reverse (v : Pol) :
    uWave m i (!σ) (-ξ) (-l) v = uWave m i σ ξ l v := by
  rw [uWave, normal_reverse, size_reverse, ← neg_one_mul, waveU_scale, neg_one_smul,
    neg_apply, neg_neg, polAt_reverse]
  rfl

lemma lifted_reverse (v : Pol) :
    lifted m i (!σ) (-ξ) (-l) v = star (lifted m i σ ξ l v) := by
  rw [lifted, uWave_reverse, rad_neg, aWave_reverse, lifted, star_add, star_smul,
    star_smul, star_trivial, star_enc, star_enc, Complex.star_def, Complex.conj_I,
    neg_smul, lin_fromA.map_neg, enc_neg, smul_neg]

lemma Lift_reverse :
    Lift m i (!σ) (-ξ) (-l) = (Lift m i σ ξ l).map (starRingEnd ℂ) := by
  ext j k : 2
  exact congrFun (lifted_reverse m i σ ξ l (polUnit k)) j

lemma signedLong_reverse (L : Long) (x : V 3) :
    signedLong L (!σ) x (-ξ) = -signedLong L σ x ξ := by
  cases σ <;> simp only [signedLong, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, neg_neg]

end

/-! ## Regularity -/

section

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ∞ω} {z : Z}
  {m : Z → Mat 4 4} {i : Z → Tcr} {ξ : Z → V 3} {l : Z → LongValue} {v : Z → Pol}
  [LiftAPI]
  (σ : Bool)
  (dm : ContDiffAt ℝ k m z) (di : ContDiffAt ℝ k i z)
  (dξ : ContDiffAt ℝ k ξ z) (dl : ContDiffAt ℝ k l z)
  (hm : TimeFrame (m z)) (hξ : ξ z ≠ 0)
include dm dξ hm hξ

lemma cd_polAt (dv : ContDiffAt ℝ k v z) :
    ContDiffAt ℝ k (fun y => polAt (m y) σ (ξ y) (v y)) z := by
  have := (LiftAPI.cd_tt k).contDiffAt.comp z ((cd_normal σ dm dξ hm hξ).prodMk dv)
  exact this

lemma cd_aWave (dv : ContDiffAt ℝ k v z) :
    ContDiffAt ℝ k (fun y => aWave (m y) σ (ξ y) (v y)) z := by
  have := (LiftAPI.cd_waveA k).contDiffAt.comp z (dm.prodMk
    ((cd_size σ dm dξ hm hξ).prodMk ((cd_normal σ dm dξ hm hξ).prodMk dv)))
  exact this

include di dl

lemma cd_uWave (dv : ContDiffAt ℝ k v z) :
    ContDiffAt ℝ k (fun y => uWave (m y) (i y) σ (ξ y) (l y) (v y)) z := by
  have dw := dl.clm_apply (cd_polAt σ dm dξ hm hξ dv)
  have := (LiftAPI.cd_waveU k).contDiffAt.comp z (dm.prodMk (di.prodMk
    ((cd_size σ dm dξ hm hξ).prodMk ((cd_normal σ dm dξ hm hξ).prodMk (dv.prodMk dw)))))
  exact this

lemma cd_lifted (dv : ContDiffAt ℝ k v z) :
    ContDiffAt ℝ k (fun y => lifted (m y) (i y) σ (ξ y) (l y) (v y)) z := by
  have du := cd_enc (lin_fromU.cd (cd_uWave σ dm di dξ dl hm hξ dv))
  have da := cd_enc (lin_fromA.cd (cd_aWave σ dm dξ hm hξ dv))
  have := (((contDiffAt_rad hξ).comp z dξ).smul du).add ((lin_cscale Complex.I).cd da)
  exact this

lemma cd_Lift :
    ContDiffAt ℝ k (fun y => Lift (m y) (i y) σ (ξ y) (l y)) z := by
  refine contDiffAt_pi (Φ := fun y j q => Lift (m y) (i y) σ (ξ y) (l y) j q)
    |>.mpr fun j => contDiffAt_pi.mpr fun q => ?_
  exact contDiffAt_pi.mp (cd_lifted σ dm di dξ dl hm hξ (v := fun _ => polUnit q)
    contDiffAt_const) j

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

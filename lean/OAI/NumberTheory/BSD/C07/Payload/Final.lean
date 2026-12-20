module

public import OAI.NumberTheory.BSD.C07.Payload.Finish
public import OAI.NumberTheory.BSD.C07.Apply.Spec
public import OAI.NumberTheory.BSD.C07.Separator.Spec
public import OAI.NumberTheory.BSD.C07.Payload.Images
public import OAI.NumberTheory.BSD.C12.Test.API
import OAI.NumberTheory.BSD.C07.Payload.Form
import OAI.NumberTheory.BSD.C07.Payload.Demotion

/-!
# Normalizing phases to complete the calibrated payload

Fix a raw payload and a demotion. After the marker change (in a further
extension), relabel phases and conjugate probes. The calibration equation
still holds. The demotion can be chosen standard and equidistributed by
the propagation/Haar theorem in just one system of the raw payload.
-/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD.C07

open RankCircuits.EC (Geo)
open MeasureTheory
open scoped Quaternion

section phase
variable [_root_.OAI.NumberTheory.BSD.RFClosed]
variable {S : ArithSys} {E : Geo} {G H : PhaseGroup}
variable {κ : Type} [Finite κ]
variable {D : Kit S E G κ} {K : ℝ} {P : Probes E S.A.N}

variable [AmbientAPI] [MosaicAPI] [CoupledCutsAPI] [Probes.API]

private theorem rotate_form {T : Portrait κ} (ht : T.Valid) (hD : D.Valid K)
    (hp : P.Good S.k.N) (q : UQuat) (s : Set (Z G)) :
    (T.form D (P.rotate q) s 0).entry (vAxis .E) (hAxis .E) =
      (q : ℍ) * (T.form D P s 0).entry (vAxis .E) (hAxis .E) * star (q : ℍ) := by
  unfold Portrait.form Studio.form
  have hp' := hp.gen.api
  have sub (H H' : QPair) (i j) : (H - H').entry i j = H.entry i j - H'.entry i j := QPair.sub_apply ..
  rw [show (P.rotate q).gen = P.gen.rotate q from rfl, sub, sub,
    hp'.H_rotate (ht.regular hD), hp'.H_rotate (ht.regular_through hD s),
    mul_sub, sub_mul]
  rfl

private theorem relabel {γ : G → UQuat} (hc : D.Calibrated P γ) (hD : D.Valid K)
    (hp : P.Good S.k.N) (q : UQuat) (f : G → H) (hf : Measurable f)
    (heq : ∀ g, (f g : UQuat) = q * γ g * q⁻¹) :
    (D.map f hf).Calibrated (P.rotate q) (fun g => g) := by
  refine ⟨measurable_subtype_coe, fun T ht s hs => ?_⟩
  have hform :
      T.form (D.map f hf) P s 0 = T.form D P (Z.remap f ⁻¹' s) 0 := by
    unfold Portrait.form Studio.form
    rw [ht.studio.through_map hD f hf hs]
    rfl
  have hz := Z.measurable_remap hf
  rw [rotate_form ht (hD.map f hf) hp, hform, hc.mix T ht (hz hs), Kit.law_map,
    LayerLaw.coneMoment_map, Measure.restrict_map hz hs,
    integral_map_of_stronglyMeasurable hz
      (Z.measurable_scale measurable_subtype_coe).stronglyMeasurable, mul_smul_comm, smul_mul_assoc]
  congr 1
  let L := ((ContinuousLinearMap.mul ℝ ℍ).flip (star (q : ℍ))).comp
    (ContinuousLinearMap.mul ℝ ℍ q)
  refine (L.integral_comp_comm (D.law.integrable_scale _ _ _ hc.meas).restrict).symm.trans ?_
  refine integral_congr_ae (.of_forall fun z => ?_)
  change L (z.scale γ) = (Z.remap f z).scale _
  rw [Z.scale, Z.scale, Z.g_remap, heq, UQuat.coe_mul, UQuat.coe_mul,
    UQuat.coe_inv, UQuat.inv_eq_star, map_smul]
  rfl

end phase

variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.SlotAPI]
  [_root_.OAI.NumberTheory.BSD.C07.Rotation] [_root_.OAI.NumberTheory.BSD.C07.Haar]
  [_root_.OAI.NumberTheory.BSD.Masks.CosetAPI] [_root_.OAI.NumberTheory.BSD.Masks.PropagationAPI]
  [_root_.OAI.NumberTheory.BSD.Masks.GenericAPI] [_root_.OAI.NumberTheory.BSD.C07.AmbientAPI]
  [_root_.OAI.NumberTheory.BSD.C07.MosaicAPI] [_root_.OAI.NumberTheory.BSD.C07.CoupledCutsAPI]
  [_root_.OAI.NumberTheory.BSD.Probes.API] [_root_.OAI.NumberTheory.BSD.AC.BarePlace.PullEvalGap]
  [_root_.OAI.NumberTheory.BSD.AC.BarePlace.EvalGap]

public theorem finish_impl : Finish where
  finish {E _} ha {S} _ _ D := by
    have h := D.raw 1 Nat.one_pos
    obtain ⟨d, hstd, hed⟩ := Demotion.exists_standard ha
      ((D.kit 1 Nat.one_pos).pkt.full 1) (h.toValid.rho_one.symm ▸ zero_lt_one)
      D.trace (h.candidate 1) (h.hereditary 1)
    obtain ⟨T, f, dense, trimmed, -, hr⟩ := Rotation.rotate D.probes_good
    let P := D.probes.push f.base.F.N
    have hp : P.Good T.k.N :=
      D.probes_good.api.good_push f.base.linear.N f.base.F.N.vol_obj
    let R : Rot (T.goodEnv E) d.G := d.r.map (f.base.eMap _)
    have he : R.EqDist := hed.map (f.base.compat_eMap _).pres
    have kits (n : ℕ) (hn : 0 < n) :
        ∃ X : Kit T E d.G (Fin n), X.Success D.K (P.rotate d.q) R := by
      have u := D.raw n hn
      obtain ⟨act, hv, hc⟩ := hr.turn u.toValid u.candidate u.calibrated d.H d.mem_H
      let Y := {(D.kit n hn).persist f with act := act}
      exact ⟨Y.map d.phase d.meas, hv.map d.phase d.meas,
        fun A => ⟨(D.kit n hn).persist_candidate_map f A d.phase d.meas
          (d.candidate (u.candidate A) (u.hereditary A)), he⟩,
        relabel hc hv hp d.q d.phase d.meas (fun _ => rfl)⟩
    exact ⟨T, d.G, dense, trimmed, ⟨f.base⟩, ⟨{
      probes := P.rotate d.q
      probes_good := hp.rotate d.q
      r := R
      trace := fun p _ => d.trace D.trace p _
      eqDist := he
      standard := hstd
      K := D.K
      kit n hn := (kits n hn).choose
      success n hn := (kits n hn).choose_spec
    }⟩⟩

end OAI.NumberTheory.BSD.C07

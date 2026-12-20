module

public import OAI.NumberTheory.BSD.RADCOM.C07.D.RigTasks
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.CalLaw
import OAI.NumberTheory.BSD.RADCOM.C07.D.Exact
import OAI.NumberTheory.BSD.RADCOM.C07.D.QuadPair
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cap
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Erase
import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Width

/-!
# Calibration from signed responses

For a legal calibration configuration we can run an extra trial. The
masked signed colength measured there gives the mixed Gram entry. The
known pure entries and Gram positivity give exactly the positivity
required in decoding, for arbitrary raw phase masks (choose a suitable
ink). Thus the decoded quaternion is unit and its moment equals the
required calibration integral.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials.Rig

open Sheet OAI.NumberTheory.HeckeWeil.AR HMat MeasureTheory PhaseV
open scoped Quaternion RealInnerProductSpace

variable {T : Tower} [T.Bridge]
    {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] (r : Rig T W P)

private structure Setup where
  B : Box
  w : ℝ
  e : ℝ
  l : ℝ
  A : HMat ℕ
  S : HMat ℕ
  t : Draw
  pair : CalPair (r.y 0) B t.y t.z e l A
  extra : r.Extra S t
  width : S + t.w.c • diagId {t.z} = A
  legal : t.w.Legal B e l


namespace Setup

private lemma exists_setup {B i j e l A}
    (pair : CalPair (r.y 0) B i j e l A)
    (q : Width) (hl : q.Legal B e l)
    (ha : A.diagonal i = q.a) (hc : A.diagonal j = q.c) (w : ℝ) :
    ∃ u : Setup r, u.B = B ∧ u.t.y = i ∧ u.t.z = j ∧ u.e = e ∧ u.l = l ∧ u.A = A ∧ u.w = w := by
  let S := A - A.diagonal j • diagId {j}
  have ds : S.DP (r.y 0) := by
    have h := pair.dp.erase (i := j) (by simp)
    rw [Finset.union_comm, Finset.singleton_union, Finset.erase_insert pair.fresh] at h
    exact h
  have di : S.diagonal i = q.a := by
    simp [S, diagonal_diagId, pair.ne, ha]
  obtain ⟨t,ht,rfl,rfl,rfl⟩ := r.has_extra ds pair.mem pair.mod q di
  have eq : S + t.w.c • diagId {t.z} = A := by
    rw [← Rat.cast_smul_eq_qsmul ℝ, ← hc]
    exact sub_add_cancel ..
  exact ⟨⟨B,w,e,l,A,S,t,pair,ht,eq,hl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

open Cones in
private lemma exists_large (B : Box) :
    ∃ u : Setup r, u.B = B ∧ u.l * u.B.h < u.e := by
  obtain ⟨i,hi⟩ := r.axes.nonempty
  have fresh : 0 ∉ r.y 0 := fun h => by have := r.axes.mod 0 h; omega
  let l := B.nuHi
  let e := l * B.h + 1
  have hl : 0 < l := Real.exp_pos _
  obtain ⟨q,hq⟩ := Width.exists_legal (e := e) (by unfold e; positivity) (le_refl l)
  let A := q.a • diagId (r.y 0) + q.c • diagId {0}
  have di : A.diagonal i = q.a := by
    have ne : i ≠ 0 := by rintro rfl; contradiction
    simp [A, diagonal_rat_smul, diagonal_diagId, hi, ne]
  have dz : A.diagonal 0 = q.c := by
    simp [A, diagonal_rat_smul, diagonal_diagId, fresh]
  have pair : CalPair (r.y 0) B i 0 e l A := by
    refine ⟨hi, fresh, rfl, hq.nonneg, hq.slope,
      ((DP.diagId _).rat_smul q.a_pos).add_union ((DP.diagId _).rat_smul q.c_pos),
      fun t ht => ?_⟩
    rw [di, dz]
    have a : 0 < (q.a : ℝ) := Rat.cast_pos.mpr q.a_pos
    have c : 0 < (q.c : ℝ) := Rat.cast_pos.mpr q.c_pos
    refine lt_of_lt_of_le ?_ (cap_mono a c le_rfl le_rfl ht.1)
    have pos : 0 < cap q.a q.c B.lo := by unfold cap harm; positivity
    rw [← div_lt_one pos, div_eq_mul_inv, cap_inv a c, ← one_div, ← one_div]
    exact lt_trans hq.small (by norm_num)
  obtain ⟨u,b,_,_,eu,lu,_⟩ := exists_setup r pair q hq di dz 0
  exact ⟨u,b,by rw [eu,lu,b]; exact lt_add_one _⟩

variable {r} (u : Setup r)

private abbrev cell := r.extra u.S u.B u.w u.t
private abbrev trial : Trial := ⟨0,u.e,u.l⟩

private lemma rho :
    1 * ∏ k ∈ (r.y 0).erase u.t.y, u.A.diagonal k = u.cell.ρ := by
  change _ = ((r.q 0).rf u.S).ρ * W.r (r.o.x u.t)
  rw [one_mul, r.rho u.extra.dp, r.furnished.rank,
    ← Finset.prod_erase_mul _ _ u.pair.mem, u.extra.coord, mul_assoc, one_div,
    mul_inv_cancel₀ (Rat.cast_pos (K := ℝ) |>.mpr u.t.w.a_pos).ne', mul_one]
  refine Finset.prod_congr rfl fun k hk => ?_
  have ne : k ≠ u.t.z := fun he => u.pair.fresh (he ▸ (Finset.mem_erase.mp hk).2)
  simp [← u.width, diagonal_rat_smul, diagonal_diagId, ne]


private abbrev gram (f : ℕ → Film) (j : Ink) (m : Set (Z ⊤)) :=
  (r.phase 0 (f 0) j).calGram r.Y u.B u.w u.t.y u.t.z u.e u.l m u.A

variable [Decoder] (hb : r.Built) {f : ℕ → Film} (hf : r.Reads f)
include hb

omit [Decoder] in
private lemma pos : 0 < u.cell.ρ :=
  (hb.good_extra u.extra ..).ρ_pos

include hf

/-- Measured mixed Gram entry. -/
private lemma mixed (j) {m} (hm : MeasurableSet m) :
    u.gram f j m u.t.y u.t.z =
      u.cell.ρ • u.cell.response u.trial (j.label ⁻¹' m) := by
  let v := r.phase 0 (f 0) j
  have mass (i s) :
      r.o.both v u.S u.B u.w m u.t u.e u.l i s =
        u.cell.ρ * u.cell.mass (u.cell.mask (j.label ⁻¹' m) ⊔ u.cell.win u.trial i s) := by
    have mask : u.cell.mask (j.label ⁻¹' m) =
        (v.proj u.S u.B u.w m).ker * (r.o.gx u.t).full := by
      have hp := hm.preimage j.measurable_label
      rw [cell, ← (hb.decoded_extra u.extra u.B u.w).ker_proj hp,
        hf.proj_extra u.extra _ _ hp, Arr.ker_mul_id]
      rfl
    rw [mask, Cell.mass, mul_div_cancel₀ _ (u.pos hb).ne']
    rfl
  unfold gram
  rw [← u.width, ← r.furnished.signal _ (v := v) (r.armed 0) (hf.masks 0 j)
    u.extra.toAt u.pair.mod u.legal hm, Cell.response, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_smul, Width.signal, Width.signal, mass, mass, ← mul_sub, mul_div_assoc]
  rfl

variable [T.Laws] [T.Levels] [W.TorComplete] [CalibrationTheory]

private lemma psd : u.cell.PSD u.trial := by
  intro M hM a q
  obtain ⟨j,m,hm,rfl⟩ := Ink.encodes hM
  have entries := CalibrationTheory.entries (y := r.y 0) (v := r.phase 0 (f 0) j)
    (r.armed 0).toValid (hf.masks ..) (r.input.primes .E) r.input.good u.pair hm u.w
  have law : (r.phase 0 (f 0) j).intensity.μ.restrict (u.B.profile.piece m).hypo =
      (u.cell.law.restrict (Prod.fst ⁻¹' (j.label ⁻¹' m))).map j.write :=
    (hf.agrees_extra u.extra u.B u.w).law_piece j hm
  have eps := HMat.quad_nonneg entries.psd
    (a • QMat.unitCol u.t.y - QMat.unitCol u.t.z * QMat.scalar (star q))
  rw [HMat.quad_axis_pair, entries.left, entries.right, u.rho, law] at eps
  have mix := u.mixed hb hf j hm
  unfold gram at mix
  rw [mix, real_inner_smul_right, integral_map j.measurable_write.aemeasurable,
    integral_map j.measurable_write.aemeasurable, mul_assoc u.cell.ρ,
    mul_left_comm (2*a), ← mul_sub, mul_assoc u.cell.ρ _ (‖q‖ ^ 2),
    ← mul_add] at eps
  · exact nonneg_of_mul_nonneg_right eps (u.pos hb)
  all_goals exact (show Measurable _ from by unfold D; fun_prop).aestronglyMeasurable

private lemma unit (B) : ∀ᵐ x ∂((f 0).view B), ‖x.1.2‖ = 1 := by
  obtain ⟨t,rfl,h⟩ := exists_large r B
  rw [show (f 0).view t.B = t.cell.law from hf.agrees_extra t.extra t.B t.w]
  exact (hb.decoded_extra t.extra t.B t.w).unit (t := t.trial) t.legal (t.psd hb hf) h

private lemma trialCalibration :
    (r.phase 0 (f 0) .clamp).TrialCalibration r.Y (r.y 0) 1 where
  cross := by
    intro B i j e l A m pair q hl ha hc hm w
    obtain ⟨t,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := exists_setup r pair q hl ha hc w
    have mix := t.mixed hb hf .clamp hm
    have dec : t.cell.Decoded := hb.decoded_extra t.extra ..
    have agree := hf.agrees_extra t.extra t.B t.w
    have law : (r.phase 0 (f 0) .clamp).intensity.μ.restrict (t.B.profile.piece m).hypo =
        (t.cell.law.restrict (Prod.fst ⁻¹' (Ink.clamp.label ⁻¹' m))).map Ink.clamp.write :=
      agree.law_piece .clamp hm
    unfold gram at mix
    rw [mix, dec.calibration (t := t.trial) t.legal (t.psd hb hf)
      (hm.preimage Ink.clamp.measurable_label), t.rho, law,
      integral_map Ink.clamp.measurable_write.aemeasurable]
    · refine congrArg (_ • ·) (integral_congr_ae (ae_restrict_of_ae ?_))
      rw [← show (f 0).view t.B = t.cell.law from agree]
      filter_upwards [unit hb hf t.B] with s hs
      change (Real.sqrt (Real.exp s.1.1) * D t.e t.l (base s)) • s.1.2 =
        D t.e t.l (base s) • Real.exp (s.1.1 / 2) • (Ink.clamp.g s.1 : ℍ)
      rw [Ink.clamp_eq hs, smul_smul, mul_comm, Real.exp_half]
    · exact (show Continuous _ from by unfold D; fun_prop (disch := (intro; positivity))).aestronglyMeasurable

private lemma calibrated : r.Calibrated (f 0) where
  unit := unit hb hf
  calibration := CalibrationTheory.extend (r.armed 0).toValid (hf.masks ..)
    (r.input.primes .E) r.input.good (trialCalibration hb hf)

end Setup

public theorem calibrationThm [Decoder] [CalibrationTheory] : CalibrationThm where
  calibrated hb _ hf := Setup.calibrated hb hf

end OAI.NumberTheory.BSD.RADCOM.Trials.Rig

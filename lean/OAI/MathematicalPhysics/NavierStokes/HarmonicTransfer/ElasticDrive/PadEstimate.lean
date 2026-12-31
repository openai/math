module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.IdealElasticResponse
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.BoreBounds.AreaAndFluxEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayoutElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.FastRig
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingularBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ElasticDrive.Pad

open Analysis.AsymptoticField Packet Set
open scoped FastPack
open ContinuousLinearMap renaming map_add → ladd, map_zero → lzero, map_sub → lsub, map_neg → lneg

variable [Scale] {μ : Bool} {w : Width} {n : Ypk}

/-! ## Surface input -/

lemma domain_box {m : Mom} (hm : m.Box μ w) : m.n ∈ domain w :=
  ⟨m, hm.masked, rfl⟩

abbrev dep (n : Ypk) : Qpkt := liftQ (Z n)

lemma mass_n (hn : n ∈ domain w) : BoreBounds.Mass w n := by
  obtain ⟨m, hm, rfl⟩ := hn
  exact BoreBounds.nj_mass hm

lemma mass_dep (hn : n ∈ domain w) : BoreBounds.Mass w (dep n) :=
  ((mass_n hn).vert (vert_uppY _)).neg.vert vert_liftQ

/-- Factor the distance to the outer face out of the displacement. -/
lemma dep_face (n : Ypk) (i) {x} (hx : x ∈ qSlab.dom) :
    dep n i x = (1 - x.1.2) • liftQ (-faceAvg n) i x := by
  rw [dep, liftQ_apply _ _ hx, liftQ_apply _ _ hx, Z,
    Pack.neg_apply, TrigonometricField.neg_apply,
      Pack.neg_apply, TrigonometricField.neg_apply, smul_neg]
  congr 1
  exact Elastic.factor rfl n i hx.1.1 hx.1.2

lemma face_bound (hn : n ∈ domain w) (r : ℝ) :
    WOver (dep n) tWeight {x | ‖1 - x.1.2‖ ≤ r} (.const r) := by
  have h : WOver (liftQ (-faceAvg n)) tWeight univ (.const 1) :=
    (vert_liftQ.wOver (vert_faceAvg.wOver (mass_n hn).bound).neg).mono (by cost_le)
  intro x hx hr i
  have h' := ((h x hx trivial).smul_bound (show ‖1 - x.1.2‖ ≤ r from hr)).mono
    (show _ ≤ Cost.const r by change Cost.const (r * 1) ≤ _; rw [mul_one])
  rw [dep_face _ _ hx]
  exact h' i

/-! ## Background and perturbed surfaces -/

lemma mass_pale {f : Qpkt} (h : BoreBounds.Mass w f) :
    Pale w f (Real.exp (-0.429)) :=
  ⟨h.bound.mono (by cost_le), h.good.macro, h.good.real⟩

section
variable [Base]

abbrev axis := Base.axisRef .spin
abbrev padLevel := liftQ axis

lemma surf_eq (n : Ypk) : surf n = padLevel + dep n := ladd ..

abbrev isurf (n) := Ring.inverse (2 * surf n)

variable [Challenge] [KPop] [DPop] [BaseLaw]

lemma level_base : Packet.Base padLevel := vert_liftQ.base (BaseLaw.axisRef_base _)

lemma dt_level : dt padLevel = 0 := by
  rw [padLevel, ← vert_liftQ.dt, axis, BaseLaw.axisRef_dt, lzero]

lemma dz_level : dz padLevel = 0 := by
  rw [padLevel, ← vert_liftQ.dz, axis, BaseLaw.axisRef_dz, lzero]

lemma level_gap : Pale w (2 * padLevel - 1) ‖hM‖ := by
  have h := ((Base.two.mul (BaseLaw.axisRef_base .spin)).sub Base.one).pale
    (w := w) (BaseLaw.axisRef_close _)
  have g := vert_liftQ.pale h
  rw [two_mul, lsub, ladd, liftQ_one, ← two_mul] at g
  exact g

lemma surf_dz : dz (surf n) = dz (dep n) := by
  rw [surf_eq, ladd, dz_level, zero_add]

lemma surf_along (r : Run) : r.along (surf n) = r.along (dep n) := by
  unfold Run.along
  rw [surf_dz, surf_eq, ladd, ladd, dt_level, level_base.sole.da_eq, zero_add, zero_add]

variable (hn : n ∈ domain w)
include hn

lemma surf_gap : Pale w (2 * surf n - 1) ‖hM‖ := by
  have h := mass_pale (mass_dep hn)
  rw [surf_eq, mul_add, add_sub_right_comm, two_mul (dep n)]
  exact (level_gap.add (h.add h)).mono (by tfast)

lemma surf_close : ‖2 * surf n - 1‖ < 1 :=
  (surf_gap hn).norm.trans_lt (by tfast)

lemma surf_unit : IsUnit (2 * surf n) := near_unit (surf_close hn)

lemma isurf_pale : Pale w (isurf n) 1 := by
  have h : Pale w (2 * surf n) 1 :=
    sub_add_cancel (2 * surf n) 1 ▸ ((surf_gap hn).add .one).mono (by tfast)
  have g := h.bnd.inverse (surf_close hn)
  exact ⟨g.bound, g.macro, by rw [isurf, ← Ring.inverse_star, h.real]⟩

lemma isurf_gap : WOver (isurf n - 1) tWeight univ (.const ‖hM‖) := by
  have he : isurf n - 1 = -((2 * surf n - 1) * isurf n) := by
    rw [sub_mul, one_mul, isurf, Ring.mul_inverse_cancel _ (surf_unit hn), neg_sub]
  rw [he]
  exact ((surf_gap hn).bound.mul (isurf_pale hn).bound).neg.mono (by cost_le)

end

/-! ## Speed profiles -/

lemma Q_over {u R} : WOver Q u R 1 := by
  rw [profile_Q.sole.single]
  exact WOver.embed fun _ _ _ => (Packet.norm_at_le ..).trans Q_norm

section
variable [PadPop] [PadPopBounds]

lemma wt_norm : ‖wt‖ ≤ 1 :=
  wt_profile.norm_le fun _ _ => PadPopBounds.qPad_le _

lemma wt_int (f : Ypk) : intQ (wt * (Q * (Q * liftQ f))) = f := by
  have hg : NearlyInternalOn (fun q => q ^ 2 * qPad q) (uIcc (1 / 2) 4) :=
    ((RegularOn.id.pow _).mul PadPopBounds.qPad_regular).ni.mono (subset_univ _)
  apply Pack.ext
  intro i
  ext x hx
  rw [intQ_apply _ _ hx]
  refine (intervalIntegral_congr ?_).trans
    ((intervalIntegral_clm hg (.toSpanSingleton 𝓡 (f i x))).trans ?_)
  · intro q hq
    have hy : (x, q) ∈ qSlab.dom :=
      ⟨hx, qBand.ordConnected.uIcc_subset qBand.lo_mem qBand.hi_mem hq⟩
    beta_reduce
    rw [wt_profile.mul_apply _ _ hy, profile_Q.mul_apply _ _ hy,
      profile_Q.mul_apply _ _ hy, liftQ_apply _ _ hy]
    change (qPad q : 𝓒) * (q * (q * f i x)) = (q ^ 2 * qPad q) • f i x
    rw [Algebra.smul_def, map_mul, map_pow]
    ring
  · rw [PadPopBounds.qPad_moment]
    exact one_smul 𝓡 (f i x)

end

/-! ## Qualitative properties of the load -/

section
variable {r r' : Run} {J : Set 𝓡}

namespace Run.Good
variable (h : r.Good w)
include h

lemma macro_u : Macro w r.u := by
  simpa using h.u.macro.add profile_Q.macro

lemma macro_m : Macro w r.m := by
  simpa using h.m.macro.add Macro.one

lemma real_u : star r.u = r.u := by
  have he := h.u.real
  rwa [star_sub, profile_Q.real, sub_left_inj] at he

lemma real_m : star r.m = r.m := by
  have he := h.m.real
  rwa [star_sub, star_one, sub_left_inj] at he

lemma along {f} (hf : Packet.Good w f) : Packet.Good w (r.along f) :=
  ((hf.dt.smul _).add (hf.dz.mul_left h.macro_u h.real_u)).add (h.v.mul hf.da)

variable [Base] [Challenge] [KPop] [DPop] [BaseLaw] (hn : n ∈ domain w)
include hn

lemma slope : Packet.Good w (r.along (surf n)) := by
  rw [surf_along]
  exact h.along (mass_dep hn).good

lemma rr : Packet.Good w (r.rr (surf n)) := by
  have hi := (isurf_pale hn).macro
  have hr := (isurf_pale hn).real
  have ha := h.slope hn
  exact (((h.along ha).mul_right hi hr).sub
    ((ha.mul_right hi hr).pow (by decide))).sub (h.v.pow (by decide))

lemma load : Packet.Good w (r.load n) :=
  (h.rr hn).mul_left h.macro_m h.real_m

end Run.Good

lemma dep_agree {n'} (hn : Agree (Column J) n n') :
    Agree (Column J) (dep n) (dep n') :=
  agree_vert vert_liftQ (hn.uppY _).neg

lemma Run.Match.along (h : r.Match J r') (hj : IsOpen J) {f f'}
    (hf : Agree (Column J) f f') :
    Agree (Column J) (r.along f) (r'.along f') :=
  let ho := hj.preimage Frame.z.continuous
  (((hf.dt ho).smul _).add (h.u.mul (hf.dz ho))).add (h.v.mul hf.da)

lemma Run.Match.rr (h : r.Match J r') (hj : IsOpen J) {Y Y'}
    (hs : Agree (Column J) Y Y') (u : IsUnit (2 * Y)) (u' : IsUnit (2 * Y')) :
    Agree (Column J) (r.rr Y) (r'.rr Y') := by
  have hi := (hs.mul_left 2).inverse u u'
  have hg := h.along hj hs
  exact (((h.along hj hg).mul hi).sub ((hg.mul hi).pow 2)).sub (h.v.pow 2)

section
variable [Base] [Challenge] [KPop] [DPop] [BaseLaw]

lemma Run.Match.load (h : r.Match J r') (hj : IsOpen J) {n' w'}
    (hn : n ∈ domain w) (hn' : n' ∈ domain w') (ha : Agree (Column J) n n') :
    Agree (Column J) (r.load n) (r'.load n') := by
  have hs : Agree (Column J) (surf n) (surf n') := by
    rw [surf_eq, surf_eq]
    exact (Agree.refl _ _).add (dep_agree ha)
  exact h.m.mul (h.rr hj hs (surf_unit hn) (surf_unit hn'))

lemma load_quiet (hj : IsOpen J) (hn : Agree (Column J) n 0)
    (hv : Agree (Column J) r.v 0) : Agree (Column J) (r.load n) 0 := by
  have h : r.Match J r := ⟨.refl _ _, .refl _ _, .refl _ _⟩
  have hz : r.along 0 = 0 := by simp [Run.along]
  have hd := dep_agree hn
  rw [show dep 0 = 0 by simp [dep, Z]] at hd
  have hg := h.along hj hd
  rw [hz, ← surf_along] at hg
  have hs := h.along hj hg
  rw [hz] at hs
  have hout := (((hs.mul_right (isurf n)).sub
    ((hg.mul_right (isurf n)).pow 2)).sub (hv.pow 2)).mul_left r.m
  simpa only [Run.load, Run.rr, isurf, zero_mul, sq, sub_zero, mul_zero] using hout

lemma load_yRate (hn : n ∈ domain w) (hy : n.YRate)
    (hu : r.u.YRate) (hv : r.v.YRate) (hm : r.m.YRate) :
    (r.load n).YRate := by
  have o := qyRateOK
  have hs : (surf n).YRate :=
    ((BaseLaw.axisRef_YRate _).add (hy.uppY _).neg).liftQ
  have hs2 : (2 * surf n).YRate := by rw [two_mul]; exact hs.add hs
  have hi := hs2.inverse (surf_close hn) o
  have ha {f : Qpkt} (hf : f.YRate) : Qpkt.YRate (r.along f) :=
    (((hf.dt o).smul _).add (hu.mul (hf.dz o) o)).add (hv.mul hf.da o)
  have hg := ha hs
  exact hm.mul ((((ha hg).mul hi o).sub ((hg.mul hi o).pow 2 o)).sub (hv.pow 2 o)) o

end

lemma disc_load {R : 𝓡 → Run} {Y} (hr : Disc R) (hy : Disc Y)
    (hc : ∀ x, ‖x‖ < 1 → ‖2 * Y x - 1‖ < 1) :
    Disc (fun x => (R x).m * (R x).rr (Y x)) :=
  have ha {f} (hf : Disc f) : Disc (fun x => (R x).along (f x)) :=
    (((Disc.const _).smul (Asymptotic.Disc.pmap hf _)).add
      (hr.fst.mul (Asymptotic.Disc.pmap hf _))).add (hr.snd.fst.mul (Asymptotic.Disc.pmap hf _))
  have hi := ((Disc.const 2).mul hy).inverse hc
  have hg := ha hy
  have ht := ((ha hg).mul hi).sub ((hg.mul hi).pow 2)
  hr.snd.snd.mul (ht.sub (hr.snd.fst.pow 2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {s : Set E} {R : E → Run}

variable [Base] [Challenge] [KPop] [DPop] [BaseLaw]

lemma rig_load {f} (hr : RigOn R s) (hf : RigOn f s)
    (hm : MapsTo f s (domain w)) :
    RigOn (fun x => (R x).load (f x)) s := by
  intro p hp he
  exact disc_load (hr hp he)
    (Asymptotic.Disc.pmap ((Disc.const _).add (Asymptotic.Disc.pmap (hf hp he) _).neg) _)
    (fun x hx => surf_close (hm (he x hx)))

end

/-! ## Estimating the stress -/

variable {r : Run}

/-- Model elastic stress before averaging. -/
def stress (n : Ypk) := Q * (Q * dz (dz (dep n)))

lemma stress_good (hn : n ∈ domain w) : Good w (stress n) :=
  ((mass_dep hn).good.dz.dz.mul_left profile_Q.macro profile_Q.real).mul_left
    profile_Q.macro profile_Q.real

open BoreBounds

abbrev stressCost := zCost.had fCost

lemma stress_over (hn : n ∈ domain w) : WOver (stress n) tWeight univ stressCost :=
  let h := (mass_dep hn).dz
  (Q_over.mul (Q_over.mul (h.bound.dz h.good.macro.z))).mono (by cost_le)

/-- Accuracy in the model stress. -/
abbrev defect : Cost := .const (Real.exp (-0.578))

private lemma factor_gap (a b c : Qpkt) :
    a * c - b = (a - b) * c + b * (c - 1) := by
  rw [sub_mul, mul_sub, mul_one, sub_add_sub_cancel]

namespace DirectRun

variable [Base] (h : DirectRun μ w n r)
include h

lemma ou : WOver r.u tWeight univ (.const 1) := by
  rw [← sub_add_cancel r.u Q]
  exact (h.u.add Q_over).mono (by cost_le)

lemma om : WOver r.m tWeight univ (.const 1) := by
  rw [← sub_add_cancel r.m 1]
  exact (h.m.add .one).mono (by cost_le)

/-- Approximate a material derivative by the unperturbed axial derivative. -/
lemma freeze {f : Qpkt} (hf : Macro w f)
    (ho : WOver f tWeight univ (.const (Real.exp (-0.42)))) :
    WOver (r.along f - Q * dz f) tWeight univ (.const (Real.exp (-0.85))) := by
  have he : r.along f - Q * dz f =
      P⁻¹ • dt f + (r.u - Q) * dz f + r.v * da f := by
    rw [Run.along, sub_mul]; abel
  rw [he]
  have ht := ho.dt hf.wide.t
  exact (((ht.smul _).add (h.u.mul (ho.dz hf.z))).add
    (h.v.mul ho.da)).mono (by cost_le)

section Global
variable [Challenge] [KPop] [DPop] [BaseLaw] (hn : n ∈ domain w)
include hn

/-- Apply to vertical motion (the static part drops out). -/
lemma slope_err :
    WOver (r.along (surf n) - Q * dz (dep n)) tWeight univ (.const (Real.exp (-0.85))) := by
  rw [surf_along]
  have hd := mass_dep hn
  exact h.freeze hd.good.macro (hd.bound.mono (by cost_le))

lemma slope : WOver (r.along (surf n)) tWeight univ (.const (Real.exp (-0.42))) := by
  rw [← sub_add_cancel (r.along (surf n)) (Q * dz (dep n))]
  exact ((h.slope_err hn).add (Q_over.mul (mass_dep hn).dz.bound)).mono (by cost_le)

/-- Apply again; here we also differentiate the error we had before. -/
lemma acc_err :
    WOver (r.along (r.along (surf n)) - stress n) tWeight univ
      (.const (Real.exp (-0.71))) := by
  have hg := (h.good.slope hn).macro
  have hm := hg.sub (profile_Q.macro.mul (mass_dep hn).good.dz.macro)
  have hd := Q_over.mul ((h.slope_err hn).dz hm.z)
  rw [lsub, pd_mul, profile_Q.dz, zero_mul, zero_add, mul_sub] at hd
  have hs := (h.freeze hg (h.slope hn)).add hd
  rw [sub_add_sub_cancel] at hs
  exact hs.mono (by cost_le)

/-- From that to the main term of radial acceleration:
dividing by 2Y doesn't hurt much. -/
lemma rr_main :
    WOver (r.along (r.along (surf n)) * isurf n - stress n)
      tWeight univ (.const (Real.exp (-0.7))) := by
  rw [factor_gap]
  exact (((h.acc_err hn).mul (isurf_pale hn).bound).add
    ((stress_over hn).mul (isurf_gap hn))).mono (by cost_le)

lemma rr_err :
    WOver (r.rr (surf n) - stress n) tWeight univ (.const (Real.exp (-0.7))) := by
  rw [Run.rr, sub_right_comm _ _ (stress n), sub_right_comm _ _ (stress n), sq, sq]
  have hs := (h.slope hn).mul (isurf_pale hn).bound
  exact (((h.rr_main hn).sub (hs.mul hs)).sub (h.v.mul h.v)).mono (by cost_le)

/-- Leading stress estimate. Main new error from mass deviation
times model stress. -/
lemma load_gap : WOver (r.load n - stress n) tWeight univ defect := by
  rw [Run.load, mul_comm, factor_gap]
  exact (((h.rr_err hn).mul h.om).add ((stress_over hn).mul h.m)).mono (by cost_le)

lemma load_over : WOver (r.load n) tWeight univ (defect ⊔ stressCost) := by
  rw [← sub_add_cancel (r.load n) (stress n)]
  exact (h.load_gap hn).add (stress_over hn)

end Global

/-! ## Far upstream estimate -/

variable {z : 𝓡}

/-- Upstream, material differentiation wins a factor zGain. -/
lemma up_along {f : Qpkt} (hf : Macro w f) {c : ℝ} (hc : 0 < c)
    (ho : WOver f tWeight (ZPatch z) (.const c))
    (hz : ZLeft ‖B‖ z) :
    WOver (r.along f) tWeight (ZPatch z) (.const (c * zGain z)) := by
  have ht := ho.dt hf.wide.t
  have hd := up_dz hz hf ho
  refine (((ht.smul _).add ((h.ou.restrict (subset_univ _)).mul hd)).add
    ((h.up _ hz).mul ho.da)).mono ?_
  cost_le (atoms := [c, zGain z]) [hc, zGain_lower z]

variable (hz : ZLeft ‖B‖ z)
variable [Challenge] [KPop] [DPop] [BaseLaw] (hn : n ∈ domain w)
include hz hn

lemma up_rr : WOver (r.rr (surf n)) tWeight (ZPatch z) (u2 z) := by
  have hs : WOver (r.along (surf n)) tWeight (ZPatch z) (u1 z) := by
    rw [surf_along]
    have hm := mass_dep hn
    exact h.up_along hm.good.macro (Real.exp_pos _) (hm.up hz) hz
  have ha := h.up_along (h.good.slope hn).macro
    (mul_pos (Real.exp_pos _) (zGain_pos _)) hs hz
  have hi := (isurf_pale hn).bound.restrict (subset_univ (ZPatch z))
  have hv := h.up _ hz
  have hr := hs.mul hi
  rw [Run.rr, sq, sq]
  refine (((ha.mul hi).sub (hr.mul hr)).sub (hv.mul hv)).mono ?_
  cost_le (atoms := [zGain z]) [zGain_lower z]

lemma up_load : WOver (r.load n) tWeight (ZPatch z) (u2 z) := by
  refine ((h.om.restrict (subset_univ _)).mul (h.up_rr hz hn)).mono ?_
  cost_le (atoms := [zGain z]) [zGain_lower z]

end DirectRun

/-! ## Averaging -/

/-- Encode multiplication by the averaging weight as a `Vert` operator;
this lets us use a uniform estimate on the full collection map. -/
lemma Profile.vert {p g} (hp : Profile p g) (hn : ‖p‖ ≤ 1) :
    Vert (fun f => p * f) := by
  refine ⟨ContinuousLinearMap.mul 𝓒 _ (p 0), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f
    change p 0 * star f = star (p 0 * f)
    rw [star_mul', hp.base.single.star_zero_eq]
  · intro f
    change p 0 * _ = TrigonometricField.pd _ (p 0 * f)
    rw [TrigonometricField.pd_mul, hp.pd_zero rfl, zero_mul, zero_add]
  · intro f
    change p 0 * _ = TrigonometricField.pd _ (p 0 * f)
    rw [TrigonometricField.pd_mul, hp.pd_zero rfl, zero_mul, zero_add]
  · intro f x hx _ hf
    change ‖p 0 x * f x‖ ≤ _
    exact um_mul_left ((Packet.norm_at_le ..).trans hn) (hf x hx rfl rfl)
  · exact hp.sole.mul_apply

variable [PadPop]

/-- Collect all vertical operations of `press`. -/
def collect : Qpkt →L[𝓒] Ypk :=
  singY.comp (intQ.comp (ContinuousLinearMap.mul 𝓒 _ wt))

def pressL : Qpkt →L[𝓒] Ypk := (-shadeCoeff) • red.comp collect

lemma press_eq (f) : press f = (-shadeCoeff) • red (collect f) := rfl

lemma press_zero : press 0 = 0 := pressL.map_zero

lemma press_sub (f g) : press (f - g) = press f - press g := pressL.map_sub ..

variable [PadPopBounds] {f g : Qpkt}

lemma vert_collect : Vert collect :=
  vert_singY.comp (vert_intQ.comp (wt_profile.vert wt_norm))

lemma press_good (hf : Good w f) : Good w (press f) :=
  (vert_collect.good hf).red.smul _

lemma press_over (hf : Macro w f) {c} (ho : WOver f tWeight univ c) :
    WOver (press f) tWeight univ (‖-shadeCoeff‖ • c) :=
  ((vert_collect.wOver ho).red (vert_collect.isMacro hf).z).smul _

lemma press_agree {J} (hj : IsOpen J) (hf : Agree (Column J) f g) :
    Agree (Column J) (press f) (press g) :=
  ((agree_vert vert_collect hf).red (hj.preimage Frame.z.continuous)).smul _

lemma press_yRate (hf : f.YRate) : Ypk.YRate (press f) :=
  let hw : wt.YRate := fun i =>
    .of_pd_eq_zero (fun _ _ => zero_le_one) (wt_profile.pd_zero rfl i)
  (((hw.mul hf qyRateOK).intQ.singY).red yRateOK).smul _

open LinearMapClass in
lemma press_stress (n : Ypk) : press (stress n) = leading n := by
  have he : cpowN (-Ex.e) / K ^ 2 * K = shadeCoeff := by
    have : K ≠ 0 := (cpowN_pos _).ne'
    unfold shadeCoeff
    field_simp
  rw [press, stress, dep, ← vert_liftQ.dz, ← vert_liftQ.dz, wt_int, Z, lneg, lneg,
    ← (vert_uppY _).dz, ← (vert_uppY _).dz,
    lneg, Elastic.singY_uppY rfl, lneg, neg_smul, smul_neg, neg_neg]
  rw [leading, map_smul_of_tower, Elastic.pad_apply, smul_smul, mul_comm K, he,
    map_smul_of_tower]

namespace DirectRun

variable [Base] [Challenge] [KPop] [DPop] [BaseLaw]
  (h : DirectRun μ w n r) (hn : n ∈ domain w)
include h hn

/-- Approximation by the linear elasticity operator. -/
lemma approx :
    WOver (press (r.load n) - leading n) tWeight univ (.const err) := by
  rw [← press_stress, ← press_sub]
  exact (press_over ((h.good.load hn).sub (stress_good hn)).macro (h.load_gap hn)).mono
    (by rw [norm_neg, shadeCoeff, norm_div]; cost_le)

lemma bound : WOver (press (r.load n)) tWeight univ pCost :=
  (press_over (h.good.load hn).macro (h.load_over hn)).mono
    (by rw [norm_neg, shadeCoeff, norm_div]; cost_le)

lemma up_press (z) (hz : ZLeft ‖B‖ z) :
    WOver (press (r.load n)) tWeight (ZPatch z) (u2 z) := by
  have hm := vert_collect.good (h.good.load hn)
  have hr := (vert_collect.wPatch (h.up_load hz hn)).red hm.macro.z
  refine (hr.smul _).mono ?_
  rw [norm_neg, shadeCoeff, norm_div]
  cost_le (atoms := [zGain z]) [zGain_pos z]

/-- Final pressure budget with leading model response on K.
The downstream gain (pure only) comes directly from reduction. -/
lemma paid (hd : Direct μ w) : Paid μ w (press (r.load n)) (kp (leading n)) where
  good := press_good (h.good.load hn)
  bound := h.bound hn
  approx := by
    have hb := (h.bound hn).sub_kp.add (h.approx hn).kp_only
    rw [ContinuousLinearMap.map_sub, ← add_sub_assoc, sub_add_cancel] at hb
    exact hb.mono (by cost_le)
  up := h.up_press hn _
  down {z} hz hf := by
    obtain rfl := hd hf
    have hm := vert_collect.good (h.good.load hn)
    have hc := (vert_collect.wOver (h.load_over hn)).restrict (subset_univ (ZPatch z))
    refine ((hc.red_far hm.macro hz.1).smul _).mono ?_
    rw [norm_neg, shadeCoeff, norm_div]
    cost_le (atoms := [zGain z]) [zGain_pos z]

end DirectRun

/-! ## Direct operator -/

variable [Base] [Solver]

@[implicit_reducible]
def elasticDirect : Elastic where
  response μ n := press ((solve μ n).load n)

omit [PadPopBounds] in
lemma directFormula : letI := elasticDirect; Formula := by
  let := elasticDirect
  exact ⟨fun _ _ => rfl⟩

variable [Challenge] [KPop] [DPop] [BaseLaw] [SolverLaw]

lemma directLaw : letI := elasticDirect; ElasticLaw := by
  let := elasticDirect
  have d : Direct false .narrow := fun _ => rfl
  constructor
  · intro _ _ hd _ hm
    exact (SolverLaw.direct hd (domain_box hm)).paid (domain_box hm) hd
  · intro μ w hd
    refine (Asymptotic.RigOn.pmap (rig_load (SolverLaw.rig hd) RigOn.id (mapsTo_id _)) pressL).mono ?_
    rintro _ ⟨m, hm, rfl⟩
    exact domain_box hm
  · intro _ _ _ _ hd hd' _ _ hm hm' ha
    have hs := SolverLaw.front hd hd' (domain_box hm) (domain_box hm') ha
    exact press_agree stable_front.isOpen
      (hs.load stable_front.isOpen (domain_box hm) (domain_box hm') ha)
  · intro _ _ _ _ hd hd' _ _ hm hm' ha
    have hs := SolverLaw.precore hd hd' (domain_box hm) (domain_box hm') ha
    exact press_agree stable_precore.isOpen
      (hs.load stable_precore.isOpen (domain_box hm) (domain_box hm') ha)
  · intro _ hm hy
    obtain ⟨hu, hv, hm'⟩ := (SolverLaw.direct d (domain_box hm)).y_rate rfl hy
    exact press_yRate (load_yRate (domain_box hm) hy hu hv hm')
  · intro m hm ha
    have hv := (SolverLaw.direct d (domain_box hm)).noSpin rfl
    have hj : IsOpen {z : 𝓡 | ‖emissionTimescale‖ < ‖z‖} := isOpen_lt continuous_const continuous_norm
    rw [← press_zero]
    exact press_agree hj (load_quiet hj ha
      (fun i x hx h => hv i x hx (lt_trans (by tfast : ‖B‖ < ‖emissionTimescale‖) h)))

end HarmonicTransfer.ElasticDrive.Pad

namespace HarmonicTransfer.ElasticDrive

theorem buildElastic :
    WStep (BaseLaw PadPopBounds Pad.SolverLaw)
      (Elastic Pad.Formula : ElasticLaw) := by
  filter_upwards with _
  intros
  exact ⟨Pad.elasticDirect, Pad.directFormula, Pad.directLaw⟩

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes

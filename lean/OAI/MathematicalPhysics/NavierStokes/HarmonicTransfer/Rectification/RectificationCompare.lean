module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.MomentConservationLaws
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.NormalizedBoreMismatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayoutElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Delivery

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatePropagation.Rules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.MomentEstimatesForBankStep
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Rectification

open Analysis.AsymptoticField ElasticDrive HarmonicTransfer.Frame Packet
open scoped FastPack

section

variable [Scale]

/-! ## The short pass across the interaction -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X}

/-- Across the short core, at a given label. -/
def Pass (l : Label) (f : Packet b) (a : ℝ) : Prop :=
  ∀ x ∈ b.dom, ‖z x‖ ≤ ‖D‖ → ‖f l x‖ ≤ a

theorem pass_active {z : 𝓡} (h : ‖z‖ ≤ ‖D‖) : z ∈ active true :=
  fun hz => not_lt_of_ge (h.trans (by spend2)) hz.1

namespace Pass

variable {l : Label} {f g : Packet b} {a c : ℝ}

theorem mono (h : Pass l f a) (le : a ≤ c) : Pass l f c :=
  fun x hx hz => (h x hx hz).trans le

theorem neg (h : Pass l f a) : Pass l (-f) a := by
  intro x hx hz
  rw [Pack.neg_apply, TrigonometricField.neg_apply, norm_neg]
  exact h x hx hz

theorem add (h : Pass l f a) (k : Pass l g a) : Pass l (f + g) a := by
  intro x hx hz
  rw [Pack.add_apply, TrigonometricField.add_apply]
  exact um_add (h x hx hz) (k x hx hz)

theorem sub (h : Pass l f a) (k : Pass l g a) : Pass l (f - g) a := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem da (h : Pass l f a) : Pass l (da f) a := by
  intro x hx hz
  rw [da_apply, TrigonometricField.smul_apply]
  exact um_smul_left (Label.norm_im_le l) (h x hx hz)

variable [Panel b]

theorem dt (h : Pass l f a) (hl : l.low) {w} (hs : TrigonometricField.TSlow w l (f l)) :
    Pass l (dt f) (w.tRate * a) := by
  intro x hx hz
  have est := hs.dt_add hx fun _ _ ht => h _ (Panel.setT_dom hx ht) (by rwa [z_setT])
  rw [hl.ω_eq, map_zero, mul_zero, zero_smul, add_zero] at est
  rw [Packet.dt, pd_apply]
  exact est

theorem across [ModelVectorSpace X X₀] (h : Pass l (dz f) a)
    (left : ∀ x ∈ b.dom, ‖z x‖ ≤ ‖D‖ → z x ∈ precore → ‖f l x‖ ≤ a) :
    Pass l f (‖D‖ * a) := by
  intro x hx hz
  let t := -D - z x
  have ht : ‖t‖ ≤ ‖D‖ :=
    um_sub (norm_neg D).le hz
  have mem := Panel.step_ez_mem hx
  have hn : 0 ≤ a := (norm_nonneg _).trans (h x hx hz)
  have var : ‖f l (x + t • ez) - f l x‖ ≤ ‖t‖ * a := by
    refine (f l).reg.ni.dc_dirDerivWithin (f l).reg.diff (fun r _ => mem r) fun r hr => ?_
    have hz' : ‖z (x + r • ez)‖ ≤ ‖D‖ := by
      rw [map_add, map_smul, z_ez, smul_eq_mul, mul_one]
      exact um_add hz ((dc_norm_step hr).trans ht)
    rw [← cds_singleton, cds_of_mem_nhds (b.isOpen.mem_nhds (mem r)),
      cds_singleton, ← TrigonometricField.pd_apply _ _ (mem r)]
    exact h _ (mem r) hz'
  have zl : z (x + t • ez) = -D := by simp [t]
  have pre : -D ∈ precore :=
    ⟨by rw [norm_neg]; spend2, neg_neg_of_pos (cpowN_pos _)⟩
  refine um_stay ?_ (um_symm (var.trans (mul_le_mul_of_nonneg_right ht hn)))
  exact (left _ (mem t) (by rw [zl, norm_neg]) (zl.symm ▸ pre)).trans
    (le_mul_of_one_le_left hn (by spend2))

end Pass

end

/-! ## Low particle flux comparison on the short pass -/

section

open Ride Compact

variable [Base] [GratingSpectrum]

/-- Two banks to be compared: linked incoming data and same free profile. -/
structure Compared (s s' : Tick) : Prop where
  bank : s.b = s'.b
  first : s.OK
  second : s'.OK
  link : Linked Pre PreRest s.kit s'.kit s.run s'.run
  sole : Sole (Base.m s.b)
  norm : ‖Base.m s.b‖ ≤ ‖K‖⁻¹ ^ 2

namespace Compared

variable {s s' : Tick} {l : Label}

lemma equation [GrateGood] (hs : s.OK)
    {x} (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖D‖) (l : Label) :
    dz (s.m * s.u) l x = - (dt s.m + da (s.m * s.run.dv)) l x := by
  have h := hs.equation l x hx (front_active _ (pass_active hz))
  have lt : z x < Bw := col_lt (cpowN_pos _).le (hz.trans_lt (by spend2))
  have hd := s.drift_zero l x hx lt
  rw [s.cont_eq, s.v_eq] at h
  simp only [Pack.add_apply, TrigonometricField.add_apply, hd,
    Pack.zero_apply, TrigonometricField.zero_apply, add_zero] at h ⊢
  apply eq_neg_of_add_eq_zero_left
  rwa [← add_assoc, add_comm (dz _ _ _)]

variable [GrateGood]

lemma bulk (hs : s.OK) {x} (hx : x ∈ qSlab.dom) (hz : ‖z x‖ ≤ ‖D‖) :
    At (s.m - Base.m s.b) x (.const (Real.exp (-0.289))) := by
  rw [s.m_eq, s.m₀_eq, add_assoc, add_sub_cancel_left]
  have hi := (hs.inject.size hs.program.size).plain.at_mem hx (Set.mem_univ _)
  have hm := (hs.good.dm.core (z x) x.2 (fun he => he.1.not_ge hz)).plain.at_mem hx
    (mem_qPatch_self _)
  replace hm : At s.run.dm x (.const (Real.exp (-0.289))) := by
    intro l
    refine (hm l).trans ?_
    rw [Cost.eval_smul, Cost.eval_const, Cost.eval_const]
    exact (mul_le_mul_of_nonneg_right (majorant_max ..) (by positivity)).trans (by tfast)
  refine (hi.add hm).mono (sup_le ?_ le_rfl)
  exact ⟨by tfast, by tfast, by tfast⟩

lemma bulkVel (hs : s.OK) (hl : l.low) {p} (h : VelBounds p) :
    Pass l ((s.m - Base.m s.b) * p) (Real.exp (-0.577)) := by
  intro x hx hz
  have hv := (h.bound (z x)).plain.at_mem hx (mem_zPatch_self _)
  exact (((bulk hs hx hz).mul hv).low hl).trans (by tfast)

omit [Base] [GratingSpectrum] [GrateGood] in
lemma slowVel (hl : l.low) {p}
    (h : ∀ z, ‖z‖ ≤ ‖D‖ →
      WOver (dz p) pWeight (ZPatch z) ⟨Real.exp (-0.4), 1, 1⟩) :
    Pass l (dz (p : Qpkt)) (Real.exp (-0.4)) := by
  intro x hx hz
  exact ((h _ hz).plain.at_mem hx (mem_zPatch_self _)).low hl

/-- Momentum difference for velocity relative to free. Strip off the
base-density contribution; its size is larger but we only need it
times a low velocity difference. -/
lemma momentum (hc : Compared s s') (hl : l.low) {p p'}
    (hp : VelBounds p) (hp' : VelBounds p')
    (hz : Pass l (dz p) (Real.exp (-0.4))) (hz' : Pass l (dz p') (Real.exp (-0.4)))
    (h : Pre p p') :
    Pass l (s.m * p - s'.m * p') (Real.exp (-0.577)) := by
  have hv : Pass l (p - p') (‖D‖ * Real.exp (-0.4)) := by
    refine Pass.across ?_ ?_
    · rw [map_sub]; exact hz.sub hz'
    intro x hx _ hr
    rw [Pack.sub_apply, TrigonometricField.sub_apply, h.agree l x hx hr, sub_self, norm_zero]
    exact (Real.exp_pos _).le
  have hv₀ : Pass l (Base.m s.b * (p - p')) (Real.exp (-0.577)) := by
    intro x hx hzx
    rw [hc.sole.mul_apply, TrigonometricField.mul_apply]
    spend2 [hc.norm, hv x hx hzx]
  have e : s.m * p - s'.m * p' =
      Base.m s.b * (p - p') + ((s.m - Base.m s.b) * p - (s'.m - Base.m s'.b) * p') := by
    rw [hc.bank, mul_sub, sub_mul, sub_mul]
    abel
  rw [e]
  exact hv₀.add ((bulkVel hc.first hl hp).sub (bulkVel hc.second hl hp'))

variable (hc : Compared s s')
include hc

lemma axial (hl : l.low) :
    Pass l (s.m * s.run.du - s'.m * s'.run.du) (Real.exp (-0.577)) :=
  momentum hc hl hc.first.good.du hc.second.good.du
    (slowVel hl hc.first.good.du_z) (slowVel hl hc.second.good.du_z) hc.link.du

lemma transverse (hl : l.low) :
    Pass l (s.m * s.run.dv - s'.m * s'.run.dv) (Real.exp (-0.577)) :=
  momentum hc hl hc.first.good.dv hc.second.good.dv
    (slowVel hl hc.first.good.dv_z) (slowVel hl hc.second.good.dv_z) hc.link.dv

lemma incoming (hl : l.low) {x} (hx : x ∈ qSlab.dom) (hr : z x ∈ precore) :
    (s.m - s'.m) l x = 0 := by
  have k {t : Tick} (ht : t.OK) : t.inj l = 0 := by
    by_contra hn
    exact (ht.inj_label hn).elim hl.not_isK hl.not_isD
  rw [s.m_eq, s'.m_eq, s.m₀_eq, s'.m₀_eq, hc.bank,
    Pack.sub_apply, TrigonometricField.sub_apply, sub_eq_zero]
  have h := hc.link.dm l x hx hr
  simp only [Pack.sub_apply, kp_apply, ite_eq_right hl.not_isK, sub_zero] at h
  simp only [Pack.add_apply, k hc.first, k hc.second, add_zero, TrigonometricField.add_apply, h]

lemma time (hl : l.low) :
    Pass l (dt (s.m - s'.m)) (Real.exp (-0.577)) := by
  have h : Pass l (s.m - s'.m) (Real.exp (-0.289)) := by
    have i : Pass l (s.m - Base.m s.b) (Real.exp (-0.289)) :=
      fun _ hx hz => (bulk hc.first hx hz).low hl
    rw [hc.bank] at i
    rw [← sub_sub_sub_cancel_right s.m s'.m (Base.m s'.b)]
    exact i.sub fun _ hx hz => (bulk hc.second hx hz).low hl
  have hs := hc.first.compact_m.wide.sub hc.second.compact_m.wide
  exact (h.dt hl (hs.t l)).mono (by tfast)

/-- Integrate particle continuity per speed bin: derivative of low
axial current difference is small; from small current difference we
recover small low mass difference (division by speed of unit norm). -/
lemma mass (hl : l.low) :
    Pass l (s.m - s'.m) (Real.exp (-0.5765)) := by
  have e : s.m * s.u - s'.m * s'.u =
      speed * (s.m - s'.m) + (s.m * s.run.du - s'.m * s'.run.du) := by
    rw [s.u_eq, s'.u_eq, mul_add, mul_add, mul_comm speed, sub_mul, add_sub_add_comm]
  have hz : Pass l (dz (s.m * s.u - s'.m * s'.u)) (Real.exp (-0.577)) := by
    have h := ((hc.time hl).add (hc.transverse hl).da).neg
    rw [map_sub, map_sub, sub_add_sub_comm] at h
    intro x hx hr
    rw [map_sub, Pack.sub_apply, TrigonometricField.sub_apply, equation hc.first hx hr,
      equation hc.second hx hr, neg_sub_neg, ← neg_sub]
    exact h x hx hr
  have cur : Pass l (s.m * s.u - s'.m * s'.u) (Real.exp (-0.5765)) := by
    refine (hz.across ?_).mono (by tfast)
    intro x hx hz hr
    rw [e, Pack.add_apply, TrigonometricField.add_apply, speed_mul_at _ _ hx,
      hc.incoming hl hx hr, mul_zero, zero_add]
    exact hc.axial hl x hx hz
  have k := cur.sub ((hc.axial hl).mono (by tfast))
  rw [e, add_sub_cancel_right] at k
  intro x hx hr
  have h := k x hx hr
  rw [speed_mul_at _ _ hx, norm_mul] at h
  simpa [norm_of_mem_qBand hx.2] using h

/-- The smallness of the difference of low area moments.

Across this short distance we can compare particle fluxes via the
continuity equation and incoming agreement. The low velocity difference
is especially good because we also have control on its axial derivative.
-/
theorem area (hl : l.low) :
    Pass l (s.out.n - s'.out.n) (Real.exp (-0.716)) := by
  change Pass _ (intQ (s.m - Base.m s.b) - intQ (s'.m - Base.m s'.b)) _
  rw [← map_sub, hc.bank, sub_sub_sub_cancel_right]
  intro x hx hz
  refine (norm_intQ_majorant (b := s.b) hx (Real.exp_pos (-0.5765)).le _ ?_).trans (by tfast)
  intro q hq
  refine ⟨hc.mass hl _ hq hz, fun h => ?_⟩
  have i {t : Tick} (ht : t.OK) (k : majorant t.b q = 0) : t.m l (x, q) = 0 := by
    have ha := ((ht.good.m (z (x, q)) q).plain.at_mem hq (mem_qPatch_self _)).low hl
    exact norm_le_zero_iff.mp (ha.trans k.le)
  rw [Pack.sub_apply, TrigonometricField.sub_apply, i hc.first h, i hc.second (hc.bank ▸ h), sub_self]

end Compared

end

/-! ## Through-core estimate -/

variable {l : Label}

theorem areaInt {f : Ypk} {a} (h : Pass l f a) :
    Pass l (intY .core f) a := by
  intro x hx hz
  have b := point_intY .core f l hx (fun y hy => h (x, y) ⟨hx, hy⟩ hz)
  rwa [Block.len, norm_one, one_mul] at b

theorem transport {f : Skt} (hl : l.low)
    (hs : Macro .wide f) (h : Pass l f (Real.exp (-0.716)))
    (hg : ‖f l‖ ≤ Real.exp (-0.56)) :
    Pass l (dt f + U • dz f) (Real.exp (-1.003)) := by
  refine ((h.dt hl (hs.t l)).mono (by tfast)).add ?_
  have b := (hs.z l).norm_dz_sub
  rw [Width.κ_wide_low hl, map_zero, mul_zero, zero_smul, sub_zero,
    Width.zMax, one_mul] at b
  intro x _ _
  rw [Pack.smul_apply, dz, pd_apply, TrigonometricField.smul_apply]
  exact (norm_smul_le_of_le le_rfl
    ((TrigonometricField.norm_apply_le ..).trans (b.trans hg))).trans (by tfast)

variable [ElasticDrive.Elastic] [DirectMap]
  {s s' : State} {w : Width}

theorem macroN (hs : s.Core true w) : Macro .wide s.N := by
  have bank b := (vert_intY .core).isMacro (hs.trial.rows b).good.n.macro
  have hn : Macro w s.N := (bank _).add (bank _)
  exact hn.wide

variable [Vacuum] [BoreAfter]

theorem kin (hl : l.low) (hs : s.Core true w) :
    Pass l (red s.iF - (dt s.iY + U • dz s.iY)) (Real.exp (-1.003)) :=
  fun _ hx hz => (((BoreAfter.kin hs).plain.at_mem hx (pass_active hz)).low hl).trans (by tfast)

variable (h : s.Core true w) (h' : s'.Core true .narrow)
include h h'

theorem fluxDiff (hl : l.low) (hm : s.Match precore s')
    (hn : Pass l (s.N - s'.N) (Real.exp (-0.716))) :
    Pass l (s.iF - s'.iF) (Real.exp (-1.001)) := by
  have hy : s.iY - s'.iY = -(s.N - s'.N) := by
    simp only [State.iY, State.diY, hm.feed]
    abel
  have motion : Pass l (dt (s.iY - s'.iY) + U • dz (s.iY - s'.iY)) (Real.exp (-1.003)) := by
    refine transport hl (hy.symm ▸ ((macroN h).sub (macroN h')).neg)
      (hy.symm ▸ hn.neg) ?_
    rw [← sub_sub_sub_cancel_right s.iY s'.iY ExteriorPotential.half, Pack.sub_apply]
    spend2 [BoreAfter.y_low h _ hl, BoreAfter.y_low h' _ hl]
  have k := (kin hl h).sub (kin hl h')
  rw [sub_sub_sub_comm, ← map_sub, add_sub_add_comm, ← map_sub, ← smul_sub, ← map_sub] at k
  replace k := k.add motion
  rw [sub_add_cancel] at k
  by_cases ha : Label.m l = 0
  · have dzf : Pass l (dz (s.iF - s'.iF)) (Real.exp (-1.003)) := by
      intro x hx hz
      have i := k x hx hz
      rw [red_apply, ite_eq_left ha, hl.cr_eq, inv_one, one_smul] at i
      rw [dz, pd_apply]
      exact i
    refine (dzf.across ?_).mono (by tfast)
    intro x hx _ hr
    rw [Pack.sub_apply, TrigonometricField.sub_apply,
      hm.iF stable_precore _ _ hx hr, sub_self, norm_zero]
    positivity
  intro x hx hz
  have i := k x hx hz
  rw [red_apply, ite_eq_right ha] at i
  exact i.trans (by tfast)

variable [ElasticDrive.Base] [GratingSpectrum] [Challenge] [KPop] [DPop] [Ride.Solver]
  [BaseLaw] [GrateGood]
  [CoreLocality] [ActiveLaw] [ActiveCore]

theorem quiet (hf : s.feed = s'.feed)
    (hg : s.gr.part Label.isD = s'.gr.part Label.isD) : Quiet s.iF := by
  intro l hl x hx hx₁
  have hm := CoreLocality.precore h h' hf hg
  have hc b : Compared (s.tick true w b) (s'.tick true .narrow b) :=
    ⟨rfl, h.trial.tick b, h'.trial.tick b,
      ActiveLaw.pre h.trial h'.trial hm hg b, (BaseLaw.m_base b).only, BaseLaw.m_norm b⟩
  have rows {t : State} {v} (ht : t.Core true v) b :
      t.rows b = (t.tick true v b).out :=
    congrFun (ActiveCore.output ht).symm b
  have area b : Pass l ((s.rows b).n - (s'.rows b).n) (Real.exp (-0.716)) := by
    rw [rows h, rows h']
    exact (hc b).area hl
  have hn : Pass l (s.N - s'.N) (Real.exp (-0.716)) := by
    rw [State.N, State.N, add_sub_add_comm, ← map_sub, ← map_sub]
    exact (areaInt (area _)).add (areaInt (area _))
  have hz : ‖x.2‖ ≤ ‖D‖ := hx₁.trans (by tfast)
  have hd := fluxDiff h h' hl hm hn x hx hz
  have hi := (BoreAfter.low h').f_near l hl x hx (pass_active hz) (hz.trans (by tfast))
  rw [Pack.sub_apply, TrigonometricField.sub_apply] at hd
  exact um_pass hd (hi.trans (by tfast))

end

public theorem through : WStep
    (BaseLaw GrateGood
      CoreLocality ActiveLaw ActiveCore BoreAfter) (: ThroughLaw) := by
  filter_upwards
  intros
  exact ⟨fun h h' => quiet h h'⟩

end HarmonicTransfer.Rectification

end

end OAI.MathematicalPhysics.NavierStokes

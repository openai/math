module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Mail
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Bridge
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Regular pulse families give regular marked news families -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

open scoped Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Filter
open Kerr (x polar ang)
open SmoothBranching.NP (cyl)
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Topology

open Matrix

namespace Delivery
open SmoothBranching SmoothBranching.Extensions

/-- News obtained by a time derivative on each generator. -/
def report (σ : News) : News :=
  fun p => (-2:ℝ) • deriv (fun t => σ (tx t (sp p))) (p 0)

/-- Symmetric trace-free angular tensors. -/
def stf (N : V 3) : Submodule ℝ (Mat 3 3) where
  carrier := {m | m.IsSymm ∧ m *ᵥ N = 0 ∧ m.trace = 0}
  zero_mem' := ⟨isSymm_zero, zero_mulVec _, trace_zero ..⟩
  add_mem' {m n} hm hn := ⟨hm.1.add hn.1, by rw [add_mulVec, hm.2.1, hn.2.1, add_zero],
    by rw [trace_add, hm.2.2, hn.2.2, add_zero]⟩
  smul_mem' a m hm := ⟨hm.1.smul a, by rw [smul_mulVec, hm.2.1, smul_zero],
    by rw [trace_smul, hm.2.2, smul_zero]⟩

variable {p : V 4} {N : V 3} {σ : News}

lemma cyl_tx (hN : N ∈ News.sky) (t) : tx t N ∈ cyl := by
  change sp _ ∈ News.sky
  rw [sp_tx]
  exact hN

lemma dt (h : σ.Smooth) (hp : p ∈ cyl) :
    HasDerivAt (fun t => σ (tx t (sp p))) (pd 0 σ p) (p 0) := by
  simpa only [tx_sp] using hasDerivAt_tx_left (x := sp p)
    ((h.angular _ (cyl_tx hp (p 0))).cd.differentiableAt (by decide))

lemma report_pd (h : σ.Smooth) (hp : p ∈ cyl) :
    report σ p = (-2:ℝ) • pd 0 σ p := by rw [report, (dt h hp).deriv]

lemma report_stf (h : σ.Smooth) (hp : p ∈ cyl) : report σ p ∈ stf (sp p) := by
  have hh (t) : σ (tx t (sp p)) ∈ stf (sp p) :=
    let a := h.angular _ (cyl_tx hp t)
    ⟨a.symm, by simpa only [sp_tx] using a.tangent, a.trace⟩
  rw [report_pd h hp]
  refine (stf _).smul_mem _ ((stf _).closed_of_finiteDimensional.mem_of_tendsto
    (dt h hp).tendsto_slope (.of_forall (fun t => ?_)))
  exact ((stf _).smul_mem _ ((stf _).sub_mem (hh _) (hh _)) : _)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma cd_report {w : P → V 4} {z} (dw : ContDiffAt ℝ ∞ w z) {f : P → News}
    (df : ContDiffAt ℝ ∞ (Function.uncurry f) (z,w z)) :
    ContDiffAt ℝ ∞ (fun y => report (f y) (w y)) z := by
  let g (y) (t) := f y (tx t (sp (w y)))
  have dg : ContDiffAt ℝ ∞ (Function.uncurry g) (z, w z 0) :=
    ContDiffAt.comp (f := fun x => (x.1,tx x.2 (sp (w x.1)))) (g := Function.uncurry f) (z,w z 0)
      (by rwa [tx_sp])
      (contDiffAt_fst.prodMk (contDiffAt_snd.tx ((dw.comp _ contDiffAt_fst).sp)))
  have d := dg.fderiv (contDiffAt_pi.mp dw 0) (by decide)
  exact (d.clm_apply (contDiffAt_const (c := 1)) |>.const_smul (-2:ℝ) : _)

lemma cd_report_family {f : P → News} {z}
    (df : ContDiffAt ℝ ∞ (Function.uncurry f) (z,p)) :
    ContDiffAt ℝ ∞ (fun x => report (f x.1) x.2) (z,p) := by
  exact cd_report (f := fun x => f x.1) contDiffAt_snd
    (df.comp (f := fun x => (x.1.1,x.2)) ((z,p),p) (contDiffAt_fst.fst.prodMk contDiffAt_snd))

lemma path_degree (h : σ.Smooth) (N) :
    (fun t => σ (tx t N)) = (fun t => σ (tx t (dir N))) := by
  funext t
  simpa only [sp_tx, tx_zero] using h.degree (tx t N)

lemma smooth_report (h : σ.Smooth) : News.Smooth (report σ) where
  angular p hp :=
    let m := report_stf h hp
    ⟨cd_report (f := fun _ => σ) contDiffAt_id ((h.angular p hp).cd.comp (p,p) contDiffAt_snd),
      m.1, m.2.1, m.2.2⟩
  degree p := by rw [report, path_degree h, report, sp_tx, tx_zero]
  zero t := by
    simp only [report, sp_tx, h.zero, deriv_const, smul_zero]

lemma diff_path (h : σ.Smooth) (N t) :
    DifferentiableAt ℝ (fun s => σ (tx s N)) t := by
  by_cases hn : N = 0
  · simp only [hn, h.zero]; exact differentiableAt_const _
  rw [path_degree h]
  exact (hasDerivAt_tx_left
    ((h.angular _ (cyl_tx (rad_dir hn) t)).cd.differentiableAt (by decide))).differentiableAt

lemma report_add {τ : News} (h : σ.Smooth) (h' : τ.Smooth) :
    report (σ + τ) = report σ + report τ := by
  funext p
  simp only [report, Pi.add_apply]
  rw [deriv_fun_add (diff_path h ..) (diff_path h' ..), smul_add]

lemma report_smul (a : ℝ) (σ : News) : report (a • σ) = a • report σ := by
  funext p
  change (-2:ℝ) • deriv (a • (fun t => σ (tx t (sp p)))) (p 0) = a • report σ p
  rw [deriv_const_smul_field, smul_comm, report]

/-- Algebraic linear extension for seeing preservation of affine families,
without assuming the intercept or slope of such a family smooth a priori. -/
lemma report_extension :
    ∃ L : News →ₗ[ℝ] News, ∀ σ : News, σ.Smooth → report σ = L σ := by
  let m : Submodule ℝ News :=
    { carrier := {σ | σ.Smooth}
      zero_mem' := News.Smooth.zero'
      add_mem' := News.Smooth.add
      smul_mem' := fun a _ h => News.Smooth.smul h a }
  let r : m →ₗ[ℝ] News :=
    { toFun := fun σ => report σ
      map_add' := fun σ τ => report_add σ.property τ.property
      map_smul' := fun a σ => report_smul a σ }
  obtain ⟨L,h⟩ := r.exists_extend
  exact ⟨L,fun σ hs => DFunLike.congr_fun h.symm ⟨σ,hs⟩⟩

lemma support_report {r : ℝ} (h : ∀ q, r ≤ |q 0| → σ q = 0) (hp : r < |p 0|) :
    report σ p = 0 := by
  have he : (fun t => σ (tx t (sp p))) =ᶠ[𝓝 (p 0)] (fun _ => 0) :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds hp)).mono fun t ht => h _ ht.le
  rw [report, he.deriv_eq, deriv_const, smul_zero]

lemma family_report {D : Set P} {f} (h : PulseFamily D f) :
    PulseFamily D (fun z => report (f z)) where
  smooth z hz := smooth_report (h.smooth z hz)
  cd z hz p hp := cd_report_family (h.cd z hz p hp)
  support := by
    obtain ⟨r,hr⟩ := h.support
    exact ⟨r+1, fun z hz _ hp => support_report (hr z hz) ((lt_add_one _).trans_le hp)⟩

variable {B : Bridge} {T L : Tilt} {S : Beam} {a : ℝ}

lemma late_mail (h : B.Good) (hs : Sweep T L) (ha : T a = straight a)
    (hz : ∀ q : Sky, q.2 ≠ 0 → q.1 ≤ a → S q = 0) :
    (B.mail T S).Late B a := by
  intro v hv N hN
  change B.ship T S _ = 0
  have hp := sky_ne (h.cyl_send v hN)
  have ht : B.whenCut T (B.send v N) ≤ a := (hs.mono hN).le_iff_le.mp (by
    rw [Bridge.whenCut, h.ray_send v hN, h.decode_send v hN, hs.target, ha, aim_straight]
    exact hv)
  rw [B.ship_eq T S hp, h.ray_send v hN, hz _ (Bridge.pick_spec hN).1 ht, map_zero]

lemma tendsto_late (h : B.Good) {x : Notice} (hl : x.Late B a) (hN : N ∈ News.sky) :
    Tendsto (fun t => x.σ (tx t N)) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := h.bounded_above a
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop M] with t ht
  have hp := cyl_tx hN t
  have hn := h.sky_ray (sky_ne hp)
  have e := h.send_decode hp
  rw [← e]
  refine (hl _ (le_of_not_gt fun hg => ht.not_ge ?_) _ hn).symm
  have e' := hM _ hg.le _ hn
  rw [e, tx_zero] at e'
  exact e'

lemma good_late (h : B.Good) (hs : Sweep T L) (ha : T a = straight a)
    (hl : Live L S univ) (hz : ∀ q : Sky, q.2 ≠ 0 → q.1 ≤ a → S q = 0) :
    (B.mail T S).Good ∧ (B.mail T S).Late B a :=
  let d := h.smooth_ship hs hl
  let l := late_mail h hs ha hz
  ⟨⟨smooth_report d, d, fun _ => tendsto_late h l, fun _ => report_pd d⟩, l⟩

/-- AP bounded cuts land at bounded marking times. -/
lemma bounded (h : B.Good) (hs : Sweep T L) (a : ℝ) :
    ∃ r, ∀ p, sp p ≠ 0 → r ≤ |p 0| → a ≤ |B.whenCut T p| := by
  let f (x : ℝ × V 3) := B.send (aim (T x.1) x.2) x.2 0
  have c : ContinuousOn f (Icc (-a) a ×ˢ News.sky) := by
    intro x hx
    have dt := (hs.cdT.contDiffAt.comp x contDiffAt_fst)
    have d := (h.cd_send (aim (T x.1) x.2) hx.2).comp x
      ((contDiff_aim.comp_contDiffAt x (dt.prodMk contDiffAt_snd)).prodMk contDiffAt_snd)
    exact (contDiffAt_pi.mp d 0).continuousAt.continuousWithinAt
  obtain ⟨r,hr⟩ := (isCompact_Icc.prod compact_sky).bddAbove_image c.abs
  refine ⟨r+1,fun p hp hb => le_of_not_gt fun hg => (lt_add_one r).not_ge (hb.trans ?_)⟩
  have hn := h.sky_ray hp
  apply hr
  refine ⟨(B.whenCut T p,B.ray p), ⟨abs_le.mp hg.le, hn⟩, ?_⟩
  simp only [f, hs.target, Bridge.whenCut, h.decode_time _ hn]

lemma family_ship {D : Set P} {s : P → Beam}
    (h : B.Good) (hs : Sweep T L)
    (d : ∀ z ∈ D, ∀ q : Sky, q.2 ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry s) (z,q))
    (w : ∀ᶠ z in 𝓝ˢ D, Weight 2 (s z))
    (c : ∃ a, ∀ z ∈ D, ∀ q : Sky, q.2 ≠ 0 → a ≤ |q.1| → s z q = 0) :
    PulseFamily D (fun z => B.ship T (s z)) where
  smooth z hz := by
    apply h.smooth_ship hs
    exact ⟨fun _ => hs.cdL.contDiffAt,
      fun _ _ hu => hs.pos _ (n_sky hu),
      fun _ u hu => (d z hz (_,u) hu).comp (f := fun q => (z,q)) _
        (contDiffAt_const.prodMk contDiffAt_id),
      (w.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds⟩
  cd z hz _ hp := (h.cd_ship hs (f := Function.uncurry s) (sky_ne hp)
    (w.filter_mono (nhds_le_nhdsSet hz)) (d z hz) : _)
  support := by
    obtain ⟨a,ha⟩ := c
    obtain ⟨r,hr⟩ := bounded h hs a
    refine ⟨r,fun z hz p hb => ?_⟩
    by_cases hp : sp p = 0
    · exact B.ship_axis _ _ hp
    rw [B.ship_eq _ _ hp, ha z hz _ (Bridge.pick_spec (h.sky_ray hp)).1 (hr p hp hb), map_zero]

lemma linearity (h : B.Good) (hs : Sweep T L) :
    ∃ F : Beam →ₗ[ℝ] News, ∀ S, Live L S univ → ∀ S' : Beam,
      (∀ p : Sky, p.2 ≠ 0 → S' p = S p) → F S' = (B.mail T S).f := by
  obtain ⟨l,hl⟩ := report_extension
  let r : Beam →ₗ[ℝ] News :=
    ⟨⟨B.ship T, B.ship_add T⟩, B.ship_smul T⟩
  refine ⟨l.comp r,fun S hS S' e => ?_⟩
  change l (B.ship T S') = report (B.ship T S)
  rw [hl _ (h.smooth_ship hs hS)]
  congr 1
  funext p
  by_cases hp : sp p = 0
  · rw [B.ship_axis _ _ hp, B.ship_axis _ _ hp]
  rw [B.ship_eq _ _ hp, B.ship_eq _ _ hp, e _ (Bridge.pick_spec (h.sky_ray hp)).1]

end Delivery

theorem mailProvider : MailAPI where
  good_late := Delivery.good_late
  family h hs d w c := (Delivery.family_report (Delivery.family_ship h hs d w c) : _)
  family_shear h hs d w c := (Delivery.family_ship h hs d w c : _)
  linearity := Delivery.linearity
  affine h hs hl he y := by
    choose! c d e using he y
    obtain ⟨l,r⟩ := Delivery.linearity h hs
    refine ⟨l c,l d,fun b hb => ?_⟩
    rw [← map_smul, ← map_add]
    exact (r _ (hl _ hb) _ (fun p hp => (e p hp b hb).symm)).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

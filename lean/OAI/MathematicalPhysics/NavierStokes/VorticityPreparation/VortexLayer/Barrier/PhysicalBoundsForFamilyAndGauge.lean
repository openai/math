module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Barrier.PhysicalBoundsAndContinuation

/-!
# Physical bounds for the family and a gauge for the variation

Paper I: the physical-space low-order control of the derivative uses
an independent impulse, i.e. a new gauge for the derivative vorticity.
Here in fact we take a (tiny-step) difference quotient. The impulse is
transported on the velocity for the positive step; its source includes
the velocity difference quotient crossed with the vorticity at parameter
zero. Thus no derivative on that vorticity; a bootstrap and the same passive
bound as for a single run will suffice.

This gives physical safety (`Barrier.safe`).
-/

open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.VortexLayer.Barrier

open Set Analysis.AsymptoticField Chamber
open scoped Topology ContDiff FastVector

variable [RealTheory]

structure Batch (l : Line) (h : ℕ) (M : ℝ) : Prop extends l.RunsOK h M where
  ledger : Ledger l.p h

namespace Batch
variable {l : Line} {h : ℕ} {M : ℝ} (hb : Batch l h M) (f : Fluid)

section

omit [RealTheory]

private lemma secant_curl {f g : R3 → R3} {x : R3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : ℝ) :
    curl (a • (f - g)) x = a • (curl f x - curl g x) :=
  (curl_op.const_smul a _ x).trans (congrArg (a • ·) (curl_op.sub hf hg))

private lemma source_curl {f g w v : R3 → R3} {x : R3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hw : DifferentiableAt ℝ w x) (hd : coordDivergence w x = 0) (hv : DifferentiableAt ℝ v x)
    (a : ℝ) :
    curl (fun y => (a • (f - g)) y + cross ((a • v) y) (w y)) x =
      a • (curl f x - curl g x - lieTwo v w x) := by
  have h : DifferentiableAt ℝ (a • v) x := hv.const_smul _
  have h' : DifferentiableAt ℝ (a • (f - g)) x := (hf.sub hg).const_smul _
  have hl : lieTwo (a • v) w x = a • lieTwo v w x := lieTwo_op.const_smul_left a v w x
  rw [curl_op.add h' (differentiableAt_cross h hw),
    secant_curl hf hg, ← neg_lieTwo_of_coordDivergence_zero h hw hd,
    hl, ← sub_eq_add_neg, ← smul_sub]

private lemma affine {X : Type*} [AddCommGroup X] [Module ℝ X]
    (p : Param) (x y : X) :
    y = p.factor • ((x + p.step true • y) - (x + p.step false • y)) := by
  simp [Param.step, Param.factor, (p.eps_pos 5).ne']

end

include hb

lemma trial {a : ℝ} (ha : a ∈ Icc (-1) 1) : Trial (l.atPar a) f h M :=
  ⟨hb.run a ha f, hb.ledger⟩

lemma pair (i : Bool) : Trial (l.pair i) f h M :=
  hb.trial f (l.p.step_mem i)

lemma geometry : l.s.Good l.p := (hb.pair .visc true).schedule

lemma pos : 0 < l.s.L := hb.geometry.L_pos

variable [ImpulseTheory] [rich : Rich l.p M]

lemma at_safe {a : ℝ} (ha : a ∈ Icc (-1) 1) : (l.atPar a).Safe f h (M ^ 5) := by
  have : Rich (l.atPar a).p M := rich
  exact (hb.trial f ha).safe

lemma safe (i : Bool) : (l.pair i).Safe f h (M ^ 5) :=
  hb.at_safe f (l.p.step_mem i)

local notation "J" => l.p.I f

lemma drift : Drift l.p l.s f 1 ((l.pair true).vel f) := by
  have : Rich (l.pair true).p M := rich
  exact (hb.pair f true).full.goodDrift

lemma vel (i : Bool) : CxRPer 9 l.s.L ((l.pair i).vel f) J :=
  (hb.safe f i).vel_reg.of_le (by quota_order)

lemma vort (i : Bool) : CxPer 9 l.s.L ((l.pair i).ω f) J :=
  (hb.safe f i).ω_reg.of_le (by quota_order)

/-- Vorticity difference quotient. -/
def dz (l : Line) (f : Fluid) : Field :=
  fun t => l.p.factor • ((l.pair true).ω f t - (l.pair false).ω f t)

/-- Velocity induced by the difference quotient. -/
def du (l : Line) (f : Fluid) : Field :=
  fun t => biotSavart l.s.L (dz l f t)

/-- Total velocity difference quotient. -/
def dv (l : Line) (f : Fluid) : Field :=
  l.dambient f + du l f

/-- One-form source. -/
def charge (l : Line) (f : Fluid) : Field :=
  fun t x => l.dsource f t x + cross (dv l f t x) ((l.pair false).ω f t x)

/-- The independent impulse for this secant. -/
def gauge (l : Line) (f : Fluid) : Field :=
  impulse l.s.L (fun _ => l.p.nu f) ((l.pair true).vel f)
    (charge l f) (l.p.start f) (l.dinit f)

lemma dz_reg : CxPer 9 l.s.L (dz l f) J :=
  ((hb.vort f true).sub (hb.vort f false)).smul_time
    (c := fun _ => l.p.factor) continuousOn_const

lemma du_reg : CxPer 9 l.s.L (du l f) J :=
  (hb.dz_reg f).biotSavart hb.pos

lemma charge_reg : CxRPer 9 l.s.L (charge l f) J := by
  have hv : CxRPer 9 l.s.L (dv l f) J :=
    ((hb.dambient_reg f).of_le (by quota_order)).add
      ((hb.du_reg f).cxRPer hb.pos isCompact_Icc) hb.pos
  exact ((hb.dsource_reg f).of_le (by quota_order)).add
    (hv.bil0 ((hb.vort f false).cxRPer hb.pos isCompact_Icc) hb.pos .cross) hb.pos

lemma dv_eq {t} (ht : t ∈ J) :
    dv l f t = l.p.factor • ((l.pair true).vel f t - (l.pair false).vel f t) := by
  have hu : du l f t = l.p.factor •
      (biotSavart l.s.L ((l.pair true).ω f t) - biotSavart l.s.L ((l.pair false).ω f t)) := by
    rw [du, dz, biotSavart_smul, biotSavart_sub ((hb.vort f true).contDiff ht).continuous
      ((hb.vort f false).contDiff ht).continuous (.inl hb.pos)]
  have ha : l.dambient f t =
      l.p.factor • ((l.pair true).ambient f t - (l.pair false).ambient f t) := by
    rw [Line.pair, Line.pair, Line.atPar_ambient, Line.atPar_ambient]
    exact affine l.p (l.ambient f t) _
  rw [dv, Pi.add_apply, ha, hu, ← smul_add, sub_add_sub_comm]
  rfl

lemma dz_eq :
    VorticityEquation (fun _ => l.p.nu f) ((l.pair true).vel f) (fun t => curl (charge l f t))
      (dz l f) J := by
  have hv (i) t (ht : t ∈ J) := ((hb.vel f i).slice t ht).smooth.of_le (show 1 ≤ _ by decide)
  have hz (i) t (ht : t ∈ J) := ((hb.vort f i).contDiff ht).of_le (show 2 ≤ _ by decide)
  refine (((hb.safe f true).vorts.difference (hb.safe f false).vorts
    (hv true) (hv false) (hz true) (hz false)).const_smul l.p.factor).congr_F ?_
  intro t ht
  funext x
  have hs (i) :=
    ((hb.pair f i).source_reg.slice t ht).smooth.differentiable (by quota_order) x
  have ha : l.dsource f t = l.p.factor •
      ((l.pair true).source f t - (l.pair false).source f t) := by
    rw [Line.pair, Line.pair, Line.atPar_source, Line.atPar_source]
    exact affine l.p (l.source f t) _
  have hd : coordDivergence ((l.pair false).ω f t) x = 0 := by
    rw [← (hb.safe f false).curl_eq t ht]
    exact coordDivergence_curl ((((hb.safe f false).m_reg.contDiff ht).of_le
      (by quota_order)).contDiffAt)
  dsimp only
  unfold charge
  rw [hb.dv_eq f ht, ha]
  exact source_curl (hs true) (hs false) ((hz false t ht).differentiable (by decide) x) hd
    (((hv true t ht).differentiable (by decide) x).sub
      ((hv false t ht).differentiable (by decide) x)) _

omit hb [ImpulseTheory] rich [RealTheory] in
lemma initial (l : Line) (f : Fluid) : gauge l f (l.p.start f) = l.dinit f :=
  impulse_initial

lemma impulse_eq :
    CxPer 3 l.s.L (gauge l f) J ∧
    Impulses (fun _ => l.p.nu f) ((l.pair true).vel f) (charge l f) (gauge l f) J :=
  solve_impulse_real (k := 3) (by decide) hb.pos (hb.drift f).lo (hb.drift f).short
    (l.p.nu_nonneg f) (hb.vel f true) (hb.charge_reg f)
    ((input_per (hb.dinit f)).of_le (by quota_order))

lemma gauge_curl : ∀ t ∈ J, curl (gauge l f t) = dz l f t := by
  refine curl_match hb.pos (hb.drift f).lo (l.p.nu_nonneg f)
    ((hb.vel f true).of_le (by decide)) ((hb.charge_reg f).of_le (by decide))
    (hb.impulse_eq f).1 ((hb.dz_reg f).of_le (by decide))
    (hb.impulse_eq f).2 (hb.dz_eq f) ?_
  have ha : l.dinit f = l.p.factor • ((l.pair true).init f - (l.pair false).init f) :=
    affine l.p (l.init f) _
  have hi i : (l.pair i).ω f (l.p.start f) = _ := initial_ω (l.pair i) f
  rw [initial, ha, dz, hi true, hi false]
  funext x
  have hd i := (input_per (hb.pair f i).init).smooth.differentiable (by quota_order) x
  exact secant_curl (hd true) (hd false) _

/-! ## Secant bootstrap -/

variable {t : ℝ}

lemma vort_loc (ht : t ∈ J) (i : Bool) :
    Localized l.p l.s t 4 (M ^ 5 / l.p.R t) (l.p.eps 20) ((l.pair i).ω f t) :=
  ⟨(hb.safe f i).ω_size t ht, fun x hx => ((hb.safe f i).tail t ht x hx).2⟩

lemma charge_loc (ht : t ∈ J) (hu : ∀ x, ‖du l f t x‖ * l.p.R t ^ (1.8 : ℝ) ≤ 1) :
    Localized l.p l.s t 4 (M / l.p.R t ^ (2 : ℝ)) (l.p.eps 15) (charge l f t) := by
  have hr := l.p.rangeI ht
  have hv x : ‖dv l f t x‖ ≤ l.p.R t ^ (-1.2 : ℝ) := by
    rw [dv, Pi.add_apply, Pi.add_apply]
    pay [hu x, (hb.dambient f t ht x trivial).norm_le, hr]
  have hc x := norm_cross_le (dv l f t x) ((l.pair false).ω f t x)
  have hz := hb.vort_loc f ht false
  have hs x := (hb.dsource f t ht x trivial).norm_le
  constructor
  · intro x
    rw [charge]
    pay [hc x, hz.size x, hv x, hs x, hr]
  · intro x hx
    rw [charge]
    pay [hc x, hz.tail x hx, hv x, hs x, hr]

omit [ImpulseTheory] in
lemma initial_small (x : R3) :
    ‖gauge l f (l.p.start f) x‖ ≤ M / l.p.R (l.p.start f) ^ (2 : ℝ) := by
  rw [initial]
  pay [(hb.dinit f).small x, l.p.rangeI (l.p.start_mem_I f)]

lemma conditional (ht : t ∈ J)
    (hu : ∀ s ∈ Icc (l.p.start f) t, ∀ x, ‖du l f s x‖ * l.p.R s ^ (1.8 : ℝ) ≤ 1) :
    ∀ x, ‖gauge l f t x‖ ≤ M ^ 4 / l.p.R t ^ 2 := by
  have hw : Window l.p f t := ⟨ht.1, ht.2⟩
  have hd := hb.drift f
  have hd' : Drift l.p l.s f t ((l.pair true).vel f) :=
    ⟨hw, hb.geometry, fun s hs => hd.jet s (hw.subset hs)⟩
  have hr : Rider l.p l.s f t M .cov ((l.pair true).vel f)
      (charge l f) (gauge l f) 2 4 (l.p.eps 15) := by
    refine ⟨hd', le_rfl, by norm_num, ⟨by norm_num, by norm_num⟩,
      ((hb.impulse_eq f).1.mono hw.subset).of_le (by decide),
      transport_cov ((hb.impulse_eq f).2.mono hw.subset),
      .of_support (hb.initial_small f) (l.p.eps_pos _).le ?_,
      fun s hs => hb.charge_loc f (hw.subset hs) (hu s hs)⟩
    rw [initial]
    intro x hx
    exact core_mono _ _ _ (show (2 : ℝ) ≤ 4 by norm_num) ((hb.dinit f).support hx)
  have := (hr.localized .mild (right_mem_Icc.mpr hw.lo)).size
  norm_num at this
  exact this

lemma recovery (ht : t ∈ J)
    (hg : ∀ x, ‖gauge l f t x‖ ≤ M ^ 4 / l.p.R t ^ 2) (x : R3) :
    ‖du l f t x‖ * l.p.R t ^ (1.8 : ℝ) < 1 := by
  have hr := l.p.rangeI ht
  have hz y : ‖dz l f t y‖ ≤ (l.p.eps 6)⁻¹ := by
    rw [dz, Pi.smul_apply, Pi.sub_apply]
    pay [(hb.vort_loc f ht true).size y, (hb.vort_loc f ht false).size y, hr]
  have hu : ‖du l f t x‖ ≤ M ^ 5 / l.p.R t ^ 2 :=
    velocity hb.geometry hb.ledger (l.p.I_subset f ht)
      (((hb.impulse_eq f).1.contDiff ht).of_le (by decide))
      (hb.gauge_curl f t ht) hg hz x
  pay [hu, hr]

lemma du_bound : ∀ t ∈ J, ∀ x, ‖du l f t x‖ * l.p.R t ^ (1.8 : ℝ) ≤ 1 := by
  refine bootstrap _ hb.pos ?_ ?_ ?_
    (fun t ht h => hb.recovery f ht (hb.conditional f ht h))
  · exact (hb.du_reg f).continuousOn.norm.mul
      (((l.p.continuous_R.comp continuous_fst).rpow_const
        (fun _ => .inl (l.p.R_pos _).ne')).continuousOn)
  · intro t ht i x
    dsimp only
    rw [(hb.du_reg f).per t ht i x]
  · refine hb.recovery f (l.p.start_mem_I f) (fun y => ?_)
    pay [hb.initial_small f y, l.p.rangeI (l.p.start_mem_I f)]

lemma all_safe : l.Safe h (M ^ 5) := by
  refine ⟨fun _ ha f => hb.at_safe f ha, fun f => ?_⟩
  refine ⟨gauge l f, (hb.impulse_eq f).1.of_le (by decide), hb.gauge_curl f,
    fun t ht x => ?_⟩
  have hg := hb.conditional f ht
    (fun s hs => hb.du_bound f s (Icc_subset_Icc_right ht.2 hs)) x
  pay [hg, l.p.rangeI ht]

end Batch

/-- The family is safe at cost `M^5` given cost-`M` inputs and sufficient margins. -/
theorem safe [ImpulseTheory] {l : Line} {h : ℕ} {M : ℝ} [Rich l.p M]
    (run : l.RunsOK h M) (fund : Ledger l.p h) : l.Safe h (M ^ 5) :=
  Batch.all_safe ⟨run, fund⟩

end VorticityPreparation.VortexLayer.Barrier

end

end OAI.MathematicalPhysics.NavierStokes

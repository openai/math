module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Barrier.PassiveBoundInUnwindingRegime
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Roadmap
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.RealTheory
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-!
# Physical bounds and continuation

We work first on a prefix where the chamber exists. Assuming provisionally
the (weaker) bounds on the velocity piece `u` and its derivative, the total
velocity is a good drift, so the passive estimates give the sharp sizes of
impulse and vorticity. The vorticity estimate also suffices to get the crude
high norms within budget. This closes the provisional bounds via
Biot–Savart. The estimates then allow continuation on the full interval.

Paper I: “Size and localization during unwinding”, in the case where we
start directly with a small impulse. Both fluids are covered.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.VortexLayer.Barrier

open Set Analysis.AsymptoticField Chamber
open scoped Topology ContDiff FastVector
local notation "D " => fderiv ℝ

/-!
## Tools for the physical-space bootstrap

The velocity and its gradient are recovered from the impulse and vorticity
with only a logarithmic cost for the tiny-scale cutoff. At the very high
end we allow very large crude bounds from chamber energy; the ledger is what
we need on the scales to pay for these, along with other absolute and
order-dependent constants.

We also record a bootstrap principle.
-/

section

variable {p : Param} {s : Schedule} {f : Fluid} {h : ℕ} {K M : ℝ}

/-- Derivative count at handoff. We run the chamber at order `quota h + 11`,
with crude high norms through `quota h + 6` for vorticity and `quota h + 5`
for velocity. -/
def quota (h : ℕ) := h + 64

/-- Allow this much for inputs to a chamber high-norm estimate. -/
abbrev gross (p : Param) (a : ℝ) := ((p.eps a)⁻¹) ^ 4

/-- Price of the energy estimate with exponent `c`. -/
def Fee (p : Param) (a b : ℝ) (c : ℕ) : Prop :=
  (gross p a * Real.exp p.G) ^ c * gross p a ≤ (p.eps b)⁻¹

structure Ledger [RealTheory] (p : Param) (h : ℕ) : Prop where
  kernel : chamberBSC ≤ p.G
  singular : singularC 3 newtonC ≤ p.G
  direction : directionC ≤ p.G
  curl : ‖3 * pdCost (quota h + 17) 1 1‖ ≤ p.G
  chamber : Fee p 1 1.5 (high_real (quota h + 6)).choose
  impulse : Fee p 1.5 2 (impulse_high_real (quota h)).choose

section Scales
variable [Scale] {l : RepresentativeSequence Param}

private lemma fee_evt (hs : Scales l) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (c : ℕ) :
    Ev i, Fee (l i) a b c := by
  filter_upwards [hs.eps_pow hab (↑(5 * c + 4 : ℕ) : ℝ)] with i hi
  have he : Real.exp (l i).G ≤ ((l i).eps a)⁻¹ := by
    rw [Param.eps, Real.exp_neg, inv_inv, Real.exp_le_exp]
    exact Real.self_le_rpow_of_one_le (le_trans (by norm_num) (l i).two_G) ha
  rw [Real.rpow_natCast] at hi
  unfold Fee gross
  refine le_trans ?_ (inv_anti₀ ((l i).eps_pos b) hi)
  rw [← inv_pow, pow_add, pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by pay [])
  exact pow_le_pow_left₀ (by pay []) (by pay [he]) _

lemma ledger [RealTheory] (hs : Scales l) (h : ℕ) : Ev i, Ledger (l i) h := by
  filter_upwards [hs.huge_G chamberBSC, hs.huge_G (singularC 3 newtonC),
    hs.huge_G directionC, hs.huge_G ‖3 * pdCost (quota h + 17) 1 1‖,
    fee_evt hs le_rfl (show (1 : ℝ) < 1.5 by norm_num) (high_real (quota h + 6)).choose,
    fee_evt hs (by norm_num) (show (1.5 : ℝ) < 2 by norm_num) (impulse_high_real (quota h)).choose]
      with i h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end Scales

section
variable (p : Param) [rich : Rich p M]
include rich

-- Intermediate crude scale joins.
lemma gap :
    (p.eps 1.5) ^ (1e-30 : ℝ) ≤ p.eps 1 ∧
    (p.eps 2) ^ (1e-30 : ℝ) ≤ p.eps 1.5 :=
  ⟨Rich.eps_gap p (by norm_num), Rich.eps_gap p (by norm_num)⟩

end

lemma Window.short {b : ℝ} (hw : Window p f b) : b - p.start f ≤ 4 :=
  (hw.length (right_mem_Icc.mpr hw.lo)).2.trans (by norm_num)

lemma period (hs : s.Good p) : 1 ≤ s.L ∧ s.L ≤ p.geom := by
  refine ⟨?_, hs.cost⟩
  pay [hs.r_one, hs.room, hs.L_pos]

section

variable (hs : s.Good p) [rich : Rich p M] {t : ℝ} {m z : R3 → R3}
include rich

private lemma loss : 0 ≤ Real.log (p.G / p.eps 10) ∧ Real.log (p.G / p.eps 10) ≤ p.G ^ 11 := by
  rw [Real.log_div p.G_pos.ne' (p.eps_pos _).ne', Param.eps, Real.log_exp, sub_neg_eq_add]
  have h := Real.log_nonneg (show 1 ≤ p.G by pay [])
  constructor <;> pay [h, Real.log_le_self p.G_pos.le]

include hs

private lemma sees (x : R3) : SeesAtMost s.L p.G m x :=
  .inl ⟨hs.L_pos, by pay [period hs]⟩

variable [RealTheory]

lemma velocity [ImpulseTheory] (cash : Ledger p h) (ht : t ∈ Icc (0 : ℝ) 1)
    (hm : ContDiff ℝ 1 m) (hc : curl m = z)
    (hval : ∀ x, ‖m x‖ ≤ M ^ 4 / p.R t ^ 2)
    (hcurl : ∀ x, ‖z x‖ ≤ (p.eps 6)⁻¹)
    (x : R3) : ‖biotSavart s.L z x‖ ≤ M ^ 5 / p.R t ^ 2 := by
  subst z
  refine (biotSavart_curl_value hm (sees hs x) (p.eps_pos 10) (by pay [])
    (fun y _ => hval y) (fun y _ => hcurl y)).trans ?_
  pay [cash.direction, loss (p := p), p.range ht]

lemma gradient [KernelTheory] (cash : Ledger p h) (ht : t ∈ Icc (0 : ℝ) 1)
    (hval : ∀ x, ‖z x‖ ≤ M ^ 4 / p.R t)
    (hz : JetBoundOn 1 1 1 z univ (p.eps 2)⁻¹)
    (x : R3) : ‖D (biotSavart s.L z) x‖ ≤ M ^ 5 / p.R t := by
  refine (biotSavart_log hz (sees hs x) (p.eps_pos 10) (by pay []) hval).trans ?_
  pay [cash.singular, loss (p := p), p.range ht]

end

/-- First exit argument, on a periodic cell. -/
lemma bootstrap {L a b : ℝ} (g : ℝ → R3 → ℝ) (hL : 0 < L)
    (hc : ContinuousOn (fun z => g z.1 z.2) (Icc a b ×ˢ univ))
    (hp : ∀ t ∈ Icc a b, IsPer L (g t))
    (hi : ∀ x, g a x < 1)
    (hs : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, ∀ x, g s x ≤ 1) → ∀ x, g t x < 1) :
    ∀ t ∈ Icc a b, ∀ x, g t x ≤ 1 := by
  let U : Set (ℝ × R3) := Icc a b ×ˢ closure (perBox L)
  have hU : IsCompact U := isCompact_Icc.prod (isCompact_closure_perBox L)
  let S := U ∩ (fun z => g z.1 z.2) ⁻¹' Ici 1
  have hS : IsCompact S :=
    hU.of_isClosed_subset
      ((hc.mono (prod_mono Subset.rfl (subset_univ _))).preimage_isClosed_of_isClosed
        hU.isClosed isClosed_Ici) inter_subset_left
  have bad {t x} (ht : t ∈ Icc a b) (hx : 1 ≤ g t x) : ∃ y, (t, y) ∈ S := by
    obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
    exact ⟨_, ⟨ht, subset_closure hk⟩, hx.trans_eq ((hp t ht).perShift x k).symm⟩
  intro r hr z
  by_contra! hz
  obtain ⟨y, hy⟩ := bad hr hz.le
  obtain ⟨⟨t, x⟩, ⟨⟨ht, _⟩, hx⟩, hm⟩ := hS.exists_isMinOn ⟨_, hy⟩ continuous_fst.continuousOn
  change t ∈ Icc a b at ht
  change 1 ≤ g t x at hx
  refine (hs t ht ?_ x).not_ge hx
  intro s hst w
  have cw : ContinuousOn (fun u => g u w) (Icc a s) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hu => ⟨Icc_subset_Icc_right (hst.2.trans ht.2) hu, trivial⟩)
  by_contra! hw
  obtain ⟨u, hu, he⟩ := intermediate_value_Ioo hst.1 cw ⟨hi w, hw⟩
  obtain ⟨v, hv⟩ := bad (t := u) ⟨hu.1.le, hu.2.le.trans (hst.2.trans ht.2)⟩ he.ge
  exact hu.2.not_ge (hst.2.trans (hm hv))

/-! ## Jet and order bookkeeping -/

/-- Order inequalities (also after casting to the smoothness index). -/
macro &"quota_order" : tactic =>
  `(tactic| (norm_cast <;> (try unfold quota) <;> (try unfold din) <;> omega))

variable {k : ℕ} {A : ℝ} {z : R3 → R3}

lemma input_per (hz : GoodInit p s f h K z) :
    SpatiallyPeriodic (h + 83 : ℕ) s.L z :=
  ⟨hz.crude.contDiff, hz.per⟩

lemma jet_bc (hz : JetBoundOn k 1 1 z univ A) : bcNorm k z ≤ A :=
  hz.sup_le univ_nonempty

end

/-! ## Estimates on a successful prefix -/

variable [RealTheory]

/-- Pointwise frame of assumptions for one run. `M` is input cost and margin. -/
structure Trial (r : Run) (f : Fluid) (h : ℕ) (M : ℝ) : Prop
    extends r.OK f h M where
  ledger : Ledger r.p h

/-- Successful prefix. -/
structure Start (r : Run) (f : Fluid) (h : ℕ) (M b : ℝ) : Prop
    extends Trial r f h M, Window r.p f b where
  regular : Regular (quota h + 11 : ℕ) r.s.L (r.ν f) (r.ambient f)
    (fun t => curl (r.source f t)) (r.p.start f) (curl (r.init f)) b

/-- The provisional assumption is that this is at most one. -/
def test (r : Run) (f : Fluid) (t : ℝ) (x : R3) :=
  max (‖r.u f t x‖ * r.p.R t ^ (1.8 : ℝ))
      (‖D (r.u f t) x‖ * r.p.R t ^ (0.8 : ℝ))

variable {r : Run} {f : Fluid} {h : ℕ} {M b t : ℝ}

namespace Trial

variable (hr : Trial r f h M)
include hr

lemma pos : 0 < r.s.L := hr.schedule.L_pos

lemma data_ω : SpatiallyPeriodic (quota h + 17 : ℕ) r.s.L (curl (r.init f)) :=
  (input_per hr.init).lin hr.pos .curl (by quota_order)

lemma src_ω : CxRPer (quota h + 17 : ℕ) r.s.L (fun t => curl (r.source f t)) (r.p.I f) :=
  hr.source_reg.lin hr.pos .curl (by quota_order)

variable [Rich r.p M]

lemma initial_m_jet :
    JetBoundOn (h + 83) 1 1 (r.init f) univ (gross r.p 1) :=
  hr.init.crude.weaken (by pay [r.p.cash])

lemma initial_ω_jet :
    JetBoundOn (quota h + 17) 1 1 (curl (r.init f)) univ (gross r.p 1) :=
  ((hr.init.crude.order (by quota_order)).curl zero_lt_one).weaken
    (by pay [r.p.cash, hr.ledger.curl])

lemma src_ω_jet (ht : t ∈ r.p.I f) :
    JetBoundOn (quota h + 17) 1 1 (curl (r.source f t)) univ (r.p.eps 25) :=
  (((hr.source_tiny _ ht).order (by quota_order)).curl zero_lt_one).weaken
    (by pay [hr.ledger.curl])

end Trial

omit [RealTheory] in
lemma initial_m (r : Run) (f : Fluid) : r.m f (r.p.start f) = r.init f :=
  impulse_initial

omit [RealTheory] in
lemma initial_ω (r : Run) (f : Fluid) : r.ω f (r.p.start f) = curl (r.init f) :=
  chamber_initial

namespace Start

variable (hs : Start r f h M b)
include hs

lemma restrict (ht : t ∈ Icc (r.p.start f) b) : Start r f h M t :=
  ⟨hs.toTrial, ⟨ht.1, ht.2.trans hs.hi⟩, hs.regular.mono ht.2⟩

lemma ωReg : CxPer (quota h + 11 : ℕ) r.s.L (r.ω f) (Icc (r.p.start f) b) :=
  hs.regular.cx

lemma ωEq : VorticityEquation (r.ν f) (r.vel f) (fun t => curl (r.source f t)) (r.ω f)
    (Icc (r.p.start f) b) :=
  hs.regular.eqn

-- Using ImpulseTheory as the kernel API.
variable [ImpulseTheory]

lemma uReg : CxPer (quota h + 11 : ℕ) r.s.L (r.u f) (Icc (r.p.start f) b) :=
  hs.ωReg.biotSavart hs.pos

lemma velReg : CxRPer (quota h + 11 : ℕ) r.s.L (r.vel f) (Icc (r.p.start f) b) :=
  ((hs.ambient_reg.mono hs.subset).of_le (by quota_order)).induced_of_cxPer
    hs.ωReg hs.pos isCompact_Icc

omit [ImpulseTheory] in
lemma ambientDiff (ht : t ∈ Icc (r.p.start f) b) : Differentiable ℝ (r.ambient f t) :=
  (hs.ambient_reg.slice t (hs.subset ht)).smooth.differentiable (by quota_order)

lemma uDiff (ht : t ∈ Icc (r.p.start f) b) : Differentiable ℝ (r.u f t) :=
  (hs.uReg.slice t ht).smooth.differentiable (by quota_order)

lemma velDiv (ht : t ∈ Icc (r.p.start f) b) : coordDivergence (r.vel f t) = 0 := by
  have hu : coordDivergence (r.u f t) = 0 :=
    coordDivergence_biotSavart ((hs.ωReg.slice t ht).smooth.of_le (by quota_order)) (.inl hs.pos)
  funext x
  exact (coordDivergence_op.add (hs.ambientDiff ht x) (hs.uDiff ht x)).trans
    (by rw [hs.ambient_div t (hs.subset ht), hu, Pi.zero_apply, add_zero])

lemma impulse :
    CxPer (quota h + 5 : ℕ) r.s.L (r.m f) (Icc (r.p.start f) b) ∧
    Impulses (r.ν f) (r.vel f) (r.source f) (r.m f) (Icc (r.p.start f) b) :=
  solve_impulse_real (by quota_order) hs.pos hs.lo hs.short (r.p.nu_nonneg f)
    hs.velReg
    ((hs.source_reg.mono hs.subset).of_le (by quota_order))
    ((input_per hs.init).of_le (by quota_order))

lemma match_curl :
    ∀ t ∈ Icc (r.p.start f) b, curl (r.m f t) = r.ω f t :=
  curl_match hs.pos hs.lo (r.p.nu_nonneg f)
    (hs.velReg.of_le (by quota_order)) ((hs.source_reg.mono hs.subset).of_le (by quota_order))
    (hs.impulse.1.of_le (by quota_order)) (hs.ωReg.of_le (by quota_order))
    hs.impulse.2 hs.ωEq (by rw [initial_m, initial_ω])

/-! ## Passive estimates -/

variable [Rich r.p M]

lemma drift (testOK : ∀ t ∈ Icc (r.p.start f) b, ∀ x, test r f t x ≤ 1) :
    Drift r.p r.s f b (r.vel f) := by
  unfold test at testOK
  have he t : r.vel f t = r.ambient f t + r.u f t := rfl
  refine ⟨hs.toWindow, hs.schedule, fun t ht => ?_⟩
  rw [he, add_sub_right_comm]
  have hr := hs.range ht
  intro x hx
  have j : JetBoundAt 1 2 (r.p.G * r.p.R t)⁻¹ (r.u f t) x (r.p.R t ^ (-1.5 : ℝ)) := by
    refine ⟨((hs.uReg.slice t ht).smooth.of_le (by quota_order)).contDiffAt, ?_⟩
    rw [jetNorm_one]
    pay [testOK t ht x, hr]
  exact (((hs.pert t (hs.subset ht) x hx).mono (by decide) (by norm_num) (by pay [hr])).add
    j).weaken (by pay [hr])

variable (hd : Drift r.p r.s f b (r.vel f))
include hd

lemma mLocal (ht : t ∈ Icc (r.p.start f) b) :
    Localized r.p r.s t 3 (M ^ 4 / r.p.R t ^ 2) (r.p.eps 20) (r.m f t) := by
  have hr : Rider r.p r.s f b M .cov (r.vel f) (r.source f) (r.m f) 2 2 (r.p.eps 25) := by
    refine ⟨hd, le_rfl, by norm_num, ⟨by norm_num, by norm_num⟩,
      hs.impulse.1.of_le (by quota_order), transport_cov hs.impulse.2, ?_, ?_⟩
    · rw [initial_m]
      refine .of_support (fun x => ?_) (r.p.eps_pos _).le hs.init.support
      pay [hs.init.small x, hs.range hs.start]
    · intro t ht
      have hq x := (hs.source_tiny t (hs.subset ht) x trivial).norm_le
      exact ⟨fun x => by pay [hq x, hs.range ht], fun x _ => by pay [hq x]⟩
  have := hr.localized .strong ht
  norm_num at this
  exact this

lemma ωLocal (ht : t ∈ Icc (r.p.start f) b) :
    Localized r.p r.s t 3 (M ^ 4 / r.p.R t) (r.p.eps 20) (r.ω f t) := by
  have hr : Rider r.p r.s f b M .vec (r.vel f) (fun t => curl (r.source f t))
      (r.ω f) 1 2 (r.p.eps 25) := by
    refine ⟨hd, le_rfl, by norm_num, ⟨by norm_num, by norm_num⟩,
      hs.ωReg.of_le (by quota_order),
      transport_vec hs.ωEq (fun _ => hs.velDiv), ?_, ?_⟩
    · rw [initial_ω]
      refine .of_support (fun x => ?_) (r.p.eps_pos _).le hs.init.curl_support
      pay [hs.init.curl_small x, hs.range hs.start]
    · intro t ht
      have hq x := (hs.src_ω_jet (hs.subset ht) x trivial).norm_le
      exact ⟨fun x => by pay [hq x, hs.range ht], fun x _ => hq x⟩
  have := hr.localized .strong ht
  norm_num at this
  exact this

lemma low (t) (ht : t ∈ Icc (r.p.start f) b) (x) : ‖r.ω f t x‖ ≤ r.p.G := by
  pay [(hs.ωLocal hd ht).size x, hs.range ht]

/-! ## Crude high norms -/

lemma ωHigh (ht : t ∈ Icc (r.p.start f) b) :
    JetBoundOn (quota h + 6) 1 1 (r.ω f t) univ (r.p.eps 1.5)⁻¹ := by
  have hp := period hs.schedule
  refine ((((hs.ωReg.of_le (by quota_order)).slice t ht).bc hs.pos).bound).weaken ?_
  refine le_trans ((high_real (quota h + 6)).choose_spec (B := gross r.p 1)
    hs.pos hs.lo hs.short (r.p.nu_nonneg f) (by pay []) (by pay [])
    (by pay [hp]) (by pay [hp])
    ((hs.ambient_reg.mono hs.subset).of_le (by quota_order))
    ((hs.src_ω.mono hs.subset).of_le (by quota_order))
    hs.ωReg hs.ωEq ?_ ?_ ?_ (hs.low hd) hd.deriv t ht) ?_
  · rw [initial_ω]
    exact jet_bc (hs.initial_ω_jet.order (by quota_order))
  · intro t ht
    exact (jet_bc ((hs.ambient_high t (hs.subset ht)).order (by quota_order))).trans
      (by pay [])
  · intro t ht
    exact (jet_bc ((hs.src_ω_jet (hs.subset ht)).order (by quota_order))).trans
      (by pay [])
  · refine le_trans ?_ hs.ledger.chamber
    exact le_mul_of_one_le_right (by positivity) (by pay [])

lemma velHigh (ht : t ∈ Icc (r.p.start f) b) :
    JetBoundOn (quota h + 5) 1 1 (r.vel f t) univ (gross r.p 1.5) := by
  have hu := JetBoundOn.biotSavart (hs.ωHigh hd ht) hs.pos
  rw [← chamberBSC] at hu
  exact (((hs.ambient_high t (hs.subset ht)).order (by quota_order)).add
    (hu.order (by quota_order))).weaken (by pay [hs.ledger.kernel, period hs.schedule, gap r.p])

lemma mHigh (ht : t ∈ Icc (r.p.start f) b) :
    JetBoundOn (quota h) 1 1 (r.m f t) univ (r.p.eps 2)⁻¹ := by
  have hp := period hs.schedule
  have hg := gap r.p
  have hm : SpatiallyPeriodic (quota h) r.s.L (r.m f t) :=
    (hs.impulse.1.slice t ht).of_le (by quota_order)
  refine (hm.bc hs.pos).bound.weaken ?_
  refine le_trans ((impulse_high_real (quota h)).choose_spec
    (A := gross r.p 1.5) (B := gross r.p 1.5)
    hs.pos hs.lo hs.short (r.p.nu_nonneg f) (by pay [hg]) (by pay [])
    (by pay [hp, hg]) (by pay [hp, hg]) (by pay [hg])
    (hs.velReg.of_le (by quota_order))
    ((hs.source_reg.mono hs.subset).of_le (by quota_order))
    hs.impulse.1 hs.impulse.2 ?_ (fun _ ht => jet_bc (hs.velHigh hd ht)) ?_
    hd.deriv t ht) hs.ledger.impulse
  · rw [initial_m]
    exact (jet_bc (hs.initial_m_jet.order (by quota_order))).trans (by pay [hg])
  · intro t ht
    exact (jet_bc ((hs.source_tiny t (hs.subset ht)).order (by quota_order))).trans
      (by pay [hg])

/-! ## Closing the bootstrap -/

omit hd in
private theorem recovery (ht : t ∈ Icc (r.p.start f) b)
    (hm : ∀ x, ‖r.m f t x‖ ≤ M ^ 4 / r.p.R t ^ 2)
    (hz : ∀ x, ‖r.ω f t x‖ ≤ M ^ 4 / r.p.R t)
    (hjet : JetBoundOn 1 1 1 (r.ω f t) univ (r.p.eps 2)⁻¹) (x : R3) :
    test r f t x < 1 := by
  have hu : ‖r.u f t x‖ ≤ M ^ 5 / r.p.R t ^ 2 :=
    velocity hs.schedule hs.ledger (hs.unit ht)
      ((hs.impulse.1.slice t ht).smooth.of_le (by quota_order))
      (hs.match_curl t ht) hm (fun y => by pay [hz y, hs.range ht]) x
  have hg : ‖D (r.u f t) x‖ ≤ M ^ 5 / r.p.R t :=
    gradient hs.schedule hs.ledger (hs.unit ht) hz hjet x
  unfold test
  pay [hu, hg, hs.range ht]

private theorem improves (ht : t ∈ Icc (r.p.start f) b) (x : R3) :
    test r f t x < 1 :=
  hs.recovery ht (hs.mLocal hd ht).size (hs.ωLocal hd ht).size
    (((hs.ωHigh hd ht).order (by quota_order)).weaken (by pay [gap r.p])) x

omit hd

private theorem base (x : R3) : test r f (r.p.start f) x < 1 := by
  have h := hs.range hs.start
  refine hs.recovery hs.start ?_ ?_ ?_ x
  · rw [initial_m]
    exact fun y => by pay [hs.init.small y, h]
  · rw [initial_ω]
    exact fun y => by pay [hs.init.curl_small y, h]
  · rw [initial_ω]
    exact (hs.initial_ω_jet.order (by quota_order)).weaken (by pay [])

lemma goodDrift : Drift r.p r.s f b (r.vel f) := by
  refine hs.drift (bootstrap (test r f) hs.pos ?_ ?_ hs.base ?_)
  · have hr (q : ℝ) : Continuous (fun z : ℝ × R3 => r.p.R z.1 ^ q) :=
      (r.p.continuous_R.comp continuous_fst).rpow_const fun _ => .inl (r.p.R_pos _).ne'
    exact (hs.uReg.continuousOn.norm.mul (hr _).continuousOn).sup
      ((hs.uReg.continuousOn_fderiv (by quota_order)).norm.mul (hr _).continuousOn)
  · intro t ht i x
    have hp := hs.uReg.per t ht
    rw [test, test, hp i x, hp.fderiv i x]
  · intro t ht htest x
    have ht' := hs.restrict ht
    exact ht'.improves (ht'.drift htest) (right_mem_Icc.mpr ht.1) x

end Start

/-! ## Continuation to full time -/

namespace Trial

variable [ImpulseTheory] [Rich r.p M]
variable (hr : Trial r f h M)
include hr

lemma full : Start r f h M 1 := by
  have hw : Window r.p f 1 := ⟨(r.p.start_lt_one f).le, le_rfl⟩
  refine ⟨hr, hw, regular_real (by quota_order) hr.pos hw.lo hw.short (r.p.nu_nonneg f)
    (hr.ambient_reg.of_le (by quota_order)) hr.src_ω hr.data_ω (r.p.eps 1.5)⁻¹ ?_⟩
  intro t ht hreg
  have hs : Start r f h M t := ⟨hr, ⟨ht.1, ht.2⟩, hreg⟩
  have ht' := right_mem_Icc.mpr ht.1
  exact jet_bc ((hs.ωHigh hs.goodDrift ht').order (by quota_order))

lemma safe : r.Safe f h (M ^ 5) := by
  have hs := hr.full
  have hd := hs.goodDrift
  refine {
    m_reg := hs.impulse.1.of_le (by quota_order)
    ω_reg := hs.ωReg.of_le (by quota_order)
    vel_reg := hs.velReg.of_le (by quota_order)
    vel_div := fun _ => hs.velDiv
    curl_eq := hs.match_curl
    initial := initial_m r f
    impulse := hs.impulse.2
    vorts := hs.ωEq
    one := by pay [r.p.cash]
    m_size := fun t ht x => by pay [(hs.mLocal hd ht).size x, hs.range ht]
    ω_size := fun t ht x => by pay [(hs.ωLocal hd ht).size x, hs.range ht]
    tail := ?_
    m_crude := fun _ => hs.mHigh hd
    ω_crude := fun _ ht =>
      ((hs.ωHigh hd ht).order (by quota_order)).weaken (by pay [gap r.p])
    vel_crude := fun _ ht =>
      ((hs.velHigh hd ht).order (by quota_order)).weaken (by pay [gap r.p])
    jet_b := hd.jet }
  intro t ht x hx
  have hf : x ∉ core r.p r.s t 3 := fun h3 => hx (core_mono _ _ _ (by norm_num) h3)
  exact ⟨(hs.mLocal hd ht).tail x hf, (hs.ωLocal hd ht).tail x hf⟩

end Trial
end VorticityPreparation.VortexLayer.Barrier

end

end OAI.MathematicalPhysics.NavierStokes

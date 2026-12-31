module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Lights
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.TransportBoundsAndLocalization
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Regions and rates for unwinding

A spire specifies one region at a time. It carries a mild frame;
those rolling (roll=1) follow the depth R, those parked (roll=0)
can propagate even constant amplitudes. We set up the geometry
and rates and give a first application to longitude passengers.
-/

open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.LP

open Filter Set
open scoped Topology ContDiff FastVector

/-- Common drift and diffusion hypotheses. -/
structure Wind (d : Rigging) (s : Segment) (ν : ℝ → ℝ) (σ : ℝ) (v : Field R3) : Prop where
  reg : CxRPer 1 d.L v s.I
  div : ∀ t ∈ s.I, coordDivergence (v t) = 0
  regν : ContinuousOnR ν s.I
  diff : σ ∈ Icc 0 d.p.V⁻¹
  diffν : ∀ t ∈ s.I, |ν t - σ ^ 2| ≤ σ ^ 2 / d.p.tierBudget 159000
  vel : ∀ t ∈ s.I, ∀ x, ‖v t x - d.H t x‖ ≤ d.R t ^ (-1.27 : ℝ)
  strain : ∀ t ∈ s.I, ∀ x, ‖fderiv ℝ (v t - d.H t) x‖ ≤ d.R t ^ (-0.25 : ℝ)

/-- Estimates used for longitude passengers in a continuing chart. -/
structure Through (d : Rigging) (s : Segment) (ν : ℝ → ℝ) (v : Field R3) (χ : Field ℝ) : Prop where
  impulse {f g} :
    Impulses ν v g f s.I → CxPer 2 d.L f s.I →
    f s.a = 0 → Small d.p s f →
    (∀ t ∈ s.I, ∀ x, 0.03 ≤ χ t x → ‖g t x‖ ≤ d.R t ^ (-2.21 : ℝ)) →
    ∀ t ∈ s.I, ∀ x, 0.04 ≤ χ t x → ‖f t x‖ ≤ d.R t ^ (-2.20 : ℝ)
  scalar {f g : Field ℝ} :
    Passive ν v g f s.I → CxPer 2 d.L f s.I →
    f s.a = 0 → Small d.p s f →
    (∀ t ∈ s.I, ∀ x, 0.03 ≤ χ t x → ‖g t x‖ ≤ d.R t ^ (-3.21 : ℝ)) →
    ∀ t ∈ s.I, ∀ x, 0.04 ≤ χ t x → ‖f t x‖ ≤ d.R t ^ (-3.20 : ℝ)

namespace Descent

variable {d : Rigging} {s : Segment} {a : Air ℝ} {k : Kind}
  {t : ℝ} {x : R3}

/-- Size of advector error allowed. -/
abbrev gust (d : Rigging) (t : ℝ) := d.R t ^ (-1.27 : ℝ)

/-- Late (post-g) real mild regime on a segment. -/
structure Watch (d : Rigging) (s : Segment) (a : Air ℝ) : Prop
    extends Office d.p (LP.arena d) s a where
  ok : d.OK
  lo : d.g ≤ s.a
  hi : s.b ≤ d.f
  quiet : ∀ t x, QuietAt d.p a t x
  vel : ∀ t ∈ s.I, ∀ x, ‖a.err (LP.arena d) t x‖ ≤ gust d t
  mild : ∀ t ∈ s.I, ∀ x, MildAt d.p (LP.arena d) a t x

/-- Zero coupled advection in the air; reserve the coupling for diffusivity variations. -/
def breeze (ν ν' : ℝ → ℝ) (σ : ℝ) (v : Field R3) : Air ℝ := ⟨v, 0, ν, ν', σ⟩

variable {ν ν' : ℝ → ℝ} {σ : ℝ} {v : Field R3}

lemma set_watch (hd : d.OK)
    (hs : s.Good) (lo : d.g ≤ s.a) (hi : s.b ≤ d.f)
    (hw : Wind d s ν σ v)
    (hc : ContinuousOnR ν' s.I)
    (hd' : ∀ t ∈ s.I, |ν' t| ≤ σ ^ 2 / d.p.tierBudget 159000) :
    Watch d s (breeze ν ν' σ v) := by
  have r := hd.arena s
  have hr t (ht : t ∈ s.I) := hd.r_slow (Icc_subset_Icc lo hi ht)
  have err : (breeze ν ν' σ v).err (arena d) = v - d.H := by
    funext t x
    rw [Air.err, ofRealVec_real]
    rfl
  refine ⟨⟨hs, r, hw.reg, .zero, hw.regν, hc, hw.div,
    fun _ _ => coordDivergence_op.zero, hw.diff, hw.diffν, hd'⟩,
    hd, lo, hi, ?_, err.symm ▸ hw.vel, ?_⟩
  · intro t x
    change ‖imVec ℝ (v t x)‖ ≤ σ / d.p.tierBudget 0 ∧ ‖(0 : R3)‖ ≤ σ / d.p.tierBudget 0
    rw [← ofRealVec_real (v t x), imVec_ofRealVec, norm_zero]
    constructor <;> payfund [hw.diff.1]
  · intro t ht x
    refine .of_small rfl ?_ ?_
    · rw [err, Pi.sub_apply, Pi.sub_apply]
      payfund [hw.vel t ht x, (hr t ht).1]
    · rw [err, Pi.sub_apply]
      payfund [hw.strain t ht x, (hr t ht).1]

lemma watch (hd : d.OK)
    (hs : s.Good) (lo : d.g ≤ s.a) (hi : s.b ≤ d.f)
    (hw : Wind d s ν σ v) :
    Watch d s (breeze ν 0 σ v) :=
  set_watch hd hs lo hi hw
    (continuousOnR_of_continuousOn continuousOn_const)
    (fun _ _ => abs_zero.le.trans (by payfund [hw.diff.1]))

/-- Rate is `r` times the winding rate. -/
def Rolling (d : Rigging) (s : Segment) (r : ℝ) (ρ : ℝ → R3) : Prop :=
  ∀ t ∈ s.I, ρ t = r • rate d.R t

/-- Mask ready for transport, with rolling fraction and hot frame. -/
structure Spire (d : Rigging) (s : Segment) (a : Air ℝ) (r : ℝ) (χ : Field ℝ) :
    Prop where
  shade : Shade d.p (arena d) s a χ
  roll : r ∈ Icc 0 1
  wick : ∃ e : Reed, e.Good d.p (arena d) s ∧ Rolling d s r e.ρ ∧
    ∀ t ∈ s.I, ∀ x, 0.02 ≤ χ t x → e.TameAt d.p t x

namespace Watch

variable (h : Watch d s a)
include h

lemma start : s.a ∈ s.I := ⟨le_rfl, h.segment.le⟩

lemma stage : s.I ⊆ Icc d.g d.f := Icc_subset_Icc h.lo h.hi

lemma release_le : release ≤ s.a := h.ok.rg.trans h.lo

lemma released : s.I ⊆ Icc release d.f := Icc_subset_Icc h.release_le h.hi

lemma ground : Ground d.p (LP.arena d) s d.Θ :=
  restingGround h.ok.coarse h.release_le h.hi

lemma lower (ht : t ∈ s.I) : d.p.tierBudget 178000 ≤ d.R t := by
  payfund [(h.ok.r_slow (h.stage ht)).1]

lemma upper (ht : t ∈ s.I) : d.R t ≤ d.p.V ^ (0.61 : ℝ) := by
  payfund [(h.ok.r_slow (h.stage ht)).2]

lemma pos (ht : t ∈ s.I) : 0 < d.R t := h.ok.clock.pos (h.released ht)

variable {b : Flat} {c : VortexLayer.Chart}

private lemma shade (hl : Torch d b c s)
    (hb : ∀ t ∈ s.I, c.R t / b.r ≤ d.R t) :
    Shade d.p (LP.arena d) s a (d.fire b c) := by
  refine ⟨hl.mask, fun t ht x => ?_⟩
  have hg := hl.grad t ht x
  rw [mul_div_assoc] at hg
  have hg' := hg.trans (mul_le_mul_of_nonneg_left (hb t ht) (d.p.pos _).le)
  refine affordable _ (norm_nonneg _) t x (by payfund [hg', h.upper ht]) ?_
  have hv := h.vel t ht x
  unfold gust at hv
  payfund [hg', hv, h.lower ht, h.upper ht, h.air.diff.2]

private lemma rolling (hl : Torch d b c s) (hb : 1 ≤ b.r) (he : c.R = d.R) :
    Spire d s a 1 (d.fire b c) := by
  obtain ⟨e, hg, hr, hm⟩ := hl.moving
  refine ⟨h.shade hl ?_, ⟨zero_le_one, le_rfl⟩, e, hg, ?_, hm⟩
  · rw [he]; intro t ht; pay [hb, h.pos ht]
  · rw [hr, he]; exact fun _ _ => (one_smul ..).symm

private lemma parked (hl : Torch d b c s) (hb : 1 ≤ b.r)
    (hd : ContDiff ℝ 1 c.R) {z : ℝ} (hz : z ≤ b.r)
    (he : ∀ t, s.a ≤ t → c.R t = z) :
    Spire d s a 0 (d.fire b c) := by
  obtain ⟨e, hg, hr, hm⟩ := hl.moving
  refine ⟨h.shade hl ?_, ⟨le_rfl, zero_le_one⟩, e, hg, ?_, hm⟩
  · intro t ht; rw [he t ht.1]; payfund [hz, hb, h.lower ht]
  · intro t ht
    have hu := uniqueDiffOn_Ici s.a t ht.1
    have dz : deriv c.R t = 0 := by
      rw [← ((hd.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.derivWithin hu)]
      exact ((hasDerivWithinAt_const _ _ z).congr he (he _ ht.1)).derivWithin hu
    rw [hr, rate, dz, zero_div, zero_smul, zero_smul]

lemma T : Spire d s a 1 d.tfire :=
  h.rolling (h.ok.torchT h.release_le h.hi) h.ok.chartT.one rfl

lemma U (hb : s.b ≤ d.s) : Spire d s a 1 d.ufire :=
  h.rolling (h.ok.torchU h.release_le hb) h.ok.chartU.one rfl

lemma S : Spire d s a 0 d.sfire :=
  h.parked (h.ok.torchSpec (h.ok.plan.timeline.1.trans h.lo) h.hi)
    h.ok.chartSpec.one h.ok.chartSpec.clock.smooth h.ok.chartSpec.one
    (fun _ ht => h.ok.timing.spec_park _ (h.ok.timing.timeline.2.2.1.trans (h.lo.trans ht)))

lemma P : Spire d s a 0 d.pfire :=
  h.parked (h.ok.torchPilot h.release_le h.hi) h.ok.chartPilot.one
    h.ok.chartPilot.clock.smooth h.ok.chartPilot.one (fun _ _ => rfl)

lemma W (ha : d.s ≤ s.a) : Spire d s a 0 d.wfire :=
  h.parked (h.ok.torchWing h.release_le h.hi) h.ok.chartWing.one
    h.ok.chartWing.clock.smooth le_rfl
    (fun _ ht => h.ok.timing.wing_park _ (ha.trans ht))

lemma wing_shade (hb : s.b ≤ d.s) : Shade d.p (LP.arena d) s a d.wfire := by
  refine h.shade (h.ok.torchWing h.release_le h.hi) ?_
  intro t ht
  have he : d.wing.R t = d.R t := h.ok.timing.wing_R _ (ht.2.trans hb)
  rw [he]; pay [h.ok.chartWing.one, h.pos ht]

end Watch

/-! ## Sufficient condition on amplitude -/

/-- Critical growth exponent (per unit of roll) in powers of inverse depth. -/
abbrev critical : Kind → ℝ
  | .impulse => 2
  | .vorts => 1
  | .scalar => 0

/-- Scaled power of depth growing at least as fast as critical, above price floor. -/
structure Tempo (d : Rigging) (s : Segment) (r : ℝ) (k : Kind) (A : ℝ → ℝ) : Prop where
  power : ∃ m c : ℝ, m ≤ -critical k * r ∧
    ∀ t ∈ s.I, A t = c * d.R t ^ m
  price : ∀ t ∈ s.I, (d.p.bond 156000)⁻¹ ≤ A t

variable {r : ℝ} {A : ℝ → ℝ}

lemma Tempo.nonneg (h : Tempo d s r k A) (ht : t ∈ s.I) : 0 ≤ A t :=
  (inv_nonneg.mpr (d.p.pos _).le).trans (h.price t ht)

private lemma slope (k : Kind) (z : ℝ) (hz : z ≤ 0) (i : Fin 3) :
    k.growth ((z • !₂[-1, -1, 2] : R3) i) ≤ -critical k * z := by
  fin_cases i <;> cases k <;> norm_num [Kind.growth, critical] <;> linarith only [hz]

/-- Such a power dominates the frame rates, using decreasing depth. -/
lemma Watch.gain (h : Watch d s a) {ρ : ℝ → R3}
    (hr : 0 ≤ r) (roll : Rolling d s r ρ)
    (hA : Tempo d s r k A) : Gain d.p s k ρ A := by
  obtain ⟨m, c, hm, he⟩ := hA.power
  let z := fun t => deriv d.R t / d.R t
  let g := fun t => A t * (m * z t)
  have hs := h.ok.clock.smooth
  have hd t (ht : t ∈ s.I) : HasDerivWithinAt A (g t) s.I t := by
    refine ((((hs.differentiable (by simp) t).hasDerivAt.rpow_const
      (.inl (h.pos ht).ne')).const_mul c).hasDerivWithinAt.congr he
      (he _ ht)).congr_deriv ?_
    unfold g
    rw [Real.rpow_sub_one (h.pos ht).ne', he _ ht]
    unfold z; ring
  have hc : ContinuousOn A s.I := fun _ ht => (hd _ ht).continuousWithinAt
  have hz : ContinuousOn z s.I :=
    (hs.continuous_deriv le_rfl).continuousOn.div hs.continuous.continuousOn
      (fun _ ht => (h.pos ht).ne')
  refine ⟨hA.price, g, ⟨hc, fun _ ht => (hd _ ht).mono inter_subset_left⟩,
    hc.mul (continuousOn_const.mul hz), fun t ht i => ?_⟩
  have hn : z t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (h.ok.nonpos (h.stage ht)) (h.pos ht).le
  apply mul_le_mul_of_nonneg_left _ (hA.nonneg ht)
  rw [roll _ ht, rate, smul_smul]
  refine (slope _ _ (mul_nonpos_of_nonneg_of_nonpos hr hn) _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonpos_right hm hn

/-! ## Propagation rates -/

/-- A budget to carry one load between covered zones in region O. -/
structure Permit (d : Rigging) (s : Segment) (a : Air ℝ) (O : Zone) (loss : ℝ)
    (k : Kind) (A : ℝ → ℝ) : Prop where
  nonneg : ∀ {t}, t ∈ s.I → 0 ≤ A t
  send {u : Load ℝ k} {O' I : Zone} :
    u.Good d.p (arena d) s a →
    Cover d.p (arena d) s a O' I →
    WithinZone s O O' →
    (∀ x, O' s.a x → u.bound s.a x (A s.a)) →
    (∀ t ∈ s.I, ∀ x, O' t x → u.force t x (A t)) →
    ∀ t ∈ s.I, ∀ x, I t x → u.bound t x (loss * A t)

/-- Fixed loss for warm transport. -/
abbrev toll (d : Rigging) := d.p.tierBudget 117100

variable {O : Zone} {χ : Field ℝ}

/-- Transport at critical (or faster) growth in a chart. -/
lemma Watch.precise (h : Watch d s a) (l : Spire d s a r χ)
    (warm : ∀ t ∈ s.I, ∀ x, O t x → 0.02 ≤ χ t x)
    (hA : Tempo d s r k A) :
    Permit d s a O (toll d) k A where
  nonneg := hA.nonneg
  send hu cover within := by
    obtain ⟨e, he, rho, tame⟩ := l.wick
    exact cover.sheltered h.toOffice hu he
      (fun t ht x hx => tame t ht x (warm t ht x (within t ht x hx)))
      (fun t ht x _ => h.mild t ht x)
      (h.gain l.roll.1 rho hA)

/-- Allowance to absorb crude clock loss. -/
structure Price (d : Rigging) (s : Segment) (loss : ℝ) : Prop where
  one : 1 ≤ loss
  cost : ∀ t ∈ s.I, toll d * (d.Θ t / d.Θ s.a) ^ 100 ≤ loss

/-- Transport through arbitrary region (not assuming warm). -/
lemma Watch.crude (h : Watch d s a) {loss B : ℝ} (hl : Price d s loss)
    (hb : AboveFloor d.p a.σ B) :
    Permit d s a O loss k (fun _ => B) := by
  refine ⟨fun _ => hb.nonneg, fun hu cover _ hi hf t ht x hx => ?_⟩
  exact raise_price
    (cover.coarse h.toOffice hu h.ground (fun t ht x _ => h.mild t ht x) hb hi hf t ht x hx)
    (mul_le_mul_of_nonneg_right (hl.cost t ht) hb.nonneg)

lemma Watch.price (h : Watch d s a) : Price d s (d.p.tierBudget 252000) where
  one := by payfund []
  cost t ht := by
    obtain ⟨lo, hi⟩ := h.ground.range t ht
    payfund [lo, hi, (h.ground.range _ h.start).1]

lemma Watch.deep (h : Watch d s a) (lo : d.s ≤ s.a) :
    Price d s (d.p.tierBudget 222000) where
  one := by payfund []
  cost t ht := by
    have g := h.ok.coarse
    have hs : d.s ∈ Icc release d.f := ⟨h.ok.rs, h.ok.sf⟩
    have ht' := h.released ht
    have hf : d.f ∈ Icc release d.f := ⟨h.ok.rf, le_rfl⟩
    payfund [g.theta_mono hs (h.released h.start) lo, g.theta_mono ht' hf ht'.2,
      g.theta_late, (g.theta_range _ hs).1, (g.theta_range _ ht').1]

/-! ## Through estimates -/

variable {f g : Field (k.E ℝ)}

lemma Permit.one {loss : ℝ} (h : Permit d s a O loss k A)
    {I} (cover : Cover d.p (arena d) s a O I)
    (u : (Load.one f g).Good d.p (arena d) s a)
    (hi : ∀ x, ‖f s.a x‖ ≤ A s.a)
    (hf : ∀ t ∈ s.I, ∀ x, O t x → ‖g t x‖ ≤ A t)
    (ht : t ∈ s.I) (hx : I t x) :
    ‖f t x‖ ≤ loss * A t :=
  (h.send u cover (fun _ _ _ => id)
    (fun y _ => Load.one_bound (hi y))
    (fun t ht x hx => Load.one_force (hf t ht x hx)) t ht x hx).2

lemma Watch.pass (h : Watch d s a) (l : Spire d s a 1 χ)
    (hA : Tempo d s 1 k A)
    (u : (Load.one f g).Good d.p (arena d) s a)
    (hi : ∀ x, ‖f s.a x‖ ≤ A s.a)
    (hf : ∀ t ∈ s.I, ∀ x, 0.03 ≤ χ t x → ‖g t x‖ ≤ A t)
    (ht : t ∈ s.I) (hx : 0.04 ≤ χ t x) :
    ‖f t x‖ ≤ toll d * A t := by
  have c := (l.shade.warm 0.03 0.04 (by norm_num)).cover (by norm_num)
    (fun t _ x _ => h.quiet t x)
  refine (h.precise l ?_ hA).one c u hi (fun t ht x hx => hf t ht x hx.le) ht hx
  exact fun _ _ _ hy => le_trans (by norm_num) hy.le

lemma Watch.tempo_impulse (h : Watch d s a) :
    Tempo d s 1 .impulse (fun t => d.R t ^ (-2.21 : ℝ)) where
  power := ⟨-2.21, 1, by norm_num [critical], fun _ _ => (one_mul _).symm⟩
  price _ ht := by payfund [h.lower ht, h.upper ht]

lemma Watch.tempo_scalar (h : Watch d s a) :
    Tempo d s 1 .scalar (fun t => d.R t ^ (-3.21 : ℝ)) where
  power := ⟨-3.21, 1, by norm_num [critical], fun _ _ => (one_mul _).symm⟩
  price _ ht := by payfund [h.lower ht, h.upper ht]

private lemma Tempo.start (h : Tempo d s r k A) (ht : s.a ∈ s.I) (hi : f s.a = 0) :
    ∀ x, ‖f s.a x‖ ≤ A s.a := by
  intro x
  rw [hi, Pi.zero_apply, norm_zero]
  exact h.nonneg ht

/-- Through a rolling chart: passengers from zero with source controlled on warm zone. -/
lemma Watch.through (h : Watch d s a) (l : Spire d s a 1 χ) :
    Through d s a.ν a.v χ where
  impulse eqn rf hi sf hf t ht x hx :=
    (h.pass l h.tempo_impulse (.one rf (fun _ => sf) eqn)
      (h.tempo_impulse.start h.start hi) hf ht hx).trans
      (by payfund [h.lower ht])
  scalar eqn rf hi sf hf t ht x hx :=
    (h.pass l h.tempo_scalar (.one rf (fun _ => sf) eqn)
      (h.tempo_scalar.start h.start hi) hf ht hx).trans
      (by payfund [h.lower ht])

theorem central (hd : d.OK) (h : Wind d s ν σ v)
    (hs : s.Good) (lo : d.g ≤ s.a) (hi : s.b ≤ d.f) :
    Through d s ν v d.tfire :=
  let w := watch hd hs lo hi h
  w.through w.T

theorem umbrella (hd : d.OK) (h : Wind d s ν σ v)
    (hs : s.Good) (lo : d.g ≤ s.a) (hi : s.b ≤ d.s) :
    Through d s ν v d.ufire :=
  let w := watch hd hs lo (hi.trans hd.sf) h
  w.through (w.U hi)

/-! ### Euler passengers in deep chart -/

lemma Watch.in_body (h : Watch d s a) (ht : t ∈ s.I)
    (hx : x ∈ d.plan.body t) : 0.99 ≤ d.tfire t x := by
  obtain ⟨y, (hy : 0.99 ≤ d.n.T.hot y), label⟩ := hx
  rw [Rigging.tfire, (h.ok.torchT h.release_le h.hi).push t ht label]
  exact hy

/-- Global impulse from tiny data with forcing tiny off the central body. -/
lemma Watch.impulse (h : Watch d s a) (dry : a.σ = 0)
    {f g : Field R3}
    (reg : CxPer 2 d.L f s.I) (solve : Impulses a.ν a.v g f s.I)
    (hi : ∀ x, ‖f s.a x‖ ≤ d.p.loose⁻¹)
    (hc : ∀ t ∈ s.I, ∀ x ∉ d.plan.body t, ‖g t x‖ ≤ d.p.loose⁻¹)
    (hf : ∀ t ∈ s.I, ∀ x, ‖g t x‖ ≤ d.R t ^ (-2.21 : ℝ))
    (ht : t ∈ s.I) (x : R3) :
    ‖f t x‖ ≤ d.R t ^ (-2.20 : ℝ) := by
  have u : (Load.one (k := .impulse) f g).Good d.p (LP.arena d) s a :=
    .one reg (fun e => (e dry).elim) solve
  rcases le_total (d.tfire t x) 0.04 with cold | warm
  · have c := (h.T.shade.cold 0.04 0.99 (by norm_num)).cover (by norm_num)
      (fun t _ x _ => h.quiet t x)
    refine ((h.crude h.price (.inr ⟨dry, by payfund []⟩)).one c u hi
      (fun t ht x hx => hc t ht x (fun hb => hx.not_ge (h.in_body ht hb))) ht cold).trans
      (by payfund [h.lower ht, h.upper ht])
  · exact (h.pass h.T h.tempo_impulse u
      (fun y => (hi y).trans (by payfund [h.lower h.start, h.upper h.start]))
      (fun t ht x _ => hf t ht x) ht warm).trans (by payfund [h.lower ht])

/-- Dry passenger bounds on last leg: impulse as above; vorticity by global loss. -/
lemma passenger (hd : d.OK) {v}
    (hv : Wind d ⟨d.s, d.f⟩ 0 0 v) : Passenger d.p d.plan v := by
  have hs : (Segment.mk d.s d.f).Good :=
    ⟨le_trans (by norm_num [start]) (hd.plan.timeline.1.trans hd.gs), hd.sf,
      hd.plan.timeline.2.2.2.trans (by norm_num)⟩
  have h := watch hd hs hd.gs le_rfl hv
  constructor
  · intro f g reg solve hi hc hf t
    exact h.impulse rfl reg solve hi hc hf
  · intro f g reg solve hi hf t ht x
    exact ((h.crude (k := .vorts) h.price (.inr ⟨rfl, zero_le_one⟩)).one
      (cover_unit (fun t _ => h.quiet t)) (.one reg (fun e => (e rfl).elim) solve)
      hi (fun t ht x _ => hf t ht x) ht (x := x) trivial).trans (by payfund [])

end Descent
end VorticityPreparation.LayerGeneration.Phys.LP

end

end OAI.MathematicalPhysics.NavierStokes

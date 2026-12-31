module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Framed
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stroke.PressureForSparseAggregates
public import OAI.Analysis.VectorCalculus.Pullback
import OAI.Analysis.NormEstimates.Absorption

/-!
# The stroke theorem

We start with the **bootstrap on a live prefix**.

This closes the coarse perturbation bounds in the presence of active
vorticity. We bootstrap **only the label-packet bounds** including
tails; the pressure estimate handles even very rough packets, so we
can recover drift control throughout, allowing initial-time losses on
its derivative. (The parabolic gradient bound used in doing this
requires no further bootstrap.) At this stage we don't yet get the
*sharp* heat estimates.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity.Stroke
open Block Block.Cert LocalizedVorticity.Passive Lens
open scoped FastVector StrokePay Still

/-! ## Tail propagation -/

def label (S : Stroke) {ι : Type} (D : Bundle ι) (i : ι) (t : ℝ) : VF :=
  pullVec (S.F t) (D.w i t)

def rim (p : Cell) (r : ℝ) : ℝ := radius p r + p.startRad / 2

def rate (p : Cell) := p.E ^ (0.00004 : ℝ)

variable {p : Cell} [cash : Engine p]

namespace Still
attribute [scoped trop_rule] rim.eq_def rate.eq_def
end Still

lemma penalty_floor {r} (hr : 0 ≤ r) : Real.exp (-rate p) * fuel p ≤ penalty p r := by
  have g : fuel p + p.E ^ (0.00003 : ℝ) ≤ rate p + fuel p * r := by pay
  unfold penalty
  pay [lin% g, tailFee_eq (p := p)]

lemma penalty_gain (r : ℝ) {Q} (hQ : 1 ≤ Q) :
    p.V ^ 2 * penalty p r ≤ penalty p (r + Q) := by
  have g : fuel p ≤ fuel p * Q := by pay
  unfold penalty
  rw [mul_add]
  pay [lin% g, tailFee_eq (p := p)]

variable {S : Stroke} {k : Kind} {P R : ℝ} {A : Set R3} {b t : ℝ}

lemma tails {v c} (h : S.Noise p k A) (hb : b ≤ S.b)
    (w : S.HasSetup p v c b) {f z r}
    (hf : Evolves p.L p.V S.F v c S.a b f)
    (hz : p.SeatedIn A z)
    (l : Launch p z (f S.a) r 1)
    (x) (hx : rim p r ≤ perDist p.L z x) :
    ‖f b x‖ ≤ 4 * penalty p r := by
  have gap : rim p r - radius p r = p.startRad / 2 := add_sub_cancel_left _ _
  have hp := penalty_pos p r
  have hr := l.nonneg
  have top : r ≤ fuel p := by pay [l.margin, hr]
  have hu := l.bound
  rw [div_one] at hu
  refine ((relaxed w hf).outside (m := rate p)
    (by pay [hr]) ⟨by pay [gap], by pay [gap]⟩ (by pay) ⟨by pay, by pay⟩
    (.inl (fun t ht' y hy => ?_)) hp.le l.tight hu x hx).trans ?_
  · have ym := hz.buffer (closedBall_subset_closedBall (by pay) hy)
    exact (h.active t ⟨ht'.1, ht'.2.trans hb⟩ y ym).trans (by pay [gap])
  · pay [penalty_floor (p := p) hr, hp]

lemma Framed.end_tight (h : S.Framed p k P A) {z f g r Q}
    (hz : p.SeatedIn A z) (hold : S.Holds p z)
    (fg : (S.block p k A).Reach f g)
    (hQ : 1 ≤ Q) (l : Launch p z f r Q) :
    Tight p z g (r + Q) := by
  have hr := l.nonneg
  have hr' : r ≤ fuel p := by pay [hr, l.margin, hQ]
  obtain ⟨-, _, _, w, sharp, hw, rfl, e⟩ := fg
  intro x hx
  obtain ⟨y, rfl⟩ := (S.F.bijective S.b).surjective x
  have hy : rim p r ≤ perDist p.L z y := by
    refine h.per.perDist_transfer (by pay) S.b (fun u hu => (dist_triangle _ u _).trans_lt ?_) hx
    have ud := hold u (closedBall_subset_closedBall (by pay [hr, hr'])
      (ball_subset_closedBall hu))
    rw [radius, ← add_assoc, add_mul, add_comm (_ * _)]
    have hm : dist (S.F S.b u) u + p.startRad/2 ≤ Q * p.startRad := by pay [ud, hQ]
    have uk := mem_ball.mp hu
    unfold rim radius at uk
    linear_combination uk + hm
  have a := tails h.noise le_rfl sharp.setup hw hz (l.mono le_rfl hQ) y hy
  rw [e] at a
  pay [S.F.norm_of_pullVec S.b g y, a, h.D_le ⟨sub_nonneg.mp h.length.1, le_rfl⟩ y,
    penalty_pos p r, penalty_gain (p := p) r hQ]

/-! ## Bootstrap condition -/

def limit (p : Cell) (z x : R3) : ℝ :=
  if p.h * p.E ^ (0.0002 : ℝ) ≤ perDist p.L z x then fee p else p.E ^ (0.00002 : ℝ)

variable {ι : Type} [Fintype ι] {D : Bundle ι}

/-- Our one bootstrap condition (`boot`) has two parts:
label sup control under a generous ceiling, and tiny
label tails beyond a fixed radius. No derivative condition. -/
structure Progress (S : Stroke) (p : Cell) (k : Kind) (P : ℝ) (A : Set R3)
    (R b : ℝ) (D : Bundle ι) : Prop where
  core : S.OKCore p k P A R
  live : Live p (p.SeatedIn A) S.score b D
  boot : ∀ t ∈ Icc S.a b, ∀ i x, ‖S.label D i t x‖ ≤ limit p (D.z i) x

def grain (S : Stroke) (D : Bundle ι) (i : ι) (t : ℝ) : VF :=
  D.c i • S.label D i t

namespace Progress

variable (h : S.Progress p k P A R b D)
include h

omit cash in
lemma cut (ht : t ∈ Icc S.a b) : S.Progress p k P A R t D :=
  ⟨h.core, h.live.cut ht, fun _ ht' => h.boot _ ⟨ht'.1, ht'.2.trans ht.2⟩⟩

lemma frame : S.Framed p k P A := h.core.framed

omit cash in
lemma now : b ∈ Icc S.a b := ⟨h.live.time.1, le_rfl⟩

lemma evolves (i) :
    Evolves p.L p.V S.F D.v (viscosityRatio p.V D.e.ν) S.a b (S.label D i) :=
  .pull (by pay) (h.live.fields i).reg (h.live.fields i).pde

lemma size (i) : SupLe (S.label D i b) (p.E ^ (0.00002 : ℝ)) := by
  intro x
  refine (h.boot _ h.now i x).trans ?_
  unfold limit
  split
  · pay
  · exact le_rfl

omit cash in
lemma tail (i x) (hx : p.h * p.E ^ (0.0002 : ℝ) ≤ perDist p.L (D.z i) x) :
    ‖S.label D i b x‖ ≤ fee p :=
  (h.boot _ h.now i x).trans_eq (ite_eq_left hx)

lemma guard (i x) (hx : R < perDist p.L 0 x) :
    ‖D.w i b x‖ ≤ p.tailFee := by
  obtain ⟨y, rfl⟩ := (S.F.bijective b).surjective x
  refine (S.F.norm_of_pullVec b _ y).trans ?_
  have hy := h.tail i y (h.frame.per.perDist_transfer (by pay) b (fun x h' => by
    rw [dist_zero_right]
    exact (h.core.guard _ h.live.time _ ((h.live.layout.region i).buffer
      (closedBall_subset_closedBall (by pay) (ball_subset_closedBall h')))).trans_lt hx) le_rfl)
  unfold label at hy
  pay [hy, h.frame.D_le h.live.time y]

lemma field (i) : SupLe (D.w i b) (p.V ^ 3) := by
  intro x
  obtain ⟨y, rfl⟩ := (S.F.bijective b).surjective x
  refine (S.F.norm_of_pullVec b _ y).trans ?_
  change _ * ‖S.label D i b y‖ ≤ _
  pay [h.size i y, h.frame.D_le h.live.time y]

lemma aggregate : SupLe (D.J b) (p.V ^ 8) := by
  rw [h.live.total _ h.now]
  have term i : SupLe (D.c i • D.w i b) (p.V ^ 3) :=
    ((h.field i).smul _).mono (by pay [h.live.layout.strength i])
  refine (SupLe.sum (fun i _ => term i)).mono ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  pay [h.live.layout.card]

omit cash in
lemma sum_equation : pullVec (S.F.symm b) (∑ i, S.grain D i b) = D.J b := by
  rw [pullVec_sum, h.live.total b h.now]
  exact Finset.sum_congr rfl fun i _ => by
    rw [grain, label, pullVec_smul, Motion.pullVec_symm_pullVec]

omit cash in
lemma forcing : S.perturb D.v b = D.e.w b + response p S.F b (∑ i, S.grain D i b) := by
  rw [response, h.sum_equation, perturb, h.live.eqn b h.now]
  exact (congrArg (· - _) (add_assoc ..)).trans (add_sub_cancel_left _ _)

lemma well (i) : WellField p.L (S.label D i b) := by
  have hf := (h.live.fields i).slice h.now
  exact {
    smooth := S.F.contDiff_pullVec _ hf.smooth
    div := by
      rw [label, Motion.coordDivergence_pullVec _ _ (hf.smooth.of_le (by decide)), hf.div]
      rfl
    per := h.frame.per.pullVec _ hf.per }

/-- Crude regularity via the physical equation. -/
lemma gradient (hb : S.a < b) (i x) :
    ‖fderiv ℝ (S.label D i b) x‖ ≤ p.V ^ 200 / (b - S.a) := by
  have bc := cash.smooth h.core.steady ⟨hb, h.live.time.2⟩
    (h.frame.short h.live.time.2) h.live.env h.live.sumTest h.live.eqn
    (fun _ ht => (h.cut ht).aggregate) (h.live.fields i)
    (fun _ ht => (h.cut ht).field i)
  rw [label]
  have j := bc (S.F b x) trivial
  change JetBoundAt _ _ _ _ _ (_ / (b - S.a)) at j
  pay [S.F.norm_fderiv_pullVec' b (j.smooth.differentiableAt (by simp)),
    j.norm_le, j.fderiv_le zero_lt_one le_rfl, sub_pos.mpr hb,
    h.frame.B_le h.live.time x, h.frame.D_le h.live.time x, (h.frame.still h.live.time).dbwd x]

/-- Make a pressure-test packet. We may optionally subtract a
supplied packet approximation (for the prediction argument). -/
lemma dust (hb : S.a < b) (i) {U} (hu : U ≤ p.E ^ (0.0005 : ℝ))
    {g : VF} (wg : WellField p.L g) (sg : p.Supported (D.z i) g)
    (dg : ∀ x, ‖fderiv ℝ g x‖ ≤ p.V ^ (1000 : ℝ))
    (close : ∀ x, (‖D.c i‖ / p.unit) * ‖S.label D i b x - g x‖ ≤ U) :
    Dust p (D.z i) (S.grain D i b - D.c i • g) (b-S.a) ∧
      SupLe (S.grain D i b - D.c i • g) (p.unit * U) := by
  rw [grain, ← smul_sub]
  have w := ((h.well i).sub wg).smul (D.c i)
  have c := h.live.layout.strength i
  have s (x) : ‖(D.c i • (S.label D i b - g)) x‖ ≤ p.unit * U := by
    rw [Pi.smul_apply, Pi.sub_apply, norm_smul]
    pay [close x]
  refine ⟨⟨w, ?_, ?_⟩, s⟩
  · intro x _
    refine ⟨(w.smooth.of_le (by decide)).contDiffAt, ?_⟩
    rw [jetNorm_one, fderiv_const_smul_field, Pi.smul_apply _ (fderiv ℝ _) _, norm_smul,
      fderiv_sub ((h.well i).smooth.differentiable
        (by simp) x) (wg.smooth.differentiable (by simp) x)]
    pay [s x, h.gradient hb i x, hu, dg x, c, sub_pos.mpr hb, h.frame.short h.live.time.2]
  · intro x hx
    rw [Pi.smul_apply, Pi.sub_apply, sg x (by pay [hx]), sub_zero, norm_smul]
    pay [h.tail i x (by pay [hx]), c]

lemma pile (hb : S.a < b) :
    Pile p A D.z D.c (fun i => S.grain D i b) (b-S.a) where
  layout := h.live.layout
  age := sub_pos.mpr hb
  short := h.frame.short h.live.time.2
  each i := by
    have g := h.dust hb i le_rfl WellField.zero (fun _ _ => rfl)
      (fun x => by simp; pay)
      (fun x => by rw [Pi.zero_apply, sub_zero]; pay [h.live.layout.strength i, h.size i x])
    simpa using g.1

variable [ImpulseTheory]

lemma thru (hb : S.a < b)
    (hc : p.SmallVolume ι) :
    p.Thru (D.J b) := by
  rw [← h.sum_equation]
  exact (h.pile hb).thru (h.frame.still h.live.time) h.frame.per hc

lemma kick (hb : S.a < b) {j} (q : Still p j A S.F b) :
    Kick q (b - S.a) (S.perturb D.v b) q.tab := by
  rw [h.forcing]
  exact ((h.frame.ambient h.live.env ⟨hb, le_rfl⟩ h.live.time.2 q).add
    ((h.pile hb).coarse q)).weaken (sub_pos.mpr hb) (by pay)

lemma coarse (hb : S.a < b) : S.Coarse p k A D.v b :=
  ⟨_, h.kick hb (h.frame.still h.live.time)⟩

lemma setup : S.HasSetup p D.v (viscosityRatio p.V D.e.ν) b :=
  h.frame.setup h.live.time h.live.env h.live.reg h.live.sol
    fun _ ht => (h.cut ⟨ht.1.le, ht.2.le⟩).coarse ht.1

end Progress

/-! ## Continuation -/

section
variable [ImpulseTheory]

theorem progress (k0 : S.OKCore p k P A R)
    (live : Live p (p.SeatedIn A) S.score b D)
    (in0 : Starts p S.a 1 D) : S.Progress p k P A R b D := by
  have start (i) : ∃ r, Launch p (D.z i) (S.label D i S.a) r 1 := by
    rw [label, k0.id_start, pullVec_id]
    exact in0 i
  refine ⟨k0, live, bootstrap (u := S.label D)
    (by pay : 0 < p.L)
    (fun i => CxPer.motionPull (live.fields i).reg k0.framed.per le_rfl)
    (by pay : 0 < fee p) (fun i x => ?_) (fun i x => ?_) (fun t ht ih i x => ?_)⟩
  · unfold limit
    split
    · exact le_rfl
    pay
  · obtain ⟨r, l⟩ := start i
    have top : r ≤ fuel p := by pay [l.margin, l.nonneg]
    unfold limit
    split
    · rename_i hx
      pay [l.tight x (by pay [l.nonneg, top, hx]), penalty_fee l.nonneg top]
    pay [l.bound x]
  · have h : S.Progress p k P A R t D := ⟨k0, live.cut ht, ih⟩
    have ev := h.evolves i
    obtain ⟨r, l⟩ := start i
    have top : r ≤ fuel p := by pay [l.margin, l.nonneg]
    unfold limit
    split
    · rename_i hx
      have hy := tails h.frame.noise h.live.time.2 h.setup ev (live.layout.region i)
        l x (by pay [hx, top, l.nonneg])
      pay [hy, penalty_fee l.nonneg top]
    · pay [(relaxed h.setup ev).sup l.bound x]

end

/-!
# Sharpening the estimates

We complete two estimates requiring more than the coarse pressure
bootstrap:

* sharp estimates even in heat strokes, obtained by exploiting
  preheating for all times with substantial noise;
* the residual bound for predicting the drift in a quadratic stroke:
  again uses the rough-input pressure estimate, this time on packet
  errors.

We also assemble the reliability and activation results.
-/

namespace Progress

/-! ## Sharp estimate for heating strokes -/

section Heat

def window (p : Cell) := p.h * p.E ^ (0.001 : ℝ)
def resolution (p : Cell) := p.h * p.E ^ (-5.5 : ℝ)

attribute [local trop_rule] window.eq_def resolution.eq_def

variable (h : S.Progress p .heat P A R b D)
  {δ : ℝ} (lo : p.E ^ (-3.4 : ℝ) ≤ δ) (hi : δ ≤ q0 p ^ 4)
  (prev : DriftBound p.V S.F D.v S.a b δ)

include h lo hi prev

-- To access the proxy comparison theorem, here's the patch setup:
-- in particular, the spending on velocity to date.
lemma patch {z} (hz : p.SeatedIn A z) (hb : p.V ^ (-5 : ℝ) ≤ b - S.a) :
    HeatPatch p.L p.V S.F D.v (viscosityRatio p.V D.e.ν) S.a b (q1 p) (p.V ^ 20)
      z (window p) (rate p) (δ * p.E ^ (0.0001 : ℝ)) := by
  have W : closedBall z (window p) ⊆ A :=
    (closedBall_subset_closedBall (by pay)).trans hz.buffer
  have sub : Icc S.a b ⊆ Icc S.a S.b := Icc_subset_Icc_right h.live.time.2
  have len : S.a ≤ b := h.live.time.1
  refine {
    duration := by pay
    radius := ⟨by pay, by pay⟩
    tail_rate := ⟨by pay, by pay⟩
    tolerance := ⟨by pay, by pay⟩
    cov_upper := ?_
    viscosity t := (h.live.env.viscosity t).trans (by pay)
    drift := prev.mono le_rfl (by pay)
    frozen := (h.frame.noise.frozen rfl _ _ W (by pay) (by pay)).mono sub le_rfl (by pay)
    dy t ht y _ := (h.frame.noise.heat_flat rfl t (sub ht) y).trans (by pay) }
  exact (covariance_le len (fun t ht => h.frame.noise.active t (sub ht) z
    (W (mem_closedBall_self (by pay))))).trans (by pay [h.frame.short h.live.time.2])

variable [ImpulseTheory]

/-- Comparison to a Gaussian proxy, in a preheated zone.
Error at level `δ` times small losses. -/
lemma relief (hb : p.V ^ (-5 : ℝ) ≤ b - S.a) (i)
    (hc : ∀ y, resolution p ^ 2 * ‖y‖^2 ≤ inner ℝ y (covariance p.V S.F S.a b (D.z i) y)) :
    Relief p .heat (D.z i) (S.grain D i b) (δ * p.E ^ (0.001 : ℝ)) := by
  have ev := h.evolves i
  have first := h.cut ⟨le_rfl, h.live.time.1⟩
  obtain ⟨g, a, gdiv, gs, gd, gc⟩ := (relaxed h.setup ev).proxy
    (h.patch lo hi prev (h.live.layout.region i) hb)
    ⟨by pay, by pay⟩ hc (first.well i).div (first.size i)
  have wg : WellField p.L g := ⟨⟨a.smooth, gdiv⟩, a.per⟩
  have j : JetBoundOn 1 1 p.h g univ (p.E ^ (5.7 : ℝ)) := by
    intro x _
    refine ⟨(wg.smooth.of_le (by decide)).contDiffAt, ?_⟩
    rw [jetNorm_one]
    pay [gs x, gd x]
  have c := h.live.layout.strength i
  refine .inr ⟨rfl, _, wg.smul (D.c i), (j.const_smul (D.c i)).weaken (by pay), fun x hx => ?_⟩
  rw [grain, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul]
  pay [c, lo, gc x (closedBall_subset_closedBall (by pay) hx)]

-- Hence, halve the spending.
lemma improve (hb : S.a < b) : DriftSlice p.V S.F D.v S.a b (δ / 2) := by
  rcases h.core.preheat rfl b h.live.time with weak|⟨long, low⟩
  · obtain ⟨q⟩ := still_of_frame h.core.cost weak
    exact (h.kick hb q).report hb (by pay)
  · let q := h.frame.still h.live.time
    have heat := (h.pile hb).kick q (by pay)
      (fun i => h.relief lo hi prev long i
        (low _ ((h.live.layout.region i).buffer (mem_closedBall_self (by pay)))))
    have ambient := h.frame.ambient h.live.env ⟨hb, le_rfl⟩ h.live.time.2 q
    exact Kick.report (q := q) (by rw [h.forcing]; exact ambient.add heat)
      hb (by pay)

omit lo hi prev

theorem heated : DriftBound p.V S.F D.v S.a b (p.E ^ (-3.4 : ℝ)) := by
  refine absorb_halving (by pay) (by pay) h.setup.drift ?_
  intro r lo hi prev
  exact DriftBound.mono
    (fun _ ht => (h.cut ⟨ht.1.le, ht.2.le⟩).improve lo hi (prev.mono ht.2.le le_rfl) ht.1)
    le_rfl (le_max_right ..)

end Heat

variable [ImpulseTheory]

theorem sharp (h : S.Progress p k P A R S.b D) :
    S.Sharp p k A D.v (viscosityRatio p.V D.e.ν) :=
  h.frame.sharp h.live.env h.setup
    (fun _ ht => (h.cut ⟨ht.1.le, ht.2.le⟩).coarse ht.1)
    (fun e => by subst k; exact h.heated)

/-! ## Predicting drift in quadratic strokes -/

lemma prediction_error (h : S.Progress p .quad P A R b D) (hb : S.a < b)
    {g : ι → VF} (wg : ∀ i, WellField p.L (g i)) (sg : ∀ i, p.Supported (D.z i) (g i))
    (dg : ∀ i x, ‖fderiv ℝ (g i) x‖ ≤ p.V ^ (1000 : ℝ))
    (close : ∀ i x, (‖D.c i‖ / p.unit) * ‖S.label D i b x - g i x‖ ≤ p.E ^ (-1.8 : ℝ))
    (x) (hx : x ∈ A) :
    jetNorm 1 1 p.h
      (drift S.F D.v b - pullVec (S.F b) (response p S.F b (∑ i, D.c i • g i))) x ≤
        p.h * p.E ^ (-4.01 : ℝ) * transient (b-S.a) := by
  have age := sub_pos.mpr hb
  have short := h.frame.short h.live.time.2
  have pack i := h.dust hb i (by pay) (wg i) (sg i) (dg i) (close i)
  have pile : Pile p A D.z D.c (fun i => S.grain D i b - D.c i • g i) (b-S.a) :=
    ⟨h.live.layout, age, short, fun i => (pack i).1⟩
  let q := h.frame.still h.live.time
  have kick := pile.kick q (by pay) (fun i => .inl (pack i).2)
  have reg {f : ι → VF} (hf : ∀ i, WellField p.L (f i)) :
      Continuous (pullVec (S.F.symm b) (∑ i, f i)) :=
    (S.F.symm.contDiff_pullVec b (WellField.sum (fun i _ => hf i)).smooth).continuous
  rw [Finset.sum_sub_distrib, response, pullVec_sub, biotSavart_sub
    (reg (f := fun i => S.grain D i b) (fun i => (h.well i).smul _))
    (reg (fun i => (wg i).smul _)) (.inl (by pay))] at kick
  change jetNorm 1 1 _ (pullVec _ (S.perturb D.v b) - _) _ ≤ _
  rw [← pullVec_sub, h.forcing, add_sub_assoc]
  have ambient := h.frame.ambient h.live.env ⟨hb, le_rfl⟩ h.live.time.2 q
  exact ((ambient.add kick).active age short hx).trans (by pay [age])

/-! ## Passing to block statements -/

theorem reach (h : S.Progress p k P A R S.b D) {u}
    (hu : Advects p.L D.e.ν D.v u (Icc S.a S.b)) :
    (S.block p k A).Reach (u S.a) (u S.b) :=
  ⟨hu.slice h.now, _, _, _, h.sharp, .pull (by pay) hu.reg hu.pde,
    by rw [h.core.id_start, pullVec_id], rfl⟩

theorem covered (h : S.Progress p k P A R b D)
    {Q} (hQ : 1 ≤ Q) (hd : ∀ x, ‖S.F.D S.b x‖ ≤ Q) :
    Covered p R (2*Q) (S.block p k A) b D where
  bound := h.aggregate
  thru := h.thru
  guard := h.guard
  finish e := by
    change b = S.b at e
    subst b
    exact ⟨h.reach, h.core.gain h.setup hQ hd⟩

end Progress

lemma stable {f g M Q} (hd : ∀ x, ‖S.F.D S.b x‖ ≤ Q)
    (fg : (S.block p k A).Reach f g) (hb : SupLe f M) : SupLe g (2*Q*M) := by
  obtain ⟨-, _, _, w, sharp, hw, rfl, e⟩ := fg
  intro y
  obtain ⟨x, rfl⟩ := (S.F.bijective S.b).surjective y
  have h := (relaxed sharp.setup hw).sup hb x
  rw [e] at h
  pay [h, S.F.norm_of_pullVec S.b g x, hd x, hb x]

variable [ImpulseTheory]

theorem OKCore.reliable (h : S.OKCore p k P A R)
    {Q} (hQ : 1 ≤ Q) (hd : ∀ x, ‖S.F.D S.b x‖ ≤ Q)
    {seat : R3 → Prop}
    (hs : seat ≤ p.SeatedIn A) (hh : seat ≤ S.Holds p) :
    ReliableOn p seat R (2 * Q) (S.block p k A) := by
  have hc : 1 ≤ 2 * Q := by pay
  exact {
    toSteady := h.steady
    one_le := hc
    stable := stable hd
    tails hz fg := h.framed.end_tight (hs _ hz) (hh _ hz) fg hc
    covers l s := (progress h (l.enlarge hs) (s.mono le_rfl hc)).covered hQ hd }

variable [Chamber.ViscousTheory]

theorem actual_quad (h : S.OK p .quad P A R)
    {e z} {w : Wire ι} (he : Env.Allowed p S.score.I e) (hw : p.Ready A z w)
    (hs : Success p R (S.block p .quad A) e w) :
    S.Actual p A e z w := by
  have pr := progress h.toOKCore (b := S.b)
    (live_actual he hw hs.session.toRunPrefix)
    (starts_actual (S := S.score) le_rfl (by pay) hw)
  exact ⟨pr.sharp, fun _ ht _ =>
    (pr.cut ⟨ht.1.le, ht.2.le⟩).prediction_error ht.1⟩

theorem law : Stroke.Law p where
  reliable h _ hQ hd := h.toOKCore.reliable hQ hd le_rfl
    (fun _ hz x hx => h.disp x (hz.buffer (closedBall_subset_closedBall (by pay) hx)))
  noise h := h.framed.noise
  actual h := actual_quad h
  leray := leray

theorem theory [Passive.Theory] : Stroke.Theory where
  eventual _ hp := (eventually_engine hp).mono fun _ _ => law

end VorticityPreparation.LocalizedVorticity.Stroke

end

end OAI.MathematicalPhysics.NavierStokes

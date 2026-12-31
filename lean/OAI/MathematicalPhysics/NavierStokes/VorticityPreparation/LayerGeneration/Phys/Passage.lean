module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Improvement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Comparison
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Descent

/-!
# From Fast to unwinding

Here we close estimates for the viscous branch in Fast and then throughout
our three stretches of unwinding, the second stretch conditional on the
reset certificate.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set
open scoped ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys

open LP VortexLayer Chamber Fall

/-! ## Closing the Fast estimates -/

namespace Fast

variable {d : Rigging} {k : ℕ} {x : Exposure d k} {t : ℝ}
variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
  [SonarLaw d.p ℝ]

lemma Limit.station (h : Limit x t) : Station x t :=
  ⟨h, fun _ hs => (h.atTime hs).agree, h.purse⟩

variable [Fees d.p]

lemma View.station (h : View x t) : Station x t :=
  (h.closure (h.purse.strong h.opening) (fun _ g => g.station.strong)).station

lemma through [TinyLaw d.p] [Stock d.p k ℝ] [Stock d.p k ℂ]
    (h : x.Day t) (ht : t ≤ d.g) : Station x t :=
  (openView h ht).station

end Fast

/-!
## Merging into the single impulse

At the switch to slow unwinding, merge all three impulses and
gauged tangents once and for all. Add the three scalar gauges,
i.e. simply add the three gauged impulses.
-/

/-- Collecting the order-independent budgets. -/
class Fare (p : TierBudgets) : Prop where
  tiny : TinyLaw p
  sonar : SonarLaw p ℝ
  fast : Fast.Fees p
  rate : Tax p

namespace Fare
attribute [instance] tiny sonar fast rate
end Fare

namespace Exposure

variable {d : Rigging} {k : ℕ} {x : Exposure d k} {t : ℝ}

/-- Merged gauge. -/
def purse (x : Exposure d k) := x.B .A d.g + x.B .S d.g + x.B .P d.g

/-- Gauging from given scalar data. -/
def sew (x : Exposure d k) (t) (f) := x.total.gauge x.r d.L t f

def early (x : Exposure d k) := x.sew d.g x.purse

lemma sew_at {f} : x.sew t f t = f := Pair.gauge_init

lemma early_start : x.early d.g = x.purse := sew_at

abbrev Boot (d : Rigging) (k i : ℕ) (f : R3 → ℝ) :=
  IsPer d.L f ∧ JetBoundOn (tier k 20) 1 1 f univ (d.p.tierBudget i)

abbrev Bill (d : Rigging) (k i : ℕ) (s : Segment) (B : LP.Field ℝ) :=
  Band true d.L s.I (tier k 20) B (d.p.tierBudget i)

lemma purse_high (h : Fast.View x d.g) : Boot d k 266500 x.purse := by
  have b := (((h.scalar .A).add (h.scalar .S)).add (h.scalar .P)).trim (n := tier k 20)
    (show _ ≤ d.p.tierBudget 266500 by payfund [])
  exact ⟨(b.slice h.now).per, b.jet h.now⟩

abbrev pack (x : Exposure d k) := x.total.pack

abbrev Run (x : Exposure d k) (s) := Reach d s d.p.V⁻¹ x.r x.total

abbrev prelude (d : Rigging) (t : ℝ) : Segment := ⟨d.g, t⟩
abbrev late (d : Rigging) (t : ℝ) : Segment := ⟨d.b, t⟩

/-- Early replay, from the merged gauge. -/
structure Unwind (x : Exposure d k) (t : ℝ) : Prop extends
    run : x.Run (prelude d t) x.early where
  gauge_high : Bill d k 267000 (prelude d t) x.early
  gate : ∀ u ∈ (prelude d t).I, EarlyOut d (x.pack x.early) u

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
  [Fare d.p] [Stock d.p k ℝ] [Stock d.p k ℂ]

lemma Day.stage (h : x.Day t) (s : Segment) (lo : d.g ≤ s.a) (le : s.a ≤ s.b)
    (up : s.b ≤ t) {f i} (bi : Boot d k i f)
    (min : 265600 ≤ i := by omega) (max : i < 300000 := by omega) :
    Stage d s d.p.V⁻¹ x.r x.total (x.sew s.a f) ∧ Bill d k (i + 2) s (x.sew s.a f) := by
  have hs : s.I ⊆ Icc release t := Icc_subset_Icc (x.w.ok.rg.trans lo) up
  obtain ⟨b, g⟩ := h.startGauge s le hs h.combined i bi.1 bi.2
  exact ⟨⟨h.runway.mono le hs, lo,
    (h.reg.mono hs).trim (by payfund []) (by tierfee), ⟨by pay [], le_rfl⟩, h.wet, h.wet',
    h.supply.mono hs, g, (h.combined.1.mono hs).trim (by payfund []) (by tierfee),
    b.trim (cashMono _ (by omega))⟩, b⟩

lemma merge (h : Fast.View x d.g) :
    x.total.g x.early d.g = x.m .A true d.g + x.m .S true d.g + x.m .P true d.g := by
  have d i : Differentiable ℝ (x.B i d.g) :=
    ((h.scalar i).down 1 |>.slice h.now).smooth.differentiable (by simp)
  simp only [Pair.g, pot, m, Pair.potential, early_start, purse, (h.day.adds h.now).1]
  funext y
  simp only [Pi.add_apply]
  erw [grad_op.add ((d .A y).add (d .S y)) (d .P y), grad_op.add (d .A y) (d .S y)]
  abel

lemma combine (h : Fast.View x d.g) (y) {M W S}
    (wv : ∀ i, Fast.Wave x i d.g y (M / 3) (W / 3))
    (B : ∀ i, ‖x.B i d.g y‖ ≤ S / 3) :
    (x.pack x.early).Bounds d.g y M W S := by
  have sum {E : Type} [NormedAddCommGroup E] {a b c : E} {P : ℝ}
      (a' : ‖a‖ ≤ P / 3) (b' : ‖b‖ ≤ P / 3) (c' : ‖c‖ ≤ P / 3) : ‖a + b + c‖ ≤ P := by
    linarith [norm_add_le a b, norm_add_le (a + b) c]
  refine ⟨sum ((wv .A).1 false) ((wv .S).1 false) ((wv .P).1 false), ?_,
    sum (wv .A).2 (wv .S).2 (wv .P).2, ?_⟩
  · change ‖x.total.g _ _ _‖ ≤ _
    rw [merge h]
    exact sum ((wv .A).1 true) ((wv .S).1 true) ((wv .P).1 true)
  · change |x.early _ _| ≤ _
    rw [early_start]
    exact sum (B .A) (B .S) (B .P)

/-- The actual switch: as the price list changes, use the support
buffers to lower spectator/pilot prices near U, active price away
from U. Monitoring the merged gauge avoids ever having to bound
the gradient of the gauge scalar separately. -/
lemma handoff (h : Fast.Station x d.g) :
    EarlyIn d (x.pack x.early) d.g := by
  have g := h.runway.ok.fire_gap _ h.row
  have r := h.r_at_g
  constructor
  · intro y hy
    apply combine h.view
    · intro i
      by_cases e : i = .A
      · subst i
        exact ⟨fun δ => (h.active y δ).1.trans (by payfund [h.pitch, h.q, r]),
          (h.active y false).2.trans (by payfund [h.pitch, h.q, r])⟩
      have h0 : Fast.flame d i d.g y = 0 := by
        cases i
        · contradiction
        · exact ((g y).1 hy).1
        · exact ((g y).1 hy).2
      apply (h.current.tail i y (h0.trans_le (by norm_num))).up <;> payfund [r]
    · exact fun i => (h.scalar_cap i y).trans (by payfund [r])
  · intro y hy
    apply combine h.view
    · intro i
      cases i
      · have u : d.ufire d.g y ≤ 0 := by
          by_contra! hn
          obtain ⟨e, f⟩ := (g y).1 hn
          rcases hy with p | p <;> linarith
        apply (h.current.tail .A y (u.trans (by norm_num))).up <;> payfund [r]
      · apply (h.current.spec y).up <;> payfund [r, h.deck]
      · apply (h.current.pilot y).up <;> payfund [r]
    · exact fun i => (h.scalar_cap i y).trans (by payfund [])
  · intro y u s p
    have hi (i) : Fast.flame d i d.g y ≤ 0.92 := by cases i <;> assumption
    apply combine h.view
    · intro i
      apply (h.current.tail i y ((hi i).trans (by norm_num))).up <;> payfund []
    · exact fun i => (h.cold_B ((hi i).trans (by norm_num))).trans (by payfund [])

lemma Day.unwind (h : x.Day t) (ht : t ∈ Icc d.g d.b) : Unwind x t := by
  have c := Fast.through (h.mono ⟨x.w.ok.rg, ht.1⟩) le_rfl
  obtain ⟨a, b⟩ := h.stage (prelude d t) le_rfl ht.1 le_rfl (purse_high c.view)
  obtain ⟨u, g⟩ := a.early ht.2 (handoff c)
  exact ⟨u, b.weaken (by payfund []), g⟩

end Exposure

/-!
## Accepting a separation certificate

Reset the gauge, not the evolved impulse. The stronger accuracy after
separation (residual away from both continuing and wing charts) is
built into the reset requirement. It's local on the umbrella chart.
Thus splice with the old scalar, where we have paid for the old gauge
*and its scalar* in the early descent; in particular the cutoff gradient
is affordable.
-/

namespace Pair

variable {p : Pair} {f g j : LP.Field ℝ} {t : ℝ} {x : R3} {a b c H : ℝ}

/-- Can change the scalar away from x. -/
lemma swap (h : (p.pack f).Bounds t x a b c) (e : g t =ᶠ[nhds x] f t) :
    (p.pack g).Bounds t x a b c := by
  refine ⟨h.m, ?_, h.w, ?_⟩
  · change ‖p.m' t x + grad (g t) x‖ ≤ _
    rw [grad_op.congr e]
    exact h.g
  · change |g t x| ≤ _
    rw [e.self_of_nhds]
    exact h.B

/-- Price of splicing gauges, knowing the price of both in this overlap. -/
lemma mix (hf : (p.pack f).Bounds t x a b c) (hg : (p.pack g).Bounds t x a b c)
    {u : R3 → ℝ} (e : j t = f t + u * (g t - f t)) (hu : ‖u x‖ ≤ 1)
    (df : DifferentiableAt ℝ (f t) x) (dg : DifferentiableAt ℝ (g t) x)
    (du : DifferentiableAt ℝ u x) (dh : ‖grad u x‖ ≤ H) :
    (p.pack j).Bounds t x (8 * (a + H * c)) b (8 * c) := by
  have cf : ‖f t x‖ ≤ c := hf.B
  have cg : ‖g t x‖ ≤ c := hg.B
  refine ⟨hf.m.trans (by pay [cf, hf.m, dh]), ?_, hf.w, ?_⟩
  · have id : p.g j t x = (p.pack f).g t x +
        ((g t x - f t x) • grad u x + u x • ((p.pack g).g t x - (p.pack f).g t x)) := by
      simp only [pack, Pair.g, pot, Pi.add_apply, e, add_sub_add_left_eq_sub]
      erw [grad_op.add df (du.mul (dg.sub df)), grad_mul du (dg.sub df),
        grad_op.sub dg df, add_assoc]
      rfl
    change ‖p.g j t x‖ ≤ _
    rw [id]
    pay [cf, cg, hf.g, hg.g, dh, hu]
  · change ‖j t x‖ ≤ _
    rw [e, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    pay [cf, cg, hu]

end Pair

namespace Exposure

variable {d : Rigging} {k : ℕ} {x : Exposure d k}

abbrev active (x : Exposure d k) (B : LP.Field ℝ) (y) (K) :=
  (x.pack B).active d.b y K (d.R d.b)

/-- Local reset certificate. -/
structure Aid (x : Exposure d k) (g : LP.Field ℝ) : Prop where
  high : Boot d k 269500 (g d.b)
  price : ∀ y, 0.87 ≤ d.ufire d.b y →
    x.active g y (d.p.tierBudget 174000) ∧
      (d.tfire d.b y ≤ 0.97 → d.wfire d.b y ≤ 0.97 →
        x.active g y (d.p.D ^ (0.12 : ℝ)))

/-- Either take the whole certificate (when taking variations), or
forget the gauge (when just proving continuation). -/
lemma takes (h : x.w.pool.Reset d k) (hu : |x.u| ≤ 0.80) : ∃ g, Aid x g := by
  obtain ⟨B, b, j, g⟩ := h x.u hu
  let a := if x.tan then B else 0
  have take {y K} (m : x.w.pool.Prices x.u d.b B y (d.R d.b) K) :
      x.active (fun _ => a) y K := by
    refine ⟨m.impulse, ?_, m.vortex, ?_⟩
    · change ‖pot ((if x.tan then dParam x.w.pool.m x.u else (0 : VF ℝ)) d.b) a y‖ ≤ _
      unfold a
      split
      · exact m.gauge
      · simp [pot, grad_op.zero]
        exact (norm_nonneg _).trans m.gauge
    · change |a y| ≤ _
      unfold a
      split
      · exact m.scalar
      · simpa using (abs_nonneg _).trans m.scalar
  refine ⟨_, ?_, fun y hy =>
    ⟨take (g y hy).1, fun c w => take ((g y hy).2 c w)⟩⟩
  dsimp only [a]
  split
  · exact ⟨b, j⟩
  · exact ⟨.const 0, (JetBoundOn.const 0).weaken (by rw [norm_zero]; pay [])⟩

/-- In the outside region, all the old quantities have residual prices
(even on spectator and pilot). -/
lemma Unwind.outside (h : Unwind x d.b) {y} (hy : d.ufire d.b y ≤ 0.90)
    {K} (lo : d.p.D ^ (0.12 : ℝ) ≤ K) :
    x.active x.early y K := by
  have g := h.gate d.b ⟨h.ok.gb, le_rfl⟩
  have r := h.ok.r_at_b
  by_cases p : 0 < d.sfire d.b y ∨ 0 < d.pfire d.b y
  · apply (g.park y p).up <;> payfund [lo, r]
  · push Not at p
    apply (g.tail y hy (p.1.trans (by norm_num)) (p.2.trans (by norm_num))).up <;>
      payfund [lo, r]

lemma boot_diff {i} {f} (hf : Boot d k i f) : Differentiable ℝ f :=
  (hf.2.order (show 1 ≤ _ by tierfee)).contDiff.differentiable (by simp)

lemma Unwind.entry (h : Unwind x d.b) (reset : x.w.pool.Reset d k)
    (hu : |x.u| ≤ 0.80) :
    ∃ j, Boot d k 269600 j ∧ FirstIn d (x.pack (x.sew d.b j)) d.b := by
  obtain ⟨g, a⟩ := takes reset hu
  have e : Boot d k 267000 (x.early d.b) :=
    ⟨(h.gauge_high.slice ⟨h.le, le_rfl⟩).per, h.gauge_high.jet ⟨h.le, le_rfl⟩⟩
  let u y := Real.smoothTransition (100 * d.ufire d.b y - 88)
  have uval y : ‖u y‖ ≤ 1 := abs_le.mpr
    ⟨le_trans (by norm_num) (Real.smoothTransition.nonneg _), Real.smoothTransition.le_one _⟩
  have b : d.b ∈ Icc release d.s := ⟨h.ok.rb, h.ok.b_s⟩
  have uj (n) : JetBoundOn n 2 ((d.p.tierBudget 113000)⁻¹ * (d.n.U.r / d.R d.b)) u univ 36 :=
    h.ok.chartU.fire_cut_jet b n (by pay []) (by pay [])
  have r := h.ok.r_at_b
  have q := h.ok.U_r
  have ui : Boot d k 253000 u :=
    ⟨(h.ok.chartU.fire_per b).comp (fun y => Real.smoothTransition (100 * y - 88)),
      ((x.w.weight.down (tier k 20) (by tierfee)).unit (uj _) 251000 252000
        (by payfund [r, q]) (by payfund [r, q])).weaken (by payfund [])⟩
  have grad_bound y : ‖grad u y‖ ≤ d.R d.b := by
    refine ((uj 1 y trivial).grad (by payfund [r, q])).norm_le.trans ?_
    simp [pdCost]; payfund [r, q]
  let j := x.early d.b + u * (g d.b - x.early d.b)
  refine ⟨j, ⟨e.1.add (ui.1.mul (a.high.1.sub e.1)),
    (e.2.add (ui.2.mul (a.high.2.sub e.2))).weaken (by payfund [])⟩, ?_⟩
  have eq : x.sew d.b j d.b = x.early d.b + u * (g d.b - x.early d.b) := sew_at
  have old {y} (hy : d.ufire d.b y ≤ 0.87) :
      x.sew d.b j d.b =ᶠ[nhds y] x.early d.b := by
    have hz : u =ᶠ[nhds y] 0 :=
      h.ok.chartU.fire_cut_zero b (show 100 * d.ufire d.b y < 88 by linarith only [hy])
    filter_upwards [hz] with z hz
    simp [eq, hz]
  have fresh {y} (hy : 0.90 < d.ufire d.b y) :
      x.sew d.b j d.b =ᶠ[nhds y] g d.b := by
    have hz : u =ᶠ[nhds y] 1 :=
      h.ok.chartU.fire_cut_one b (show 88 + 1 < 100 * d.ufire d.b y by linarith only [hy])
    filter_upwards [hz] with z hz
    simp [eq, hz]
  have splice (y) {K M} (lo : d.p.D ^ (0.12 : ℝ) ≤ K) (hi : 100 * K ≤ M)
      (f : 0.87 ≤ d.ufire d.b y → x.active g y K) :
      x.active (x.sew d.b j) y M := by
    rcases le_total (d.ufire d.b y) 0.87 with l | l
    · apply (Pair.swap (h.outside (l.trans (by norm_num)) lo) (old l)).up <;> payfund [r, lo, hi]
    rcases le_or_gt (d.ufire d.b y) 0.90 with m | m
    · apply (Pair.mix (h.outside m lo) (f l) eq (uval y)
        (boot_diff e y) (boot_diff a.high y) (boot_diff ui y) (grad_bound y)).up <;>
          payfund [r, lo, hi]
    · apply (Pair.swap (f l) (fresh m)).up <;> payfund [r, lo, hi]
  refine ⟨fun y => splice y (by payfund []) (by payfund []) (fun hy => (a.price y hy).1),
    ?_, fun y c w => splice y le_rfl (by payfund []) (fun hy => (a.price y hy).2 c w)⟩
  intro y hy s p
  have z : (0.87 : ℝ) ≤ 0.90 := by norm_num
  have a := (h.gate d.b ⟨h.le, le_rfl⟩).tail y (hy.trans z) (s.trans z) (p.trans z)
  apply (Pair.swap a (old hy)).up <;> payfund []

/-- Late replay, with a new gauge. -/
structure Replay (x : Exposure d k) (t : ℝ) (B : LP.Field ℝ) : Prop extends
    run : x.Run (late d t) B where
  gauge_high : Bill d k 269700 (late d t) B
  gates : ∀ u ∈ (late d t).I, Gates d (x.pack B) u

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
  [Fare d.p] [Stock d.p k ℝ] [Stock d.p k ℂ]

lemma Day.replay {t} (h : x.Day t) (lo : d.b ≤ t) (reset : x.w.pool.Reset d k)
    (hu : |x.u| ≤ 0.80) :
    ∃ B, Replay x t B := by
  have w := x.w.ok
  obtain ⟨j, bj, first⟩ := ((h.mono ⟨w.rb, lo⟩).unwind ⟨w.gb, le_rfl⟩).entry reset hu
  obtain ⟨s, b⟩ := h.stage (late d t) w.gb lo le_rfl bj
  obtain ⟨r, g⟩ := s.late ⟨le_rfl, w.b_s⟩ first
  exact ⟨_, r, b.weaken (by payfund []), g⟩

end Exposure

/-!
## Continuing through descent

Continuation with the tangent switched **off** doesn't require
complex neighborhoods. Then we get the high chord estimates on
the inside and all tangent results by the very same estimates.
-/

open Exposure

variable {d : Rigging} {k : ℕ}

lemma Exposure.floats {x : Exposure d k} {s : Segment} {B} (g : x.Run s B) {t}
    (ht : t ∈ s.I) : x.w.floats x.u 140000 t :=
  have r := g.ok.r_slow (g.times ht)
  ⟨fun _ => ((g.strong _ ht).m _).trans (by payfund [r]),
    fun _ => ((g.strong _ ht).w _).trans (by payfund [r])⟩

namespace Tour

def viewTan (w : Tour d k) (u : ℝ) : Exposure d k := ⟨w, u, true⟩

/-- The early unconditional estimates (following Purify release). -/
structure Head (w : Tour d k) : Prop where
  cruise : w.Cruise 0.86 d.b
  fast (u : ℝ) : |u| ≤ 0.85 → Fast.Station (w.viewTan u) d.g
  unwinds (u : ℝ) : |u| < 0.86 → Unwind (w.viewTan u) d.b

/-- Following a reset. -/
structure Full (w : Tour d k) : Prop extends front : Head w where
  endplay : w.Cruise 0.77 d.f
  replays (u : ℝ) : |u| < 0.77 → ∃ B, Replay (w.viewTan u) d.f B

variable {w : Tour d k} {r u t : ℝ}

lemma Head.early (h : Head w) (u) (hu : |u| ≤ 0.85) : Unwind (w.viewTan u) d.b :=
  h.unwinds u (lt_of_le_of_lt hu (by norm_num))

lemma Full.replay (h : Full w) (u) (hu : |u| ≤ 0.75) : ∃ B, Replay (w.viewTan u) d.f B :=
  h.replays u (lt_of_le_of_lt hu (by norm_num))

lemma Cruise.day (h : w.Cruise r t) (hu : |u| < r) : (w.viewTan u).Day t :=
  ⟨h.released, h.base hu.le, hu.le.trans h.range, fun _ => ⟨r, ⟨hu, hu.le, by simp⟩, h⟩⟩

lemma Full.day (h : Full w) (hu : |u| ≤ 0.75) : (w.viewTan u).Day d.f :=
  h.endplay.day (lt_of_le_of_lt hu (by norm_num))

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
  [Fare d.p] [Stock d.p k ℝ] [Stock d.p k ℂ]

/-- Outer continuation. This pass is real; don't bootstrap the tangent.
Take slightly more than a closed interval of parameters, for subsequent
tangent estimates via crude complex caps. -/
lemma Released.cruise (h : w.Released) (ht : t ∈ Icc release d.f)
    (hr : r ∈ Ico 0 0.87) (more : d.b < t → r < 0.80 ∧ w.pool.Reset d k) :
    w.Cruise r t := by
  refine ⟨hr.1, hr.2.le, h, fun u hu => ?_⟩
  have n (a) (ha : r < a) : ∀ᶠ y in nhds u, |y| ≤ a :=
    continuous_abs.continuousAt.eventually (ge_mem_nhds (lt_of_le_of_lt hu ha))
  have l : ∀ᶠ y in nhds u, d.b < t → |y| ≤ 0.80 :=
    (Filter.eventually_all.mpr (fun e => n _ (more e).1))
  filter_upwards [n _ hr.2, l] with y hy hy'
  refine (h.chord (hy.trans (by norm_num))).run ht ?_
  intro b hb c
  have i : Day (d := d) ⟨w, y, false⟩ b := ⟨h, c, hy, by simp⟩
  rcases le_total b d.g with a | a
  · exact (Fast.through i a).floats
  rcases le_or_gt b d.b with p | p
  · exact Exposure.floats (i.unwind ⟨a, p⟩).run ⟨a, le_rfl⟩
  · have e := p.trans_le hb.2
    obtain ⟨_, g⟩ := i.replay p.le (more e).2 (hy' e)
    exact Exposure.floats g.run ⟨p.le, le_rfl⟩

lemma Released.head (h : w.Released) : Head w := by
  have c := h.cruise ⟨w.ok.rb, w.ok.bf⟩ (r := 0.86) (by constructor <;> norm_num) (by simp)
  have day u (hu : |u| ≤ 0.85) := c.day (lt_of_le_of_lt hu (by norm_num))
  exact ⟨c, fun u hu => Fast.through ((day u hu).mono ⟨w.ok.rg, w.ok.gb⟩) le_rfl,
    fun u hu => (c.day hu).unwind ⟨w.ok.gb, le_rfl⟩⟩

lemma Released.full (h : w.Released) (reset : w.pool.Reset d k) : Full w :=
  have c := h.cruise ⟨w.ok.rf, le_rfl⟩ (r := 0.77) (by constructor <;> norm_num)
    (fun _ => ⟨by norm_num, reset⟩)
  ⟨h.head, c, fun _ hu => (c.day hu).replay
    w.ok.bf reset (hu.le.trans (by norm_num))⟩

end Tour
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes

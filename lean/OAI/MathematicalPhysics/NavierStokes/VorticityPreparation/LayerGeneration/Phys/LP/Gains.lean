module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.Bernstein.ViaPairEnergy

/-!
# Scheduled sharpening and velocity costs

`Paid`: At label n+d (n derivative order, d an offset), u
has recovered the jet estimate (relative to its provisional
amplitude), throughout the slab after the corresponding cooldown.
Prove by induction on n, given jet costs for the velocity gradient
and source at the previous label. Each step we can afford to take the
100th power of the previous price.

`boost`: criterion for passive fields with Lie term; input
costs are allowed to depend on u through the previous label.

-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.LP.Bernstein

open Filter Set
open scoped Topology ContDiff FastVector

open scoped FastVorticity

variable {K : Type} [RCLike K] {p : TierBudgets} {k n : ℕ} {s : Segment} {L : ℝ}
  {ν : ℝ → K} {v q w : Field (V 3 K)}

/-- Loss budget at step m. -/
def price (p : TierBudgets) (m : ℕ) := p.tierBudget 123000 ^ (100 ^ m)

lemma price_succ (p : TierBudgets) (m) : price p (m + 1) = price p m ^ 100 := by
  simp [price, pow_succ, pow_mul]

/-- Margins through terminal order k, plus two extra orders for coupling. -/
structure Tax (p : TierBudgets) (k : ℕ) (K : Type) [RCLike K] : Prop where
  order : ((k + 2 : ℕ) : ℝ) ≤ p.tierBudget 0
  loss (n : ℕ) : n ≤ k + 2 → loss p n ≤ p.tierBudget 122000
  price : price p (k + 2) ≤ p.tierBudget 130000
  singular : singularC 3 newtonC ≤ p.tierBudget 0
  vort : ‖lieTwoCoeff 3 K‖ ≤ p.tierBudget 0

lemma tax (k : ℕ) (K : Type) [RCLike K] : ∀ᶠ p in funded, Tax p k K := by
  filter_upwards [pennies ((k + 2 : ℕ) : ℝ), steep
    ((k + 2 + 1 : ℕ) : ℝ), steep ((100 ^ (k + 2) : ℕ) : ℝ),
    pennies (singularC 3 newtonC), pennies ‖lieTwoCoeff 3 K‖] with p ho hl hp hs hv
  simp only [Real.rpow_natCast] at hl hp
  exact ⟨ho, fun n hn => (pow_le_pow_right₀ (by payfund [])
      (Nat.succ_le_succ hn)).trans (hl _ _ (by decide)),
    hp _ _ (by decide), hs, hv⟩

private lemma imp_small : ‖transpCLM (m := 3) (n := 3) K‖ ≤ p.tierBudget 0 :=
  norm_transpCLM_le.trans (by payfund [])

/-- Cooldown per step times number of steps. -/
def delay (p : TierBudgets) (m : ℕ) := m * (p.tierBudget 120001)⁻¹

/-- Ready at order n with offset d, at price H. -/
structure Draw (p : TierBudgets) (k : ℕ) (s : Segment) (d n : ℕ) (t H : ℝ) : Prop where
  step : d + n ≤ k + 2
  time : t ∈ s.I
  late : delay p (d + n) ≤ t - s.a
  paid : H = price p (d + n)

variable {d : ℕ} {t H M : ℝ}

lemma Draw.large (h : Draw p k s d n t H) : p.tierBudget 123000 ≤ H := by
  rw [h.paid]
  exact le_self_pow₀ (by payfund []) (by positivity)

lemma Draw.order (h : Draw p k s d n t H) : n ≤ k + 2 :=
  (Nat.le_add_left ..).trans h.step

lemma Draw.free (h : Draw p k s d n t H) : Draw p k s 0 (n + d) t H := by
  refine ⟨?_, h.time, ?_, ?_⟩ <;> rw [zero_add, add_comm n d]
  exacts [h.step, h.late, h.paid]

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : Field X}

/-- Has recovered jet estimate on schedule with offset d (base amplitude M). -/
def Paid (p : TierBudgets) (k : ℕ) (s : Segment) (d : ℕ) (u : Field X) (M : ℝ) : Prop :=
  ∀ ⦃n t H⦄, Draw p k s d n t H → J p n (u t) (H * M)

lemma Paid.now (h : Paid p k s 0 u M) (a : Draw p k s d n t H) :
    J p n (u t) (H * M) :=
  (h a.free).order (Nat.le_add_right ..)

lemma Paid.endpoint (h : Paid p k s d u M) (hs : Slab p k L s ν v q w)
    (htax : Tax p k K) (hd : d ≤ 2) :
    J p k (u s.b) (p.tierBudget 130000 * M) := by
  have he : d + (k + 2 - d) = k + 2 := by omega
  have a : Draw p k s d (k + 2 - d) s.b (price p (k + 2)) := by
    refine ⟨he.le, ⟨hs.seg.le, le_rfl⟩, ?_, by rw [he]⟩
    rw [he, delay]
    payfund [htax.order, hs.len]
  have hj := h a
  refine (hj.order (by omega)).weaken (mul_le_mul_of_nonneg_right htax.price ?_)
  exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hj.norm 0)) (by payfund [a.large])

lemma crude {m} (h : Held p m L s u M) (hL : 0 < L) (ht : t ∈ s.I) (hn : n ≤ m) :
    J p n (u t) (p.tierBudget 299000) :=
  ((((h.reg.slice t ht).jetOn hL).weaken (h.crude t ht)).order hn).shrink (by payfund [])

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedSpace K E] [CompleteSpace E] {u F : Field E}

/-- Gain order by order on the schedule using Bernstein. -/
private lemma induct (tax : Tax p k K) (hu : Held p (k + 8) L s u M)
    (hm : (p.tierBudget 299000)⁻¹ ≤ M) (h : Row p (k + 2) s L ν v F u)
    (step : ∀ {n t H}, Draw p k s d n t H → J p n (u t) (H * M) →
      Pack p n v F u (H ^ 12) (H * M) t) :
    Paid p k s d u M := by
  intro n
  induction n with
  | zero =>
    intro t H a
    exact (J.base (hu.reg.slice t a.time).smooth.continuous (hu.bound t a.time)).weaken
      (by payfund [hm, a.large])
  | succ n ih =>
    intro t H a
    let r : Segment := ⟨s.a + delay p (d + n), t⟩
    have hra : s.a ≤ r.a := le_add_of_nonneg_right (by unfold delay; payfund [])
    have hrb : r.b ≤ s.b := a.time.2
    have len : (p.tierBudget 120001)⁻¹ ≤ r.b - r.a := by
      have hl := a.late
      rw [← add_assoc, delay, Nat.cast_add, Nat.cast_one] at hl
      change _ ≤ t - (s.a + delay p (d + n))
      unfold delay
      linarith only [hl]
    have hs := h.wind.seg
    have hr : r.Good := ⟨hs.lo.trans hra, sub_nonneg.mp (by payfund [len]), hrb.trans hs.hi⟩
    have sub : r.I ⊆ s.I := Icc_subset_Icc hra hrb
    let H' := price p (d + n)
    have da z (hz : z ∈ r.I) : Draw p k s d n z H' :=
      ⟨by have := a.step; omega, sub hz,
        le_sub_iff_add_le'.mpr hz.1, rfl⟩
    have aa := da r.b ⟨hr.le, le_rfl⟩
    refine (((h.down a.order).restrict hr sub).gain len (by payfund [aa.large])
      (by payfund [aa.large, hm]) (fun z hz => step (da z hz) (ih (da z hz)))
      ((Nat.cast_le.mpr aa.order).trans tax.order)).weaken ?_
    rw [a.paid, ← add_assoc, price_succ]
    change _ ≤ H' ^ 100 * M
    payfund [hm, aa.large, tax.loss n aa.order]

/-- Recovery for Lie transport. To gain from order n to n+1, may estimate
velocity derivative and source assuming recovery at n. -/
lemma boost (tax : Tax p k K) (wind : Wind p (k + 2) s L ν v)
    (hu : Held p (k + 8) L s u M) (hm : (p.tierBudget 299000)⁻¹ ≤ M)
    {B} {Z : Mat 3 3 K →L[K] E →L[K] E}
    (hop : IsTrAdv B Z) (hz : ‖Z‖ ≤ p.tierBudget 0)
    (eqn : TransportEquation B ν v F u s.I) (hf : CxRPer (k + 2 : ℕ) L F s.I)
    (step : ∀ {n t H}, Draw p k s d n t H → J p n (u t) (H * M) →
      J p n (jacobian (v t)) (H ^ 6) ∧ J p n (F t) (H ^ 8 * M)) :
    Paid p k s d u M := by
  have hL := wind.Lpos
  have hjac : CxRPer (k + 2 : ℕ) L (fun t => jacobian (v t)) s.I :=
    wind.reg.lin hL .jacobian (by simp)
  refine induct tax hu hm ⟨wind, hu.reg.of_le (by apply Nat.cast_le.mpr; omega),
    hf.sub (hjac.bil0 ((hu.reg.of_le (by apply Nat.cast_le.mpr; omega)).cxRPer hL isCompact_Icc)
      hL (.bilin Z)) hL, ?_⟩ ?_
  · refine eqn.hasDtR.congr (fun _ _ => rfl) (fun t _ => ?_)
    ext x; beta_reduce
    rw [hop.apply]
    abel
  · intro n t H a j
    obtain ⟨hv, hf⟩ := step a j
    refine ⟨hv.weaken (by payfund [a.large]),
      (hf.sub (hv.bilin (Z.bilinearRestrictScalars ℝ) j)).weaken ?_, j,
      (crude hu hL a.time (by have := a.order; omega)).weaken (by payfund [hm, a.large])⟩
    rw [ContinuousLinearMap.norm_bilinearRestrictScalars]; payfund [hm, hz, a.large]

end

/-! ## Logarithmic BS estimate on scaled jets -/

variable [KernelTheory] {f : R3 → V 3 K} {A : ℝ}

lemma gradBS (hs : singularC 3 newtonC ≤ p.tierBudget 0) (hl : L ∈ Icc (1 : ℝ) (p.tierBudget 280000))
    (hf : ∀ y, ‖f y‖ ≤ A)
    (hc : J p 1 f (p.tierBudget 299500 * A)) (x) :
    ‖fderiv ℝ (biotSavart L f) x‖ ≤ p.tierBudget 1 * A := by
  have hL := zero_lt_one.trans_le hl.1
  let r := (p.tierBudget 299600)⁻¹
  have hr : r ≤ L := by unfold r; payfund [hl.1]
  have hlog := log_cost p 0 (x := L / r) (by payfund [hl.1]) (by payfund [hl.2])
  refine (biotSavart_log_deriv (hc.contDiff.differentiable (by decide)) (.self hL)
    (by unfold r; payfund []) hr hf
    (fun y => (hc y trivial).fderiv_le (by payfund []) le_rfl)).trans ?_
  payfund [hf x, hlog.1, hlog.2, hs]

/-- Log estimate on jetted gradient by taking derivatives. -/
private lemma jacBS (tax : Tax p k K) (hl : L ∈ Icc (1 : ℝ) (p.tierBudget 280000))
    (hf : J p n f A) (hc : J p (n + 1) f (p.tierBudget 299500 * A)) (hn : (n : ℝ) ≤ p.tierBudget 0) :
    J p n (jacobian (biotSavart L f)) (loss p n * A) := by
  have hL := zero_lt_one.trans_le hl.1
  induction n generalizing f A with
  | zero =>
    have hb := contDiff_biotSavart (k := 1) hc.contDiff (.inl hL)
    refine J.base (contDiff_jacobian hb (show (0 : ℕ∞ω) + 1 ≤ _ by decide)).continuous (fun x => ?_)
    exact (norm_jacobian_le _ x).trans (by payfund [hf.norm x, gradBS tax.singular hl hf.norm hc x])
  | succ n ih =>
    have hb : ContDiff ℝ (n + 1 + 1 : ℕ) (biotSavart L f) :=
      contDiff_biotSavart (k := ((n + 1 + 1 : ℕ) : ℕ∞)) hc.contDiff (.inl hL)
    have hA := (norm_nonneg _).trans (hf.norm 0)
    have hv (x) : ‖jacobian (biotSavart L f) x‖ ≤
      p.tierBudget 2 * A := (norm_jacobian_le _ x).trans (by
      payfund [hA, gradBS tax.singular hl hf.norm (hc.order (by omega)) x])
    have hn' : (n : ℝ) ≤ p.tierBudget 0 := (Nat.cast_le.mpr n.le_succ).trans hn
    have hd (i) := ih
      ((hf.partial i).weaken (show _ ≤ p.tierBudget 1 * p.V * A by payfund [hA, hn']))
      ((hc.partial i).weaken (by payfund [hA, hn])) hn'
    have he (i) : jacobian (biotSavart L (partialDeriv i f)) =
      partialDeriv i (jacobian (biotSavart L f)) := by
      rw [biotSavart_partialDeriv (hc.contDiff.of_le (by push_cast; simp)) (.inl hL)]
      exact (funext fun y => jacobian_op.partialDeriv_comm i (hb.of_le
         (by push_cast; rw [add_assoc]; exact le_add_self)).contDiffAt).symm
    simp_rw [he] at hd
    exact (J.next (contDiff_jacobian hb (by simp)) hv hd).weaken (by payfund [hA, loss_succ p n])

/-- Both ways to estimate velocity at this order:
jacobian from same-order vorticity, or value from same-order impulse. -/
lemma velocity (tax : Tax p k K) (hl : L ∈ Icc (1 : ℝ) (p.tierBudget 280000))
    (a : Draw p k s d n t H) (hw : Held p (k + 8) L s w M)
    (hm : (p.tierBudget 299000)⁻¹ ≤ M) (j : J p n (w t) (H * M)) :
    J p n (jacobian (biotSavart L (w t))) (H ^ 3 * M) ∧
    J p n (biotSavart L (curl (w t))) (H ^ 3 * M) := by
  have hL := zero_lt_one.trans_le hl.1
  have hc := crude hw hL a.time (n := n + 1) (by have := a.order; omega)
  have hj := jacBS tax hl j (hc.weaken (by payfund [hm, a.large]))
    ((Nat.cast_le.mpr a.order).trans tax.order)
  refine ⟨hj.weaken (by payfund [tax.loss _ a.order, a.large, hm]), ?_⟩
  rw [biotSavart_curl (hc.contDiff.of_le (by simp)) (.inl hL), curl_op.eq]
  intro y hy
  refine (JetBoundAt.sum_fin (fun i => (hj.column i y hy).map_of_le_one _
    (curl_op.restrict.le i))).weaken ?_
  push_cast; payfund [tax.loss _ a.order, a.large, hm]

lemma div_add_bs {u : R3 → V 3 K} (hu : ContDiff ℝ 1 u)
    (hf : ContDiff ℝ 1 f) (hL : 0 < L) :
    coordDivergence (u + biotSavart L f) = coordDivergence u := by
  have hv := contDiff_biotSavart (k := 1) hf (.inl hL)
  ext x
  rw [coordDivergence_op.add_pi (hu.differentiable one_ne_zero x)
    (hv.differentiable (by decide) x), coordDivergence_biotSavart hf (.inl hL)]
  exact add_zero _

omit [KernelTheory] in
private lemma ambient (tax : Tax p k K) (hq : Ambient p (k + 8) L s q)
    (hL : 0 < L) (a : Draw p k s d n t H) :
    J p n (q t) H ∧ J p n (jacobian (q t)) H := by
  have j := (((hq.reg.slice t a.time).jetOn hL).weaken
    (hq.bound t a.time)).order (show n + 1 ≤ _ by have := a.order; omega)
  refine ⟨((j.order n.le_succ).shrink (by payfund [])).weaken (by payfund [a.large]),
    ((j.jacobian one_pos).shrink (by payfund [])).weaken ?_⟩
  rw [pdCost_unit]; push_cast
  payfund [a.large, (Nat.cast_le.mpr a.order).trans tax.order]

omit [KernelTheory] in
lemma near {I} (reg : ContinuousOnR ν I)
    (diff : ∀ t ∈ I, ‖ν t - ((p.V⁻¹ ^ 2 : ℝ) : K)‖ ≤ p.V⁻¹ ^ 2 / p.tierBudget 159000) :
    Chamber.Near ν I (p.V⁻¹ ^ 2) (1 / 2) :=
  ⟨reg, by payfund [], by norm_num, le_rfl, fun t ht => (diff t ht).trans (by payfund [])⟩

/-! ## Active chamber first -/

/-- Active vorticity problem on a slab, ambient drift q. -/
structure Base (p : TierBudgets) (k : ℕ) (L : ℝ) (s : Segment) (ν : ℝ → K)
    (v q w : Field (V 3 K)) : Prop extends Slab p k L s ν v q w where
  tax : Tax p k K
  im : ∀ t ∈ s.I, ∀ x, ‖imVec K (v t x)‖ ≤ p.V⁻¹ / p.tierBudget 0

namespace Base

variable (h : Base p k L s ν v q w)
include h

omit [KernelTheory] in
lemma Lpos : 0 < L := zero_lt_one.trans_le h.period.1

lemma wind : Wind p (k + 2) s L ν v where
  seg := h.seg
  period := h.period
  regν := (near h.regν h.diff).visc.brcOn
  diff := h.diff
  reg := ((h.ambient.reg.induced_of_cxPer h.small.reg h.Lpos isCompact_Icc).congr
    h.induced).of_le (by apply Nat.cast_le.mpr; omega)
  div t ht := by
    rw [h.induced ht]
    exact (div_add_bs ((h.ambient.reg.slice t ht).smooth.of_le (by norm_cast; omega))
      ((h.small.reg.slice t ht).smooth.of_le (by norm_cast; omega)) h.Lpos).trans (h.ambient.div t ht)
  im t ht x := by payfund [h.im t ht x]

private lemma activeJac (a : Draw p k s d n t H)
    (j : J p n (w t) (H * 1)) : J p n (jacobian (v t)) (H ^ 4) := by
  have hq := (Bernstein.ambient h.tax h.ambient h.Lpos a).2
  have hv := (velocity h.tax h.period a h.small (by payfund []) j).1
  have reg := (h.small.reg.slice t a.time).biotSavart h.Lpos
  rw [h.induced a.time, show jacobian (induced L q w t) =
      fun y => jacobian (q t) y + jacobian (biotSavart L (w t)) y from
    funext fun x => jacobian_op.add ((h.ambient.reg.slice t a.time).smooth.differentiable (by simp) x)
      (reg.smooth.differentiable (by simp) x)]
  exact (hq.add hv).weaken (by payfund [a.large])

/-- Unforced case. -/
private lemma pay {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedSpace K X]
    [CompleteSpace X] {u : Field X} {B} {Z : Mat 3 3 K →L[K] X →L[K] X}
    (hop : IsTrAdv B Z) (hz : ‖Z‖ ≤ p.tierBudget 0)
    (hu : Held p (k + 8) L s u M) (hm : (p.tierBudget 299000)⁻¹ ≤ M)
    (eqn : TransportEquation B ν v 0 u s.I)
    (step : ∀ {n t H}, Draw p k s 0 n t H → J p n (u t) (H * M) →
      J p n (jacobian (v t)) (H ^ 4)) :
    Paid p k s 0 u M :=
  boost h.tax h.wind hu hm hop hz eqn .zero fun a j =>
    ⟨(step a j).weaken (by payfund [a.large]),
      (JetBoundOn.const 0).weaken (by payfund [a.large, hm])⟩

/-- Recover jets of active vorticity. The velocity Jacobian
at a given order can be paid from vorticity at the same order. -/
lemma paid : Paid p k s 0 w 1 :=
  h.pay lieTwo_op h.tax.vort h.small (by payfund []) h.vorts.trEq h.activeJac

lemma sharp (a : Draw p k s d n t H) : J p n (jacobian (v t)) (H ^ 4) :=
  h.activeJac a (h.paid.now a)

/-- Can also recover in a modified wind. -/
lemma subtract {u : Field (V 3 K)}
    (reg : CxRPer (k + 2 + 1 : ℕ) L u s.I)
    (div : ∀ t ∈ s.I, coordDivergence (u t) = 0)
    (im : ∀ t ∈ s.I, ∀ x, ‖imVec K (u t x)‖ ≤ p.V⁻¹ / p.tierBudget 0) :
    Wind p (k + 2) s L ν (v - u) ∧
      ∀ t ∈ s.I, jacobian ((v - u) t) = fun y => jacobian (v t) y - jacobian (u t) y := by
  have dv t ht := (h.wind.reg.slice t ht).smooth.differentiable (by simp)
  have du t ht := (reg.slice t ht).smooth.differentiable (by simp)
  refine ⟨{ h.wind with
    reg := h.wind.reg.sub reg h.Lpos
    div := ?_, im := ?_ }, fun t ht => funext fun y =>
      jacobian_op.sub (dv t ht y) (du t ht y)⟩
  · intro t ht
    ext x
    rw [Pi.sub_apply, coordDivergence_op.sub_pi (dv t ht x) (du t ht x), div t ht, h.wind.div t ht]
    exact sub_self _
  · intro t ht x
    rw [Pi.sub_apply, Pi.sub_apply, map_sub]
    exact (norm_sub_le ..).trans
      ((add_le_add (h.im t ht x) (im t ht x)).trans (by ring_nf; exact le_rfl))

end Base

/-! ## Applications -/

theorem _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.SmoothingLaw.eventually
    (k : ℕ) :
    ∀ᶠ p in funded, SmoothingLaw p k := by
  filter_upwards [tax k ℂ, tax k ℝ] with p tc tr
  constructor
  · intro L s ν v q w u m w₁ hs A M hA hM hw hm hu hiv hiu pw he pm
    have h : Base p k L s ν v q w := ⟨hs, tc, hiv⟩
    -- First recover tag vorticity at amplitude A in actual wind.
    have ww := h.pay lieTwo_op tc.vort hw hA.1 pw.trEq (fun a _ => h.sharp a)
    refine ⟨Paid.endpoint (d := 0) ?_ hs tc (by decide), ww.endpoint hs tc (by decide)⟩
    have wl := hw.reg.cxRPer h.Lpos isCompact_Icc
    have ul : CxRPer (k + 2 + 1 : ℕ) L u s.I :=
      ((wl.biotSavart h.Lpos).congr hu).of_le (by norm_cast; omega)
    obtain ⟨wind, sub⟩ := h.subtract ul (fun t ht => by
      rw [hu ht]
      exact coordDivergence_biotSavart
        ((wl.slice t ht).smooth.of_le (by norm_cast; omega)) (.inl h.Lpos)) hiu
    -- Then tag impulse in modified wind, amplitude M (possibly much smaller).
    -- For jacobian of u pay from w₁; for value of u pay instead from m.
    refine boost tc wind hm hM.1 lieOne_op imp_small pm.trEq
      ((ul.of_le (by simp)).bil0 (wl.of_le (by norm_cast; omega)) h.Lpos .cross) ?_
    intro n t H a j
    rw [sub t a.time, hu a.time]
    have cj := (velocity tc hs.period a hm hM.1 j).2
    rw [he t a.time] at cj
    exact ⟨((h.sharp a).sub (velocity tc hs.period a hw hA.1 (ww a)).1).weaken
      (by payfund [a.large, hA.1, hA.2]), (cj.cross (ww a)).weaken
      (by payfund [a.large, hA.1, hA.2, hM.1])⟩
  · intro L s ν v q w hs m g B ν' q' v' hq rc hn hm hg hb hv pm pg pb
    have h : Base p k L s ν v q w := by
      refine ⟨hs, tr, fun t ht x => ?_⟩
      rw [show imVec ℝ (v t x) = 0 from by ext; simp]
      payfund []
    have h₀ : (p.tierBudget 299000)⁻¹ ≤ 1 := by payfund []
    have mm := h.pay lieOne_op imp_small hm h₀ pm.trEq (fun a _ => h.sharp a)
    have hL := h.Lpos
    have rm := hm.reg.cxRPer hL isCompact_Icc
    have rv : CxRPer (k + 2 : ℕ) L v' s.I :=
      ((hq.reg.of_le (by norm_cast; omega)).induced_of_cxPer
        (hg.reg.lin hL .curl (by norm_cast; omega)) hL isCompact_Icc).congr hv
    have rv' {n t H} (a : Draw p k s 2 n t H) (j : J p n (g t) (H * 1)) :
        J p n (v' t) (H ^ 4) := by
      rw [hv a.time]
      exact ((ambient tr hq hL a).1.add (velocity tr hs.period a hg h₀ j).2).weaken
        (by payfund [a.large])
    have sharp {n t H} (a : Draw p k s 2 n t H) : J p n (jacobian (v t)) (H ^ 6) :=
      (h.sharp a).weaken (by payfund [a.large])
    -- The tangent velocity v' costs tangent gauge g at same order.
    -- Diffusion coupling needs order n+2 of m, hence g starts two cooldowns later.
    have gg : Paid p k s 2 g 1 := by
      refine boost tr h.wind hg h₀ lieOne_op imp_small pg.trEq
        ((rv.bil0 ((hs.small.reg.of_le (by norm_cast; omega)).cxRPer hL isCompact_Icc)
          hL .cross).add
          ((rm.lin hL (.coordLaplacian ℝ) (by norm_cast; omega)).smul_time ⟨rc, _, hn⟩ hL) hL) ?_
      intro n t H a j
      refine ⟨sharp a, (((rv' a j).cross (h.paid.now a)).add
        (((mm a.free).coordLaplacian (by payfund [])).const_smul (ν' t))).weaken ?_⟩
      rw [lapCost, cost, cost]
      push_cast
      payfund [a.large, (Nat.cast_le.mpr a.order).trans tr.order, hn t a.time]
    have bb : Paid p k s 2 B 1 :=
      boost tr h.wind hb h₀ advect_op
        ((@norm_zero (Mat 3 3 ℝ →L[ℝ] ℝ →L[ℝ] ℝ) _).trans_le (p.pos 0).le) pb.trEq
        (rv.bil0 (rm.of_le (by norm_cast; omega)) hL (.bilin (dotCLM ℝ))) fun a _ =>
          ⟨sharp a, ((rv' a (gg a)).dot (mm.now a)).weaken (by payfund [a.large])⟩
    rw [← mul_one (p.tierBudget 130000)]
    exact ⟨h.paid.endpoint hs tr (by decide), mm.endpoint hs tr (by decide),
      gg.endpoint hs tr le_rfl, bb.endpoint hs tr le_rfl⟩

end VorticityPreparation.LayerGeneration.Phys.LP.Bernstein

end

end OAI.MathematicalPhysics.NavierStokes

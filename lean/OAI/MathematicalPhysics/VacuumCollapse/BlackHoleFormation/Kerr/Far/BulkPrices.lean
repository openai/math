module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Prices
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law.Low
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Bills
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeEnvelope
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.WeightFacts
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.RelGrow
import Mathlib.Tactic.FinCases

/-!
# Budgets at a bulk energy probe near infinity

We build the input for nonlinear error pricing. Besides slice and bulk
budgets we use low-order bounds and a slab envelope for the dangerous
connection components. This lets us improve the weakest curvature bulk
weight `W*x` to `W*y` at the probe, where `y` also pays for low-order dangerous
coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false
noncomputable section
open scoped RelGrow SmoothBranching.Ultra.Grow
open SmoothBranching.Ultra

variable {d : Drum}

open Gauge Filter
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {t : d.Time} {θ : Bool} {δ : Hy ℝ} {n : ℕ} {l : Level}
variable {g : Hy (ℕ → ℝ)}

open Jet

/-! ## Bulk lifts -/

/-- The effective degeneracy factor `y` at a probe. -/
private def effective [UIdx] (g : ℕ → ℝ) (z : d.zone.Loc) : ℝ :=
  x z + g (current (z.val 0))^2

/-- Feed a fraction of the curvature slice bound into bulk. -/
private lemma effective_cap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Jet d.zone E} (hu : FarCost u (farWeight l) true n δ θ t)
    (hg : Often fun k A => g k ≲ A) :
    ∀ᶠ p in t.bulk.probes, Ev (x p.x ≤ 1/8) →
      Jet.ZCap p.x n θ u (δ * p.A / √(farWeight l p.x * effective g p.x)) := by
  have hc [UIdx] : Continuous (fun z : d.zone.Loc => farWeight l z) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (contDiffAt_farWeight (k := 1) l (d.good.x_pos z.property)
      (d.good.x_lt z.property) z.property.1.1).continuousAt.comp continuous_subtype_val.continuousAt
  have hl : ∀ᶠ p in t.bulk.probes, ∀ w : Word, w.length ≤ n → Ev (x p.x ≤ 1/8) →
      g (current (p.x.val 0)) * (√(farWeight l p.x) * ‖u.Zs w p.x‖) ≲{θ} δ * p.A := by
    rw [eventually_countable_forall]
    intro w
    rw [eventually_all]
    intro hw
    apply t.envelope_bulkOn g hg {z | x z ≤ 1/8}
      (.of_forall (measurableSet_le continuous_x.measurable measurable_const))
      (fun z => √(farWeight l z) * ‖u.Zs w z‖)
    · intro i
      have hc' : Continuous (u.Zs w).run :=
        (u.Zs w).continuousOn.domRestrict.congr (fun z => (u.Zs w).out_val z)
      exact hc.sqrt.mul hc'.norm
    · intro r hr
      refine (hu.slice r hr).mono fun p hp hx => ?_
      relgrow [hp hx w hw]
  filter_upwards [hu.bulk, hl] with p hu hl hx w hw
  have hb := hu hx w hw
  simp only [bulkWeight, ↓reduceIte] at hb
  unfold effective
  relgrow [hb, hl w hw hx, weight_far_pos l p.x, (weight_x p.x).1]

/-- Some radial power is affordable on driver sources. -/
private lemma bulk_driver (t : d.Time) (hg : Often fun k A => g k ≲ A) :
    ∀ᶠ p in t.bulk.probes, g (current (p.x.val 0)) * x p.x ^ (-3/8 : ℝ) ≲ p.A := by
  have hc : ∀ [UIdx], Continuous (fun z : d.zone.Loc => x z ^ (-3/8 : ℝ)) :=
    (continuous_x.comp continuous_subtype_val).rpow_const fun z =>
      Or.inl (d.good.x_pos z.property).ne'
  have h := t.envelope_bulkOn (θ := false) (ε := 1) g hg Set.univ (.of_forall MeasurableSet.univ)
    _ hc (fun r _ => (r.slice_x_rpow (show _ < -3/8 by norm_num)).mono fun _ h _ => by
      simpa only [Rel, one_mul] using h)
  exact h.mono fun p h => by
    simpa only [Rel, one_mul] using h (.of_forall (Set.mem_univ _))

/-! ## Weight inequalities -/

/-- High/low interaction with **high** dangerous connection. Through level
two, even after paying for low curvature (`x^(-13/8)`), the resulting
square weight `W/y` still fits. The lower bound for y in terms of time is
important here. At the last level every dangerous connection derivative we
need counts as low, so we won't need this gain there. -/
private lemma deep_gain {l : Level} (hl : l ≠ 3) {z : ∀ [UIdx], d.zone.Loc}
    {y : Hy ℝ} (hxy : x z ≲ y) (hty : (1 + z.val 0) ^ (-5/4 : ℝ) ≲ y) :
    farWeight l z ≲ y * (deepWeight l z / x z) * x z ^ (13/4 : ℝ) := by
  have ht : Ev (0 ≤ z.val 0) := .of_forall z.property.1.1
  unfold farWeight deepWeight
  fin_cases l
  any_goals exact (hl rfl).elim
  all_goals simp only [Level.expo]; ugrow [weight_x z, ht, hxy, hty]

private lemma current_decay (hg : ∀ k : Hy ℕ, ((k:ℝ) + 1)^(-5/8 : ℝ) ≲ g k)
    (z : ∀ [UIdx], d.zone.Loc) :
    (1 + z.val 0)^(-5/8 : ℝ) ≲ g (current (z.val 0)) := by
  have hk : Ev (0 ≤ (current (z.val 0):ℝ)) := .of_forall (Nat.cast_nonneg _)
  have ht : Ev (32 * current (z.val 0) ≤ z.val 0) :=
    .of_forall (tick_current_le z.property.1.1)
  ugrow [hg (current (z.val 0)), hk, ht]

/-- Internal ℓ² envelope dominating a small power of time decay,
eventually used to capture finitely many slab bounds at once. -/
private structure Envelope where
  mass : Hy (ℕ → ℝ)
  often : Often fun k A => mass k ≲ A
  decay : ∀ k : Hy ℕ, ((k:ℝ) + 1)^(-5/8 : ℝ) ≲ mass k

private lemma getEnvelope {F : Hy ℕ → Hy ℝ → Prop} (h : Often F) :
    ∃ e : Envelope, ∀ k : Hy ℕ, F k (e.mass k) := by
  obtain ⟨g, hg, h⟩ := often_envelope ((often_rpow (β := -5/8) (by norm_num)).and h)
  have hg' : Often fun k A => g k ≲ A := often_of_sq hg
  exact ⟨⟨g, hg', fun k => (h k).2.1⟩, fun k => (h k).2.2⟩

namespace Envelope

variable (e : Envelope) (z : ∀ [UIdx], d.zone.Loc)

private lemma mass_bound (k : Hy ℕ) : e.mass k ≲ 1 :=
  often_one e.often k

private lemma eff_pos : Ev (0 < effective e.mass z) :=
  .of_forall (add_pos_of_pos_of_nonneg (d.good.x_pos z.property) (sq_nonneg _))

private lemma x_eff : x z ≲ effective e.mass z := by
  unfold effective
  ugrow [(weight_x z).1]

private lemma eff_one : effective e.mass z ≲ 1 := by
  unfold effective
  ugrow [weight_x z, e.mass_bound (current (z.val 0))]

private lemma eff_time : (1 + z.val 0)^(-5/4 : ℝ) ≲ effective e.mass z := by
  have ht : Ev (0 ≤ z.val 0) := .of_forall z.property.1.1
  unfold effective
  ugrow [current_decay e.decay z, (weight_x z).1, ht]

private lemma eff_deep : δ * e.mass (current (z.val 0)) / (2:Level).weight (z.val 0) ≲
    δ * effective e.mass z := by
  have ht : Ev (0 ≤ z.val 0) := .of_forall z.property.1.1
  unfold effective
  simp only [Level.weight, Level.expo_two]
  ugrow [current_decay e.decay z, (weight_x z).1, ht]

private lemma deep_improve (hl : l ≠ 3) (a : Hy ℝ) :
    δ * a / √(deepWeight l z / x z) ≲
      δ * effective e.mass z *
        boost ((a / √(farWeight l z)) * x z ^ (13/8 : ℝ) / √(effective e.mass z)) := by
  have hd : Ev (0 < deepWeight l z) :=
    .of_forall (deepWeight_pos l (d.good.x_pos z.property) z.property.1.1)
  unfold boost
  ugrow [deep_gain hl (e.x_eff z) (e.eff_time z), e.eff_pos z, hd, weight_far_pos l z, (weight_x z).1]

private lemma q_improve (l : Level) {a : Hy ℝ}
    (h : e.mass (current (z.val 0)) * x z ^ (-3/8 : ℝ) ≲ a) :
    δ * e.mass (current (z.val 0)) / (3:Level).weight (z.val 0) ≲
      δ * 1 * ((a / √(farWeight l z)) * x z ^ (3/2 : ℝ)) := by
  have ht : Ev (l.weight (z.val 0) ≤ (3:Level).weight (z.val 0)) :=
    .of_forall (l.weight_le z.property.1.1)
  ugrow [ht, h, (weight_x z).1, weight_far_upper l z, weight_far_pos l z, weight_level l z]

end Envelope

/-! ## Pricing both sides -/

private lemma quote_of {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Counter d.zone Axis} {T r ε : Hy ℝ} {u v : Jet d.zone E} (he : ε ≺₀ 1)
    (h : Bill c T false (u-v) (ε*r)) (h' : Bill c.succ T true v (1*r)) :
    Quote c ε T true u v r := by
  have hv : Bill c T true v r := h'.pred.trans (by ugrow [])
  refine ⟨?_, hv, h⟩
  rw [← sub_add_cancel u v]
  exact (h.gain (by ugrow [he])).add hv

variable {P W A : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {L : Law P W A} {w w' : Wave d P W A} {N : ℕ} {ε : Hy ℝ}

/-- One column of the two-wave pricing table. Parameterize the scales by the
market and the orders by a separate counter: the two columns use slightly
different derivative counts. -/
private structure Book (s : Market d) (c : Counter d.zone Axis)
    (L : Law P W A) (w : Wave d P W A) (δ : Hy ℝ) (θ : Bool) :
    Prop where
  u : Bill c s.U θ w.u (δ * s.R)
  v : Bill c s.V θ (L.v w) (δ * (s.X * s.R))
  a : Bill c s.G θ w.a (δ * 1)
  deep : Bill c (boost s.U) θ (L.deep w) (δ * s.y)
  p : Bill c 1 θ w.p (δ * 1)
  q : Bill c s.G θ w.q (δ * 1)

private lemma combine {s : Market d} (hs : s.Good) (he : s.ε ≺₀ 1)
    (h : Book s s.c L (w-w') s.ε false) (h' : Book s s.c.succ L w' 1 true) :
    s.Rates L w w' where
  toGood := hs
  u := quote_of he h.u h'.u
  u_more := h'.u.trans (by ugrow [])
  v := quote_of he (L.v_sub w w' ▸ h.v) h'.v
  v_more := h'.v.trans (by ugrow [])
  a := quote_of he h.a h'.a
  deep := quote_of he (L.deep_sub w w' ▸ h.deep) h'.deep
  p := quote_of he h.p h'.p
  q := quote_of he h.q h'.q

private def Envelope.market (e : Envelope) (l : Level) (n : ℕ) (ε : Hy ℝ) (p : Probe d.zone) :
    Market d :=
  ⟨l, n, ε, p, effective e.mass p.x⟩

/-- Do the pricing for one wave (the difference, or the higher-order second
solution). Abstract over the choice of envelope: the final `y` must work at
once for both waves. We only require the envelope to realize some finite
collection of slab bounds, represented as one predicate `F`. -/
private lemma side (hc : L.Costs w N δ θ t) (hl : L.Low w N δ θ t) (hp : w.Param δ θ t)
    (l : Level) (n : ℕ) (ε : Hy ℝ) :
    ∃ F : Hy ℕ → Hy ℝ → Prop, Often F ∧
      ∀ e : Envelope, (∀ k : Hy ℕ, F k (e.mass k)) →
      ∀ᶠ p in t.bulk.probes, x p.x ≺ 1 →
        ∀ (i j : ℕ), i ≤ N-20 → j ≤ l.order N → ∀ hr hs,
          Book (e.market l n ε p) ⟨d.vec, p.x, i, j, hr, hs⟩ L w δ θ := by
  refine ⟨_, hl.deep.and (hp.q N), fun e he => ?_⟩
  filter_upwards [effective_cap (hc.u l) e.often, (hc.v l).bulk, (hc.a l).bulk,
      (hc.deep l).bulk, bulk_driver t e.often, t.bulk_mem]
    with p hu hv ha hd hdriver ht htiny i j hi hj hr hs
  have htime : Ev (p.x.val 0 ≤ t.val) := ht.mono fun h => h.1.2
  have hfar : Ev (x p.x ≤ 1/8) := by ugrow [htiny]
  obtain ⟨lou, lov, loa⟩ := hl.point _ htime hfar
  have hslab := ht.mono fun h => mem_slab_current h.1
  have lod := ((he _).1 p.x hslab hfar).trans (e.eff_deep p.x)
  have hq := (he _).2 p.x hslab
  have hx := (weight_x p.x).1
  have hy := e.eff_pos p.x
  have hpos := weight_far_pos l p.x
  have hj' := hj.trans (l.order_le N)
  constructor
  · refine ⟨lou.mono hi, ((hu hfar).mono hj).trans ?_⟩
    dsimp only [Market.R, Market.U, Market.X, Market.H, Envelope.market]
    ugrow [hx, hy, hpos]
  · refine ⟨(lov.mono hi).trans ?_, ((hv hfar).mono hj).trans ?_⟩
    · dsimp only [Market.R, Market.X, Envelope.market]
      ugrow [hx]
    · simp only [bulkWeight, Bool.false_eq_true, ↓reduceIte]
      dsimp only [Market.R, Market.V, Market.X, Market.H, Envelope.market]
      ugrow [hx, hpos]
  · refine ⟨(loa.mono (hi.trans (by omega))).trans (by ugrow []), ((ha hfar).mono hj).trans ?_⟩
    simp only [bulkWeight, Bool.false_eq_true, ↓reduceIte, transportWeight]
    dsimp only [Market.G, Market.X, Market.H, Envelope.market]
    ugrow [hx, hpos]
  · refine ⟨lod.mono (hi.trans (by omega)), ?_⟩
    by_cases hl : l = 3
    · exact (lod.mono (show j ≤ N-15 by rw [hl] at hj; exact hj)).trans
        (by dsimp only [Envelope.market, boost]; ugrow [])
    · exact ((hd hfar).mono hj).trans (e.deep_improve p.x hl p.A)
  · exact ((hp.p j p.x htime).trans (by ugrow [])).bill
  · refine ⟨(hq.mono (hi.trans (by omega))).trans ?_,
      (hq.mono hj').trans (e.q_improve p.x l hdriver)⟩
    ugrow [weight_level 3 p.x, e.mass_bound (current (p.x.val 0))]

public lemma bulk_prices (hN : 1200 ≤ N) (he : ε ≺₀ 1)
    (hc : L.Costs (w-w') N ε false t)
    (hc' : L.Costs w' (N+20) 1 true t)
    (hl : L.Low (w-w') N ε false t)
    (hl' : L.Low w' (N+20) 1 true t)
    (hp : (w-w').Param ε false t)
    (hp' : w'.Param 1 true t)
    (l : Level) :
    ∀ᶠ p in t.bulk.probes, x p.x ≺ 1 →
      ∃ y : Hy ℝ, Prices L w w' l (l.order N) ε p y := by
  obtain ⟨_, h, H⟩ := side hc hl hp l (l.order N) ε
  obtain ⟨_, h', H'⟩ := side hc' hl' hp' l (l.order N) ε
  obtain ⟨e, henv⟩ := getEnvelope (h.and h')
  filter_upwards [H e (fun k => (henv k).1), H' e (fun k => (henv k).2)] with p h h' htiny
  let s := e.market l (l.order N) ε p
  have hlow : (l.order N + 1)/2 ≤ N - 20 := by have := l.order_le N; omega
  have hs : s.Good := ⟨htiny, e.eff_pos p.x, e.x_eff p.x, e.eff_one p.x⟩
  refine ⟨s.y, combine hs he
    (h htiny _ _ hlow le_rfl s.c.le s.c.half)
    (h' htiny ((l.order N + 1)/2+1) (l.order N+1) (by omega) ?_ s.c.succ.le s.c.succ.half)⟩
  rw [l.order_add _ _ (by omega)]
  omega

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

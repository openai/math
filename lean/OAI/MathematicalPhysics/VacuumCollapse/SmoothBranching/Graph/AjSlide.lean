module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj.Adjust
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.SceneAj
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphBarrier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.StationDynamics
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODESphereSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-!
# Gate construction and trapping

We complete the construction of a gate (Aj1) and use it for trapping
bi-infinite causal paths.
We also apply the gauge barriers to clamping, and supply the
`Scene.AjAPI` contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Function Set
open scoped ContDiff Topology

section
namespace Aj

local notation "X" => ℝ × V 3
local notation "Y" => ℝ × (X →L[ℝ] ℝ)

/-!
## A sliding family and a smooth gate

We obtain a family of barriers from the signed gauge. Its endpoint
already has all the gate properties except smoothness. We smooth it,
keeping it strictly below (on the smaller-radius side) so paths up
to the gate or even slightly beyond are still below the endpoint.
-/

section Family
open Extensions

variable {P : ℝ} {U : X → ℝ}

lemma period_jet (p : Periodic U (P, 0)) : Periodic (jet U) (P, 0) :=
  fun q => Prod.ext (p q) (period_df p q)

/-- Smooth approximation strictly from below, satisfying given
open conditions on first jets. -/
lemma smooth_below (hP : 0 < P) (c : ContDiff ℝ 1 U) (p : Periodic U (P, 0))
    (M : X × Y → Prop)
    (per : ∀ q y, M (q + (P, 0), y) = M (q, y))
    (near : ∀ q : X, rad q.2 = 1 → ∀ᶠ z in 𝓝 (q, jet U q), M z) :
    ∃ V' : X → ℝ, ∃ a > 0, ContDiff ℝ ∞ V' ∧ Periodic V' (P, 0) ∧
      ∀ q : X, rad q.2 = 1 → M (q, jet V' q) ∧ V' q + a < U q := by
  let W (d : ℝ) (q : X) := U q - d
  have jetW (d q) : jet (W d) q = (U q - d, fderiv ℝ U q) :=
    Prod.ext rfl (fderiv_sub_const d)
  have shift : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ q ∈ cycle P, ∀ᶠ z in 𝓝 (q, jet (W d) q), M z := by
    refine (compact_cycle P).eventually_forall_of_forall_eventually ?_
    intro q hq
    simp_rw [jetW]
    have t : Tendsto (fun z : ℝ × X => (z.2, U z.2 - z.1, fderiv ℝ U z.2))
        (𝓝 (0, q)) (𝓝 (q, jet U q)) := by
      have co : Continuous (fun z : ℝ × X => (z.2, U z.2 - z.1, fderiv ℝ U z.2)) :=
        continuous_snd.prodMk (((c.continuous.comp continuous_snd).sub continuous_fst).prodMk
          ((c.continuous_fderiv one_ne_zero).comp continuous_snd))
      simpa only [sub_zero, jet] using co.tendsto (0, q)
    exact t.eventually (eventually_eventually_nhds.mpr (near q hq.2))
  have pos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hd, h⟩ := (pos.and (shift.filter_mono nhdsWithin_le_nhds)).exists
  have cw : ContDiff ℝ 1 (W d) := c.sub contDiff_const
  obtain ⟨v, cv, tv, pv⟩ := PDE.smoothApprox (n := 1) cw
  have ev : ∀ᶠ i in atTop, ∀ q ∈ cycle P,
      M (q, jet (v i) q) ∧ v i q + d / 2 < U q := by
    refine (compact_cycle P).eventually_all ?_
    intro q hq
    have ta := tv q (mem_univ q)
    have t : Tendsto (fun z : ℕ × X => (z.2, jet (v z.1) z.2)) (atTop ×ˢ 𝓝 q)
        (𝓝 (q, jet (W d) q)) :=
      tendsto_snd.prodMk_nhds (ta.tendsto.prodMk_nhds
        (ta.fderiv_right (m := 0) (by decide)).tendsto)
    refine (t.eventually (h q hq)).and ?_
    have lt : W d q + d / 2 < U q := calc
      _ < W d q + d := add_lt_add_right (half_lt_self hd) _
      _ = U q := sub_add_cancel _ _
    exact (ta.tendsto.add_const (d / 2)).eventually_lt
      ((c.continuous.tendsto q).comp tendsto_snd) lt
  obtain ⟨i, hi⟩ := ev.exists
  have pi : Periodic (v i) (P, 0) := pv i _ (p.comp (· - d))
  refine ⟨v i, d / 2, half_pos hd, cv i, pi, cycle_all hP ?_ hi⟩
  intro q
  dsimp only
  rw [per, period_jet pi q, pi q, p q]

/-- Strict barrier in a radial band. -/
structure Barrier (P : ℝ) (F : X × Y → ℝ) (lo hi : ℝ) (U : X → ℝ) : Prop where
  cd : ContDiff ℝ 1 U
  period : Periodic U (P, 0)
  range (q : X) : rad q.2 = 1 → U q ∈ Ioo lo hi
  strict (q : X) : rad q.2 = 1 → res F U q < 0

/-- Strict gate, still finite regularity. -/
structure Door (P : ℝ) (F : X × Y → ℝ) (Γ : X → ℝ)
    (pin sink : ℝ → V 3) (lo hi w : ℝ) (U : X → ℝ) : Prop extends Barrier P F lo hi U where
  close (q : X) : rad q.2 = 1 → |U q - Γ q| < w
  post (q : X) : rad q.2 = 1 → q.2 = pin q.1 → Γ q < U q
  pre (q : X) : rad q.2 = 1 → q.2 = sink q.1 → U q < Γ q

/-- Smooth gate, with a sliding family. -/
structure SlidingDoor (P : ℝ) (F : X × Y → ℝ) (Γ : X → ℝ)
    (pin sink : ℝ → V 3) (lo hi w : ℝ) (U : X → ℝ) : Prop
    extends Door P F Γ pin sink lo hi w U where
  smooth : ContDiff ℝ ∞ U
  slide : ∃ b > 0, ∃ δ > 0, ∃ A : ℝ → X → ℝ,
    A 0 = Γ ∧ (∀ s, Periodic (A s) (P, 0)) ∧ Continuous (uncurry A) ∧
    (∀ s ∈ Ioc 0 δ, Barrier P F lo hi (A s)) ∧
    (∀ q : X, rad q.2 = 1 → U q + b < A δ q)

variable {n : ℕ} {B : X → V 3} {a : X → ℝ} {pin sink : ℝ → V 3}
  {f : X × ℝ → X} (h : Stream n P B a pin sink f)
  {F : X × Y → ℝ} {Γ L D : X → ℝ} {q : X}
  {lo hi w : ℝ}

private lemma near_pole {ι : Type*} {l : Filter ι}
    {z : ι → X} {u v : ℝ} {r s : ι → ℝ}
    (cp : Continuous pin) (t : Tendsto z l (𝓝 q))
    (tr : Tendsto r l (𝓝 u)) (ts : Tendsto s l (𝓝 v))
    (lt : q.2 = pin q.1 → u < v) :
    ∀ᶠ i in l, (z i).2 = pin (z i).1 → r i < s i := by
  by_cases eq : q.2 = pin q.1
  · exact (tr.eventually_lt ts (lt eq)).mono fun _ hi _ => hi
  · have ne : ∀ᶠ x in 𝓝 q, x.2 ≠ pin x.1 :=
      (isOpen_ne_fun continuous_snd (cp.comp continuous_fst)).mem_nhds eq
    exact (t.eventually ne).mono fun _ h e => (h e).elim

lemma Door.smooth_below (d : Door P F Γ pin sink lo hi w U)
    (hP : 0 < P) (cg : Continuous Γ) (pg : Periodic Γ (P, 0))
    (cp : Continuous pin) (pp : Periodic pin P)
    (cs : Continuous sink) (ps : Periodic sink P)
    (per : ∀ q y, F (q + (P, 0), y) = F (q, y))
    (cont : ∀ q : X, rad q.2 = 1 → ∀ r ∈ Ioo lo hi, ∀ j, ContinuousAt F (q, r, j)) :
    ∃ V', ∃ b > 0, Door P F Γ pin sink lo hi w V' ∧ ContDiff ℝ ∞ V' ∧
      ∀ q : X, rad q.2 = 1 → V' q + b < U q := by
  let M (z : X × Y) :=
    F z < 0 ∧ z.2.1 ∈ Ioo lo hi ∧ |z.2.1 - Γ z.1| < w ∧
    (z.1.2 = pin z.1.1 → Γ z.1 < z.2.1) ∧
    (z.1.2 = sink z.1.1 → z.2.1 < Γ z.1)
  have period (q y) : M (q + (P, 0), y) = M (q, y) := by
    simp only [M, Prod.fst_add, Prod.snd_add, add_zero]
    rw [per, pg q, pp q.1, ps q.1]
  have near (q : X) (hq : rad q.2 = 1) : ∀ᶠ z in 𝓝 (q, jet U q), M z := by
    have cf : ContinuousAt F (q, jet U q) := cont q hq _ (d.range q hq) _
    have tq := continuous_fst.tendsto (q, jet U q)
    have tr : Tendsto (fun z => z.2.1) (𝓝 (q, jet U q)) (𝓝 (U q)) :=
      (continuous_fst.comp continuous_snd).tendsto (q, jet U q)
    have tg := (cg.tendsto q).comp tq
    have neg : F (q, jet U q) < 0 := d.strict q hq
    exact (cf.eventually (gt_mem_nhds neg)).and <|
      (tr.eventually (isOpen_Ioo.mem_nhds (d.range q hq))).and <|
      ((tr.sub tg).abs.eventually (gt_mem_nhds (d.close q hq))).and <|
      (near_pole cp tq tg tr (d.post q hq)).and (near_pole cs tq tr tg (d.pre q hq))
  obtain ⟨V', b, hb, c, p, good⟩ := Aj.smooth_below hP d.cd d.period M period near
  exact ⟨V', b, hb, {
    cd := c.of_le (by decide)
    period := p
    strict q hq := (good q hq).1.1
    range q hq := (good q hq).1.2.1
    close q hq := (good q hq).1.2.2.1
    post q hq := (good q hq).1.2.2.2.1
    pre q hq := (good q hq).1.2.2.2.2
  }, c, fun q hq => (good q hq).2⟩

include h

lemma Stream.eventually_door (lin : Linearization P F Γ B a)
    (g : Test n P F Γ B a pin L D)
    (pin_neg : ∀ t, L (t, pin t) < 0)
    (sink_pos : ∀ t, 0 < L (t, sink t))
    (band : ∀ q : X, rad q.2 = 1 → Γ q ∈ Ioo lo hi) (hw : 0 < w) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Door P F Γ pin sink lo hi w (sheet Γ L D s) := by
  let A := sheet Γ L D
  have p (s) : Periodic (A s) (P, 0) :=
    period_sheet lin.Γ_period g.L_period g.D_period s
  have c : ContDiff ℝ 3 (uncurry A) :=
    cd_sheet lin.Γ_cd (g.L_cd.of_le h.three) (g.D_cd.of_le h.three)
  have ev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q : X, rad q.2 = 1 →
      A s q ∈ Ioo lo hi ∧ |A s q - Γ q| < w ∧
      (q.2 = pin q.1 → L q + s * D q < 0) ∧
      (q.2 = sink q.1 → 0 < L q + s * D q) := by
    refine cycle_eventually h.pos ?_ ?_
    · intro s q
      simp only [Prod.fst_add, Prod.snd_add, add_zero]
      rw [p s q, lin.Γ_period q, h.pin_period q.1, h.sink_period q.1, g.L_period q, g.D_period q]
    · rintro ⟨t, x⟩ hx
      have ta : Tendsto (uncurry A) (𝓝 (0, t, x)) (𝓝 (Γ (t, x))) := by
        have eq : uncurry A (0, t, x) = Γ (t, x) := congrFun (sheet_zero Γ L D) _
        rw [← eq]
        exact c.continuous.tendsto _
      have tq := continuous_snd.tendsto ((0 : ℝ), t, x)
      have tg := (lin.Γ_cd.continuous.tendsto (t, x)).comp tq
      have tl : Tendsto (fun z : ℝ × X => L z.2 + z.1 * D z.2) (𝓝 (0, t, x)) (𝓝 (L (t, x))) := by
        have co : Continuous (fun z : ℝ × X => L z.2 + z.1 * D z.2) :=
          (g.L_cd.continuous.comp continuous_snd).add
            (continuous_fst.mul (g.D_cd.continuous.comp continuous_snd))
        simpa only [zero_mul, add_zero] using co.tendsto (0, t, x)
      have neg : (t, x).2 = pin (t, x).1 → L (t, x) < 0 := by
        change x = pin t → _
        rintro rfl
        exact pin_neg t
      have pos : (t, x).2 = sink (t, x).1 → 0 < L (t, x) := by
        change x = sink t → _
        rintro rfl
        exact sink_pos t
      have small : |Γ (t, x) - Γ (t, x)| < w := by simpa
      filter_upwards [ta.eventually (isOpen_Ioo.mem_nhds (band _ hx)),
        (ta.sub tg).abs.eventually (gt_mem_nhds small),
        near_pole h.pin_cd.continuous tq tl tendsto_const_nhds neg,
        near_pole h.sink_cd.continuous tq tendsto_const_nhds tl pos]
        with z h₁ h₂ h₃ h₄
      exact fun _ => ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨k, hk, strict⟩ := g.upper h.pos h.three lin
  have pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  filter_upwards [pos, strict, ev.filter_mono nhdsWithin_le_nhds] with s hs hr hf
  have eq (q : X) : sheet Γ L D s q = Γ q - s * (L q + s * D q) := by
    rw [sheet, sq, mul_add, mul_assoc, sub_add_eq_sub_sub]
  refine {
    cd := (c.of_le (by decide)).comp (contDiff_const.prodMk contDiff_id)
    period := p s
    range q hq := (hf q hq).1
    strict q hq := (hr q hq).trans_lt (mul_neg_of_neg_of_pos hk (pow_pos hs _))
    close q hq := (hf q hq).2.1
    post := ?_
    pre := ?_
  }
  · intro q hq e
    have neg := mul_neg_of_pos_of_neg hs ((hf q hq).2.2.1 e)
    rw [eq, sub_eq_add_neg]
    exact lt_add_of_pos_right _ (neg_pos.mpr neg)
  · intro q hq e
    rw [eq]
    exact sub_lt_self _ (mul_pos hs ((hf q hq).2.2.2 e))

lemma Stream.exists_door (lin : Linearization P F Γ B a)
    (ribbon : HasRibbon n P F Γ pin)
    (band : ∀ q : X, rad q.2 = 1 → Γ q ∈ Ioo lo hi)
    (cont : ∀ q : X, rad q.2 = 1 → ∀ r ∈ Ioo lo hi, ∀ j, ContinuousAt F (q, r, j))
    (hw : 0 < w) :
    ∃ U, SlidingDoor P F Γ pin sink lo hi w U := by
  obtain ⟨L, D, g, neg, pos⟩ := h.exists_signed lin ribbon
  obtain ⟨δ, hδ, sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (h.eventually_door lin g neg pos band hw)
  have d (s) (hs : s ∈ Ioc 0 δ) : Door P F Γ pin sink lo hi w (sheet Γ L D s) := sub hs
  obtain ⟨U, b, hb, door, smooth, below⟩ := (d δ ⟨hδ, le_rfl⟩).smooth_below
    h.pos lin.Γ_cd.continuous lin.Γ_period h.pin_cd.continuous h.pin_period
    h.sink_cd.continuous h.sink_period lin.period cont
  exact ⟨U, door, smooth, b, hb, δ, hδ, sheet Γ L D, sheet_zero Γ L D,
    period_sheet lin.Γ_period g.L_period g.D_period,
    (cd_sheet lin.Γ_cd (g.L_cd.of_le h.three) (g.D_cd.of_le h.three)).continuous,
    fun s hs => (d s hs).toBarrier, below⟩

end Family

/-!
## Gate sliding principle

Consider a causal path remaining forever under a strict outflow barrier.
By periodicity the outflow condition extends to some uniform strip. So
the path must even stay uniformly away from the barrier, as its gap
would have to strictly increase in the strip. Thus one can slide the
barrier against the path: they cannot touch (even at infinity) so long
as strictness holds. This gives the gate trapping conclusion.
-/

section Slide

open RadGraph

private lemma margin_aux {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (cont : Continuous f) (safe : ∀ t, f t ≤ 0)
    (inc : ∀ x y, x ≤ y → (∀ t ∈ Icc x y, -c < f t) →
      f x - 2 * c * x ≤ f y - 2 * c * y) (a : ℝ) :
    f a ≤ -c := by
  by_contra! bad
  have co : Continuous (fun t => f t - c * t) :=
    cont.sub (continuous_const.mul continuous_id)
  have le : a ≤ a + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨x, hx, mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr le) co.continuousOn
  have low : -c < f x := by
    have hh : f a - c * a ≤ f x - c * x := mx (left_mem_Icc.mpr le)
    linarith only [hh, bad, mul_le_mul_of_nonneg_left hx.1 hc.le]
  have lt : x < a + 1 := by
    refine lt_of_le_of_ne hx.2 ?_
    rintro rfl
    have hh : f a - c * a ≤ f (a + 1) - c * (a + 1) := mx (left_mem_Icc.mpr le)
    linarith only [hh, bad, safe (a + 1)]
  have ev := (cont.continuousAt.eventually (lt_mem_nhds low)).and
    (show ∀ᶠ y in 𝓝 x, y < a + 1 from gt_mem_nhds lt)
  obtain ⟨y, gt, sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (ev.filter_mono nhdsWithin_le_nhds)
  change x < y at gt
  have more := inc x y gt.le (by
    rintro t ⟨le', hi⟩
    rcases le'.eq_or_lt with rfl | gt'
    · exact low
    · exact (sub ⟨gt', hi⟩).1)
  have upper : f y - c * y ≤ f x - c * x :=
    mx ⟨hx.1.trans gt.le, (sub ⟨gt, le_rfl⟩).2.le⟩
  linarith only [more, upper, mul_lt_mul_of_pos_left gt hc]

variable {P lo hi : ℝ} {F : X × Y → ℝ} {U : X → ℝ}

/-- Uniform extension to a strip. -/
lemma Barrier.strip (b : Barrier P F lo hi U)
    (hP : 0 < P) (per : ∀ q y, F (q + (P, 0), y) = F (q, y))
    (cont : ∀ q : X, rad q.2 = 1 → ∀ r ∈ Ioo lo hi, ∀ j, ContinuousAt F (q, r, j)) :
    ∃ c > 0, ∀ q : X, rad q.2 = 1 → ∀ r, |r - U q| < c →
      r ∈ Ioo lo hi ∧ F (q, r, fderiv ℝ U q) < -(2 * c) := by
  have ev : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ q : X, rad q.2 = 1 →
      z.2 + U q ∈ Ioo lo hi ∧ F (q, z.2 + U q, fderiv ℝ U q) < -(2 * z.1) := by
    refine cycle_eventually hP ?_ ?_
    · intro z q
      dsimp only
      rw [per, b.period q, period_df b.period q]
    · intro q hq
      have range0 : (0 : ℝ × ℝ).2 + U q ∈ Ioo lo hi := by simpa using b.range q hq
      have lt : F (q, (0 : ℝ × ℝ).2 + U q, fderiv ℝ U q) < -(2 * (0 : ℝ × ℝ).1) := by
        simpa [res] using b.strict q hq
      have cr : Continuous (fun p : (ℝ × ℝ) × X => p.1.2 + U p.2) :=
        continuous_fst.snd.add (b.cd.continuous.comp continuous_snd)
      have cj := continuous_snd.prodMk (cr.prodMk
        ((b.cd.continuous_fderiv one_ne_zero).comp continuous_snd))
      have cc : Continuous (fun p : (ℝ × ℝ) × X => -(2 * p.1.1)) :=
        (continuous_const.mul continuous_fst.fst).neg
      have t := (cont q hq _ range0 _).tendsto.comp (cj.tendsto (0, q))
      exact ((cr.continuousAt.eventually (isOpen_Ioo.mem_nhds range0)).and
        (t.eventually_lt (cc.tendsto _) lt)).mono fun _ hh _ => hh
  obtain ⟨r, hr, sub⟩ := Metric.eventually_nhds_iff.mp ev
  obtain ⟨c, hc, lt⟩ := exists_between hr
  refine ⟨c, hc, ?_⟩
  intro q hq y hy
  have d : dist (c, y - U q) 0 < r := by
    simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos hc, lt] using hy.trans lt
  simpa only [sub_add_cancel] using sub d q hq

/-- Band hypotheses needed for sliding. -/
structure Band (P : ℝ) (g : V 4 → Mat 4 4) (lo hi : ℝ) : Prop where
  P_pos : 0 < P
  lo_nonneg : 0 ≤ lo
  per : ∀ q y, speed g (q + (P, 0), y) = speed g (q, y)
  cont : ∀ q : X, rad q.2 = 1 → ∀ r ∈ Ioo lo hi, ∀ j, ContinuousAt (speed g) (q, r, j)
  sliced (x : V 4) : rad (sp x) ∈ Ioo lo hi → Sliced (g x)

variable {g : V 4 → Mat 4 4} {x : V 4} {G : RadGraph}

private lemma test_time {H : V 4 → ℝ} {k : ℝ} (c : ContDiffAt ℝ 1 H x)
    (le : ∀ v, (Cone.ofSlice (g x)).causal v → k * v 0 ≤ fderiv ℝ H x v) :
    (Lor.ofSlice g).WTimeAt (fun x => H x - k * x 0) x := by
  let L : V 4 →L[ℝ] ℝ := k • ContinuousLinearMap.proj 0
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr
    (c.sub L.contDiff.contDiffAt), ?_⟩
  intro v hv
  rw [jac_mulVec]
  change 0 ≤ fderiv ℝ (fun x => H x - L x) x v
  rw [fderiv_fun_sub (c.differentiableAt one_ne_zero) L.differentiableAt,
    L.fderiv, sub_apply, sub_nonneg]
  exact le v hv

namespace Band

variable (h : Band P g lo hi)
include h

lemma reg (b : Barrier P (speed g) lo hi G.r) : G.Reg 1 univ where
  pos _ hx := h.lo_nonneg.trans_lt (b.range _ hx).1
  cd _ _ := b.cd.contDiffAt

variable [SpeedAPI]

lemma strip (b : Barrier P (speed g) lo hi G.r) :
    ∃ c > 0, ∀ x : V 4, |G.gap x| < c →
      Sliced (g x) ∧ ∀ v, (Cone.ofSlice (g x)).causal v →
        2 * c * v 0 ≤ fderiv ℝ G.gap x v := by
  obtain ⟨c, hc, st⟩ := b.strip h.P_pos h.per h.cont
  refine ⟨c, hc, fun x hx => ?_⟩
  have hq : rad (base x).2 = 1 := rad_angle _
  obtain ⟨band, lt⟩ := st (base x) hq _ hx
  have hr := h.lo_nonneg.trans_lt band.1
  have hs := h.sliced x band
  refine ⟨hs, ?_⟩
  have hs' : Sliced (g (place (base x) (rad (sp x)))) := by rwa [place_base]
  have opt := optimal hr hs' (fderiv ℝ G.r (base x))
  rw [place_base] at opt
  intro v hv
  have eq := normal_gap hq hr (b.cd.differentiable one_ne_zero _) v
  rw [place_base] at eq
  rw [← eq]
  exact (mul_le_mul_of_nonneg_right (le_neg.mpr lt.le) (opt.nonneg hv)).trans (opt.le hv)

variable {p : ℝ → V 4}

lemma margin (b : Barrier P (speed g) lo hi G.r)
    (causal : (Lor.ofSlice g).CausalOn p univ)
    (time : ∀ t, p t 0 = t)
    (off : ∀ t, sp (p t) ≠ 0)
    (safe : ∀ t, G.gap (p t) ≤ 0) :
    ∃ c > 0, ∀ t, G.gap (p t) ≤ -c := by
  obtain ⟨c, hc, st⟩ := h.strip b
  have cp : Continuous p := continuousOn_univ.mp causal.continuousOn
  have cd t := (h.reg b).cd_gap (mem_univ _) (off t)
  have cont : Continuous (fun t => G.gap (p t)) := continuous_iff_continuousAt.mpr
    (fun t => (cd t).continuousAt.comp cp.continuousAt)
  refine ⟨c, hc, margin_aux hc cont safe ?_⟩
  intro x y le near
  have test : G.gap (p x) - 2 * c * p x 0 ≤ G.gap (p y) - 2 * c * p y 0 := by
    refine causal.test_le (fun x => G.gap x - 2 * c * x 0) le (subset_univ _) ?_
    intro t ht
    have small : |G.gap (p t)| < c := abs_lt.mpr ⟨near t ht, (safe t).trans_lt hc⟩
    exact test_time (cd t) (st _ small).2
  rw [time, time] at test
  exact test

lemma slide {δ : ℝ} (hδ : 0 < δ) {A : ℝ → X → ℝ}
    (per : ∀ s, Periodic (A s) (P, 0)) (cont : Continuous (uncurry A))
    (bar : ∀ s ∈ Ioc 0 δ, Barrier P (speed g) lo hi (A s))
    (causal : (Lor.ofSlice g).CausalOn p univ)
    (time : ∀ t, p t 0 = t)
    (off : ∀ t, sp (p t) ≠ 0)
    (safe : ∀ t, rad (sp (p t)) ≤ A δ (base (p t))) :
    ∀ t, rad (sp (p t)) ≤ A 0 (base (p t)) := by
  let K := {s | ∀ t, rad (sp (p t)) ≤ A s (base (p t))}
  have closed : IsClosed K := by
    unfold K
    rw [ofPred_forall]
    exact isClosed_iInter fun t =>
      isClosed_le continuous_const (cont.comp (continuous_id.prodMk continuous_const))
  have ne : (Icc 0 δ ∩ K).Nonempty := ⟨δ, ⟨hδ.le, le_rfl⟩, safe⟩
  obtain ⟨s, ⟨⟨hs, le⟩, good⟩, min⟩ :=
    (isCompact_Icc.inter_right closed).exists_isMinOn ne continuous_id.continuousOn
  rcases hs.eq_or_lt with rfl | pos
  · exact good
  obtain ⟨c, hc, bound⟩ := h.margin (G := ⟨A s⟩) (bar s ⟨pos, le⟩) causal time off
    (fun t => sub_nonpos.mpr (good t))
  have ev : ∀ᶠ s' in 𝓝 s, ∀ q : X, rad q.2 = 1 → -c + A s q < A s' q := by
    refine cycle_eventually h.P_pos ?_ ?_
    · intro s' q
      dsimp only
      rw [per s q, per s' q]
    · intro q _
      have co : Continuous (fun z : ℝ × X => -c + A s z.2) :=
        continuous_const.add (cont.comp (continuous_const.prodMk continuous_snd))
      have lt : -c + A s q < A s q := by simpa
      exact (co.continuousAt.eventually_lt (x₀ := (s, q)) cont.continuousAt lt).mono
        fun _ hz _ => hz
  have left : ∀ᶠ s' in 𝓝[<] s, s' ∈ Ioo 0 s := Ioo_mem_nhdsLT pos
  obtain ⟨s', hs', near⟩ := (left.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  have good' : s' ∈ K := fun t =>
    (sub_le_iff_le_add.mp (bound t)).trans (near _ (rad_angle _)).le
  exact (hs'.2.not_ge (min ⟨⟨hs'.1.le, hs'.2.le.trans le⟩, good'⟩)).elim

lemma escape {pin sink : ℝ → V 3} {Γ : RadGraph} {w : ℝ}
    (d : SlidingDoor P (speed g) Γ.r pin sink lo hi w G.r) :
    ∃ b > 0, ∀ p : ℝ → V 4, (Lor.ofSlice g).CausalOn p univ → (∀ t, p t 0 = t) →
      (∀ t, sp (p t) ≠ 0) → (∀ t, G.gap (p t) ≤ b) → ∀ t, Γ.gap (p t) ≤ 0 := by
  obtain ⟨b, hb, δ, hδ, A, init, per, cont, bar, below⟩ := d.slide
  refine ⟨b, hb, ?_⟩
  intro p causal time off near t
  rw [gap, ← init, sub_nonpos]
  refine h.slide hδ per cont bar causal time off ?_ t
  intro u
  refine (sub_le_iff_le_add.mp (near u)).trans ?_
  rw [add_comm]
  exact (below _ (rad_angle _)).le

end Band

end Slide

end Aj
end

section

open SphereField World
open scoped Matrix.Norms.Elementwise

namespace Aj

local notation "X" => ℝ × V 3

/-! ## Feeding in north–south dynamics -/

def orbit (B : X → V 3) (z : X × ℝ) : X :=
  (z.1.1 + z.2, (odeC B).flow z.1.1 z.1.2 (z.1.1 + z.2))

section Dynamics

variable {B : X → V 3} {a : X → ℝ} {n R : ℕ} {P χ : ℝ} {src sink : V 3}

private lemma cd_pole (reg : Good B n univ) (hx : rad src = 1) :
    ContDiff ℝ n (fun t => φ B (t, src)) :=
  contDiff_iff_contDiffAt.mpr fun t =>
    (reg.cd_φ (mem_univ t) hx).comp t (contDiffAt_id.prodMk contDiffAt_const)

lemma stream_of_dynamics (h : NS.Dynamics B P src sink R χ) (hn : 3 ≤ n)
    (reg : Good B n univ) (pa : Periodic a (P, 0))
    (ca : ∀ q : X, rad q.2 = 1 → ContDiffAt ℝ n a q)
    (neg : (∫ t in (0 : ℝ)..P, a (t, φ B (t, sink))) < 0) :
    Stream n P B a (fun t => φ B (t, src)) (fun t => φ B (t, sink)) (orbit B) where
  n3 := hn
  pos := h.pos
  B_period := by
    rintro ⟨t, x⟩
    rw [Prod.mk_add_mk, add_zero, h.period]
  B_cd q := reg.cd (mem_univ q.1)
  a_period := pa
  a_cd := ca
  pin_rad t := reg.rad_φ (mem_univ t) h.rad_src
  pin_cd := cd_pole reg h.rad_src
  pin_period := h.src_periodic
  sink_rad t := reg.rad_φ (mem_univ t) h.rad_sink
  sink_cd := cd_pole reg h.rad_sink
  sink_period := h.sink_periodic
  ne t := by
    intro e
    apply h.ne
    rw [← reg.label_φ (mem_univ t) h.rad_src, e, reg.label_φ (mem_univ t) h.rad_sink]
  int_sink := neg
  orbit_rad hq _ := reg.rad_flow trivial trivial hq
  orbit_cd {q} hq s := by
    have endTime : ContDiffAt ℝ n (fun z : X × ℝ => z.1.1 + z.2) (q, s) :=
      contDiffAt_fst.fst.add contDiffAt_snd
    exact endTime.prodMk ((reg.cd_flow (mem_univ q.1) (mem_univ (q.1 + s)) hq).comp
      (g := (odeC B).flowMap) (q, s)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk endTime)))
  orbit_period := by
    rintro ⟨t, x⟩ _ s
    simp only [Prod.mk_add_mk, add_zero, orbit]
    rw [add_right_comm t P s, h.flow_period]
  init {q} _ := by simp only [orbit, add_zero, Evolution.flow_self, Prod.mk.eta]
  add {q} hq s t := by
    simp only [orbit]
    rw [reg.flow_flow trivial trivial trivial hq, add_assoc]
  deriv {q} hq := by
    have d := reg.hasDerivAt_flow (mem_univ q.1) (mem_univ (q.1 + 0)) hq
    have t := (hasDerivAt_id' (0 : ℝ)).const_add q.1
    simpa only [orbit, comp_apply, add_zero, Evolution.flow_self, Prod.mk.eta, one_smul] using
      t.prodMk (d.scomp 0 t)
  pin_orbit t s := Prod.ext rfl (reg.flow_φ (mem_univ t) (mem_univ (t + s)) h.rad_src)
  sink_orbit t s := Prod.ext rfl (reg.flow_φ (mem_univ t) (mem_univ (t + s)) h.rad_sink)
  contract δ hδ ε hε := by
    have big : Tendsto (fun m : ℕ => m * P) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const h.pos
    obtain ⟨m, hm, c⟩ := ((big.eventually (eventually_ge_atTop 1)).and
      (h.phase_contract hδ hε)).exists
    exact ⟨m * P, hm, fun q hq => c q.1 hq⟩

end Dynamics

/-! ## Clamping -/

section Clamp

open RadGraph

variable {P : ℝ} {n : ℕ} {g : V 4 → Mat 4 4} {Γ : RadGraph}
  {B : X → V 3} {a L D : X → ℝ} {pin : ℝ → V 3}

variable [SpeedAPI] [BarrierAPI]

/-- Clamping by barrier levels of a gauge. We only need regularity of
the metric near the sheet. -/
lemma Gauge.clamp (h : Gauge n P (speed g) Γ.r B a pin L D)
    (hP : 0 < P) (hn : (2 : ℕ∞ω) ≤ n)
    (cp : ContDiff ℝ 2 Γ.r) (per : Periodic Γ.r (P, 0))
    (hp : ∀ q : X, rad q.2 = 1 → 0 < Γ.r q)
    {w : ℝ} (hw : 0 < w)
    (reg : ∀ p, |Γ.gap p| < w → ContDiffAt ℝ 1 g p ∧ ∀ᶠ x in 𝓝 p, Sliced (g x))
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ x y, (Lor.ofSlice g).Causal univ x y →
      Γ.gap y ≤ -ε → Γ.gap x ≤ -δ := by
  obtain ⟨c, hc, ev⟩ := h.upper
  have cs := cd_sheet cp (h.L_cd.of_le hn) (h.D_cd.of_le hn)
  have per' := period_sheet per h.L_period h.D_period
  have near : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q : X, rad q.2 = 1 →
      0 < sheet Γ.r L D s q ∧ Γ.r q - sheet Γ.r L D s q < min w ε ∧
      0 < L q + s * D q := by
    refine cycle_eventually hP ?_ ?_
    · intro s q
      dsimp only
      rw [per' s q, per q, h.L_period q, h.D_period q]
    · intro q hq
      have cn : Continuous (fun z : ℝ × X => Γ.r z.2 - sheet Γ.r L D z.1 z.2) :=
        (cp.continuous.comp continuous_snd).sub cs.continuous
      have cl : Continuous (fun z : ℝ × X => L z.2 + z.1 * D z.2) :=
        (h.L_cd.continuous.comp continuous_snd).add
          (continuous_fst.mul (h.D_cd.continuous.comp continuous_snd))
      filter_upwards [
        cs.continuous.continuousAt.eventually (lt_mem_nhds (a := 0)
          (by simpa only [sheet_zero] using hp q hq)),
        cn.continuousAt.eventually (gt_mem_nhds (a := min w ε)
          (by simpa only [sheet_zero, sub_self] using lt_min hw he)),
        cl.continuousAt.eventually (lt_mem_nhds (a := 0)
          (by simpa only [zero_mul, add_zero] using h.pos q))]
        with z hz hz' hz'' _ using ⟨hz, hz', hz''⟩
  have pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, sign, near⟩ :=
    (pos.and (ev.and (near.filter_mono nhdsWithin_le_nhds))).exists
  let H : RadGraph := ⟨sheet Γ.r L D s⟩
  have ch : ContDiff ℝ 2 H.r := cd_sheet_fixed cp (h.L_cd.of_le hn) (h.D_cd.of_le hn) s
  obtain ⟨δ, hd, lower⟩ := cyl_min hP (L := fun q => Γ.r q - H.r q)
    (fun _ _ => (cp.sub ch).continuous.continuousAt) (per.sub (per' s)) (fun q hq => by
      have e : Γ.r q - H.r q = s * (L q + s * D q) := by
        dsimp only [H, sheet]
        ring
      exact e.symm ▸ mul_pos hs (near q hq).2.2)
  have diff (p) : H.gap p - Γ.gap p ∈ Ico δ (min w ε) := by
    have hq : rad (base p).2 = 1 := rad_angle _
    rw [gap, gap, sub_sub_sub_cancel_left]
    exact ⟨lower _ hq, (near _ hq).2.1⟩
  have r : H.Reg 2 univ :=
    ⟨fun _ hx => (near _ hx).1, fun _ _ => ch.contDiffAt⟩
  have gnear : H.RegularNear g univ := by
    intro p _ hz
    have d := diff p
    rw [hz, zero_sub] at d
    apply reg
    rw [abs_of_neg (neg_pos.mp (hd.trans_le d.1))]
    exact (lt_min_iff.mp d.2).1
  have out : H.Outflow g univ := by
    refine (outflow_iff (r.of_le (by norm_num)) ?_).mpr ?_
    · intro q ht hq
      exact (gnear _ trivial (r.gap_pt ht hq)).2.self_of_nhds
    · intro q _ hq
      exact (sign q hq).trans (mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg _))
  refine ⟨δ, hd, fun x y causal hy => ?_⟩
  have hy' : H.gap y ≤ 0 := by linarith only [hy, (lt_min_iff.mp (diff y).2).2]
  have hx := out.causal_nonpos r gnear (fun _ _ => trivial) causal hy'
  linarith only [hx, (diff x).1]

end Clamp

end Aj

/-! ## Specializing to the tangent station -/

namespace Scene

open Aj RadGraph

variable [SpeedAPI] {s : Scene} {k : ℕ}

private lemma stream (h : s.Local k) :
    Stream (k + 5) s.P s.B s.a s.pin s.sinkPath (orbit s.B) := by
  have one : (1 : ℕ∞ω) ≤ (k + 5 : ℕ) := by exact_mod_cast Nat.succ_pos _
  have le : ((k + 5 : ℕ) : ℕ∞ω) ≤ (k + 9 : ℕ) := by
    exact_mod_cast (show k + 5 ≤ k + 9 by omega)
  have neg : (∫ t in (0 : ℝ)..s.P, s.a (t, s.sinkPath t)) < 0 := by
    rw [h.int_sink]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr h.dynamics.chi_pos) h.P_pos
  exact stream_of_dynamics h.dynamics (by omega) (h.field.mono one le) h.a_period
    (fun q hq => (h.a_cd q hq).of_le le) neg

private lemma aj_band (h : s.Local k) : Band s.P s.g rim stop where
  P_pos := h.P_pos
  lo_nonneg := rim_pos.le
  per := h.linearization.period
  cont _ hq _ hr j := (speed_cd (WithTop.coe_le_coe.mpr le_top)
    (rad_pos_iff.mp (hq.symm ▸ zero_lt_one)) (rim_pos.trans hr.1)
    h.g_cd.contDiffAt (h.sliced _) j).continuousAt
  sliced p _ := h.sliced p

omit [SpeedAPI] in
private lemma gap_at (h : s.Local k) (G : RadGraph)
    (t : ℝ) {x} (hx : rad x = 1) :
    G.gap (s.Γ.pt (t, x)) = s.Γ.r (t, x) - G.r (t, x) := by
  have e := sub_eq_zero.mp (h.reg.gap_pt (mem_univ t) hx)
  rw [gap, e, h.reg.base_pt (mem_univ t) hx]

private lemma door_gate (h : s.Local k) {inner u : ℝ} (hi : 0 < inner) (G : RadGraph)
    (d : SlidingDoor s.P (speed s.g) s.Γ.r s.pin s.sinkPath rim stop (u / 4) G.r) :
    s.Gate inner u G where
  reg := ⟨((aj_band h).reg d.toBarrier).pos, fun _ _ => d.smooth.contDiffAt⟩
  per := d.period
  above t z hz := (d.range (t, z) hz).1
  below t z hz := (d.range (t, z) hz).2
  strict x hx := by
    obtain ⟨c, hc, st⟩ := (aj_band h).strip d.toBarrier
    obtain ⟨hs, bound⟩ := st x (by rwa [hx, abs_zero])
    intro v hv ne
    rw [grad_dot]
    exact (mul_pos (by positivity) (hs.causal_pos hv ne)).trans_le (bound v hv)
  post t := by
    rw [pinPt, gap_at h G t (h.rad_pin t), sub_neg]
    exact d.post _ (h.rad_pin t) rfl
  near t z := d.close (t, z)
  excludes t := by
    rw [sinkPt, gap_at h G t (h.rad_sinkPath t), sub_pos]
    exact d.pre _ (h.rad_sinkPath t) rfl
  escape := by
    obtain ⟨a, ha, esc⟩ := (aj_band h).escape d
    refine ⟨a, ha, fun p c t ok => esc p c t ?_ (fun y => (ok y).2)⟩
    exact fun y => rad_pos_iff.mp (hi.trans_le (ok y).1)

theorem makeAjAPI [BarrierAPI] : AjAPI where
  gauge h := (stream h).exists_gauge h.linearization h.ribbon
  gate h u hu := by
    obtain ⟨U, d⟩ := (stream h.toLocal).exists_door h.linearization h.ribbon h.bounds
      (aj_band h.toLocal).cont (by positivity : 0 < u / 4)
    exact ⟨⟨U⟩, door_gate h.toLocal h.inner_mem.1 _ d⟩
  clamp {s k} h := by
    obtain ⟨L, D, g⟩ := (stream h).exists_gauge h.linearization h.ribbon
    have hn : (2 : ℕ∞ω) ≤ (k + 5 : ℕ) := by
      exact_mod_cast (show 2 ≤ k + 5 by omega)
    have one : (1 : ℕ∞ω) ≤ (k + 10 : ℕ) := by exact_mod_cast Nat.succ_pos _
    exact g.clamp h.P_pos hn (h.linearization.Γ_cd.of_le (by norm_num))
      h.Γ_period h.pos zero_lt_one
      (fun _ _ => ⟨(h.g_cd.of_le one).contDiffAt, Eventually.of_forall h.sliced⟩)

end Scene

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Graph.Scene.makeAjAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lights
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ByReading
import OAI.NumberTheory.Langlands.Jensen.DebtGap
public import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryGeom
import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryLimit
import OAI.NumberTheory.Langlands.StrongStencil
import OAI.Geometry.Langlands.RelativeDisplacement
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FundDigit
import OAI.NumberTheory.Langlands.Digit.QuickDigit
import OAI.NumberTheory.Langlands.BLine.HarmMax

/-! # Removing the ordinary continuity qualification -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Geometry.Langlands

open Digit BLine Jensen Filter Topology

open ProbabilityTheory MeasureTheory

private def costUnit : ℝ := ∫ x, max x 0 ∂gaussianReal 0 1

private theorem costUnit_pos : 0 < costUnit := by
  let μ := gaussianReal 0 1
  have : μ.IsOpenPosMeasure :=
    ⟨fun U ho hn => fun e => (ho.measure_pos volume hn).ne'
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero e)⟩
  have i : Integrable (fun x => x) μ :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  exact integral_pos_of_integrable_nonneg_nonzero (μ := μ) (x := 1)
    (continuous_id.max continuous_const) (i.sup (integrable_const _)) (fun _ => le_max_right ..)
    (by norm_num)

private theorem gaussian_gap {C : Ac} [Tensor C] [Rows C] {T : LMS C} {A} (x y : T A)
    (h : displacement x y = gaussianReal 0 (dist x y ^ 2).toNNReal) :
    gap y x = dist x y * costUnit := by
  have k := integral_max_displacement x y 0
  have he : displacement x y = Measure.map (fun z => dist x y * z) (gaussianReal 0 1) := by
    rw [h,gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))
  rw [BT.shift_zero, he, integral_map (by fun_prop) (by fun_prop)] at k
  rw [← k, costUnit, ← integral_const_mul]
  congr 1
  ext z
  rw [sub_zero,mul_max_of_nonneg _ _ dist_nonneg,mul_zero]

section

variable {p : Nat.Primes} [IsAlgClosed (Tilt p (Cp p))]
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable [API]
variable {L : ℕ → Type} [∀ i, AddCommGroup (L i)] [∀ i, Finite (L i)]
  [∀ i, PPower p (L i)] {s : Scale} [s.Rate L]
  {U : Tilt p (Cp p) → OShell p L} (hU : BranchMovesOn s S V U)

local notation "P" i:max => physical p (L i)
local notation "q" i:max z:max y:max => (Geometry.dSq (P i) (U y i) (U z i) / s.den3 i)
local notation "c" i:max y:max => (Geometry.cost (P i) (U y i) / s.den i)
local notation "score" i:max z:max y:max a:max => (√(q i z y) * costUnit + a * (c i y))

include hU

omit [IsAlgClosed (Tilt p (Cp p))] [s.Rate L] in
private theorem score_fronds {z} (hz : pt z ∈ V) :
    ∀ᶠ d in buds z, ∀ a : ℝ, ∀ ε > 0, ∀ᶠ i in s.l,
      ∀ᶠ y in d.fronds, pt y ∈ V → score i z y a ≤ a * (c i z) + ε := by
  obtain ⟨M,hM,k⟩ := WideMovesOn.controls (.inr hU)
  obtain ⟨_,_,_,_,hsays⟩ := hU.shows
  refine (hU.fronds z hz).mono fun d hd a ε he => ?_
  have lim : Continuous (fun r : ℝ => √(M*r)*costUnit + |a| * r) := by fun_prop
  obtain ⟨δ,hδ,h⟩ : ∃ δ > 0, √(M*δ)*costUnit + |a| * δ < ε := by
    exact ((frequently_gt_nhds (0:ℝ)).and_eventually
      ((lim.continuousAt (x := 0)).eventually (gt_mem_nhds (by simpa using he)))).exists
  filter_upwards [k,hsays,s.pos_den,hd δ hδ] with i k m den hfr
  filter_upwards [hfr] with y hd' hy
  have lq : q i z y ≤ M*δ :=
    (k z hz y hy).2.trans (mul_le_mul_of_nonneg_left hd' hM)
  have lc : |(c i y) - (c i z)| ≤ δ := by
    have w := m.showsOn.presented
    rw [← sub_div, abs_div, abs_of_pos den]
    exact (div_le_div_of_nonneg_right ((P i).abs_cost_sub_le
      (w.isShell hy) (w.isShell hz)) den.le).trans hd'
  have ac : a * ((c i y) - (c i z)) ≤ |a| * δ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    gcongr
  linarith [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt lq) costUnit_pos.le]

variable [GraphDebt] [Rack.DebtAPI.{0,0}]
variable (hL : Lights S V) (ho : IsOpen V) (hs : V ⊆ S.region)

include hL ho hs

omit [s.Rate L] in
private theorem score_approx {z} (hz : pt z ∈ V) (ε : ℝ) (he : 0 < ε) :
    ∃ a : ℝ, ∀ᶠ i in s.l, ∃ f, ApproxTestOn V f ε ∧
      ∀ y, pt y ∈ V → f y = score i z y a := by
  obtain ⟨b,k,e,B,showing⟩ := hU.shows
  let r := max k 0 - min b 0 + 1
  obtain ⟨C,-,CA⟩ := debtApproximation.{0,0} (U := V) B he
  refine ⟨C * e.sign * r, ?_⟩
  filter_upwards [showing,s.pos_n,s.pos_den3,s.pos] with i u hn hd hm
  let w := (s.den3 i)⁻¹
  obtain ⟨l⟩ := hL w (inv_pos.mpr hd)
  let D := ALab.ofFinite (L i)
  have pp : PPower p D := inferInstanceAs (PPower p (L i))
  let t := s.n i*r - s.n i * min b 0 + 1
  let x y := l.meter.read D (delta t (U y i))
  have hx : ByReading l.T S V l.g D (fun y => U y i) t w x :=
    ⟨l.convolution, l.joint, _, Row.Iso.refl _, l.valid, l.renders,
      fun _ _ _ => (LMS.act_refl ..).symm⟩
  have debt := hx.debt ho hs (widenShowsWith (D := D) u
    (mul_le_mul_of_nonneg_left (min_le_left _ 0) hn.le)
    (mul_le_mul_of_nonneg_left (le_max_left _ 0) hn.le))
    (mul_nonpos_of_nonneg_of_nonpos hn.le (min_le_right ..))
    (mul_nonneg hn.le (le_max_right ..)) (s.n i * r) (by unfold r; linarith)
    (by unfold t; linarith)
  rw [show w * (_ * B) = B from inv_mul_cancel_left₀ hd.ne' B] at debt
  have := l.pure
  refine ⟨_, CA l.joint debt (harmOn_const 0) (x z), ?_⟩
  intro y hy
  have rp : 0 ≤ r := by unfold r; linarith [le_max_right k (0:ℝ),min_le_right b (0:ℝ)]
  have ht : -(s.n i*b) ≤ t := by
    unfold t
    linarith [mul_nonneg hn.le rp, mul_le_mul_of_nonneg_left (min_le_left b 0) hn.le]
  have g := gaussian_gap (x y) (x z) (l.gaussian D
    (shows_positive (D := D) u.showsOn ht hy) (shows_positive (D := D) u.showsOn ht hz))
  have d : dist (x y) (x z) ^ 2 = q i z y := by
    rw [div_eq_inv_mul]
    exact hx.dist_sq u.showsOn ht hy hz
  rw [g, ← d, Real.sqrt_sq dist_nonneg, sub_zero]
  change _ + C * (e.sign * w * (_ * r) * (P i).cost (U y i)) = _
  congr 1
  unfold w Scale.den3 Scale.den
  field_simp

private theorem still_branch {z} (hz : pt z ∈ V) :
    ∀ᶠ y in 𝓝 z, (s.geom p L).dSq (U y) (U z) ≤ 0 := by
  obtain ⟨d,hfr,dc,di⟩ :=
    ((score_fronds hU hz).and ((buds_center z).and (buds_closed (ho.mem_nhds hz)))).exists
  have n : Metric.closedBall d.c d.r ∈ 𝓝 z := dc ▸ Metric.closedBall_mem_nhds d.c d.pos
  filter_upwards [n,(hU.harm _ hz).constant_pt] with y hy ey
  have py := di (show pt y ∈ d.closed from hy)
  have vy := WideMovesOn.valid (.inr hU) py
  have vz := WideMovesOn.valid (.inr hU) hz
  by_contra! h
  let ε := √((s.geom p L).dSq (U y) (U z)) * costUnit / 3
  have he : 0 < ε := div_pos (mul_pos (by positivity) costUnit_pos) (by norm_num)
  obtain ⟨a,ha⟩ := score_approx hU hL ho hs hz ε he
  have le := le_of_tendsto_of_tendsto
    (((Scale.tendsto_dSq vy vz).sqrt.mul_const costUnit).add ((Scale.tendsto_cost vy).const_mul a))
    ((((Scale.tendsto_cost vz).const_mul a).add_const ε).add_const ε)
  rw [ey] at le
  refine (le ?_).not_gt (by unfold ε at *; linarith)
  filter_upwards [ha,hfr a ε he] with i ⟨f,b,eq⟩ hi
  rw [← eq _ py]
  apply b.disk di _ hy
  filter_upwards [hi,d.fronds_mem] with x hx dx
  have px := di (show pt x ∈ d.closed from dx)
  exact (eq _ px).trans_le (hx px)

end

theorem lightsAPI [∀ p : Nat.Primes, IsAlgClosed (Tilt p (Cp p))] [API] [GraphDebt]
    [Rack.DebtAPI.{0,0}] : LightsAPI where
  still hL ho hs _ _ _ _ _ hr _ hU _ hz :=
    letI := Scale.Rate.mk hr
    still_branch hU hL ho hs hz
  quiet hL ho hs _ _ _ _ _ hr _ hU z hz ε hε := by
    have := Scale.Rate.mk hr
    rcases hU with w|w
    · obtain ⟨W,hW,hW'⟩ := w.equicont z hz (ε/2) (by positivity)
      filter_upwards [continuous_pt.continuousAt (ho.mem_nhds hz), hW] with y hy hy'
      exact lt_of_le_of_lt (le_of_tendsto (Scale.tendsto_dSq (w.valid hy) (w.valid hz))
        (hW'.mono fun i hi => (hi y hy').le)) (half_lt_self hε)
    · exact (still_branch w hL ho hs hz).mono fun _ h => h.trans_lt hε

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

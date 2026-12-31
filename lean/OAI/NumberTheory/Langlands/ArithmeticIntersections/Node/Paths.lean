module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Station
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.Tits

/-!
# Lift paths to rays and requests

The hypotheses are eventual in the base and stage variables. A path is taken
through the link using Gaussian tails on each time slice. The result is a ray;
this has the requisite centering thanks to sample-wise rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory _root_.Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]

open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

theorem centered_of_samples
    {T : LMS C} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fiber : Ω → LMS C} (d : T.Disintegration μ fiber) {A} (x : T A)
    (h : ∀ᵐ e ∂μ, (fiber e).Centered (d.rep x e)) :
    T.Centered x := by
  rw [Centered, ← d.integral_dist_sq, ← d.integral_dist_sq, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h, d.rep_zero A, d.rep_zero (A * A), d.rep_mul x x] with e h₀ h₁ h₂ h₃
  rw [h₃, h₂, h₁]
  exact h₀

namespace Raw
variable {s : P.stack}

abbrev slice (x : P.Path s) (i) (t : ℝ) : P.Draft i s :=
  fun j => x i j.n j.ω j.m t

namespace PathGood
variable {x : P.Path s}

theorem slices (hx : P.PathGood x) {t : ℝ} (ht : 0 ≤ t) (i) :
    P.Eligible (slice x i t) ∧
    ∀ᶠ j in P.big i, slice x i 0 j = j.ref _ ∧ rk (slice x i t j) = 0 := by
  obtain ⟨v, ⟨v₀, hv⟩, h⟩ := hx
  obtain ⟨m, hm⟩ := h t 0 ht le_rfl
  have htop := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop m)
  constructor
  · refine ⟨v₀ * (t - 0)^2 + 1, ?_⟩
    filter_upwards [htop] with M hM
    filter_upwards [hm, (hv.mul_const ((t - 0)^2)).eventually
      (ge_mem_nhds (lt_add_one _))] with n hn hv'
    intro ω
    obtain ⟨hz, -, hg, hd⟩ := (hn i ω).2 M hM
    rw [hz] at hd
    rw [dist_comm]
    -- also changed in Gaussian
    constructor
    · exact hd.trans_le hv'
    · rw [dist_comm]
      exact hg
  · apply Often.eventually
    filter_upwards [htop] with M hM
    filter_upwards [hm] with n hn
    intro ω
    exact ⟨((hn i ω).2 M hM).1, ((hn i ω).2 M hM).2.1⟩

variable (D : Console R i)

abbrev run (x : P.Path s) (t : ℝ) := D.take s (slice x i t)

theorem link (hx : P.PathGood x) {t} (ht : 0 ≤ t) :
    D.Link (R.sensor s) (slice x i t) (run D x t) := D.link_take _ (hx.slices ht i).1

theorem center (hx : P.PathGood x) {t} (ht : 0 ≤ t) : D.T.Centered (run D x t) := by
  refine centered_of_samples D.d _ ?_
  filter_upwards [D.sample_rk (hx.link D ht)] with e he
  apply Pure.centered
  refine tendsto_nhds_unique he (tendsto_const_nhds.congr' ?_)
  filter_upwards [(seed_tendsto e).eventually (hx.slices ht i).2] with r hr using hr.2.symm

theorem start (hx : P.PathGood x) : run D x 0 = 0 :=
  ((hx.link D le_rfl).congr ((hx.slices le_rfl i).2.mono fun _ h => h.1)).unique (D.ref _)

private theorem isGeoRay (hx : P.PathGood x) : IsGeoRay (run D x) := by
  obtain ⟨v, ⟨v₀, hv⟩, h⟩ := id hx
  have hd (t u) (ht : 0 ≤ t) (hu : 0 ≤ u) :
      dist (run D x t) (run D x u) ^ 2 = v₀ * (t - u)^2 := by
    refine (hx.link D ht).dist_sq (hx.link D hu)
      ((hv.comp P.tendsto_stage).mul_const _) (Often.eventually ?_)
    obtain ⟨m, hm⟩ := h t u ht hu
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop m)] with M hM
    filter_upwards [hm] with n hn
    exact fun ω => ((hn i ω).2 M hM).2.2.2
  intro t u ht hu
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [hd t u ht hu, mul_pow, sq_abs, hd 1 0 zero_le_one le_rfl]
  ring

end PathGood
end Raw

namespace Station
variable (S : Station P L)

abbrev Ray (s : P.stack) := ∀ i, S.M i (L.sensorRow s)

variable {s : P.stack}

/-- An abstraction of ray construction for the budget. -/
def Carries (x : P.Path s) (X : S.Ray s) : Prop :=
  ∀ i (t : ℝ), 0 ≤ t →
    (S.D i).Link (S.reg.sensor s) (slice x i t) (S.solar i (dilate t (X i)))

theorem carries_exists {x : P.Path s} (hx : P.PathGood x) : ∃ X, S.Carries x X := by
  refine ⟨fun i => (S.tits i).iso.symm (titsEnd (PathGood.run (S.D i) x)), fun i t ht => ?_⟩
  have h := (hx.isGeoRay (S.D i)).titsEnd_ray ht
  rw [hx.start (S.D i)] at h
  rw [(S.tits i).eval, IsometryEquiv.apply_symm_apply, h]
  exact hx.link _ ht

variable [Fintype I] {q : P.Menu}

def requests (h : q.Valid) : Requests L S.M where
  cap s X c := ∃ x, q.cap s x c ∧ S.Carries x X
  zero s := by
    refine ⟨_, h.zero s, fun i t _ => ?_⟩
    rw [Pi.zero_apply, dilate_zero, Solar.map_zero]
    exact (S.D i).ref _
  centered := by
    rintro s X c ⟨x, hx, H⟩ i
    have hh := (H i 1 zero_le_one).unique ((h.good hx).link _ zero_le_one)
    rw [one_dilate] at hh
    rw [← (S.solar i).centered_iff, hh]
    exact (h.good hx).center _ zero_le_one
  scale := by
    rintro s X c ⟨x, hx, H⟩ r hr
    refine ⟨_, _, h.scale hx r hr, fun i t ht => ?_⟩
    rw [dilate_dilate _ ht hr.le, mul_comm t]
    exact H i _ (mul_nonneg hr.le ht)
  mul := by
    rintro s s' X Y c d ⟨x, hx, H⟩ ⟨y, hy, K⟩
    refine ⟨_, h.mul hx hy, fun i t ht => ?_⟩
    rw [← LMS.act_dilate, ← LMS.mul_dilate, Solar.map_act, Solar.map_mul]
    exact (S.D i).sensor_mul (H i t ht) (K i t ht)

theorem requests_complete (h : q.Valid) {x : P.Path s} {c} (hx : q.cap s x c) :
    ∃ X, (S.requests h).cap s X c ∧ ∀ i (t : ℝ), 0 ≤ t →
      S.solar i (dilate t (X i)) = S.world.take i s (slice x i t) := by
  obtain ⟨X, H⟩ := S.carries_exists (h.good hx)
  exact ⟨X, ⟨x, hx, H⟩, fun i t ht => (H i t ht).unique ((h.good hx).link _ ht)⟩

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

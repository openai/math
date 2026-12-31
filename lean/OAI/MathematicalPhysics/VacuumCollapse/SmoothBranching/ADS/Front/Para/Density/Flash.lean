module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para.Density.Restore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.FlowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Tactic.ScopedNS

/-!
# A single energy model across all snapshots

For our version of ADS we now define a model
which does not have to know where, when, or how we read the
energy.

For a bin the energy is found by a weighted test already in the
strip. It settles into exact constancy after the strip. The wave
evolution for this test is the same raw linear evolution as for
the actual wave. Its derivative in energy can be controlled
directly by the weighted source. We include a taper and a
frequency ratio in the actual model.

* `flash`: one charge.
* `album`: model.
* Cheapness and exact freezing.
* Snapshot readings, using restoration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para.Density

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix RealArith Ultra.Auction

section

open Micro RM Ultra Years Lamp Null Action Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Tariff Years.TimePrice

open MeasureTheory

variable [Request] [Design]

def blind [Moment] [Tempo] (t : ℝ) : ℝ := taper t ^ 2

section

variable [Scene] [Pace] [WGeo.Yard] [Lamp] [Cups] [UIdx]

/-- The transported charge for a bin. -/
def flash (v : Veil) (φ : Signal) (i : Cell) : Flash where
  path := loc i
  energy t := blind t * (factor i t / 2) * ember v φ (bin i) t

def album (v : Veil) (φ : Signal) : Era :=
  cells.toList.map (flash v φ)

end

section
variable [Moment] [Tempo]

theorem blind_smooth : ContDiff ℝ 1 blind :=
  (taper_smooth.pow 2).of_le (by simp)

theorem blind_bound (t) : |blind t| ≤ 1 := by
  rw [blind, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (taper_le _)

theorem blind_der (w : Wrap) (t) : |deriv blind t| ≤ 2 := by
  rw [show deriv blind t = _ from ((taper_smooth.differentiable
    (by simp) t).hasDerivAt.pow 2).deriv]
  norm_num
  aprice [taper_le t, w.mild t]

theorem blind_plate (w : Wrap) (s : 0 < sigma) : Plate.Taper blind where
  smooth := blind_smooth
  bounds t := (add_le_add (blind_bound t) (blind_der w t)).trans (by norm_num)
  one t h := by
    have id : noon * sigma = chi * Real.log N := div_mul_cancel₀ _ s.ne'
    have p := mul_pos w.pos s
    have a : t ≤ noon := (mul_le_mul_iff_left₀ s).mp (by
      linarith only [h, id, p])
    rw [blind, (w.early a).1, one_pow]
  zero t h := by
    have id : noon * sigma = chi * Real.log N := div_mul_cancel₀ _ s.ne'
    have p := mul_pos w.pos s
    have a : 2 * noon ≤ t := (mul_le_mul_iff_left₀ s).mp (by
      linarith only [h, id, p])
    rw [blind, (w.endgame a).1, sq, zero_mul]

def rent : ℝ := 8 * Real.sqrt (2 * noon) + 2

omit [Request] [Design] [Moment] [Tempo] in
theorem lp {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    lpNorm f 2 volume = Real.sqrt (∫ x, f x ^ 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf.aestronglyMeasurable, Real.sqrt_eq_rpow]
  simp

theorem lp_cover (w : Wrap) {f g : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hg : MemLp g 2 volume) (b : Real.sqrt (∫ t, g t ^ 2) ≤ C)
    (h : ∀ t ∈ hours, |f t| ≤ 8 * C + 2 * |g t|)
    (zero : ∀ t ∉ hours, f t = 0) :
    lpNorm f 2 volume ≤ rent * C := by
  let a := hours.indicator (fun _ => 8 * C)
  have ha : MemLp a 2 volume :=
    memLp_indicator_const _ measurableSet_Icc _ (.inr isCompact_Icc.measure_ne_top)
  have na : lpNorm a 2 volume = Real.sqrt (2 * noon) * (8 * C) := by
    have e : (fun t => a t ^ 2) = hours.indicator (fun _ => (8 * C) ^ 2) := by
      ext t; by_cases ht : t ∈ hours <;> simp [a, ht]
    rw [lp ha, e, hours, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (mul_nonneg zero_le_two w.pos.le), sub_zero, smul_eq_mul,
      Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
  refine (lpNorm_mono_real (ha.add (hg.norm.const_smul (2:ℝ))) ?_).trans ?_
  · intro x
    change |f x| ≤ hours.indicator _ x + 2 * |g x|
    by_cases hx : x ∈ hours
    · rw [indicator_of_mem hx]; exact h x hx
    · rw [zero x hx, abs_zero, indicator_of_notMem hx]; positivity
  · refine (lpNorm_add_le ha (by norm_num)).trans ?_
    rw [lpNorm_const_smul, lpNorm_norm hg.aestronglyMeasurable, lp hg, na,
      show ((‖(2:ℝ)‖₊ : ℝ) : ℝ) = 2 by simp]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left b zero_le_two)).trans
      (le_of_eq (by unfold rent; ring))

end

variable [Scene] [Pace] [WGeo.Yard] [Lamp] [Cups]

section
variable [UIdx]

structure Script (v : Veil) (φ : Signal) : Prop where
  wrap : Wrap
  pos : 0 < sigma
  room : BandRoom true
  geo : Optic.Outlook
  good : WGeo.Ray.Good WGeo.Yard.dome
  bessel : IsBessel
  source : Source true φ
  extra (t : ℝ) (ht : t ∉ Icc (Strip.time (-11)) (Strip.time 0.5)) : φ t = 0
  ember (i) (hi : i ∈ cells) : EmberLaw v φ (bin i)
  rim (i) (hi : i ∈ cells) : Cups.Rim true (cup i)

namespace Script
variable {v : Veil} {φ : Signal} (h : Script v φ)
include h

theorem before (t) (ht : t ≤ max 0 (Strip.time (-15))) : φ t = 0 := by
  rcases le_max_iff.mp ht with a|a
  · by_contra! n
    exact (Real.rpow_pos_of_pos N_pos (-Optic.tau)).not_ge ((h.source.supp n).1.trans a)
  · exact h.extra _ fun e => (Strip.time_mono (by norm_num : (-15:ℝ) < -11)).not_ge
      (e.1.trans a)

variable {i : Cell} (hi : i ∈ cells)
include hi

theorem plateau (s t : ℝ) (a : ∀ x ∈ uIcc s t, φ x = 0) :
    Lamp.ember v φ (bin i) s = Lamp.ember v φ (bin i) t := by
  have b := h.ember i hi
  have hd (x) (hx : x ∈ uIcc s t) : HasDerivAt (Lamp.ember v φ (bin i)) 0 x := by
    rw [← b.plateau x (a x hx)]
    exact (b.smooth.differentiable (by simp) x).hasDerivAt
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => 0) hd
    intervalIntegrable_const
  exact (sub_eq_zero.mp (by simpa using eq.symm)).symm

theorem early (t) (ht : t ≤ max 0 (Strip.time (-15))) :
    (flash v φ i).energy t = 0 := by
  have e := h.plateau hi t 0 (fun x hx =>
    h.before _ (hx.2.trans (max_le ht (le_max_left _ _))))
  simp [flash, e, (h.ember i hi).start]

theorem label : ∃ a n c, Plate.Label blind (flash v φ i) a n c := by
  let n : S2 := sph.toSph i.2
  have ne : n.val = i.2 := by
    have a := sph.rad_smul_incl_toSph i.2
    rw [star_unit hi, one_smul] at a
    exact a
  refine ⟨i.1, n, Lamp.ember v φ (bin i) (Strip.time 1) / 2,
    fun t => by rw [ne]; rfl,
    fun t ht => h.early hi t (ht.le.trans (le_max_right ..)), fun t ht => ?_⟩
  have e := h.plateau hi t (Strip.time 1) (fun x hx =>
    h.extra _ fun a => (Strip.time_mono (by norm_num : (0.5:ℝ)<1)).not_ge
      ((le_min ht le_rfl).trans (hx.1.trans a.2)))
  simp only [flash, factor, ne, e]
  ring

theorem outside (t) (ht : t ∉ hours) : (flash v φ i).energy t = 0 := by
  rcases not_and_or.mp ht with a|a
  · exact h.early hi t ((not_le.mp a).le.trans (le_max_left ..))
  · simp [flash, blind, (h.wrap.endgame (not_le.mp a).le).1]

theorem ray [WGeo.Ray.FlowTheory] :
    (flash v φ i).Ray (WGeo.Ray.flow WGeo.Yard.dome) := by
  intro t u
  let x : WGeo.Ray.Point := (Optic.start i.1 i.2, i.2)
  let p := Optic.off i.1 i.2 t
  have hx : x.2 ≠ 0 := rad_pos_iff.mp (by change 0 < rad i.2; rw [star_unit hi]; exact zero_lt_one)
  have ne : p.2 ≠ 0 := h.good.flow_ne .pos 0 t hx
  have pos := rad_pos_iff.mpr ne
  have f : WGeo.Ray.flow WGeo.Yard.dome .pos t u p = Optic.off i.1 i.2 u :=
    h.good.flow_comp .pos 0 t u hx
  have a : sph.incl (sph.toSph p.2) = (rad p.2)⁻¹ • p.2 :=
    (inv_smul_eq_iff₀ pos.ne').mpr (sph.rad_smul_incl_toSph _).symm |>.symm
  change loc i u =
    let q := WGeo.Ray.flow WGeo.Yard.dome .pos t u (p.1, sph.incl (sph.toSph p.2))
    (q.1, sph.toSph q.2)
  rw [a, h.good.flow_smul .pos t u ne (inv_pos.mpr pos), f]
  dsimp only
  rw [sph.toSph_smul (inv_pos.mpr pos)]
  rfl

theorem slope : ContDiff ℝ 1 (factor i) ∧ ∀ t, |deriv (factor i) t| ≤ factor i t :=
  h.geo.ray_energy 0 (Optic.pole i.1, i.2)
    (rad_pos_iff.mp (by change 0 < rad i.2; rw [star_unit hi]; exact zero_lt_one))

theorem valid [WGeo.Ray.FlowTheory] :
    (flash v φ i).Good (WGeo.Ray.flow WGeo.Yard.dome) where
  ray := h.ray hi
  smooth := (blind_smooth.mul ((h.slope hi).1.div_const _)).mul (h.ember i hi).smooth
  supp t ht := by
    have a : t ∈ hours := by_contra (fun n => ht (h.outside hi t n))
    rw [abs_of_nonneg a.1]
    exact a.2.trans h.wrap.room.le

theorem charge (t : ℝ) (ht : t ∈ hours) :
    let e := (flash v φ i).energy
    let c := timeSize (weighed (bin i) φ) ^ 2
    let d := 8 * c + 2 * |deriv (Lamp.ember v φ (bin i)) t|
    |e t| ≤ d ∧ |deriv e t| ≤ d := by
  dsimp only [flash]
  have c := h.ember i hi
  have a := h.slope hi
  have bd := blind_smooth.differentiable (by simp) t
  have dd := (a.1.differentiable (by simp) t).div_const (2:ℝ)
  rw [deriv_fun_mul, deriv_fun_mul bd dd, deriv_div_const]
  swap; exact bd.mul dd
  swap; exact c.smooth.differentiable (by simp) t
  have e : |Lamp.ember v φ (bin i) t| ≤ _ :=
    (abs_of_nonneg (sq_nonneg _)).le.trans (c.bound t)
  have f := factor_abs h.geo h.pos ht hi
  have d : |blind t * (factor i t / 2)| ≤ 2 := by aprice [blind_bound t, f]
  constructor
  · rw [abs_mul]
    exact le_add_of_le_of_nonneg
      (mul_le_mul (d.trans (by norm_num)) e (abs_nonneg _) (by norm_num)) (by positivity)
  · refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul (blind t * _)]
    refine add_le_add (mul_le_mul ?_ e (abs_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_right d (abs_nonneg _))
    refine (abs_add_le ..).trans ?_
    refine (add_le_add (d := 2) (b := 4) ?_ ?_).trans (by norm_num)
    · aprice [f, blind_der h.wrap t]
    · aprice [f, a.2 t, blind_bound t]

theorem cost :
    (flash v φ i).cost ≤ 2 * rent * timeSize (weighed (bin i) φ) ^ 2 := by
  have e := h.ember i hi
  have p : MemLp (deriv (Lamp.ember v φ (bin i))) 2 volume :=
    (e.smooth.continuous_deriv le_rfl).memLp_of_hasCompactSupport
      (.of_support_subset_isCompact isCompact_Icc fun t n => h.source.supp
        (fun z => n (e.plateau t z)))
  rw [mul_assoc, two_mul]
  refine add_le_add (lp_cover h.wrap (sq_nonneg _) p e.derivative
    (fun t ht => (h.charge hi t ht).1) (h.outside hi))
    (lp_cover h.wrap (sq_nonneg _) p e.derivative (fun t ht => (h.charge hi t ht).2) ?_)
  intro t ht
  refine deriv_of_notMem_tsupport (fun m => ht (closure_minimal ?_ isClosed_Icc m))
  exact fun t n => by_contra fun ht => n (h.outside hi t ht)

end Script

namespace Script
variable {v : Veil} {φ : Signal} (h : Script v φ)
include h

theorem weights [BaseAPI] :
    ∑ i ∈ cells, timeSize (weighed (bin i) φ) ^ 2 ≤ N ^ (2 * b) * timeSize φ ^ 2 := by
  have f : Burst φ := by
    refine ⟨⟨(continuous_pi h.source.cont).continuousOn, _, finite_spat_le (Optic.weHigh true),
      fun t _ i n => by_contra (fun e => n (h.source.band t i e).2)⟩, ?_⟩
    intro t ht
    by_contra! e
    obtain ⟨l, r⟩ := h.source.supp e
    exact ht ⟨(Real.rpow_nonneg N_pos.le _).trans l, r.trans (by norm_num)⟩
  have g (i) (hi : i ∈ cells) : Burst (weighed (bin i) φ) :=
    f.act ((rim_columns h.room (h.rim i hi)).mono h.wrap.window.start)
  have eq (x : Signal) : timeSize x ^ 2 = ∫ t, wnorm 1 (x t) ^ 2 :=
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
  simp_rw [eq]
  rw [← integral_finsetSum _ (fun i hi => (g i hi).int_sq), ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun i hi => (g i hi).int_sq))
    (f.int_sq.const_mul _) (fun t => ?_)
  by_cases ht : t ∈ hours
  · exact h.bessel t ht _ (f.fits (mem_univ t))
  · have z := f.2 t (fun a => ht (h.wrap.window.start a))
    simp [weighed, z, wnorm_zero]

theorem cheap [BaseAPI] :
    Era.cost (album v φ) ≤ 2 * rent * (N ^ (2 * b) * timeSize φ ^ 2) := by
  rw [Era.cost, album, List.map_map, Finset.sum_map_toList]
  refine (Finset.sum_le_sum (fun i hi => h.cost hi)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h.weights (by unfold rent; positivity)

theorem clear {u} (hu : u ∉ hours) (A : Reading) :
    Era.measure (album v φ) u A = 0 := by
  rw [Era.measure, album, List.map_map, Finset.sum_map_toList]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Function.comp_apply, h.outside hi u hu, zero_smul]

theorem inside {u} (hu : u ∈ hours) {s A} (ha : Test s A) :
    ‖Era.measure (album v φ) u A -
      blind u • bins u (readBin A u) (raw true v φ u)‖ ≤ cells.card * (error true * 2) := by
  rw [Era.measure, album, List.map_map, Finset.sum_map_toList, bins, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine cap_sum _ fun i hi => ?_
  rw [Function.comp_apply]
  have e : (flash v φ i).energy u • A ((flash v φ i).path u) =
      blind u • Lamp.ember v φ (bin i) u • readBin A u i := by
    simp only [flash, readBin, smul_smul]
    congr 1
    ring
  rw [e, ← smul_sub, ← sub_smul, norm_smul, norm_smul]
  exact (mul_le_of_le_one_left (by positivity) (blind_bound u)).trans
    (mul_le_mul ((h.ember i hi).approx u hu) (read_bound h.geo h.pos hu ha hi)
      (norm_nonneg _) (Real.rpow_nonneg N_pos.le _))

end Script
end

variable [Stage] [RakeData]

/-- Model at the snapshot stage. -/
structure Preview (era : Hy Era) (v : Hy Veil) (φ : Hy Signal) : Prop where
  cheap : Cheap era (WGeo.Ray.flow WGeo.Yard.dome)
  frozen : Plate.Frozen era
  dark : Ev (∀ u ∉ hours, ∀ A, Era.measure era u A = 0)
  snapshot {u G : Hy ℝ} {s : Hy LocalScale} {t : Hy ℝ} (h : Surface u G s t)
      (hf : Ev (Optic.A + |Real.sin u| ≤ s.R * N ^ (2 * Optic.tau)))
      {A : Hy Reading} (ha : Ev (Test s A)) :
    ‖Era.measure era u A - gallery s G A t (taper u • raw true v φ u)‖ ≲[faint] small

variable [Sparse] [Timing] [Kit] [Harness.Lower] [Press] [Span]
variable [Marker] [BaseAPI] [DyadAPI] [Optic.Geometry] [CutAPI] [FlakeAPI]
variable [RakeBasic] [SpatAPI] [FreezeAPI] [CovSizeAPI] [FlameAPI] [CupsAPI]

theorem preview [WGeo.YardOptics] [WGeo.Ray.FlowTheory]
    {v : Hy Veil} {φ : Hy Signal} {q : Hy ℝ} (f : Fire true v φ q)
    (he : Ev (∀ t ∉ Icc (Strip.time (-11)) (Strip.time 0.5), φ t = 0)) :
    ∃ era : Hy Era, Preview era v φ := by
  have script : Ev (Script v φ) := by
    have a : Ev (∀ i ∈ cells, EmberLaw v φ (bin i)) :=
      ev_forall.mpr fun i => ev_imp.mpr fun hi =>
        (FlameAPI.flicker f).ember rfl _ (spice hi)
    have b : Ev (∀ i ∈ cells, Cups.Rim true (cup i)) :=
      ev_forall.mpr fun i => ev_imp.mpr fun hi => (CupsAPI.y _ (spice hi)).rim
    filter_upwards [wrap, sigma_small, bandRoom true, Optic.Geometry.bounds,
      WGeo.YardOptics.circ.close.good, bessel, f.fuel.good, he, a, b] with _ w s r o g be f e a b
    exact ⟨w, s.1, r, o, g, be, f, e, a, b⟩
  refine ⟨album v φ, ⟨?_, ?_⟩, ?_, script.mono (fun a _ h => a.clear h), ?_⟩
  · filter_upwards [script] with _ s x hx
    obtain ⟨i, h, rfl⟩ := List.mem_map.mp hx
    exact s.valid (Finset.mem_toList.mp h)
  · have c := script.mono fun s => s.cheap
    have nn : Ev (0 ≤ Era.cost (album v φ)) := .of_forall (by
      intro _; rw [Era.cost, album, List.map_map, Finset.sum_map_toList]
      exact Finset.sum_nonneg (fun _ _ => add_nonneg lpNorm_nonneg lpNorm_nonneg))
    have sz : timeSize φ ≲[faint] 1 := f.fuel.size
    unfold rent at c
    price [nn, c, sz, noon_sub, noon_long 1]
  · filter_upwards [script] with _ s
    refine ⟨blind, blind_plate s.wrap s.pos, fun x hx => ?_⟩
    obtain ⟨i, h, rfl⟩ := List.mem_map.mp hx
    exact s.label (Finset.mem_toList.mp h)
  · intro u G s t h hf A ha
    let x : Hy Vec := raw true v φ u
    have a : Ev (‖Era.measure (album v φ) u A - gallery s G A t (taper u • x)‖ ≤
        cells.card * (error true * 2) + ‖bins u (readBin A u) x - gallery s G A t x‖) := by
      filter_upwards [script, h.hr, ha] with _ c hu a
      have e : gallery s G A t (taper u • x) = blind u • gallery s G A t x := by
        simp only [gallery, print_smul, Finset.smul_sum, blind]
      rw [e]
      refine (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add (c.inside hu a) ?_)
      rw [← smul_sub, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (blind_bound _)
    have b := h.energy f hf ha
    unfold small at b ⊢
    simp only [error, ite_true, x] at a
    price [a, b, card]

end

/-! ## Reading the final density

The snapshot estimate is on the central representative of the
physical time, but its frame, magnitude key and packet labels
can use the physical time itself. This is convenient since the
test in `EraLaw` need not be in the central period.

The medium component contributes negligibly to the density by
the frequency weight. More precisely, either the measuring
band is low and this weight is already small, or that component
is annihilated exactly by the measuring packets.
-/

section

open Micro RM Ultra Years Lamp Null Action Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Tariff Years.TimePrice

variable [Request] [Design]

theorem sin_fold [Moment] (t : ℝ) : Real.sin (fold t) = Real.sin t := by
  apply periodic_fold _ t
  change Function.Periodic _ Yperiod
  rw [Yperiod, Yradius, mul_comm _ (Nat.cast _), ← nsmul_eq_mul]
  exact Real.sin_periodic.nsmul _

variable [Scene] [Pace] [Span]

/-- The measurements to be handled on the lighted branch. -/
structure Look (i : HPane) (s : Hy LocalScale) (G t : Hy ℝ) : Prop where
  full : Ev (tT = fullT)
  visit : Visit i s
  freq : G ≐[faint] P (mark i)
  pos : Ev (0 < G)
  time : Ev (|t - s.c.1| ≤ 0.001 * s.R)

namespace Look

variable {i : HPane} {s : Hy LocalScale} {G t : Hy ℝ} (h : Look i s G t)
include h

theorem close : Ev (|t - s.c.1| ≤ 0.003 * s.R) :=
  (h.time.and h.visit.radius).mono fun p =>
    p.1.trans (mul_le_mul_of_nonneg_right (by norm_num) p.2.1.le)

variable [Sparse] [Timing]

omit [Sparse] in
theorem top : Ev (P (mark i) ≤ 2 * N ^ b / m) := by
  have := good h.full
  exact (Timing.envelope (mark i)).mono fun e => e.2.1

omit [Sparse] in
theorem enough : P (fold t) ≲[faint] G := by
  have := good h.full
  have a : Ev (arc (fold t) (mark i) ≤ 1 + arc (mark i) s.c.1) := by
    filter_upwards [h.time, h.visit.radius] with _ ht r
    rw [arc_fold_left, arc_comm (mark i)]
    exact (arc_triangle t s.c.1 _).trans (add_le_add
      ((arc_le ..).trans (ht.trans (by linarith only [r.2]))) le_rfl)
  have smallArc : Ev (arc (fold t) (mark i) ≤ d ^ (-4 : ℝ)) := by
    price [a, h.visit.halo]
  have c := (Timing.drift (fold t) (mark i) smallArc).mono fun e => e.1
  price [c, h.freq]

theorem high : Ev (G ≤ m⁻¹ * N ^ (0.001 : ℝ)) := by
  price [h.top, h.freq]

theorem focus : Ev (Optic.A + |Real.sin (fold t)| ≤ s.R * N ^ (2 * Optic.tau)) := by
  have angle : Ev (|Real.sin (fold t)| ≤ 10 * s.R) := by
    filter_upwards [h.time, h.visit.place, h.visit.radius] with _ a b r
    rw [sin_fold]
    unfold Leak.width at b
    have c := (abs_sub_abs_le_abs_sub _ _).trans (Real.abs_sin_sub_sin_le t s.c.1)
    linarith only [a, b, c, r.1, norm_nonneg (S3.xyz s.c.2)]
  unfold Optic.A Optic.tau
  price [h.visit.low, h.visit.radius, h.top, angle]

theorem surface (hu : Ev (fold t ∈ hours)) : Surface (fold t) G s t := by
  have a : Ev (fold t ∈ Icc (-1) (3 * noon)) :=
    hu.mono fun e => ⟨by rarith [e.1], by rarith [e.1, e.2]⟩
  have lower := ((dawn h.full).and a).mono fun e => e.1 _ e.2
  have form := ((slope h.full).and a).mono fun e => e.1 _ e.2
  refine ⟨hu, Ev.and ?_ h.high, ?_, ?_, h.close⟩
  · price [h.enough, h.pos, lower]
  · simp only [Optic.weHigh, ite_true]
    price [form, h.enough, h.pos]
  · price [h.visit.low, h.top, h.visit.radius]

theorem scale {p : Hy ℝ} (hp : Ev (p ∈ hardDyads G)) : RakeScale p s.R := by
  have l := hp.mono fun a => (hard_band a).2
  constructor
  · price [l, h.pos]
  · exact h.visit.radius.mono fun a => a.1
  · exact h.visit.radius.mono fun a => a.2
  · price [l, h.visit.low, h.freq, h.pos, h.visit.radius]
  · price [l, h.pos, h.high, huge.same_poly.1]

end Look

end

section

open Micro RM Ultra Years Lamp Null Action Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Tariff Years.TimePrice

section

variable [Period] [TimeAPI]

theorem mirror_frame [BaseAPI] {ψ : Wave} (hr : cbar ψ = ψ)
    (hs : Fits 1 ψ) (t : ℝ) {r : Rake} {p R tc} (h : r.Structured p R tc) (j : r.Label) :
    r.matrix t (atTime ψ t) (j.1, -j.2.1, j.2.2) = conj (r.matrix t (atTime ψ t) j) := by
  refine h.conj_readFiber t (a := (-j.2.1, j.2.2)) (b := j.2) rfl (fun k => ?_) j.1
  rw [← atTime_barOp (sliceable_of_one hs)]
  nth_rw 1 [← hr]
  rw [atTime_apply, atTime_apply]
  simp_rw [fiber_apply, cbar_apply]
  have e : Swap.rev (-j.2.1, j.2.2) = j.2 := by
    change (- -j.2.1, j.2.2) = _
    rw [show - -j.2.1 = j.2.1 by cases j.2.1 <;> rfl]
  simp only [e]

end

variable [Request] [Design]

section
variable [Scene] [UIdx]

theorem at_lit [TimeAPI] [GalaxyAPI]
    {ψ : Wave} (hs : Fits 1 ψ) (i : Pane) (t : ℝ) :
    atTime (Wide i (m • ψ)) t = (m * WideFn i t) • atTime ψ t := by
  rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Pi.smul_apply]
  have a := Wide_narrow i
  have p : Function.Periodic (fun t => (WideFn i t : ℂ)) Period.len :=
    a.periodic.comp Complex.ofReal
  rw [Wide, atTime_scalarOp_time p _ (sliceable_of_one hs),
    Complex.coe_smul, smul_smul]
  exact Complex.ofRealCLM.differentiable.comp (a.smooth.differentiable (by simp))

variable [StagePt] [RakePt]

omit [RakePt] in
theorem band_eq_weight {C} (c : CovSizeLaw C) (pq : ℝ × ℝ) (A : Reading)
    (t : ℝ) (r : Rake) (j : r.Label) :
    weight pq A t (r.center t j) (r.pulse t j) =
      (m * bandWeight pq.1 pq.2 (r.side j) t (r.center t j) (r.mom t j)) •
      A (r.center t j, direction (r.side j) (r.mom t j)) := by
  unfold weight gate key bandWeight
  dsimp only
  rw [pulse_rad, c.factor]
  simp only [Rake.pulse, direction, smul_smul]
  congr 1
  ring

theorem density_lit [TimeAPI] [BaseAPI] [GalaxyAPI]
    {ψ : Wave} (hr : cbar ψ = ψ) (hs : Fits 1 ψ)
    {C} (c : CovSizeLaw C)
    (i : Pane) (s : LocalScale) (G t : ℝ) (A : Reading)
    (h : ∀ pq ∈ hardPairs G, (s.frame pq.1).Structured pq.1 s.R s.c.1) :
    density s G (Wide i (m • ψ)) (Wide i (m • ψ)) t A =
      (m * WideFn i t ^ 2) • gallery s G A t (atTime ψ t) := by
  rw [Null.density, gallery, Finset.smul_sum]
  refine Finset.sum_congr rfl fun pq hp => ?_
  unfold printPair densityPair
  set r := s.frame pq.1
  dsimp only
  rw [quad, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [band_eq_weight c, r.coeff_apply]
  rw [at_lit hs]
  simp only [LinearMap.map_smul_of_tower, Pi.smul_apply]
  rw [mirror_frame hr hs t (h pq hp) j]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow,
    Rake.center, Rake.side, Rake.mom]
  rw [← Complex.conj_mul']
  ring

end

section

variable [Moment]

theorem slice_band {hot : Bool} {ψ : Wave} (h : Condition hot ψ)
    (t : ℝ) (j) (a : atTime ψ t j ≠ 0) : slam j.1 ∈ band hot := by
  by_contra! n
  have e : (fun k => fiber k ψ j) = 0 := funext fun k =>
    by_contra (fun z => n (h.spectrum ((k, j.1), j.2) z))
  exact a (by rw [atTime_apply, e]; simp)

theorem slice_fit [BaseAPI] {hot} {ψ} (h : Condition hot ψ) (t) :
    Fits 1 (atTime ψ t) :=
  (show FinSupp _ from (finite_spat_le (hi hot)).subset fun j ne => by
    have b := slice_band h t j ne
    rw [band_eq] at b
    exact b.2).fits _

theorem skip {p : ℝ} (hp : 2 ^ 22 * (m⁻¹ * N ^ (-0.09 : ℝ)) < p) {r : Rake}
    (tight : r.Tight p) {ψ} (h : Condition false ψ) (t) :
    r.matrix t (atTime ψ t) = 0 := by
  funext j
  by_contra! e
  obtain ⟨k, a, b⟩ := exists_of_ap_ne e
  have hi : slam k.1 ≤ m⁻¹ * N ^ (-0.09 : ℝ) := (slice_band h t k b).2
  rarith [hi, hp, (tight.matrix_support t _ _ a).1]

end

def editFee [Moment] (G X : ℝ) : ℝ :=
  error true * (X + X) * (m * G) +
  (X + X) * (X + X) * (m * (2 ^ 22 * (m⁻¹ * N ^ (-0.09 : ℝ))))

variable [Scene]

section
variable [UIdx] [StagePt] [RakePt]

theorem gallery_edit [CutAPI] {ψ : Wave} (hm : Condition false ψ) {t : ℝ} {x y : Vec} {X : ℝ}
    (hx : Ball 1 x X) (hy : Ball 1 y X)
    (hd : Ball 1 (x - y - atTime ψ t) (error true))
    {G} (hp : 0 < G)
    {s A} (hA : Test s A)
    (hk : ∀ z, 1 ≤ key t z)
    (rake : ∀ pq ∈ hardPairs G, (s.frame pq.1).Tight pq.1) :
    ‖gallery s G A t x - gallery s G A t y‖ ≤ (hardPairs G).card * editFee G X := by
  rw [gallery, gallery, ← Finset.sum_sub_distrib]
  refine cap_sum _ fun pq hh => ?_
  have he := hard_band (hard_mem hh).1
  have pos := zero_lt_one.trans_le (dyads_size he.1).1
  have tight := rake pq hh
  let M := (s.frame pq.1).matrix t
  have bd {x z} (h : Ball 1 x z) : wnorm 1 (M x) ≤ z := by
    simpa only [M, one_mul] using ((tight.matrix_mbd t).ap h).wnorm_le
  refine (print_diff pos hA hk x y).trans ?_
  have sum := add_le_add (bd hx) (bd hy)
  have sum0 := add_nonneg (wnorm_nonneg 1 (M x)) (wnorm_nonneg 1 (M y))
  have hz := add_nonneg hx.nonneg hx.nonneg
  have er : 0 ≤ error true := Real.rpow_nonneg N_pos.le _
  have cost := mul_nonneg m_pos.le pos.le
  have er2 := mul_nonneg er hz
  unfold editFee
  rcases lt_or_ge (2 ^ 22 * (m⁻¹ * N ^ (-0.09 : ℝ))) pq.1 with hi|lo
  · have d := bd hd
    rw [show M (x - y - atTime ψ t) = M (x - y) by
      unfold M; rw [map_sub, skip hi tight hm t, sub_zero]] at d
    exact le_add_of_le_of_nonneg (mul_le_mul (mul_le_mul d sum sum0 er)
      (mul_le_mul_of_nonneg_left he.2.2 m_pos.le) cost er2)
      (mul_nonneg (mul_nonneg hz hz) (mul_nonneg m_pos.le (mul_nonneg
        (pow_nonneg zero_le_two _) (mul_nonneg (inv_pos.mpr m_pos).le (Real.rpow_nonneg N_pos.le _)))))
  · exact le_add_of_nonneg_of_le (mul_nonneg er2 (mul_nonneg m_pos.le hp.le))
      (mul_le_mul (mul_le_mul (bd (hx.sub hy)) sum sum0 hz)
        (mul_le_mul_of_nonneg_left lo m_pos.le) cost (mul_nonneg hz hz))

end

abbrev Oil := Bool → Signal

def result [UIdx] [Lamp] (v : Veil) (φ : Oil) : Wave :=
  output true v (φ true) + output false v (φ false)

def baseVec [Pace] [Lamp] [UIdx] (v : Veil) (φ : Oil) (t : ℝ) : Vec :=
  taper (fold t) • raw true v (φ true) (fold t)

variable [Pace] [WGeo.Yard] [Lamp] [Cups] [Kit] [Press] [Span] [FlameAPI]

section
variable {v : Hy Veil} {φ : Hy Oil} (f : Blaze v φ)
include f

theorem final_fit [BaseAPI] [LampSimple] :
    Ev (cbar (result v φ) = result v φ ∧ Fits 1 (result v φ)) := by
  filter_upwards [(FlameAPI.flame (f true)).condition, (FlameAPI.flame (f false)).condition,
    LampSimple.good] with _ a b h
  have z (k) : FinSupp (output k v (φ k)) :=
    (finite_full_le (m⁻¹ ^ 2)).subset fun i e => le_of_not_gt fun hi => e (h.finite _ _ _ i hi)
  unfold result
  rw [map_add, a.real, b.real]
  exact ⟨rfl, ((z true).add (z false)).fits _⟩

variable [Sparse] [Timing]

theorem missing {t : Hy ℝ} (ht : Ev (fold t ∉ hours)) : Ev (baseVec v φ t = 0) := by
  filter_upwards [wrap, (FlameAPI.flicker (f true)).starts, ht] with _ w z ht
  unfold baseVec
  rcases not_and_or.mp ht with a|a
  · rw [z _ ((not_le.mp a).le.trans (Real.rpow_nonneg N_pos.le _)), smul_zero]
  · rw [(w.endgame (not_le.mp a).le).1, zero_smul]

variable [Stage] [RakeData]

theorem snapshot {era : Hy Era} (p : Preview era v (φ true))
    {i : HPane} {s : Hy LocalScale} {G t : Hy ℝ} (h : Look i s G t) {A : Hy Reading} (ha : Ev (Test s A)) :
    ‖Era.measure era (fold t) A - gallery s G A t (baseVec v φ t)‖ ≲[faint] small := by
  by_cases ht : Ev (fold t ∈ hours)
  · exact p.snapshot (h.surface ht) h.focus ha
  have hn := ev_not.mpr ht
  have z : Ev (‖Era.measure era (fold t) A - gallery s G A t (baseVec v φ t)‖ = 0) := by
    filter_upwards [p.dark, hn, missing f hn] with _ d hn z
    rw [d _ hn, z]
    simp [gallery, printPair, quad]
  price [z]

variable [BaseAPI]

omit [Sparse] [Timing] [Stage] [RakeData] in
theorem final_step (t : Hy ℝ) :
    ∃ X : Hy ℝ, (X ≲[faint] 1) ∧
      Ev (Ball 1 (atTime (result v φ) t) X ∧ Ball 1 (baseVec v φ t) X ∧
        Ball 1 (atTime (result v φ) t - baseVec v φ t - atTime (output false v (φ false)) t)
          (error true)) := by
  let u : Bool → Hy Vec := fun k => atTime (output k v (φ k)) t
  let w : Hy Vec := raw true v (φ true) (fold t)
  refine ⟨wnorm 1 (u true) + wnorm 1 (u false) + wnorm 1 w, ?_, ?_⟩
  · have a (k) : wnorm 1 (u k) ≲[faint] 1 := (FlameAPI.flame (f k)).energy t
    have b : wnorm 1 w ≲[faint] 1 := (FlameAPI.flicker (f true)).energy (fold t)
    aprice [a true, a false, b]
  filter_upwards [(FlameAPI.flame (f true)).condition, (FlameAPI.flame (f false)).condition,
    (FlameAPI.flicker (f true)).close, Surface.raw_fit (f true) (fold t)] with _ a b c d
  rw [result, map_add, Pi.add_apply, add_sub_right_comm, add_sub_cancel_right]
  have A := (slice_fit a t).ball_iff.mpr le_rfl
  have B := A.add ((slice_fit b t).ball_iff.mpr le_rfl)
  have C := ((d.ball_iff.mpr le_rfl).rsmul (taper (fold t))).mono
    (mul_le_of_le_one_left (wnorm_nonneg ..) (taper_le _))
  exact ⟨B.mono (le_add_of_nonneg_right C.nonneg), C.mono (le_add_of_nonneg_left B.nonneg),
    (A.sub C).fits.ball_iff.mpr (c t)⟩

variable [TimeAPI] [GalaxyAPI] [LampSimple] [CutAPI] [DyadAPI] [CovSizeAPI] [RakeBasic]

theorem law {era : Hy Era} (p : Preview era v (φ true)) (i : HPane) :
    EraLaw i (Wide i (glow v φ)) era := by
  intro s hv G pos freq t tm A ha
  have l : Look i s G t := ⟨(f true).full, hv, freq, pos, tm⟩
  obtain ⟨X, b, x⟩ := final_step f t
  have st : Ev (∀ pq ∈ hardPairs G, (s.frame pq.1).Structured pq.1 s.R s.c.1) :=
    ev_forall.mpr fun pq => ev_imp.mpr fun hp => RakeBasic.structured
      (l.scale (hp.mono fun a => (hard_mem a).1)) _
  have n : Ev (‖Null.density s G (Wide i (glow v φ)) (Wide i (glow v φ)) t A -
      Era.model era i t A‖ ≤ m * ((hardPairs G).card * editFee G X +
      ‖Era.measure era (fold t) A - gallery s G A t (baseVec v φ t)‖)) := by
    obtain ⟨_, _, cov⟩ := CovSizeAPI.law
    filter_upwards [final_fit f, (FlameAPI.flame (f false)).condition, cov, st, x, pos, ha]
      with _ r c k st x pos ha
    rw [show glow v φ = m • result v φ from rfl, density_lit r.1 r.2 k i s G t A st,
      Era.model, ← smul_sub, norm_smul]
    have w : ‖m * WideFn i t ^ 2‖ ≤ m := by
      aprice [(Wide_narrow i).bound t, m_pos]
    refine mul_le_mul w ?_ (norm_nonneg _) m_pos.le
    refine (norm_sub_le_norm_sub_add_norm_sub _ (gallery s G A t (baseVec v φ t)) _).trans ?_
    refine add_le_add ?_ (norm_sub_rev _ _).le
    exact gallery_edit c x.1 x.2.1 x.2.2 pos ha (fun z => (k.bound ..).1)
      (fun pq hp => (st pq hp).toTight)
  have ms := snapshot f p l ha
  have e : editFee G X ≲[faint] small := by
    simp only [editFee, error, ite_true, small]; price [l.high, pos, b]
  unfold small at ms e
  price [n, hard_card G, e, ms]

end

omit [Span] in
/-- Energy model on the leading wave. -/
theorem restored [Stage] [RakeData]
    [Sparse] [Timing] [Harness.Lower] [Marker]
    [BaseAPI] [DyadAPI] [Optic.Geometry] [CutAPI] [FlakeAPI]
    [RakeBasic] [SpatAPI] [FreezeAPI] [CovSizeAPI] [CupsAPI]
    [TimeAPI] [GalaxyAPI] [LampSimple] [WGeo.YardOptics] [WGeo.Ray.FlowTheory] :
    GlowAPI where
  pattern h e := by
    obtain ⟨era, p⟩ := preview (h true) e
    exact ⟨era, p.cheap, p.frozen, law h p⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Para.Density.restored

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para.Density

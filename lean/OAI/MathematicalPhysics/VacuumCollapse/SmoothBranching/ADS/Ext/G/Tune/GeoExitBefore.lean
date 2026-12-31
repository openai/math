module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Donor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.Final
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoRepairForecast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Before diagonalization: taking the exterior to compact scales

AdS. Exit from the G iteration, with an exact metric close to
the stationary pilot in compact views. Also delivering data
for optical charts.

Time here increases to the future.

* Auxiliary real facts on the time slices (`Slices`), vacuum
  equations (`Surface`), optical fields (`Legible`).
* Passage through the block archive:
  * `haul` (real seed); `outer`, `donor`.
  * `forged` (K seed); `keel`.
  * `imprint` (reading).
* `Vista` (compact-scale estimates).
* `Rink` (optical equation).
* See `keystone`, `donor_ok` for main results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix ZoomCalc.KGrow KArith

open ZoomCalc Ultra Screen AxK
open Wave Wave.Pr Weave Launch
open Archive hiding dt
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
open scoped FastAdd
sb_fix_matrix

/-!
# Time slicing the representative
-/

namespace Slices

open Porch
open Filter

/-! ## Algebra of a spacelike slice -/

variable {g : Mat 4 4}

def Test (g : Mat 4 4) :=
  ∀ v : V 4, v 0 = 0 → v ⬝ᵥ v = 1 → 0 < bil g v v

lemma test_all (p : Test g) {v : V 4} (t : v 0 = 0) (h : v ≠ 0) :
    0 < bil g v v := by
  have q : 0 < v ⬝ᵥ v := lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp h))
  let k := (Real.sqrt (v ⬝ᵥ v))⁻¹
  have e : k*k = (v ⬝ᵥ v)⁻¹ := by rw [← sq, show k = _ from rfl, inv_pow, Real.sq_sqrt q.le]
  have a := p (k • v) (by rw [Pi.smul_apply, t, smul_zero]) (by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, e, inv_mul_cancel₀ q.ne'])
  rw [bil, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, e] at a
  exact pos_of_mul_pos_right a (inv_pos.mpr q).le

lemma test_le (p : Test g) {v : V 4} (t : v 0 = 0) : 0 ≤ bil g v v :=
  if h : v = 0 then by rw [h, bil, zero_dotProduct] else (test_all p t h).le

lemma signature (s : g.IsSymm) (tt : g 0 0 < 0) (p : Test g) : Lorentz g where
  isSymm := s
  exists_neg := ⟨Pi.single 0 1, by simpa [bil] using tt⟩
  perp_pos := by
    intro v w h e l
    by_cases t : w 0 = 0
    · exact test_all p t l
    have z : bil g w v = 0 := by
      rw [bil, Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, s.eq]
      exact e
    have n : v 0 ≠ 0 := fun u => not_lt_of_ge (test_le p u) h
    let k := w 0 / v 0
    have a := test_le p (v := w - k • v) (by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, k, div_mul_cancel₀ _ n, sub_self])
    unfold bil at *
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, e, z] at a
    have f : k*k > 0 := mul_self_pos.mpr (div_ne_zero t n)
    karith [a, f*h]

section
variable [Zoom] {b : Ticks K} {x : KV 4} {a : KMat 4 4} {m : Hy (Mat 4 4)}

lemma unit {v : Hy (V 4)} (h : Ev (v ⬝ᵥ v = 1)) : ∃ w : KV 4, Reads w v := by
  refine ⟨fun i => K.of (v i), fun i => ?_⟩
  have p : Moderate (v i) := mod_of_abs (.const 1) (h.mono fun t => by
    have q : |v i| ^ 2 ≤ 1 ^ 2 := by
      rw [one_pow, ← t, sq_abs, sq]
      exact Finset.single_le_sum (f:=fun j => v j * v j)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact le_of_sq_le_sq q one_pos.le)
  exact p.reads

lemma dot {v w : KV 4} {y z : Hy (V 4)} (h : Reads v y) (k : Reads w z) :
    Reads (v ⬝ᵥ w) (y ⬝ᵥ z) :=
  Reads.sum (fun i _ => (h i).mul (k i))

variable [AxK.Theory]

lemma test (p : Solid b x a) (r : Reads a m) : Ev (Test m) := by
  simp only [Test, ev_forall, ev_imp]
  intro v t h
  obtain ⟨w, f⟩ := unit h
  have d := p.slice w ((f 0).eq Reads.zero t)
  rw [(dot f f).eq Reads.one h] at d
  exact (dot f (r.mulVec f)).ev_pos (by karith [d])

lemma det (p : Solid b x a) : a.det ≠ 0 := by karith [p.det.1]

/-- Transfer of the Firmness inequalities to the real tests,
provided exact symmetry. -/
lemma duly (p : Solid b x a) (r : Reads a m) (s : Ev m.IsSymm) :
    Ev (Sliced m ∧ m.det ≠ 0) := by
  filter_upwards [s, test p r, (r 0 0).ev_lt Reads.zero (by karith [p.tt]),
    (r.inv_mat (det p) 0 0).ev_lt Reads.zero (by karith [p.itt]),
    r.det.ev_lt Reads.zero (by karith [p.det.1])]
    with _ h g t i d
  exact ⟨⟨signature h t g, i⟩, d.ne⟩

end

end Slices

/-!
# Attaining exact vacuum
-/

namespace Surface

open Filter
open scoped Topology

section

variable {u : Seed ℝ} {y : V 4}

lemma surface (g : u.Filed) : ContDiff ℝ ∞ u.g :=
  let f := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toContinuousLinearEquiv
  (contDiff_const (c := (2:ℝ)⁻¹)).smul (g.cloth.smooth.add (f.contDiff.comp g.cloth.smooth))

lemma periodic (g : u.Filed) (x) : u.g (x + tx u.period 0) = u.g x := by
  have s : Slides u.spacePer (tx u.period 0) := fun i => by
    fin_cases i
    · exact ⟨1, by rw [Int.cast_one, one_mul]; rfl⟩
    all_goals exact slide_zero _
  exact congrArg evenM (g.cloth.tile s x)

lemma halo (g : u.GoodR) (hy : y ∈ u.LaneR 1) :
    ∀ᶠ x in 𝓝 y, x ∈ u.DomR (-1/4) := by
  have f : Continuous Ax.srad := continuous_rad.comp continuous_sp
  exact f.continuousAt.eventually (Icc_mem_nhds
    (by karith [hy.1, g.m_pos*g.gap_pos]) (by karith [hy.2, g.halo_pos]))

lemma vacuum [Canvas.API] [WAction.Theory] {g : V 4 → Mat 4 4}
    (s : EE.Spot.IsMetricAt g y)
    (r : 1 * rad (sp y) < Real.pi/2) (w : WAction.B omegaR g y = 0) :
    Coord.ricci (Canvas.phys 1 g) y = (-3 * (1:ℝ)^2) • Canvas.phys 1 g y := by
  have e : omegaR = Canvas.factor 1 := by
    funext x
    rw [Canvas.factor, one_mul]; rfl
  rw [e] at w
  have p := (Canvas.factor_pos one_pos r).ne'
  have n : Cal.nice (Canvas.factor 1) y :=
    Cal.nice_real.mpr (Eventually.of_forall fun _ =>
      (Canvas.API.smooth_factor.comp (contDiff_const.prodMk contDiff_id)).contDiffAt)
  have k := WAction.Theory.interior (Fintype.card_fin _) n s p
  rw [k.phys_B] at w
  have m : EE.Spot.IsMetricAt (Canvas.phys 1 g) y := k.phys_metric
  rw [one_pow, mul_one, ← EE.Spot.ricci_real m.nice m.det_ne]
  exact (m.isMetric.einstein_zero_iff (Fintype.card_fin _) ..).mp
    ((smul_eq_zero.mp w).resolve_left (pow_ne_zero _ p))

lemma result [Canvas.API] [WAction.Theory] (g : u.Filed) (h : u.Exact)
    (s : ∀ y ∈ u.DomR (-1/4), Sliced (u.g y) ∧ (u.g y).det ≠ 0) (hy : y ∈ u.LaneR 1) :
    Canvas.Solution 1 ∞ u.g y := by
  have a := (halo g.ticks hy).mono s
  have d := a.self_of_nhds.2
  have f : Cal.SmoothNear u.g y := Eventually.of_forall fun _ => (surface g).contDiffAt
  refine ⟨⟨one_pos, by decide, le_rfl, by rw [one_mul]; exact hy.2,
    f, a.mono (fun _ p => p.1)⟩, fun r => vacuum ?_ r (h.ein _ hy d)⟩
  exact ⟨Cal.niceM_real.mpr f, Eventually.of_forall (fun _ => Forecast.even_symm _), d⟩

end

end Surface

/-!
# Legibility of the donor: homogeneous cleaning and the foot jet
-/

namespace Legible
open Donor
open scoped Topology

variable {z : TS ℝ} {q : ℝ} {b : Ticks ℝ} {f : TS ℝ → ℝ}

lemma foot : ContDiff ℝ ∞ (TS.foot (α := ℝ)) :=
  let u := contDiff_pi.mp (contDiff_snd (n := ∞) (𝕜 := ℝ) (E := ℝ) (F := V 3 × V 3)).fst
  let v := contDiff_pi.mp (contDiff_snd (n := ∞) (𝕜 := ℝ) (E := ℝ) (F := V 3 × V 3)).snd
  contDiff_fst.prodMk ((contDiff_pi.mpr (fun i => by
    fin_cases i
    exact u 0
    exact contDiff_const
    exact u 2)).prodMk (contDiff_pi.mpr (fun i => by
      fin_cases i
      exact v 0
      exact contDiff_const
      exact v 2)))

lemma smooth (g : ContDiff ℝ ∞ f) (hz : z ∈ cone) : ContDiffAt ℝ ∞ (rehomR f) z := by
  have p : ContDiffAt ℝ ∞ (fun x : TS ℝ => -x.2.2 0) z :=
    ((contDiff_pi.mp contDiff_snd.snd 0).neg).contDiffAt
  have a := (p.inv (neg_pos.mpr hz).ne').smul contDiffAt_id.snd.snd
  exact p.mul (g.contDiffAt.comp z
    (contDiffAt_id.fst.prodMk (contDiffAt_id.snd.fst.prodMk a)))

lemma foot_smooth (g : ContDiff ℝ ∞ f) (hz : z ∈ cone) :
    ContDiffAt ℝ ∞ (rehomR f) z.foot := smooth g hz

lemma sub_smooth (g : ContDiff ℝ ∞ f) (hz : z ∈ cone) :
    ContDiffAt ℝ ∞ (fun x => fderiv ℝ (rehomR f) (TS.foot x)) z :=
  ((foot_smooth g hz).fderiv_right (by decide)).comp z foot.contDiffAt

lemma clean_smooth (g : ContDiff ℝ ∞ f) (hz : z ∈ cone) : ContDiffAt ℝ ∞ (cleanR f) z :=
  ((smooth g hz).sub ((foot_smooth g hz).comp z foot.contDiffAt)).sub
    ((sub_smooth g hz).clm_apply (contDiffAt_id.sub foot.contDiffAt))

/-- Cleaning kills the full jet through first order
(along the entire foot). -/
lemma normal (g : ContDiff ℝ ∞ f) (hz : z ∈ cone) (p : z.foot = z) :
    cleanR f z = 0 ∧ fderiv ℝ (cleanR f) z = 0 := by
  refine ⟨by simp [cleanR, p], ?_⟩
  have d := (foot.differentiable (by decide) z).hasFDerivAt
  apply ((((smooth g hz).differentiableAt (by decide)).hasFDerivAt.sub
    (((foot_smooth g hz).differentiableAt (by decide)).hasFDerivAt.comp z d)).sub
    (((sub_smooth g hz).differentiableAt (by decide)).hasFDerivAt.clm_apply
      ((hasFDerivAt_id z).sub d))).fderiv.trans
  simp [p, ContinuousLinearMap.comp_sub]

/-! ## Scaling -/

def scale (q : ℝ) : TS ℝ →L[ℝ] TS ℝ :=
  (ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.id ℝ _).prodMap
    (q • ContinuousLinearMap.id ℝ _))

lemma scale_foot (q) (z : TS ℝ) : (scale q z).foot = scale q z.foot := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  fin_cases i
  · rfl
  · exact (mul_zero q).symm
  · rfl

lemma hom (f : TS ℝ → ℝ) (hq : 0 < q) (z : TS ℝ) : rehomR f (scale q z) = q * rehomR f z := by
  change -(q * z.2.2 0) * f (z.1, z.2.1, (-(q * z.2.2 0))⁻¹ • q • z.2.2) = _
  rw [← mul_neg, mul_inv_rev, ← mul_smul, mul_assoc _ _ q, inv_mul_cancel₀ hq.ne',
    mul_one, mul_assoc]; rfl

lemma clean_hom (g : ContDiff ℝ ∞ f) (hz : z ∈ cone) (hq : 0 < q) :
    cleanR f (scale q z) = q * cleanR f z := by
  have e : scale q z.foot ∈ cone := mul_neg_of_pos_of_neg hq hz
  have a := (((smooth g e).differentiableAt (by decide)).hasFDerivAt.comp _
    (scale q).hasFDerivAt).fderiv
  rw [show rehomR f ∘ scale q = _ from funext (hom f hq),
    fderiv_const_mul ((foot_smooth g hz).differentiableAt (by decide))] at a
  simp only [cleanR, scale_foot, hom _ hq, ← map_sub,
    ← ContinuousLinearMap.comp_apply, ← a,
    smul_apply, smul_eq_mul, mul_sub]

/-! ## Periods -/

def shiftBy (t a : ℝ) : TS ℝ := (t, vec3 a 0 0, 0)

lemma foot_shift (z : TS ℝ) (t a) :
    (z + shiftBy t a).foot = z.foot + shiftBy t a := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · fin_cases i
    · rfl
    · exact (add_zero 3).symm
    · rfl
  · fin_cases j
    · rfl
    · exact (add_zero 0).symm
    · rfl

variable {t a : ℝ}

lemma shift (h : ∀ x, f (x + shiftBy t a) = f x) (z : TS ℝ) :
    rehomR f (z + shiftBy t a) = rehomR f z := by
  simp only [rehomR, shiftBy, Prod.snd_add, Prod.fst_add, add_zero]
  conv_rhs => enter [2]; rw [← h]
  simp [shiftBy, Prod.mk_add_mk]

lemma clean_shift (h : ∀ x, f (x + shiftBy t a) = f x) (z : TS ℝ) :
    cleanR f (z + shiftBy t a) = cleanR f z := by
  simp only [cleanR, foot_shift, shift h, add_sub_add_right_eq_sub,
    ← fderiv_comp_add_right]

lemma slide_self (c : ℝ) : Slides c c := ⟨1, by simp⟩

lemma per (h : Tiled b.optPerR f) (ht : Slides (b.period / b.m) t)
    (ha : Slides (2*Real.pi) a) : ∀ x, f (x + shiftBy t a) = f x := by
  refine h.tile (t := shiftBy t a) ⟨ht, fun i => ?_, fun i => slide_zero _⟩
  fin_cases i
  · exact ha
  · exact slide_zero _
  · exact slide_zero _

lemma move_time (z : TS ℝ) (t : ℝ) : (z.1+t, z.2) = z + shiftBy t 0 := by
  rw [shiftBy, show (vec3 0 0 0 : V 3) = 0 from funext (by intro i; fin_cases i <;> rfl)]
  exact Prod.ext rfl (add_zero _).symm

lemma move_angle (z : TS ℝ) (a : ℝ) :
    (z.1, z.2.1 + vec3 a 0 0, z.2.2) = z + shiftBy 0 a :=
  Prod.ext (add_zero _).symm (Prod.ext rfl (add_zero _).symm)

lemma full (h : Tiled b.optPerR f) : Clean b (rehomR f) where
  smooth _ := smooth h.smooth
  hom z _ _ p := hom _ p z
  time _ _ := by rw [move_time, shift (per h (slide_self _) (slide_zero _))]
  angle _ _ := by rw [move_angle, shift (per h (slide_zero _) (slide_self _))]

lemma cleaned (h : Tiled b.optPerR f) : Clean b (cleanR f) where
  smooth _ := clean_smooth h.smooth
  hom _ hz _ := clean_hom h.smooth hz
  time _ _ := by rw [move_time, clean_shift (per h (slide_self _) (slide_zero _))]
  angle _ _ := by rw [move_angle, clean_shift (per h (slide_zero _) (slide_self _))]

lemma freq {u : Seed ℝ} (g : u.Filed) (p : ℝ × ℝ) :
    u.freq (p.1 + u.period / u.m, p.2) = u.freq p := by
  rw [show (p.1 + u.period / u.m, p.2) = p + (u.period / u.m, 0)
    from Prod.ext rfl (add_zero _).symm]
  exact g.freq.tile (t := (u.period / u.m, 0)) ⟨slide_self _, slide_zero _⟩ _

end Legible

/-!
# The exact choice: outer data
-/

lemma ticks_closes {t : Ticks ℝ} (h : t.GoodR) :
    Outer.Closes t.beats (t.yaw * Real.pi) t.step t.period ∧ t.step ∈ Set.Icc 3 4 := by
  obtain ⟨n, a⟩ := h.beats_int
  obtain ⟨j, b⟩ := h.yaw_int
  have p := Real.pi_gt_d2
  have m : t.beats ≠ 0 := by karith [h.beats_ge]
  have l : t.lam ≠ 0 := by karith [h.lam_mem.1]
  rw [div_eq_iff (by karith [p]), h.period_eq, mul_left_comm,
    mul_div_cancel_left₀ _ l] at b
  rw [div_eq_iff (by karith)] at a
  refine ⟨⟨⟨n*2, by push_cast; exact a⟩, h.beats_ge,
    ⟨j, by karith [b]⟩, (mul_div_cancel₀ _ m).symm⟩, ?_⟩
  rw [Ticks.step, h.period_eq, mul_left_comm, mul_div_cancel_left₀ _ m]
  exact ⟨by karith [p, h.lam_mem.1*Real.pi_pos],
    by karith [Real.pi_lt_d2, h.lam_mem.2*Real.pi_pos]⟩

variable [Request] [Design] [Block]

section
variable [Foundry] [Foundry.Final]

/-- Exact solution, a realization of the minted model. -/
def haul : Hy (Seed ℝ) := Foundry.Final.exact_solution.choose

@[instance_reducible]
def outer : Outer where
  g := haul.g
  mass := haul.mass
  period := haul.period
  rate := haul.rate
  spin := haul.spin
  angle := haul.yaw * Real.pi
  short := haul.step
  beats := haul.beats

@[instance_reducible]
def donor : Donor where
  raw := haul.pact

lemma hauled : Foundry.model.Realizes haul :=
  Foundry.Final.exact_solution.choose_spec.1

lemma fixed : Ev haul.Exact :=
  Foundry.Final.exact_solution.choose_spec.2

end

variable {x y : KV 4}

-- Shared context for the construction.

set_option linter.unusedSectionVars false
variable [AxK.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory]
  [Aurora] [Beacon] [Voice] [Loom] [Dress] [Seat]
  [Tide.GaugeTheory] [Aurora.Sound] [Aurora.OK] [Voice.OK]
  [Lens] [DressBasic] [Wire] [WireCore]

variable [Shade] [Spoke] [GenericAPI.SizeTheory] [TransferTheory] [FilterTheory]
attribute [local instance] aria

variable [Tor.Actual] [Orb.Chart] [Tor.Actual.OK]

attribute [local instance] nest
variable [Foundry] [Foundry.Final] [Foundry.Minted]

/-- Present the minted model with geometry definitionally matched to the nest. -/
def ingot : Model :=
  Nest.stoke Foundry.model.seed.charge Foundry.model.seed.ink Foundry.model.seed.pot

abbrev forged : Seed K := ingot.seed

@[instance_reducible]
def keel : Keel where
  g := seed.g
  short := clocks.step
  angle := clocks.yaw * K.pi
  beats := clocks.beats

lemma realized : ingot.Realizes haul := by
  unfold ingot
  rw [← Foundry.Minted.eq_stoke]
  exact hauled

/-- `Printed` includes the realization at field level (`Traces`)
and also the tick checks. Thus we can use the archive API, for
example lifting through periods. -/
lemma imprint : Printed forged haul :=
  ⟨realized.toTraces, clocks_good⟩

lemma timings : Ev (haul.toTicks = Raw.ticks) :=
  realized.ticks_eq

attribute [local instance] outer keel donor

namespace Salvage

lemma dial : Dial clocks haul.toTicks := imprint.dial

lemma mass : Ev (Outer.mass = Aurora.mass) :=
  timings.mono fun e => congrArg Ticks.mass e

lemma range : Ev (Outer.Closes Outer.beats Outer.angle Outer.short Outer.period ∧
    Outer.short ∈ Set.Icc 3 4) :=
  imprint.filed.mono fun h => ticks_closes h.ticks

lemma short : Reads Keel.short Outer.short := dial.step

lemma angle : Reads Keel.angle Outer.angle := dial.yaw.mul Reads.pi_const

lemma beats : Reads Keel.beats Outer.beats := dial.beats

lemma short_eq : Keel.short = Voice.chart.short := step_eq

lemma seat : Price (0.8 * s 800) (Keel.short - Wave.Seat.t) :=
  short_eq.symm ▸ Voice.OK.seat

lemma yaw : Price (0.436 * s 600) Keel.angle :=
  (perf.yaw.mul (by kgrow [] : Price 0 K.pi)).mono (by karith)

lemma frugal : ExactPrice (-((s 800 : ℝ) * s 220)) Keel.beats :=
  DressBasic.timing.price

end Salvage

/-!
# The view near the keystone
-/

namespace Vista

abbrev shelf : ℝ := E - s 445

lemma shelf_pos : 0 < shelf := by eprice []

lemma landed {x : KV 4} (l : size * mark ≤ srad x) (u : srad x ≤ K.pi/2) :
    x ∈ Aria.realm := by
  rw [realm]; exact ⟨l, u.trans (by karith [mon_pos hall])⟩

lemma radius (x) : srad (macroAt x) = size * srad x := by
  rw [macroAt, Forecast.sweep, abs_of_pos size_pos]

lemma low (h : x ∈ Keel.reach) :
    size * (3 + 10 * Aurora.gap) ≤ srad (macroAt x) := by
  rw [radius]; exact mul_le_mul_of_nonneg_left h.1 size_pos.le

lemma price (h : x ∈ Keel.reach) : Price shelf (srad (macroAt x)) := by
  rw [radius]
  exact size_ex.price.mul (by kgrow [h.2, srad_nonneg x])

lemma small (h : x ∈ Keel.reach) : srad (macroAt x) ≤ 0.2 := by
  kgrow [price h, shelf_pos]

lemma place (h : x ∈ Keel.reach) : macroAt x ∈ Aria.realm :=
  landed ((mul_le_mul_of_nonneg_left
    (by rw [mark]; karith [gap_pos]) size_pos.le).trans (low h))
    ((small h).trans (by karith [pi_l]))

/-- Physical view of the K model. -/
def view (x : KV 4) : KMat 4 4 := (wrap x)⁻¹ • seed.g x

lemma view_germ (h : x ∈ Aria.realm) : view =ᶠ[nhdsZ x] Frame.physical :=
  (Nominal.suit_germ h).mono (fun _ e => congrArg ((wrap _)⁻¹ • ·) e)

lemma vista : Keel.core - Beacon.pilot.g =
    fun x => (view - Voice.station) (macroAt x) := by
  funext x
  rw [Pi.sub_apply, Pi.sub_apply, Voice.station, inner_macro]; rfl

/-- Comparing the physical geometry with the stationary pilot.
Use window estimates at macro scale, even through transition
regions. -/
lemma near (h : x ∈ Keel.reach) {n} (hn : n ≤ s 210)
    (v : Fin n → KV 4) (p : Price 0 v) :
    Price (1.99 * s 800) (iterZ n (Keel.core - Beacon.pilot.g) x v) := by
  obtain ⟨ρ, f⟩ := (platform (place h)).frame
  have probe i : Probe ρ (macroAt (v i)) := by
    have a : Price E (macroAt (v i)) :=
      (size_ex.price.smul (p i)).mono (by karith)
    exact ⟨(a 0).mono E_pos.le, a.ksp.mono f.upper⟩
  have e : view - Voice.station =ᶠ[nhdsZ (macroAt x)] Frame.physical - Voice.station :=
    (view_germ (place h)).sub (.refl ..)
  rw [vista, iterZ_change (w := fun i => macroAt (v i))
    (by intros; unfold macroAt; rw [smul_add, smul_comm size]), iterZ_congr e]
  have g : shelf ≤ ρ := by kgrow [f.exact, price h]
  apply ((f.gap_phys (small h)).jet _ probe).mono
  have j := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) fee_pos.le
  exact (by eprice [] : 1.99 * s 800 ≤ 2*shelf - s 210 * fee).trans (by karith [j, g])

/-! ## Richer movement at the inner scales -/

variable {z : K}

lemma here (h : x ∈ Keel.reach) (u : srad x ≤ 5) : Here E (macroAt x) := by
  have r : r (macroAt x) = srad x := by
    rw [r, radius, mul_div_cancel_left₀ _ size_pos.ne']
  apply here_of_bounds
  · rw [radius]
    kgrow [size_ex, u, h.1, gap_pos]
  · rw [r]; karith [h.1, gap_pos]
  · rw [r]; kgrow [u, rc_ex, rc_pos]

lemma data (a : Here E x) (l : size * mark ≤ srad x) : seed.g x = compact x := by
  have g := landed l (by kgrow [a.ex, E_pos, pi_l])
  exact (Nominal.metric g).trans ((Frame.calibrated ⟨platform g, a.ex⟩ a .self))

lemma move_data (h : x ∈ Keel.reach) (u : srad x ≤ 5) (d : Move E (macroAt x) z y) :
    seed.g y = compact y := by
  apply data ((here h u).move d)
  rw [mark]
  have p : - (size * Aurora.gap) ≤ srad y - srad (macroAt x) :=
    (abs_le.mp (by
      simpa only [abs_of_pos (mul_pos size_pos gap_pos)] using
        (d.radial.abs_lt (size_ex.mul exact_gap).low).le)).1
  karith [p, low h, size_pos*gap_pos]

lemma fly (h : x ∈ Keel.reach) (u : srad x ≤ 5) : Fly E (macroAt x) view := by
  intro θ y f
  have a := here h u
  have w t ht := (a.move (f.move t ht)).wrap_ex
  exact ((a.wrap_fly f).inv (fun t ht => (w t ht).price) (w _ zero_mem_delta).low).smul
    ((a.compact_fly f).congr (fun t ht => (move_data h u (f.move t ht)).symm))

lemma navigate (x) (b) (m : b ∈ Keel.moves) :
    Move E (macroAt x) b.2.1 (macroAt (Keel.path x b)) where
  theta := m.2.1
  time := by
    change High _ (size * (x 0 + b.1 + 0) - size * x 0)
    rw [add_zero, mul_add, add_sub_cancel_left]
    exact m.1
  space := by
    rw [macroAt, Keel.path, rot_smul,
      show rot (-b.2.1) (_ + _) = rot (-b.2.1) (shiftT b.1 (rot b.2.1 x)) +
        rot (-b.2.1) (ktx 0 b.2.2) from by rw [←rotM_mulVec, Matrix.mulVec_add,
          rotM_mulVec, rotM_mulVec],
      rot_shiftT, ← rot_add, neg_add_cancel, rot_zero, ksp_smul, ksp_add, ksp_shiftT, smul_add,
      macroAt, ksp_smul, add_sub_cancel_left]
    obtain ⟨_, d, p⟩ := m.2.2
    exact size_ex.price.smul_high ((price_rot _ (.ktx .zero p)).ksp.high d)

lemma hol (h : x ∈ Keel.reach) (u : srad x ≤ 5) :
    Hol (fun b => Keel.core (Keel.path x b)) Keel.moves := by
  intro b a m
  apply fly h u (θ := fun t => (b t).2.1) (y := fun t => macroAt (Keel.path x (b t)))
  refine ⟨a.snd.fst, ?_, fun t ht => navigate _ _ (m ht)⟩
  have r : Arc (fun t => rot (b t).2.1 x) :=
    hol_rot 0 (a.snd.fst.pair (.const x)) (fun t ht =>
      ⟨by rw [mem_disc, sub_zero]; exact (m ht).2.1.mono (by eprice []), trivial⟩)
  simp only [Keel.path, shiftT_eq_add_smul]
  exact .smul (.const _) ((r.add (a.fst.smul (.const _))).add (.ktx (.const _) a.snd.snd))

lemma macro_screw (j x) : macroAt (Keel.screw j x) = Voice.screw j (macroAt x) := by
  rw [macroAt, Keel.screw, Salvage.short_eq, ← rot_shiftT, ← rot_smul, Voice.screw,
    shiftT_eq_add_smul, shiftT_eq_add_smul, smul_add, ← mul_smul,
    mul_div_cancel₀ _ size_pos.ne']; rfl

lemma unframe (z A) : rotM z * frame (rotM z) A * (rotM z)ᵀ = A := by
  have e : rotM z * (rotM z)ᵀ = 1 := by
    rw [transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero]
  rw [frame, ← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one]

lemma screw (h : x ∈ Keel.reach) (u : srad x ≤ 5) (j) (hj : IntK j) :
    Keel.core (Keel.screw j x) =
      rotM (j * Keel.angle) * Keel.core x * (rotM (j * Keel.angle))ᵀ := by
  have r : srad (Keel.screw j x) = srad x := by rw [Keel.screw, srad_shiftT, srad_rot]
  have k : Keel.screw j x ∈ Keel.reach :=
    ⟨by rw [r]; exact h.1, by rw [r]; exact h.2⟩
  have w : wrap (macroAt (Keel.screw j x)) = wrap (macroAt x) := by
    rw [wrap, radius, r, ← radius]; rfl
  change view (macroAt (Keel.screw j x)) =
      rotM (j * Voice.chart.angle) * view (macroAt x) * (rotM (j * Voice.chart.angle))ᵀ
  rw [view, w, move_data k (r.le.trans u) .self, macro_screw, view, move_data h u .self,
    ← compact_screw (here h u) j hj, Matrix.mul_smul, Matrix.smul_mul, unframe]

end Vista

/-! # Real vacuum in place -/

namespace Slices

open Porch
open Filter

lemma breeze : Breeze clocks := by
  refine ⟨clocks_good, clocks_tiny, ?_⟩
  have p := Nominal.dry.slack_lt (ε := (1/10)^1000) (by positivity)
  change seed.slack ≤ _
  simpa [map_ofNat] using p.le

lemma solid (h : x ∈ Aria.realm) : Solid clocks x (seed.g x) := by
  have d := Nominal.poised.ann x h 0 (by decide) Fin.elim0
  refine ⟨breeze.bank le_rfl h, ?_, fun i j => (d i j).trans ?_⟩
  · rw [Matrix.IsSymm, Seed.g, evenM, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_transpose, add_comm]
  · exact pow_le_pow_of_le_one clocks_good.slack_pos.le
      (by karith [clocks_good.slack_le]) (by decide)

/-- Sliced all the way through the halo. Thus can infer
sliced in a neighborhood (`Surface.halo`). -/
lemma sober : Ev (∀ y ∈ haul.DomR (-1/4), Sliced (haul.g y) ∧ (haul.g y).det ≠ 0) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun h => ?_
  obtain ⟨x, p, ⟨w⟩⟩ := Forecast.on_spot imprint h
  exact duly (solid p) (w.plate.gFocus.reads w.spot.reads) (.of_forall (Forecast.even_symm _))

end Slices

namespace Surface

open Filter
open scoped Topology

lemma lane : Ev (∀ y, m * Outer.sill ≤ rad (sp y) → rad (sp y) ≤ Real.pi/2 →
    y ∈ haul.LaneR 1) :=
  timings.mono (fun e _ l r => ⟨by rw [e, show (10:ℝ)+1 = 11 by karith]; exact l, r⟩)

lemma period : Ev (∀ x, Outer.g (x + tx Outer.period 0) = Outer.g x) :=
  hauled.filed.mono (fun g => periodic g)

lemma smooth : Ev (ContDiff ℝ ∞ Outer.g) :=
  hauled.filed.mono (fun g => surface g)

lemma solution [Canvas.API] [WAction.Theory] : Ev (∀ x,
    m * Outer.sill ≤ rad (sp x) → rad (sp x) ≤ Real.pi/2 →
    Canvas.Solution 1 ∞ Outer.g x) := by
  filter_upwards [hauled.filed, fixed, Slices.sober, lane] with _ g h s a x l r
  exact result g h s (a _ l r)

end Surface

/-!
# Accepting the matched exterior
-/

namespace Vista

lemma draw (x) : DrawsAt Keel.g Outer.g x := by
  change DrawsAt forged.g haul.g x
  simpa only [Archive.dt_zero, add_zero] using (imprint.plate.gFocus (x := x)).draw

/-- Changing to physical away from wall and origin. -/
lemma factor {t} (p : 0 < srad x) (q : srad x < K.pi/2) :
    Focus x (Archive.dt t) (fun z => (wrap z)⁻¹)
      (fun z => (Canvas.factor 1 z ^ 2)⁻¹) := by
  simp only [Canvas.factor, one_mul]
  exact ((omegaFocus p).pow 2).inv (pow_ne_zero _
    (K.cos_pos_of_abs_lt_pi_div_two ((abs_of_pos p).symm ▸ q)).ne')

lemma physical (p : 0 < srad x) (q : srad x < K.pi/2) :
    DrawsAt view (Canvas.phys 1 Outer.g) x :=
  have a := (factor (t := 0) p q).draw
  .smul (by simpa only [Archive.dt_zero, add_zero] using a) (draw x)

lemma core (h : x ∈ Keel.reach) : DrawsAt Keel.core Outer.core x := by
  have p : 0 < srad (macroAt x) := by karith [low h, size_pos*gap_pos, size_pos]
  exact (physical p ((small h).trans_lt (by karith [pi_l]))).comp
    (.smul (.const reads_size) .id)

end Vista

theorem keystone [WAction.Theory] [Canvas.API] : OuterBeforeAPI where
  mass := Salvage.mass
  closes := Salvage.range.mono (fun h => h.1)
  short_range := Salvage.range.mono (fun h => h.2)
  period := Surface.period
  smooth := Surface.smooth
  solution := Surface.solution
  short := Salvage.short
  angle := Salvage.angle
  beats := Salvage.beats
  seat := Salvage.seat
  yaw := Salvage.yaw
  frugal := Salvage.frugal
  models := modelsOn_of_drawsAt (fun x _ => Vista.draw x)
  tame := tameZ_of_drawsAt (fun x _ => Vista.draw x)
  core_models := modelsOn_of_drawsAt (fun _ => Vista.core)
  core_tame := tameZ_of_drawsAt (fun _ => Vista.core)
  screw := fun _ => Vista.screw
  hol := fun _ => Vista.hol
  near := fun _ h _ => Vista.near h

/-!
# Clearing the rink: optical equation
-/

namespace Rink
open Porch
variable {z : TS K}

lemma widen (h : z ∈ forged.Rink 1) : z ∈ forged.Rink (-1) := by
  -- Reuse the aperture inclusions, via a realization.
  have a : Archive.Lens forged haul (-1) (-1) := ⟨imprint, Reads.one.neg⟩
  obtain ⟨_, r, s⟩ := a.lift_rink le_rfl (by karith : (-1:K) < 1) h
  exact a.rink le_rfl le_rfl (imprint.shot r) s

lemma domain (h : z ∈ forged.Rink (-1)) : forged.seat z ∈ Aria.realm := by
  have f : FieldOfView forged (-1) := ⟨imprint.good, le_rfl, by karith⟩
  exact f.lane h.2

lemma opt (h : z ∈ forged.Rink 1) : forged.opt z = 0 :=
  Nominal.opt (widen h).1 (domain (widen h))

lemma prism : Prism forged.toBooth forged.a (-1) (fleck forged.toTicks) :=
  have e : seed.slack ^ 10 ≤ fleck forged.toTicks :=
    pow_le_pow_of_le_one clocks_good.slack_pos.le
      (by karith [clocks_good.slack_le]) (by decide)
  ⟨fun y a => (Nominal.prism.boost y a).trans e,
    fun z a => (Nominal.prism.time z a).trans e,
    fun z a i => (Nominal.prism.space z a i).trans e,
    fun z a i => (Nominal.prism.mom z a i).trans e⟩

lemma regular (h : z ∈ forged.Rink (-1)) : Archive.Regular forged z :=
  have a := Airborne.from_band (b := forged.toBooth) Slices.breeze le_rfl prism h.1
  have d := a.safe (Slices.solid (domain h)).close
  ⟨rink_mom le_rfl h, d.det.ne_zero, d.upper.ne_zero, d.cos.ne_zero⟩

/-- The optical equation through the final lane at rink width,
for the delivered representative. The archive renderer
lifts even arbitrarily large real inputs through the periods.
On the K end the rink at wider aperture passes the denominator
checks (above); this margin suffices to use the equation. -/
lemma raw : Ev (∀ y ∈ rinkR haul 1, haul.optR y = 0) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun h => ?_
  have a : Archive.Lens forged haul 1 1 := ⟨imprint, Reads.one⟩
  obtain ⟨_, _, _, p, b⟩ := a.back_rink (by karith) (by karith : (-1:K) < 1) h
  have f := regular b
  have e {c : K} {q : Hy ℝ} (r : Reads c q) (v : c ≠ 0) : Ev (q ≠ 0) :=
    (r.abs.ev_pos (abs_pos.mpr v)).mono (fun t => abs_pos.mp t)
  filter_upwards [e p.metric.det f.metric, e (p.metric.inv_mat f.metric 0 0) f.inv,
    e (p.cos f.mom) f.cos, fixed, h] with _ m i c t d
  exact t.opt _ d.1 d.2 ⟨m, i, c⟩

end Rink

/-!
# Optical donor: delivery
-/

open Donor

lemma legible : Ev (Good Donor.raw) := by
  filter_upwards [hauled.filed, timings, Rink.raw] with _ g e k
  exact {
    ticks := g.ticks
    mass := rfl
    period := rfl
    rate := rfl
    spin := rfl
    beats := rfl
    short := rfl
    angle := rfl
    scale := congrArg Ticks.scale e
    size := congrArg Ticks.m e
    gap := congrArg Ticks.gap e
    boost := g.boost.smooth
    freq := g.freq.smooth
    repeat_freq := Legible.freq g
    clean_A := Legible.full (b := haul.toTicks) g.face
    clean_Q := Legible.cleaned (b := haul.toTicks) g.loft
    normal := fun _ => Legible.normal g.loft.smooth
    kl := fun z h l => k z ⟨h, l⟩ }

lemma donor_A (z : TS K) (h : z ∈ cone) : DrawsAt forged.a haul.aR z := by
  simpa only [dp_zero, add_zero] using (imprint.strip.focus_a (x := z) (ne_of_lt h)).draw

lemma donor_Q (z : TS K) (h : z ∈ cone) : DrawsAt forged.hi haul.hiR z := by
  simpa only [dp_zero, add_zero] using (imprint.strip.focus_hi (x := z) (ne_of_lt h)).draw

theorem donor_ok : Donor.OK := by
  constructor
  · exact legible
  case tame_A => exact tameZ_of_drawsAt donor_A
  case tame_Q => exact tameZ_of_drawsAt donor_Q
  all_goals rewrite [← Nominal.pact]
  · exact imprint.ticks
  · exact imprint.boost
  · exact imprint.freq
  · exact modelsOn_of_drawsAt donor_A
  · exact modelsOn_of_drawsAt donor_Q
  · rfl
  · rfl
  · rfl
  · exact fun _ h l => Rink.opt ⟨h, l⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Tune.outer
  SmoothBranching.ADS.Ext.G.Tune.keel SmoothBranching.ADS.Ext.G.Tune.donor

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Tune.keystone

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Tune.donor_ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune

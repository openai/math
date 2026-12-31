module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Cargo.RedInput
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Red
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.RedModel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureSmoothTopology
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Placing the adapted patch

* Choosing scales
* A top of slab that works through the parameter variation, with a
  test for outflow there
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Redshift

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ContDiff
open Filter Set Topology AP AP.Gauge Edge

/-! ## Scales for redshift

We select a scale h at which to start adapted time (up to a correction
for the parameter-dependence of the mass). We let h tend to zero much
slower than the old length: i.e. ε ≪ h ≪ 1. But we must retain smallness
of the incoming datum after an h²-rescaling; in particular h cannot
be chosen independently of the cargo. We implement "much" with an
iterated limit.

Just after the first pulse, varying its amplitude tunes 2m through a
window of order h. This is so that after redshift until the final
adapted time (1), the edge will have O(1)-scale variation. We cannot,
however, vary the corresponding ordinary final time with the parameter.
So choose the final time using a high estimate for the mass. In
particular the starting value of V will be bounded above by h. -/

@[expose] public section
open SmoothBranching SmoothBranching.Future.Extensions

/-- Specifications of the experiment: class of cargo, reference
mass, and size parameter for the final variation. -/
structure Design where
  B : Set Cargo
  m : ℝ
  η : ℝ
  hm : m ∈ Red.masses
  hη : η ∈ Ioc 0 0.00001

structure Scale (D : Design) where
  c : Cargo
  h : ℝ

variable {D : Design}

structure Scale.Ready (i : Scale D) (k : ℕ) : Prop where
  small : i.h ∈ Ioo 0 0.01
  mem : i.c ∈ D.B
  good : i.c.Good k
  composed : i.c.Composed
  quiet : i.c.Quiet D.m

/-- How the scales degenerate. In particular, old length is much
smaller than h, but the old data on a strip of width h still scale
well. -/
structure Approach (k : ℕ) (l : Filter (Scale D)) : Prop where
  ready : ∀ᶠ i in l, i.Ready k
  h : Tendsto Scale.h l (𝓝 0)
  old_ratio : Tendsto (fun i => i.c.ε / i.h) l (𝓝 0)
  depth {n} : rad n = 1 →
    TendsCAt k l (fun i => i.c.depth D.m i.h) (fun _ => 0) n
  scaled {z : ℝ × Q} : z.2 ≠ 0 →
    TendsCAt k l (fun i => i.c.scaled D.m i.h) (fun _ => 0) z

variable {k : ℕ}

lemma neBot_curry {I J : Type} {l : Filter I} {m : Filter J} [l.NeBot] [m.NeBot] :
    (l.curry m).NeBot := by
  constructor
  intro e
  have h : ∀ᶠ _ in l.curry m, False := by simp [e]
  exact (eventually_curry_iff.mp h).exists.choose_spec.exists.choose_spec

private lemma push_tends {E F I J : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter I} {j : I → J} {f : J → E → F} {g : E → F} {x : E}
    (h : TendsCAt k l (fun i => f (j i)) g x) :
    TendsCAt k (map j l) f g x := by
  refine ⟨h.contDiffAt, fun hn hfin => ?_, fun n hn => ?_⟩
  · rw [← map_id (f := 𝓝 x), prod_map_map_eq]
    exact eventually_map.mpr (h.eventually_contDiffAt hn hfin)
  · rw [← map_id (f := 𝓝 x), prod_map_map_eq]
    exact tendsto_map'_iff.mpr (h.tendsto_jet n hn)

theorem exists_approach (h : Cargo.Supply D.B k D.m) :
    ∃ l : Filter (Scale D), l.NeBot ∧ Approach k l := by
  obtain ⟨x, hx, he, ⟨d, hd⟩, hs⟩ := h
  let q (j : ℕ) := (j : ℝ) + 1
  let s (a : ℕ × ℕ) : Scale D := ⟨x a.2, (x a.2).ε * q a.1⟩
  let l : Filter (ℕ × ℕ) := atTop.curry atTop
  have : l.NeBot := neBot_curry
  have hi : Tendsto Prod.snd l atTop := tendsto_snd.mono_left curry_le_prod
  have hj : Tendsto Prod.fst l atTop := tendsto_fst.mono_left curry_le_prod
  have hh : Tendsto (fun a => (s a).h) l (𝓝 0) := by
    refine tendsto_const_nhds.curry_nhds (Eventually.of_forall fun j => ?_)
    simpa only [zero_mul] using he.mul_const (q j)
  have hq : Tendsto (fun a => 1 / q a.1) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hj
  refine ⟨map s l, inferInstance, ?_, tendsto_map'_iff.mpr hh, ?_, ?_, ?_⟩
  · apply eventually_map.mpr
    filter_upwards [hi.eventually hx,
      hh.eventually (gt_mem_nhds (show (0 : ℝ) < 0.01 by norm_num))]
        with a ha hb
    exact ⟨⟨mul_pos ha.2.1.pos (by unfold q; positivity), hb⟩, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2⟩
  · refine tendsto_map'_iff.mpr (hq.congr' ?_)
    filter_upwards [hi.eventually hx] with a ha
    exact (by rw [← div_div, div_self ha.2.1.pos.ne'] :
      (x a.2).ε / ((x a.2).ε * q a.1) = 1 / q a.1).symm
  · intro n hn
    refine push_tends ((((hd n hn).reindex hi).mul (tendsCAt_const hq)).congr
      (Eventually.of_forall ?_) (Eventually.of_forall fun _ => mul_zero _))
    intro z
    exact (mul_one_div ..).trans (div_div ..)
  · intro z hz
    have op : IsOpen {z : ℝ × Q | z.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    refine push_tends (TendsCOn.curry op (fun _ _ => tendsCAt_fixed (c := 0))
      (Eventually.of_forall ?_) z hz)
    intro j y hy
    have harg : TendsCAt k (atTop (α := ℕ)) (fun _ z => (q j * z.1, z.2))
        (fun z => (q j * z.1, z.2)) y :=
      (tendsCAt_fixed.mul tendsCAt_fst).prodMk tendsCAt_snd
    refine ((tendsCAt_fixed (c := (q j : ℂ) ^ 2)).mul
      (harg.andThen (hs _ hy))).congr (.of_forall ?_) (.of_forall fun _ => mul_zero _)
    rintro ⟨i, z⟩
    simp only [s, Cargo.scaled, mul_assoc, Complex.ofReal_mul, mul_pow]
    exact mul_left_comm ..

/-- A slightly enlarged parameter set, for composing limits. -/
def K : Set Param := Icc (-3) 3 ×ˢ Metric.closedBall 0 2

lemma compact_K : IsCompact K :=
  isCompact_Icc.prod (isCompact_closedBall ..)

lemma params_interior : params ⊆ interior K := by
  intro z hz
  rw [K, interior_prod_eq, interior_Icc]
  exact ⟨⟨lt_of_lt_of_le (by norm_num) hz.1.1,
    hz.1.2.trans_lt (by norm_num)⟩,
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds_of_mem
      (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hz.2))⟩

lemma zero_mem_K : (0 : Param) ∈ K :=
  ⟨⟨by change (-3 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 3; norm_num⟩,
    Metric.mem_closedBall_self (by norm_num)⟩

namespace Design
variable (D)

lemma pos : 0 < D.m := lt_of_lt_of_le (by norm_num) D.hm.1

def ref : Patch := (D.m, 0)

def β (z : Param) := D.η * z.1
def target (z) := Red.initial D.m (D.β z)

lemma target_cd {k : ℕ∞ω} (z) : ContDiffAt ℝ k D.target z :=
  contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)

lemma beta_near {z} (hz : z ∈ K) :
    ∀ᶠ y in 𝓝 z, D.β y ∈ Red.params := by
  have h : |D.β z| < 0.001 := by
    rw [β, abs_mul, abs_of_pos D.hη.1]
    exact (mul_le_mul D.hη.2 (abs_le.mpr hz.1) (abs_nonneg _) (by norm_num)).trans_lt
      (by norm_num)
  have c : ContinuousAt D.β z := continuousAt_const.mul continuousAt_fst
  exact (c.abs.eventually (gt_mem_nhds h)).mono fun _ hy => abs_le.mp (le_of_lt hy)

lemma target_bound {z} (hz : z ∈ K) : |D.target z| < 0.02 := by
  have hm := D.hm.1
  have h1 := D.hm.2
  have h : |Red.first D.m 1 (2 * D.m - 2)| ≤ 0.002 * 2 := by
    rw [Red.first, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) ?_
      (Real.exp_pos _).le (by norm_num)
    calc
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr
        ((div_le_iff₀ (by linarith)).mpr (by linarith))
      _ ≤ _ := (Real.exp_bound_div_one_sub_of_interval
          (by norm_num) (by norm_num)).trans (by norm_num)
  exact (abs_add_le ..).trans_lt ((add_le_add h (abs_le.mpr (D.beta_near hz).self_of_nhds)).trans_lt
    (by norm_num))

end Design

namespace Scale
variable (i : Scale D)

/-- Affine amplitude giving a specified first-order offset
of the horizon radius from its reference value. -/
def amp (z : Param) := Real.sqrt D.m + i.h * (D.target z / (4 * Real.sqrt D.m))

def lo := D.m - 0.01 * i.h
def hi := D.m + 0.01 * i.h
def mass (z : Param) := i.c.ε + i.amp z ^ 2

def T := -(4 * i.hi * Real.log i.h)

def P (z : Param) : Patch := (i.mass z, rise (i.mass z) i.T 0)

def offset (z) := 2 * (i.mass z - D.m) / i.h
def ratio (z) := (i.P z).b / i.h

def slope := i.h * (D.η / (4 * Real.sqrt D.m))

lemma slope_pos (hp : 0 < i.h) : 0 < i.slope :=
  mul_pos hp (div_pos D.hη.1 (mul_pos (by norm_num) (Real.sqrt_pos.2 D.pos)))

lemma amp_eq (z) : i.amp z = i.amp 0 + i.slope * z.1 := by
  unfold amp slope Design.target Red.initial Design.β
  rw [Prod.fst_zero]
  ring

lemma amp_cd {k : ℕ∞ω} (z) : ContDiffAt ℝ k i.amp z :=
  contDiffAt_const.add (contDiffAt_const.mul ((D.target_cd z).div_const _))

lemma amp_affine (b : ℝ) (y) : i.amp (b, y) =
    i.amp (0, y) + b * (i.amp (1, y) - i.amp (0, y)) := by
  simp only [i.amp_eq (_, y)]
  ring

lemma patch_cd {k : ℕ∞ω} {z} (hm : 0 < i.mass z) :
    ContDiffAt ℝ k i.P z := by
  have d : ContDiffAt ℝ k i.mass z :=
    contDiffAt_const.add ((i.amp_cd z).pow _)
  exact d.prodMk (Patch.rise_cd _ d contDiffAt_const hm)

lemma offset_expand (z) (hp : 0 < i.h) :
    i.offset z =
      2 * (i.c.ε / i.h) + D.target z +
        i.h * (2 * (D.target z / (4 * Real.sqrt D.m)) ^ 2) := by
  let a := D.target z / (4 * Real.sqrt D.m)
  have he : D.target z = a * (4 * Real.sqrt D.m) :=
    (div_mul_cancel₀ _ (mul_pos (by norm_num) (Real.sqrt_pos.2 D.pos)).ne').symm
  change 2 * (i.c.ε + (Real.sqrt D.m + i.h * a) ^ 2 - D.m) / i.h =
    2 * (i.c.ε / i.h) + D.target z + i.h * (2 * a ^ 2)
  rw [he, add_sq, Real.sq_sqrt D.pos.le]
  field_simp
  ring

lemma mass_eq (z) (hp : 0 < i.h) :
    i.mass z = D.m + i.h * (0.5 * i.offset z) := by
  rw [offset]
  field_simp
  ring

lemma ratio_exp {z} (hp : 0 < i.h) (hm : 0 < i.mass z) :
    i.ratio z = Real.exp ((i.h * Real.log i.h) *
      ((0.01 - 0.5 * i.offset z) / i.mass z)) := by
  have hg : i.h * (0.01 - 0.5 * i.offset z) = i.hi - i.mass z := by
    rw [i.mass_eq z hp, hi]; ring
  change Real.exp ((0 - i.T) / (4 * i.mass z)) / i.h = _
  rw [div_eq_iff hp.ne']
  conv_rhs => rhs; rw [← Real.exp_log hp]
  rw [← Real.exp_add, T]
  congr 1
  rw [mul_comm i.h (Real.log i.h), mul_assoc _ i.h, ← mul_div_assoc i.h, hg]
  field_simp
  ring

end Scale

namespace Approach
open SmoothBranching.Extensions
variable {l : Filter (Scale D)} (H : Approach k l) {n : ℕ∞ω}
include H

lemma slope : Tendsto Scale.slope l (𝓝 0) := by
  unfold Scale.slope
  simpa only [zero_mul] using H.h.mul_const (D.η / (4 * Real.sqrt D.m))

lemma amp (z) : Tendsto (fun i => i.amp z) l (𝓝 (Real.sqrt D.m)) := by
  unfold Scale.amp
  simpa only [zero_mul, add_zero] using
    (H.h.mul_const (D.target z / (4 * Real.sqrt D.m))).const_add (Real.sqrt D.m)

lemma epsilon : Tendsto (fun i => i.c.ε) l (𝓝 0) := by
  nth_rewrite 1 [← zero_mul (0 : ℝ)]
  exact (H.old_ratio.mul H.h).congr' (H.ready.mono fun _ hi => div_mul_cancel₀ _ hi.small.1.ne')

lemma offset (z) :
    TendsCAt n l Scale.offset D.target z := by
  have ht := D.target_cd (k := n) z
  have hp := (contDiffAt_const (c := (2 : ℝ))).mul
    ((ht.div_const (4 * Real.sqrt D.m)).pow 2)
  refine ((((tendsCAt_fixed (c := (2 : ℝ))).mul (tendsCAt_const H.old_ratio)).add
    ht.tendsCAt).add ((tendsCAt_const H.h).mul hp.tendsCAt)).congr ?_ (by simp)
  exact (tendsto_fst.eventually H.ready).mono fun _ hi =>
    (Scale.offset_expand _ _ hi.small.1).symm

lemma mass (z) :
    TendsCAt n l Scale.mass (fun _ => D.m) z := by
  refine ((tendsCAt_fixed (c := D.m)).add ((tendsCAt_const H.h).mul
    ((tendsCAt_fixed (c := (0.5 : ℝ))).mul (H.offset (n := n) z)))).congr ?_ (by simp)
  exact (tendsto_fst.eventually H.ready).mono fun _ hi =>
    (Scale.mass_eq _ _ hi.small.1).symm

lemma ratio (z) :
    TendsCAt n l Scale.ratio (fun _ => 1) z := by
  have hh : Tendsto (fun i => i.h * Real.log i.h) l (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp H.h
  have hm := H.mass (n := n) z
  have he := ((tendsCAt_fixed (c := (0.01 : ℝ))).sub
    ((tendsCAt_fixed (c := (0.5 : ℝ))).mul (H.offset z))).div hm D.pos.ne'
  refine (((tendsCAt_const hh).mul he).post Real.contDiff_exp.contDiffAt).congr ?_ (by simp)
  filter_upwards [tendsto_fst.eventually H.ready, hm.tendsto.eventually (lt_mem_nhds D.pos)]
    with _ hi hmi
  exact (Scale.ratio_exp _ hi.small.1 hmi).symm

lemma patch (z) :
    TendsCAt n l Scale.P (fun _ => D.ref) z := by
  refine (H.mass z).prodMk (((tendsCAt_const H.h).mul (H.ratio z)).congr
    (g := fun i y => (i.P y).b) ?_ (by simp))
  exact (tendsto_fst.eventually H.ready).mono fun _ hi =>
    mul_div_cancel₀ _ hi.small.1.ne'

end Approach

namespace Scale
variable (i : Scale D)

/-- Elementary bounds needed along the original slab. -/
structure Balanced (z) : Prop where
  small : i.h ∈ Ioo 0 0.01
  mass : i.mass z ∈ Icc i.lo i.hi
  low : 0.98 * i.h ≤ (i.P z).b

end Scale

lemma Approach.balanced {l : Filter (Scale D)} (H : Approach k l) :
    ∀ᶠ p in l ×ˢ 𝓝ˢ K, p.1.Balanced p.2 := by
  refine compact_K.mem_prod_nhdsSet_of_forall ?_
  intro z hz
  filter_upwards [tendsto_fst.eventually H.ready,
    (H.offset (n := 0) z).tendsto.abs.eventually (gt_mem_nhds (D.target_bound hz)),
    (H.ratio (n := 0) z).tendsto.eventually (lt_mem_nhds (show (0.98 : ℝ) < 1 by norm_num))]
    with ⟨i, y⟩ hi ho hr
  have hp : 0 < i.h := hi.small.1
  refine ⟨hi.small, ?_, ((lt_div_iff₀ hp).mp hr).le⟩
  obtain ⟨h₁, h₂⟩ : -0.02 < i.offset y ∧ i.offset y < 0.02 := abs_lt.mp ho
  change i.mass y ∈ _
  rw [i.mass_eq y hp, Scale.lo, Scale.hi]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁.le hp.le]
  · linarith only [mul_le_mul_of_nonneg_left h₂.le hp.le]

end

/-! ## The top of the quiet slab

To perturb back from the ideal solution at each scale, we need a
domain in ordinary coordinates independent of the varying parameter.
Its top (maximum w) must be strictly outflowing, *including* at early
times where its radius and speed relative to the horizon are of
order h.

Write R=2lo−α Vhi with a low estimate for the mass but using a high
estimate in Vhi. This keeps x of the top comfortably within the adapted
patch, away from x=3. And the two estimates err exactly in the favorable
direction: the top radius decreases no faster than a constant-x line
through it, so sign-level speed control in the adapted chart suffices. -/

@[expose] public section
open AP.Gauge

variable {D : Design}

namespace Patch
variable {P : Patch}

structure Sound (P : Patch) : Prop where
  m : P.m ∈ Icc 0.998 1.001
  b : P.b ∈ Icc 0 0.01

lemma Sound.ok (h : P.Sound) : P.Ok :=
  ⟨lt_of_lt_of_le (by norm_num) h.m.1,
    sub_pos.mpr (h.b.2.trans_lt (by norm_num))⟩

lemma Sound.V (h : P.Sound) {t} (ht : t ∈ Icc 0 (1.02 + 0.01)) :
    P.V t ∈ Icc 0 (1.02 + 0.01) := by
  refine ⟨add_nonneg h.b.1 (mul_nonneg h.ok.d.le ht.1), ?_⟩
  have := mul_le_mul_of_nonneg_left ht.2 h.ok.d.le
  unfold Patch.V
  unfold Patch.d at *
  linarith only [this, h.b.1]

lemma Sound.radius_more (h : P.Sound) {t} (ht : t ∈ Icc 0 (1.02 + 0.01)) {x} (hx : 1.7 ≤ x) :
    0 < P.radius t x := by
  obtain ⟨hv0, hv⟩ := h.V ht
  unfold Patch.radius
  linarith only [mul_le_mul_of_nonneg_left hx hv0, h.m.1, hv]

lemma Sound.radius (h : P.Sound) {t} (ht : t ∈ Icc 0 1.02) {x} (hx : 1.8 ≤ x) :
    0 < P.radius t x :=
  h.radius_more ⟨ht.1, ht.2.trans (by norm_num)⟩ (le_trans (by norm_num) hx)

/-- Point lies below the limit of coverage in the central region. -/
structure Covered (P : Patch) (T : ℝ) (p : Pt) : Prop where
  time : (P.clock T).T p.v ∈ Ico 0 1.02
  depth : p.w < (P.radius ((P.clock T).T p.v) 1.8)⁻¹

lemma Covered.x (h : P.Sound) {T p} (hp : P.Covered T p) (hw : 0 < p.w) :
    1.8 < (P.clock T).old p := by
  rw [← (h.ok.radius_mono T p.v).lt_iff_lt, h.ok.radius_old]
  exact (lt_inv_comm₀ (h.radius (Ico_subset_Icc_self hp.time) le_rfl) hw).mpr hp.depth

lemma covered_end (h : P.Sound) (T) {w : ℝ} (hw : w < 1) (u) :
    P.Covered T ((T, w), u) := by
  refine ⟨?_, ?_⟩
  · change (P.clock T).T T ∈ _
    rw [h.ok.clock_end]; constructor <;> norm_num
  · change w < (P.radius ((P.clock T).T T) _)⁻¹
    rw [h.ok.clock_end, radius, V_one]
    exact hw.trans ((one_lt_inv₀ (by linarith only [h.m.1])).mpr (by linarith only [h.m.2]))

end Patch

lemma Design.sound (D : Design) : D.ref.Sound :=
  ⟨⟨le_trans (by norm_num) D.hm.1, D.hm.2.trans (by norm_num)⟩, le_rfl,
    show (0 : ℝ) ≤ 0.01 by norm_num⟩

namespace Scale
variable (i : Scale D)

def α := 2 * i.lo - 0.9⁻¹
def R (v) := 2 * i.lo - i.α * rise i.hi i.T v
def top (v) := (i.R v)⁻¹

def slab : Box := ⟨0, i.T, 0, i.top⟩
def margin := 0.001 * i.h

def clock (z) := (i.P z).clock i.T
def radius (z v) := (i.P z).radius ((i.clock z).T v)

lemma top_end : i.top i.T = 0.9 := by
  rw [top, R, rise_end, mul_one, α, sub_sub_cancel, inv_inv]

lemma clock_zero (z) : (i.clock z).T 0 = 0 :=
  (i.P z).clock_zero rfl

lemma b_pos (z) : 0 < (i.P z).b := rise_pos ..

namespace Balanced
variable {i} {z} (h : i.Balanced z)
include h

lemma hp : 0 < i.h := h.small.1
lemma margin : 0 < i.margin := mul_pos (by norm_num) h.hp

lemma lo : 0.998 ≤ i.lo := by
  unfold Scale.lo
  linarith only [h.small.2, D.hm.1]

lemma hi : i.hi ≤ 1.001 := by
  unfold Scale.hi
  linarith only [h.small.2, D.hm.2]

lemma m_lo : 0.998 ≤ i.mass z := h.lo.trans h.mass.1

lemma m_pos : 0 < i.mass z := lt_of_lt_of_le (by norm_num) h.m_lo

lemma hi_pos : 0 < i.hi := h.m_pos.trans_le h.mass.2

lemma α : i.α ∈ Icc 0.8 0.9 := by
  unfold Scale.α
  have := h.mass.1.trans (h.mass.2.trans h.hi)
  constructor <;> linarith only [this, h.lo]

lemma T : 0 < i.T :=
  neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos (by norm_num) h.hi_pos)
    (Real.log_neg h.hp (h.small.2.trans (by norm_num))))

lemma hi_start : rise i.hi i.T 0 = i.h := by
  rw [rise, Scale.T, zero_sub, neg_neg,
    mul_div_cancel_left₀ _ (mul_pos (by norm_num) h.hi_pos).ne', Real.exp_log h.hp]

lemma rise_le_hi {v} (hv : v ≤ i.T) :
    rise (i.mass z) i.T v ≤ rise i.hi i.T v := by
  refine Real.exp_le_exp.mpr ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_left (inv_anti₀
    (mul_pos (by norm_num) h.m_pos)
    (mul_le_mul_of_nonneg_left h.mass.2 (by norm_num))) (sub_nonpos.mpr hv)

lemma b_hi : (i.P z).b ≤ i.h := (h.rise_le_hi h.T.le).trans_eq h.hi_start

lemma sound : (i.P z).Sound :=
  ⟨⟨h.m_lo, h.mass.2.trans h.hi⟩, (i.b_pos z).le, h.b_hi.trans h.small.2.le⟩

lemma radius_eq (v x) :
    i.radius z v x = 2 * i.mass z - rise (i.mass z) i.T v * (3 - x) := by
  rw [radius, clock, Patch.radius, h.sound.ok.V_clock]; rfl

lemma rise_ge {v : ℝ} (hv : 0 ≤ v) :
    0.98 * rise i.hi i.T v ≤ rise (i.mass z) i.T v := by
  have expand (m) : rise m i.T v =
      rise m i.T 0 * Real.exp (v / (4 * m)) := by
    rw [rise, rise, ← Real.exp_add, ← add_div, zero_sub, neg_add_eq_sub]
  rw [expand, expand (i.mass z), ← mul_assoc, h.hi_start]
  exact mul_le_mul h.low
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hv (mul_pos (by norm_num) h.m_pos)
      (mul_le_mul_of_nonneg_left h.mass.2 (by norm_num))))
    (Real.exp_pos _).le (rise_pos ..).le

lemma R_above {v : ℝ} (hv : 0 ≤ v) :
    i.radius z v 2 + 0.04 * i.h ≤ i.R v := by
  have h0 : i.h ≤ rise i.hi i.T v := by
    rw [← h.hi_start]
    exact (rise_mono h.hi_pos _).monotone hv
  have gap : i.mass z ≤ i.lo + 0.02 * i.h := by
    refine h.mass.2.trans ?_
    unfold Scale.lo Scale.hi; linarith
  rw [R, h.radius_eq]
  linarith only [gap, h0, h.rise_ge hv,
    mul_le_mul_of_nonneg_right h.α.2 (rise_pos i.hi i.T v).le]

lemma R_below {v} (hv : v ≤ i.T) :
    i.R v ≤ i.radius z v 2.2 := by
  rw [R, h.radius_eq]
  linarith only [h.mass.1, h.rise_le_hi hv,
    mul_le_mul_of_nonneg_right h.α.1 (rise_pos i.hi i.T v).le]

lemma α_nonneg : 0 ≤ i.α := le_trans (by norm_num) h.α.1

lemma R_upper (v) : i.R v ≤ 3 := by
  rw [R]
  linarith only [h.mass.1.trans (h.mass.2.trans h.hi),
    mul_nonneg h.α_nonneg (rise_pos i.hi i.T v).le]

lemma time {v} (hv : v ∈ Icc 0 i.T) :
    (i.clock z).T v ∈ Icc 0 1 := by
  have hm : Monotone (i.clock z).T := (h.sound.ok.time_mono _).monotone
  exact ⟨(i.clock_zero z).symm.trans_le (hm hv.1),
    (hm hv.2).trans_eq (h.sound.ok.clock_end _)⟩

lemma time_margin {v} (hv : v ∈ Icc 0 (i.T + i.margin)) :
    (i.clock z).T v ∈ Ico 0 1.02 := by
  refine ⟨(i.clock_zero z).symm.trans_le ((h.sound.ok.time_mono _).monotone hv.1), ?_⟩
  have hr : rise (i.mass z) i.T v ≤ Real.exp 0.001 := by
    refine Real.exp_le_exp.mpr ((div_le_iff₀ (mul_pos (by norm_num) h.m_pos)).mpr ?_)
    have ht : v ≤ i.T + 0.001 * i.h := hv.2
    linarith only [ht, h.small.2, h.m_lo]
  have he := hr.trans (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  refine (div_lt_iff₀ h.sound.ok.d).mpr ?_
  change rise (i.mass z) i.T v - (i.P z).b < 1.02 * (1 - (i.P z).b)
  linarith only [he, h.sound.b.2]

lemma covered_margin {p} (hp : p ∈ (i.slab.grow i.margin).set) :
    (i.P z).Covered i.T p := by
  have ht := h.time_margin hp.1
  refine ⟨ht, hp.2.1.2.trans_lt ?_⟩
  let r := i.radius z p.v 1.8
  have hr : 0 < r := h.sound.radius (Ico_subset_Icc_self ht) le_rfl
  have gap : r + 0.04 * i.h ≤ i.R p.v :=
    (add_le_add_left ((h.sound.ok.radius_mono _ _)
      (show (1.8 : ℝ) < 2 by norm_num)).le _).trans (h.R_above hp.1.1)
  have hle : r ≤ i.R p.v := by linarith only [gap, h.hp]
  have bound : r * i.R p.v ≤ 3 * 3 :=
    mul_le_mul (hle.trans (h.R_upper _)) (h.R_upper _) (hr.le.trans hle) (by norm_num)
  change (i.R p.v)⁻¹ + (0.001 * i.h) < r⁻¹
  rw [← lt_sub_iff_add_lt', inv_sub_inv hr.ne' (hr.trans_le hle).ne',
    lt_div_iff₀ (mul_pos hr (hr.trans_le hle))]
  linarith only [mul_le_mul_of_nonneg_left bound h.hp.le, gap, h.hp]

lemma covered {p} (hp : p ∈ i.slab.set) :
    (i.P z).Covered i.T p :=
  h.covered_margin ⟨⟨hp.1.1, hp.1.2.trans (le_add_of_nonneg_right h.margin.le)⟩,
    ⟨hp.2.1.1, hp.2.1.2.trans (le_add_of_nonneg_right h.margin.le)⟩, hp.2.2⟩

lemma R_pos {v} (hv : v ≤ i.T) : 1 < i.R v := by
  have hr : rise i.hi i.T v ≤ 1 :=
    ((rise_mono h.hi_pos _).monotone hv).trans_eq (rise_end ..)
  rw [R]
  have := mul_le_mul_of_nonneg_left hr h.α_nonneg
  linarith only [this, h.lo, h.α.2]

lemma top_pos {v} (hv : v ≤ i.T) : 0 < i.top v :=
  inv_pos.mpr (zero_lt_one.trans (h.R_pos hv))

lemma top_small {v} (hv : v ≤ i.T) : i.top v < 1 :=
  inv_lt_one_of_one_lt₀ (h.R_pos hv)

lemma slab : i.slab.Good := by
  refine ⟨h.T, fun _ hv => h.top_pos hv.2,
    fun _ _ => Eventually.of_forall fun _ => contDiffAt_const, fun v hv => ?_⟩
  have hr : ContDiffAt ℝ ω i.R v :=
    contDiffAt_const.sub (contDiffAt_const.mul
      (Patch.rise_cd _ contDiffAt_const contDiffAt_id h.hi_pos))
  have ht := hr.inv (zero_lt_one.trans (h.R_pos hv.2)).ne'
  exact (ht.eventually (by decide)).mono fun _ hcd => hcd.of_le le_top

variable {p : Pt} (hv : p.v ∈ Icc 0 i.T) (hw : p.w = i.top p.v)
include hv hw

lemma x_top : (i.clock z).old p ∈ Icc 2 2.2 := by
  have hm : StrictMono (i.radius z p.v) := h.sound.ok.radius_mono ..
  have he : i.radius z p.v ((i.clock z).old p) = i.R p.v := by
    rw [radius, clock, h.sound.ok.radius_old, hw, top, inv_inv]
  rw [mem_Icc, ← hm.le_iff_le, ← hm.le_iff_le (a := (i.clock z).old p), he]
  exact ⟨by linarith only [h.R_above hv.1, h.hp], h.R_below hv.2⟩

/-- Outflow on the top for ordinary slab coordinates, by outflow
in adapted coordinates. -/
lemma top_speed (s : State)
    (hg : s.Good ((i.clock z).old p)⁻¹ (i.P z).lapse)
    (hs : 0 < s.speed ((i.clock z).old p)⁻¹ (i.P z).lapse) :
    deriv i.top p.v < (((i.clock z).slot p).act s).speed p.w 1 := by
  let g := (i.clock z).slot p
  have hvld : g.Valid := (h.sound.ok.regular _ (hw.symm ▸ h.top_pos hv.2)
    (lt_of_lt_of_le (by norm_num) (h.x_top hv hw).1)).valid
  have hr : g.r = i.R p.v := by change p.w⁻¹ = _; rw [hw, top, inv_inv]
  let drop := (i.α * rise i.hi i.T p.v) / (4 * i.hi)
  -- The top radius drops no faster than a constant-x line through it.
  have bound : g.da + g.db * g.x ≤ -drop := by
    calc
      _ = -((2 * i.mass z - g.r) / (4 * i.mass z)) := by
        have he : 2 * i.mass z - rise (i.mass z) i.T p.v * (3 - g.x) = g.r := by
          rw [← h.radius_eq]
          exact h.sound.ok.radius_old ..
        rw [← he]
        let V := rise (i.mass z) i.T p.v
        change -(3 * (V / (4 * i.mass z))) + V / (4 * i.mass z) * g.x =
          -((2 * i.mass z - (2 * i.mass z - V * (3 - g.x))) / (4 * i.mass z))
        ring
      _ ≤ -drop := by
        rw [hr, R, neg_le_neg_iff]
        exact div_le_div₀
          (by linarith only [h.mass.1, mul_nonneg h.α_nonneg (rise_pos i.hi i.T p.v).le])
          (by linarith only [h.mass.1]) (mul_pos (by norm_num) h.m_pos)
          (mul_le_mul_of_nonneg_left h.mass.2 (by norm_num))
  have hd : HasDerivAt i.R (-drop) p.v := by
    unfold drop
    rw [mul_div_assoc]
    exact ((rise_deriv ..).const_mul _).const_sub _
  have dt : deriv i.top p.v = drop / g.r ^ 2 := by
    rw [hr]
    simpa only [neg_neg] using! (hd.fun_inv
      (zero_lt_one.trans (h.R_pos hv.2)).ne').deriv
  have hl : g.lapse (i.P z).lapse = 1 := congrFun (h.sound.ok.lapse_one _) p
  have lower : -(g.r ^ 2) * (g.act s).speed g.r⁻¹ (g.lapse (i.P z).lapse) < -drop := by
    rw [hvld.state_speed hg]
    exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (mul_pos hvld.b hvld.τ)
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hvld.x 2)) hs))).trans_le bound
  rw [neg_mul, neg_lt_neg_iff, hl, show g.r⁻¹ = p.w from inv_inv _, mul_comm] at lower
  rw [dt]
  exact (div_lt_iff₀ (pow_pos hvld.r 2)).mpr lower

end Balanced
end Scale
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Redshift

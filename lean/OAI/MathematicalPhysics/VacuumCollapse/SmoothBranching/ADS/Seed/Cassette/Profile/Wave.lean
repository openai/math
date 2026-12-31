module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Word

/-!
# Polarized shear emitters

This is the waveform/moment step of ADS (Black hole formation with a complete exterior...),
aseed subsection on prescribing mass losses and angular momentum, using the same mechanism
with our own choices of loops suited also to impulsive mass profiles. Also includes our
angular algebra for the polarization fields.

* `Yarn` etc.: elementary algebra of smooth functions (also for use with the equations).
* `Tune.loop`: nine-component smooth wave shape U(s), supported in [-1/4,1/4].
  Smooth in tuning parameters d (desired energy drop), B (skew), admissible near 1/2,0.
* `Tune.area_loop`: integral of U is zero. Also, for admissible parameters,
  * `Tune.energy`: derivative covariance ∫ U'⊗U' = 4d I;
  * `Tune.first`: and its first moment vanishes;
  * `Tune.skew`: ∫ U⊗U' = B.
* Compact primitives: `lift` of U; `knot` of U⊗U'−B ρ;
  `satin` *double* primitive of U'⊗U'−4d I ρ. Here ρ is a fixed even bump of area 1.
* `facet` polarization fields on sphere, symmetric-tracefree angular projections
  of the nine spatial unit matrices (we work with a redundant set instead of a basis
  of spatial STF matrices). `contract_sum`: sum of squares 2 at every angle.
  `drag_moment`: contracting the quadratic focusing operator on these fields
  with B of a special form (skew across first spatial indices, identity across second)
  one can obtain prescribed pure rotation 1-forms.
* Also `beacon`, a precursor polarization. `beacon_c`: its angular divergence
  gives (−2 times) a rotation, pointwise at the equator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped RealArith
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff
open scoped FastInstances

/-! ## Algebra of smooth functions -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def smooth (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Subalgebra ℝ (E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' hf hg := by
    simp only [mem_ofPred] at *; exact ContDiff.mul hf hg
  add_mem' hf hg := by
    simp only [mem_ofPred] at *; exact ContDiff.add hf hg
  algebraMap_mem' c := (contDiff_const : ContDiff ℝ ∞ (fun _ : E => c))

def Yarn (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ↥(smooth E)

instance : CommRing (Yarn E) := inferInstanceAs (CommRing ↥(smooth E))
instance : Algebra ℝ (Yarn E) := inferInstanceAs (Algebra ℝ ↥(smooth E))

def Yarn.fn (f : Yarn E) : E → ℝ := f.val

def atY (x : E) : Yarn E →ₐ[ℝ] ℝ where
  toFun f := f.fn x
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma Yarn.cd (f : Yarn E) : ContDiff ℝ ∞ f.fn := f.property
lemma Yarn.diff (f : Yarn E) (x) : DifferentiableAt ℝ f.fn x :=
  f.cd.differentiable (by simp) _
lemma Yarn.ext {f g : Yarn E} (h : ∀ x, atY x f = atY x g) : f = g := Subtype.ext (funext h)

def Yarn.of {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : Yarn E := ⟨f, hf⟩

def along {v : E → E} (hv : ContDiff ℝ ∞ v) (f : Yarn E) : Yarn E :=
  .of ((f.cd.fderiv_right le_rfl).clm_apply hv)

def strand {v : E → E} (hv : ContDiff ℝ ∞ v) : Yarn E →ₗ[ℝ] Yarn E where
  toFun := along hv
  map_add' f g := Yarn.ext fun _ => DFunLike.congr_fun (fderiv_add (f.diff _) (g.diff _)) _
  map_smul' _ f := Yarn.ext fun _ => DFunLike.congr_fun (fderiv_const_smul (f.diff _) _) _

lemma strand_mul {v : E → E} (hv : ContDiff ℝ ∞ v) (f g) :
    strand hv (f * g) = f * strand hv g + g * strand hv f :=
  Yarn.ext fun _ => DFunLike.congr_fun (fderiv_mul (f.diff _) (g.diff _)) _

def preY {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : E → F}
    (hp : ContDiff ℝ ∞ p) : Yarn F →ₐ[ℝ] Yarn E where
  toFun f := .of (f.cd.comp hp)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

abbrev Shape := Yarn ℝ

def D : Shape →ₗ[ℝ] Shape := strand (v := fun _ => 1) contDiff_const

lemma Shape.deriv (f : Shape) (x) : HasDerivAt (fun y => atY y f) (atY x (D f)) x :=
  (f.diff _).hasFDerivAt.hasDerivAt

lemma D_mul (f g) : D (f * g) = f * D g + g * D f := strand_mul ..

lemma D_zero {x c : ℝ} {f : Shape} (h : ∀ᶠ y in 𝓝 x, atY y f = c) :
    atY x (D f) = 0 :=
  (f.deriv x).unique ((hasDerivAt_const x c).congr_of_eventuallyEq h)

def sarg : Shape := Yarn.of contDiff_id

lemma D_sarg : D sarg = 1 := Yarn.ext fun x => (sarg.deriv x).unique (hasDerivAt_id _)

def flip : Shape →ₐ[ℝ] Shape := preY contDiff_id.neg

lemma flip_sarg : flip sarg = -sarg := rfl

lemma flip_D (f) : flip (D f) = -D (flip f) := by
  refine Yarn.ext fun x => ?_
  have h := ((flip f).deriv x).unique
    ((f.deriv (-x)).comp x (hasDerivAt_id x).neg)
  rw [map_neg, h]; simp; rfl

def Short (f : Shape) := ∀ x : ℝ, (1 / 4) < |x| → atY x f = 0

section

variable {f g : Shape}

lemma Short.add (hf : Short f) (hg : Short g) : Short (f + g) :=
  fun x h => by rw [map_add, hf _ h, hg _ h, zero_add]
lemma Short.sub (hf : Short f) (hg : Short g) : Short (f - g) :=
  fun x h => by rw [map_sub, hf _ h, hg _ h, sub_self]

lemma Short.scale (hf : Short f) (a : ℝ) : Short (a • f) :=
  fun x h => by rw [map_smul, hf _ h, smul_zero]
lemma Short.mul (hf : Short f) (g) : Short (f * g) :=
  fun x h => by rw [map_mul, hf _ h, zero_mul]
lemma Short.diff (hf : Short f) : Short (D f) :=
  fun _ h => D_zero ((continuous_id.abs.continuousAt.eventually (lt_mem_nhds h)).mono hf)

open MeasureTheory

lemma Shape.ii (f : Shape) (a b) : IntervalIntegrable (fun y => atY y f) volume a b :=
  f.cd.continuous.intervalIntegrable ..

def area : Shape →ₗ[ℝ] ℝ where
  toFun f := ∫ x in (-1 : ℝ)..1, atY x f
  map_add' f g := intervalIntegral.integral_add (f.ii ..) (g.ii ..)
  map_smul' _ f := intervalIntegral.integral_const_mul _ (fun y => atY y f)

lemma area_D (f) : area (D f) = atY (1 : ℝ) f - atY (-1 : ℝ) f :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => f.deriv x) ((D f).ii ..)

lemma Short.area_D (hf : Short f) : area (D f) = 0 := by
  rw [Profile.area_D, hf _ (by norm_num), hf _ (by norm_num), sub_self]

lemma area_flip (f) : area (flip f) = area f := by
  change (∫ x in (-1 : ℝ)..1, f.fn (-x)) = _
  rw [intervalIntegral.integral_comp_neg, neg_neg]
  rfl

lemma area_odd (h : flip f = -f) : area f = 0 := by
  have e := area_flip f
  rw [h, map_neg] at e; rarith [e]

/-- First moment. -/
def moment : Shape →ₗ[ℝ] ℝ where
  toFun f := area (f * sarg)
  map_add' _ _ := by rw [add_mul, map_add]
  map_smul' _ _ := by rw [smul_mul_assoc, map_smul]; rfl

lemma Short.moment_D (hf : Short f) : moment (D f) = -area f := by
  have h := (hf.mul sarg).area_D
  rw [D_mul, D_sarg, mul_one, map_add, mul_comm] at h
  exact eq_neg_of_add_eq_zero_right h

lemma moment_even (h : flip f = f) : moment f = 0 :=
  area_odd (by rw [map_mul, h, flip_sarg]; rw [mul_neg])

lemma anti_cd (f : Shape) : ContDiff ℝ ∞ (fun x => ∫ y in (-1 : ℝ)..x, atY y f) :=
  contDiff_iff_contDiffAt.mpr fun _ => ContDiffAt.integral
      (r₀ := fun z => f.fn z.2) contDiffAt_const contDiffAt_id
      (fun _ _ => (f.cd.comp contDiff_snd).contDiffAt) (by simp)

def anti (f : Shape) : Shape := Yarn.of (anti_cd f)

lemma D_anti (f) : D (anti f) = f := Yarn.ext fun x =>
  ((anti f).deriv x).unique (intervalIntegral.integral_hasDerivAt_right
    (f.ii ..) (f.cd.continuous.stronglyMeasurableAtFilter ..) f.cd.continuous.continuousAt)

lemma anti_high {c} (hc : c < 1) (hf : ∀ x, c < x → atY x f = 0) {x} (hx : c < x) :
    atY x (anti f) = area f := by
  have h := intervalIntegral.integral_add_adjacent_intervals (f.ii (-1) 1) (f.ii 1 x)
  have he : (∫ y in 1..x, atY y f) = 0 :=
    (intervalIntegral.integral_congr (g := fun _ => 0)
      (fun _ hy => hf _ ((lt_min hc hx).trans_le hy.1))).trans (by simp)
  rw [he, add_zero] at h
  exact h.symm

lemma anti_low {c} (hc : -1 < c) (hf : ∀ x, x < c → atY x f = 0) {x} (hx : x < c) :
    atY x (anti f) = 0 :=
  (intervalIntegral.integral_congr (a := -1) (b := x) (f := fun y => atY y f)
    (μ := volume) (g := fun _ => 0)
    (fun _ hy => hf _ (hy.2.trans_lt (max_lt hc hx)))).trans (by simp)

lemma Short.prim (hf : Short f) (h : area f = 0) : Short (anti f) := by
  intro x hx
  rcases lt_abs.mp hx with hx|hx
  · exact (anti_high (by norm_num) (fun _ hy => hf _ (lt_abs.mpr (.inl hy))) hx).trans h
  · exact anti_low (by norm_num) (fun _ hy => hf _ (lt_abs.mpr (.inr (by rarith [hy]))))
      (show x < -(1 / 4) by rarith [hx])

/-! ## Transition -/

def ramp : Shape := Yarn.of (f := fun x => Real.smoothTransition (1 / 2 + 2 * x))
  (Real.smoothTransition.contDiff.comp
    (contDiff_const.add (contDiff_const.mul contDiff_id)))

lemma ramp_low {x : ℝ} (h : x ≤ -(1 / 4)) : atY x ramp = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rarith [h])

lemma ramp_high {x : ℝ} (h : (1 / 4) ≤ x) : atY x ramp = 1 :=
  Real.smoothTransition.one_of_one_le (by rarith [h])

lemma ramp_mono : Monotone ramp.fn :=
  fun _ _ h => Real.smoothTransition.monotone (by rarith [h])

lemma ramp_range (x : ℝ) : atY x ramp ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma short_D_ramp : Short (D ramp) := by
  intro x hx
  rcases lt_abs.mp hx with hx|hx
  · exact D_zero ((lt_mem_nhds hx).mono fun _ hy => ramp_high hy.le)
  · exact D_zero ((gt_mem_nhds (show x < -(1 / 4) by rarith [hx])).mono fun _ hy => ramp_low hy.le)

lemma area_D_ramp : area (D ramp) = 1 := by
  rw [area_D, ramp_high (by norm_num), ramp_low (by norm_num), sub_zero]

lemma ramp_flip : flip ramp = 1 - ramp := by
  have trans (x : ℝ) : Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
    rw [eq_sub_iff_add_eq, Real.smoothTransition, Real.smoothTransition,
      sub_sub_cancel, add_comm (expNegInvGlue (1 - x)), ← add_div, add_comm (expNegInvGlue (1 - x)),
      div_self (Real.smoothTransition.pos_denom x).ne']
  refine Yarn.ext fun x => ?_
  change Real.smoothTransition (1 / 2 + 2* -x) = 1 - Real.smoothTransition (1 / 2 + 2 * x)
  rw [← trans, show 1 / 2 + 2* -x = 1 - (1 / 2 + 2 * x) by rarith]

lemma D_one : D 1 = 0 := Yarn.ext fun _ => D_zero (Eventually.of_forall fun _ => map_one _)

lemma moment_D_ramp : moment (D ramp) = 0 :=
  moment_even (by rw [flip_D, ramp_flip, map_sub, D_one]; simp)

/-! ## Disjoint odd emitters -/

/-- Support where x² lies in a window. -/
def Local (w : Set ℝ) (f : Shape) := ∀ x : ℝ, x * x ∉ w → atY x f = 0

variable {w v : Set ℝ}

lemma Local.diff (hf : Local w f) (hw : IsClosed w) : Local w (D f) :=
  fun _ hx => D_zero (mem_of_superset
    ((hw.isOpen_compl.preimage (continuous_id.mul continuous_id)).mem_nhds hx) hf)

lemma Local.scale (hf : Local w f) (a : ℝ) : Local w (a • f) :=
  fun x hx => by rw [map_smul, hf _ hx, smul_zero]

lemma Local.add (hf : Local w f) (hg : Local w g) : Local w (f + g) :=
  fun x hx => by rw [map_add, hf _ hx, hg _ hx, zero_add]

lemma Local.short (hf : Local w f) (hw : w ⊆ Iic (1 / 16)) : Short f := by
  intro x hx
  have h := mul_self_lt_mul_self (by norm_num) hx
  rw [abs_mul_abs_self] at h
  exact hf _ (fun hw' => by rarith [show x * x ≤ 1 / 16 from hw hw', h])

lemma Local.mul (hf : Local w f) (hg : Local v g) (h : Disjoint w v) : f * g = 0 := by
  refine Yarn.ext fun x => ?_
  rw [map_mul, map_zero]
  by_cases hx : x * x ∈ w
  · rw [hg _ (disjoint_left.mp h hx), mul_zero]
  · rw [hf _ hx, zero_mul]

lemma energy_pos (hf : Short f) {x : ℝ} (hx : 0 < atY x f) : 0 < area (D f * D f) := by
  refine intervalIntegral.integral_pos (by norm_num) (D f * D f).cd.continuous.continuousOn
    (fun _ _ => mul_self_nonneg _) ?_
  obtain ⟨y, hy⟩ : ∃ y : ℝ, atY y (D f) ≠ 0 := by
    by_contra! h
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => f.deriv y) ((D f).ii 1 x)
    simp_rw [h] at he
    rw [hf 1 (by norm_num), sub_zero, intervalIntegral.integral_zero] at he
    exact hx.ne he
  have h : |y| ≤ 1 := le_of_not_gt fun h => hy (hf.diff _ (by rarith [h]))
  exact ⟨y, abs_le.mp h, mul_self_pos.mpr hy⟩

structure Reed where
  f : Shape
  window : Set ℝ
  window_small : window ⊆ Iic (1 / 16)
  closed : IsClosed window
  loc : Local window f
  odd : flip f = -f
  unit : area (D f * D f) = 1

lemma single_reed {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 16) :
    ∃ r : Reed, r.window = Icc a b := by
  let f : Shape := Yarn.of (f := fun x =>
    x * (expNegInvGlue (x * x - a) * expNegInvGlue (b - x * x)))
    (contDiff_id.mul ((expNegInvGlue.contDiff.comp (by fun_prop)).mul
      (expNegInvGlue.contDiff.comp (by fun_prop))))
  have val (x : ℝ) : atY x f = x * (expNegInvGlue (x * x - a) * expNegInvGlue (b - x * x)) := rfl
  have loc : Local (Icc a b) f := by
    intro x hx; rw [val]
    by_cases h : a ≤ x * x
    · have h' : b < x * x := lt_of_not_ge (fun h' => hx ⟨h, h'⟩)
      rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h'.le), mul_zero, mul_zero]
    rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)), zero_mul, mul_zero]
  have odd : flip f = -f := Yarn.ext fun x => by
    change atY (-x) f = -atY x f
    rw [val, val, neg_mul_neg, neg_mul]
  obtain ⟨c, hc, hc'⟩ := exists_between hab
  have cp := ha.trans_lt hc
  have hp : 0 < atY (Real.sqrt c) f := by
    rw [val, Real.mul_self_sqrt cp.le]
    exact mul_pos (Real.sqrt_pos.mpr cp) (mul_pos
      (expNegInvGlue.pos_of_pos (sub_pos.mpr hc)) (expNegInvGlue.pos_of_pos (sub_pos.mpr hc')))
  have sm : Icc a b ⊆ Iic (1 / 16) := fun _ h => h.2.trans hb
  have en := energy_pos (loc.short sm) hp
  refine ⟨⟨(Real.sqrt (area (D f * D f)))⁻¹ • f, _, sm, isClosed_Icc, loc.scale _, ?_, ?_⟩, rfl⟩
  · rw [map_smul, odd, smul_neg]
  rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul]
  rw [smul_eq_mul, ← mul_inv, Real.mul_self_sqrt en.le, inv_mul_cancel₀ en.ne']

structure Choir (I : Type) where
  reed : I → Reed
  disjoint {i j} : i ≠ j → Disjoint (reed i).window (reed j).window

lemma choir (I : Type) [Countable I] : Nonempty (Choir I) := by
  obtain ⟨u, hm, hu, h⟩ := exists_seq_strictMono_tendsto (1 / 16 : ℝ)
  obtain ⟨n, hn⟩ := (h.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))).exists
  obtain ⟨s, hs⟩ := Countable.exists_injective_nat I
  let t (i) := n + 2 * s i
  choose r hr using fun i => single_reed
    (hn.le.trans (hm.monotone (show n ≤ t i from Nat.le_add_right ..)))
    (hm (Nat.lt_succ_self _)) (hu _).le
  have dis (i j) (hij : s i < s j) : Disjoint (r i).window (r j).window := by
    rw [hr, hr]
    exact disjoint_left.mpr fun _ a b =>
      (hm (show t i + 1 < t j by unfold t; omega)).not_ge (b.1.trans a.2)
  exact ⟨⟨r, fun {i j} hij => (hs.ne hij).lt_or_gt.elim (dis i j) (fun h => (dis _ _ h).symm)⟩⟩

end
open MeasureTheory
namespace Reed
variable (r : Reed)

def g := D r.f
def h := D r.g
def cost := area (r.h * r.h)

lemma even_g : flip r.g = r.g := by rw [g, flip_D, r.odd, map_neg, neg_neg]
lemma odd_h : flip r.h = -r.h := by rw [h, flip_D, r.even_g]
lemma tiny : Short r.f := r.loc.short r.window_small

lemma area_fg : area (r.f * r.g) = 0 :=
  area_odd (by rw [map_mul, r.odd, r.even_g, neg_mul])

lemma area_gh : area (r.g * r.h) = 0 :=
  area_odd (by rw [map_mul, r.odd_h, r.even_g, mul_neg])

lemma moment_gg : moment (r.g * r.g) = 0 :=
  moment_even (by rw [map_mul, r.even_g])

lemma moment_hh : moment (r.h * r.h) = 0 :=
  moment_even (by rw [map_mul, r.odd_h, neg_mul_neg])

lemma area_gg : area (r.g * r.g) = 1 := r.unit

lemma area_fh : area (r.f * r.h) = -1 := by
  have he := (r.tiny.mul r.g).area_D
  rw [D_mul, map_add, show D r.f = r.g by rfl, r.area_gg] at he
  exact eq_neg_of_add_eq_zero_left he

lemma moment_gh : moment (r.g * r.h) = -(1 / 2) := by
  have he := ((show Short r.g from r.tiny.diff).mul r.g).moment_D
  rw [D_mul, map_add, r.area_gg] at he
  unfold h; rarith [he]

def whistle (a b : ℝ) := a • r.f + b • r.g

lemma located (a b) : Local r.window (r.whistle a b) :=
  (r.loc.scale _).add ((r.loc.diff r.closed).scale _)

variable (a b c d : ℝ)

lemma quiet : area (r.whistle a b) = 0 := by
  rw [whistle, map_add, map_smul, map_smul, area_odd r.odd, g, r.tiny.area_D]
  simp

lemma D_whistle : D (r.whistle a b) = a • r.g + b • r.h := by
  rw [whistle, map_add, map_smul, map_smul]; rfl

lemma energy : area (D (r.whistle a b) * D (r.whistle c d)) = a * c + b * d * r.cost := by
  simp only [D_whistle, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add,
    map_smul, smul_eq_mul]
  rw [mul_comm r.h r.g, r.area_gg, r.area_gh, cost]; rarith

lemma center : moment (D (r.whistle a b) * D (r.whistle c d)) = -(a * d + c * b) / 2 := by
  simp only [D_whistle, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add,
    map_smul, smul_eq_mul]
  rw [mul_comm r.h r.g, r.moment_gg, r.moment_gh, r.moment_hh]; rarith

lemma skew : area (r.whistle a b * D (r.whistle c d)) = c * b - a * d := by
  rw [D_whistle, whistle]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul]
  rw [r.area_fg, r.area_fh, r.area_gg, r.area_gh]; rarith

end Reed

/-! ## Smooth tuning

On each disjoint window (indexed by a slot) the waveform is af+bf', for
vectors a and b and one normalized odd scalar emitter f; `Reed` lemmas
compute corresponding moments. Use one slot per ordered pair (k,l) of
components, setting a on component k, b on l, so that ∑ a⊗b=−B/2. This
obtains the desired skew and first moments, while only contributing diagonal
energy. Then use one further slot per component to supplement its energy.
-/

def chord (x : ℝ) := Real.sqrt (1 + Real.smoothTransition (2 * x - 1) * (x - 1))

lemma chord_sq {x} (h : 1 ≤ x) : chord x * chord x = x := by
  rw [chord, Real.smoothTransition.one_of_one_le (by rarith [h]),
    one_mul, add_sub_cancel, Real.mul_self_sqrt (by rarith [h])]

lemma chord_cd : ContDiff ℝ ∞ chord := by
  refine (contDiff_const.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (contDiff_id.sub contDiff_const))).sqrt ?_
  intro x
  change 1 + Real.smoothTransition (2 * x - 1) * (x - 1) ≠ 0
  by_cases h : 2 * x - 1 ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos h]; simp
  have hx : 1 / 2 ≤ x := by rarith [h]
  have hn := Real.smoothTransition.nonneg (2 * x - 1)
  rarith [mul_le_mul_of_nonneg_left hx hn, Real.smoothTransition.le_one (2 * x - 1)]

abbrev Pin := Fin 3 × Fin 3
/-- Desired energy loss and skew orientation moment. -/
abbrev Tune := ℝ × (Pin → Pin → ℝ)
abbrev Slot := Pin × Pin ⊕ Pin

namespace Tune

def center : Tune := (1 / 2, 0)

def choir : Choir Slot := Classical.choice (Profile.choir Slot)

def side (q : Tune) (i j : Pin) := -5 * q.2 i j

def tax (q : Tune) (i : Pin) :=
  ∑ k, q.side k i * q.side k i * (choir.reed (.inl (k, i))).cost

def has (q : Tune) (i : Pin) := 4 * q.1 - 9 / 100 - q.tax i

lemma comp_cd (i j) : ContDiff ℝ ∞ (fun q : Tune => q.2 i j) :=
  contDiff_pi.mp (contDiff_pi.mp contDiff_snd i) j

lemma side_cd (i j) : ContDiff ℝ ∞ (fun q : Tune => q.side i j) :=
  contDiff_const.mul (comp_cd ..)

lemma has_cd (i) : ContDiff ℝ ∞ (fun q : Tune => q.has i) :=
  ((contDiff_const.mul contDiff_fst).sub contDiff_const).sub
    (ContDiff.sum (fun _ _ => ((side_cd ..).mul (side_cd ..)).mul contDiff_const))

structure Fits (q : Tune) : Prop where
  skew (i j) : q.2 i j = -q.2 j i
  has (i) : 1 ≤ q.has i

lemma fits_near : ∀ᶠ q in 𝓝 center, (∀ i j, q.2 i j = -q.2 j i) → q.Fits := by
  have hh (i) : 1 < center.has i := by norm_num [has, tax, side, center]
  filter_upwards [eventually_all.mpr (fun i =>
    (has_cd i).continuous.continuousAt.eventually (lt_mem_nhds (hh i)))] with q h hs
  exact ⟨hs, fun i => (h i).le⟩

variable (q : Tune)

def a (q : Tune) (i : Pin) : Slot → ℝ
  | .inl (k, _) => if i = k then 1 / 10 else 0
  | .inr k => if i = k then chord (q.has k) else 0

def b (q : Tune) (i : Pin) : Slot → ℝ
  | .inl (k, l) => if i = l then q.side k l else 0
  | .inr _ => 0

lemma cross (i j) : ∑ s, q.a i s * q.b j s = -(q.2 i j / 2) := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, a, b, ite_mul, mul_ite]
  unfold side; rarith

lemma aa (i j) :
    ∑ s, q.a i s * q.a j s =
      if i = j then 9 / 100 + chord (q.has i) * chord (q.has i) else 0 := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, a, ite_mul]
  by_cases hij : i = j <;> norm_num [hij]

lemma bb (i j) :
    ∑ s, q.b i s * q.b j s * (choir.reed s).cost = if i = j then q.tax i else 0 := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, b, ite_mul]
  by_cases hij : i = j <;> simp [hij, tax, Fintype.sum_prod_type]

def tone (i s) := (choir.reed s).whistle (q.a i s) (q.b i s)

/-- Shear waveform. -/
def loop (q : Tune) (i : Pin) : Shape := ∑ s, q.tone i s

lemma diagonal (f g : Slot → Shape)
    (hf : ∀ s, Local (choir.reed s).window (f s))
    (hg : ∀ s, Local (choir.reed s).window (g s)) :
    (∑ s, f s) * (∑ s, g s) = ∑ s, f s * g s := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem s hs]
  exact fun _ _ h => (hf _).mul (hg _) (choir.disjoint (Ne.symm h))

lemma loc (i s) : Local (choir.reed s).window (q.tone i s) :=
  (choir.reed s).located _ _

lemma locD (i s) : Local (choir.reed s).window (D (q.tone i s)) :=
  (q.loc _ _).diff (choir.reed s).closed

lemma short_loop (i) : Short (q.loop i) := by
  intro x hx
  rw [loop, map_sum]
  exact Finset.sum_eq_zero fun s _ => (q.loc i s).short (choir.reed s).window_small _ hx

lemma area_loop (i) : area (q.loop i) = 0 := by simp [loop, tone, Reed.quiet]

def weight (i j : Pin) := if i = j then 4 * q.1 else 0

variable {q}

lemma energy (h : q.Fits) (i j) : area (D (q.loop i) * D (q.loop j)) = q.weight i j := by
  rw [loop, loop, map_sum, map_sum, diagonal _ _ (q.locD i) (q.locD j), map_sum]
  simp only [tone, Reed.energy, Finset.sum_add_distrib, aa, bb]
  rw [chord_sq (h.has i), weight]
  split
  · unfold has; rarith
  · simp

lemma first (h : q.Fits) (i j) : moment (D (q.loop i) * D (q.loop j)) = 0 := by
  rw [loop, loop, map_sum, map_sum, diagonal _ _ (q.locD i) (q.locD j), map_sum]
  simp only [tone, Reed.center, ← Finset.sum_div, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, cross]
  rw [h.skew j i]; rarith

lemma skew (h : q.Fits) (i j) : area (q.loop i * D (q.loop j)) = q.2 i j := by
  rw [loop, loop, map_sum, diagonal _ _ (q.loc i) (q.locD j), map_sum]
  simp only [tone, Reed.skew, Finset.sum_sub_distrib, cross]
  rw [h.skew j i]; rarith

variable (q)

def lift (i) := anti (q.loop i)
def dye (i j) := D (q.loop i) * D (q.loop j) - q.weight i j • D ramp

def satin (i j) := anti (anti (q.dye i j))
def knot (i j) := anti (q.loop i * D (q.loop j) - q.2 i j • D ramp)

lemma D_lift (i) : D (q.lift i) = q.loop i := D_anti _

lemma D_satin (i j) :
    D (D (q.satin i j)) = D (q.loop i) * D (q.loop j) - q.weight i j • D ramp := by
  rw [satin, D_anti, D_anti, dye]

lemma D_knot (i j) :
    D (q.knot i j) = q.loop i * D (q.loop j) - q.2 i j • D ramp :=
  D_anti _

lemma short_lift (i) : Short (q.lift i) := (q.short_loop i).prim (q.area_loop i)

variable {q}

lemma short_satin (h : q.Fits) (i j) : Short (q.satin i j) := by
  have hs : Short (q.dye i j) := ((q.short_loop i).diff.mul _).sub (short_D_ramp.scale _)
  have ha := hs.prim (by rw [dye, map_sub, energy h, map_smul, area_D_ramp]; simp)
  refine ha.prim ?_
  rw [← neg_eq_zero, ← ha.moment_D, D_anti, dye, map_sub, first h, map_smul, moment_D_ramp]
  simp

lemma short_knot (h : q.Fits) (i j) : Short (q.knot i j) := by
  refine (((q.short_loop i).mul _).sub (short_D_ramp.scale _)).prim ?_
  rw [map_sub, skew h, map_smul, area_D_ramp]; simp

end Tune

/-! ## Parameter dependence -/

def Joint (f : E → Shape) := ContDiff ℝ ∞ (fun z : ℝ × E => atY z.1 (f z.2))

variable {f g : E → Shape}

lemma Joint.const (c : Shape) : Joint (fun _ : E => c) := c.cd.comp contDiff_fst

lemma Joint.add (hf : Joint f) (hg : Joint g) : Joint (fun q => f q + g q) :=
  ContDiff.add hf hg

lemma Joint.sub (hf : Joint f) (hg : Joint g) : Joint (fun q => f q - g q) :=
  ContDiff.sub hf hg

lemma Joint.mul (hf : Joint f) (hg : Joint g) : Joint (fun q => f q * g q) :=
  ContDiff.mul hf hg

lemma Joint.scale (hf : Joint f) {a} (ha : ContDiff ℝ ∞ a) : Joint (fun q => (a q : ℝ) • f q) :=
  (ha.comp contDiff_snd).smul hf

lemma Joint.prim (hf : Joint f) : Joint (fun q => anti (f q)) :=
  contDiff_iff_contDiffAt.mpr fun _ => ContDiffAt.integral
    (r₀ := fun z => atY z.2 (f z.1.2)) contDiffAt_const contDiffAt_fst
    (fun _ _ => (ContDiff.comp hf (contDiff_snd.prodMk contDiff_fst.snd)).contDiffAt) (by simp)

lemma Joint.diff (hf : Joint f) : Joint (fun q => D (f q)) := by
  unfold Joint at *
  refine (congrArg _ (funext ?_)).mpr ((hf.fderiv_right (m := ∞) le_rfl).clm_apply
    (contDiff_const (c := (1, 0))))
  rintro ⟨x, q⟩
  exact ((f q).deriv x).unique
    ((hf.differentiable (by simp) (x, q)).hasFDerivAt.comp_hasDerivAt (f := fun t => (t, q)) x
      (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x q)))

namespace Tune

lemma joint_loop (i) : Joint (fun q : Tune => q.loop i) := by
  have ht (s) : Joint (fun q : Tune => q.tone i s) := by
    refine ((Joint.const (choir.reed s).f).scale (a := fun q : Tune => q.a i s) ?_).add
      ((Joint.const (choir.reed s).g).scale (a := fun q : Tune => q.b i s) ?_)
    · cases s with
      | inl p => exact contDiff_const
      | inr k =>
        by_cases h : i = k
        · simp only [a, h, ↓reduceIte]; exact chord_cd.comp (has_cd k)
        · simp [a, h, contDiff_const]
    · rcases s with ⟨k, l⟩|k
      · by_cases h : i = l
        · simp only [b, h, ↓reduceIte]; exact side_cd ..
        · simp [b, h, contDiff_const]
      · exact contDiff_const
  simp only [Joint, loop, map_sum]
  exact ContDiff.sum fun _ _ => ht _

lemma joint_lift (i) : Joint (fun q : Tune => q.lift i) := (joint_loop i).prim

lemma joint_satin (i j) : Joint (fun q : Tune => q.satin i j) := by
  refine (((joint_loop i).diff.mul (joint_loop j).diff).sub ((Joint.const (D ramp)).scale
    (a := fun q : Tune => q.weight i j) ?_)).prim.prim
  by_cases h : i = j
  · simp only [weight, h, ↓reduceIte]; exact contDiff_const.mul contDiff_fst
  · simp [weight, h, contDiff_const]

lemma joint_knot (i j) : Joint (fun q : Tune => q.knot i j) :=
  (((joint_loop i).mul (joint_loop j).diff).sub ((Joint.const (D ramp)).scale (comp_cd i j))).prim

end Tune

/-! ## Angular polarization -/

abbrev Fabric := Yarn X

def rot (i : Fin 2) := strand (X.cd_ray (k := ∞) i)
instance : Ang Fabric where
  ang f i := rot i f
def time := strand (v := fun _ : X => (1, 0)) contDiff_const

lemma rot_mul (i) (f g) : rot i (f * g) = f * rot i g + g * rot i f := strand_mul ..
lemma time_mul (f g) : time (f * g) = f * time g + g * time f := strand_mul ..

lemma rot_time (i) (f) : rot i (time f) = time (rot i f) :=
  Subtype.ext (Letter.dt_apply (.ray i) f.cd).symm

def beam (j k : Fin 3) : Fabric :=
  Yarn.of (contDiff_pi.mp (contDiff_pi.mp X.cd_frame j) k)

lemma beam_deriv (j k) (x d : X) :
    fderiv ℝ (beam j k).fn x d = d.frame j k := by
  let l : X →ₗ[ℝ] ℝ := {
     toFun := fun d => d.frame j k,
     map_add' := by intros; rfl, map_smul' := by intros; rfl }
  exact DFunLike.congr_fun l.toContinuousLinearMap.hasFDerivAt.fderiv d

lemma time_beam (j k) : time (beam j k) = 0 :=
  Yarn.ext fun _ => beam_deriv ..

def sky (a : Fin 3) := beam 0 a
def light (a : Fin 3) : Row Fabric := fun i => beam i.succ a

lemma rot_sky (i a) : rot i (sky a) = light a i := Yarn.ext fun x => by
  change fderiv ℝ (beam 0 a).fn x (X.ray i x) = _
  rw [beam_deriv]
  change frAng _ _ 0 _ = _
  rw [frAng_head]; rfl

lemma rot_light (i a j) :
    rot i (light a j) = if i = j then -sky a else 0 := Yarn.ext fun x => by
  change fderiv ℝ (beam j.succ a).fn x (X.ray i x) = _
  rw [beam_deriv]
  change frAng _ _ _ _ = _
  rw [frAng_screen, rd]
  split
  · rw [neg_smul, one_smul]; rfl
  · simp

def prism (p q : Row Fabric) : Two Fabric :=
  (1 / 2 : ℝ) • (outer (·*·) p q + outer (·*·) q p - innerR p q • rd)

/-- Polarization corresponding to a pair of spatial axes. -/
def facet (k : Pin) := prism (light k.1) (light k.2)

lemma prism_symm (p q i j) : prism p q i j = prism p q j i := by
  simp only [prism, outer, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, rd]
  simp only [eq_comm (a := i)]
  rw [mul_comm (p i), mul_comm (q i), add_comm]

lemma prism_trace (p q) : sumD (prism p q) = 0 := by
  simp [prism, sumD, outer, rd, innerR_eq]
  rw [← smul_add]
  convert smul_zero _ using 2
  ring

lemma rot_eq (f : Fabric) (i) : ang f i = rot i f := rfl

def gleam (a b) := innerR (light a) (light b)

lemma contract_facet (a b) :
    contract (facet (a, b)) (facet (a, b)) = (1 / 2 : ℝ) • (gleam a a * gleam b b) := by
  refine Yarn.ext fun _ => ?_
  simp [contract, dotR, sumD, outer, facet, prism, gleam, innerR_eq, rd]
  rarith

lemma prism_diag (p q) : prism p q 0 0 = (1 / 2 : ℝ) • (p 0 * q 0 - p 1 * q 1) := by
  simp only [prism, innerR_eq, outer, rd, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, ↓reduceIte,
    smul_eq_mul, mul_one]
  rw [add_sub_add_left_eq_sub, mul_comm (q 0)]

lemma prism_off (p q) : prism p q 0 1 = (1 / 2 : ℝ) • (p 0 * q 1 + q 0 * p 1) := by
  simp [prism, outer, rd]

lemma prism_off' (p q) : prism p q 1 0 = prism p q 0 1 := prism_symm ..

lemma prism_diag' (p q) : prism p q 1 1 = -prism p q 0 0 :=
  eq_neg_of_add_eq_zero_right (prism_trace p q)

lemma scatter (a c b i) :
    jQuad (facet (a, b)) (facet (c, b)) i =
      (3 / 8 : ℝ) • (gleam b b * (sky a * light c i - sky c * light a i)) +
      (3 / 4 : ℝ) • (sky b * (gleam b a * light c i - gleam b c * light a i)) := by
  obtain rfl|rfl : i = 0 ∨ i = 1 := by omega
  all_goals refine Yarn.ext fun _ => ?_
  all_goals
    simp only [jQuad, testAng, contract, dotR, sumD, outer, angB, rows, flp, angR, divB,
      mm, innerR_eq, facet, prism_diag, prism_diag', prism_off, prism_off', gleam, half,
      rot_eq, rot_mul, rot_light,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_add, map_sub, map_smul,
      Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, map_zero, mul_zero, sub_zero,
      add_zero, zero_add, map_mul, map_ofNat, map_neg, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
    rarith

/-- Generator of rotations taking the a-axis toward the c-axis. -/
def hoop (a c : Fin 3) : Row Fabric := sky a • light c - sky c • light a

lemma hoop_neg (a c) : hoop c a = -hoop a c := (neg_sub ..).symm

lemma hoop_spin (a c i j) : rot i (hoop a c j) = -rot j (hoop a c i) := by
  simp only [hoop, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, rot_mul, rot_light, rot_sky]
  by_cases h : i = j
  · rw [h, ite_eq_left rfl, ite_eq_left rfl]; ring
  · simp only [h, Ne.symm h, ↓reduceIte]; ring

variable {x : X}

lemma gleam_sum (h : x.frame.Valid) : ∑ b, atY x (gleam b b) = 2 := by
  simp only [gleam, innerR_eq, map_add, map_mul, Finset.sum_add_distrib]
  change x.frame 1 ⬝ᵥ x.frame 1 + x.frame 2 ⬝ᵥ x.frame 2 = 2
  rw [h, h]; norm_num

lemma gleam_sky (h : x.frame.Valid) (a) :
    ∑ b, atY x (sky b) * atY x (gleam b a) = 0 := by
  simp only [gleam, innerR_eq, map_add, map_mul, mul_add, ← mul_assoc,
    Finset.sum_add_distrib, ← Finset.sum_mul]
  change (x.frame 0 ⬝ᵥ x.frame 1) * _ + (x.frame 0 ⬝ᵥ x.frame 2) * _ = 0
  rw [h, h]; simp

lemma contract_sum (h : x.frame.Valid) :
    ∑ k, atY x (contract (facet k) (facet k)) = 2 := by
  simp only [Fintype.sum_prod_type, contract_facet, map_smul, map_mul, smul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, gleam_sum h]
  norm_num

lemma scatter_sum (h : x.frame.Valid) (a c i) :
    ∑ b, atY x (jQuad (facet (a, b)) (facet (c, b)) i) = 3 / 4 * atY x (hoop a c i) := by
  have vanish : ∑ b, atY x (sky b * (gleam b a * light c i - gleam b c * light a i)) = 0 := by
    simp only [map_mul, map_sub, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul,
      gleam_sky h, zero_mul, sub_self]
  simp only [scatter, map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, vanish, mul_zero, add_zero]
  simp only [hoop, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_mul,
    ← Finset.sum_mul, gleam_sum h]
  rarith

abbrev Spin (A : Type) := Fin 3 → Fin 3 → A

def drag (A : Spin Fabric) := ∑ a, ∑ c, A a c • hoop a c

def hook (A : Spin ℝ) (k l : Pin) := if k.2 = l.2 then A k.1 l.1 else 0

lemma drag_moment (h : x.frame.Valid) (A : Spin Fabric) (i) :
    ∑ k, ∑ l, hook (fun a c => atY x (A a c)) k l * atY x (jQuad (facet k) (facet l) i) =
    3 / 4 * atY x (drag A i) := by
  simp only [Fintype.sum_prod_type, hook, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  simp only [drag, Finset.sum_apply, map_sum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, scatter_sum h, mul_left_comm]

/-! ## Precursor -/

def beacon : Two Fabric := ((-4 : ℝ) • sky 2) • prism (hoop 0 1) (light 2)

lemma beacon_symm (i j) : beacon i j = beacon j i := by
  simp only [beacon, Pi.smul_apply]
  rw [prism_symm]

lemma beacon_trace : sumD beacon = 0 := by
  simp only [sumD, beacon, Pi.smul_apply, ← smul_add]
  exact (congrArg _ (prism_trace ..)).trans (smul_zero _)

lemma beacon_deriv (he : x.frame 0 2 = 0) (i j k) :
    atY x (rot i (beacon j k)) =
      -4 * atY x (light 2 i) * atY x (prism (hoop 0 1) (light 2) j k) := by
  have hz : atY x (sky 2) = 0 := he
  simp only [beacon, Pi.smul_apply, smul_eq_mul, rot_mul, map_add, map_mul, map_smul, rot_sky, hz]
  rarith

lemma beacon_c (h : x.frame.Valid) (he : x.frame 0 2 = 0) (i) :
    atY x (littleC beacon i) = -atY x (hoop 0 1 i) := by
  have s := h.dot (Pi.single 2 1) (Pi.single 2 1)
  simp [he] at s
  have sn :
      atY x (light 2 0) * atY x (light 2 0) +
      atY x (light 2 1) * atY x (light 2 1) = 1 := s
  simp only [littleC, divB, sumD, angB, angR, rows, flp, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, map_add, map_mul, rot_eq, beacon_deriv he]
  obtain rfl|rfl : i = 0 ∨ i = 1 := by omega
  · simp [prism_off', prism_diag, prism_off, half]
    rarith [sn * atY x (hoop 0 1 0)]
  · simp [prism_diag', prism_diag, prism_off, half]
    rarith [sn * atY x (hoop 0 1 1)]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile

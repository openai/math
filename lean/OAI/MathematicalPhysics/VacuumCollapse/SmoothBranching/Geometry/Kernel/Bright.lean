module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.KernelBright
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.ZoomAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingLie
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local brightness

The proof of `LocalBrightAPI`. We use weak testing twice: to bound the
derivative of an infinitesimal homothety, and to test curvature. A
direction detected by the field on the relevant scale, and the short ray
tests in that direction, give a potential for the oscillating connection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Bright

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra _root_.Filter _root_.Set Coord
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix
open scoped Topology _root_.ContDiff

local notation "U" => V 4
local notation "ι" => Fin 4

section

/-!
## Testing on a window

Some tools for weak estimates with a budget. In particular a weak
form of the fundamental theorem from a point to a whole box.
-/

open MeasureTheory

def cup : Set U := Metric.closedBall 0 1
theorem cup.compact : IsCompact cup := isCompact_closedBall ..

structure Cut (φ : U → ℝ) : Prop where
  cd : ContDiff ℝ ∞ φ
  small : Function.support φ ⊆ cup

structure Lens where
  x : U
  r : ℝ

def Lens.point (l : Lens) (y : U) := l.x + l.r • y

variable {φ : U → ℝ}

namespace Cut

theorem off (h : Cut φ) {x : U} (hx : x ∉ cup) : φ x = 0 :=
  not_ne_iff.mp (mt (@h.small x) hx)

theorem diff (h : Cut φ) (i) : Cut (pd i φ) := by
  refine ⟨h.cd.pd _ (by decide), fun x hx => ?_⟩
  by_contra he
  have hz : φ =ᶠ[𝓝 x] 0 :=
    (cup.compact.isClosed.isOpen_compl.eventually_mem he).mono fun _ hz => h.off hz
  exact hx (by rw [pd, hz.fderiv_eq]; simp)

theorem coord (h : Cut φ) (i : ι) : Cut (fun y => φ y * y i) :=
  ⟨h.cd.mul (contDiff_apply ..), fun _ hy => h.small (left_ne_zero_of_mul hy)⟩

theorem int {f : U → ℝ} (h : Cut φ) (hf : ContinuousOn f cup) :
    IntegrableOn (fun y => φ y * f y) cup volume :=
  (h.cd.continuous.continuousOn.mul hf).integrableOn_compact cup.compact

theorem full {f : U → ℝ} (h : Cut φ) (hf : ContinuousOn f cup) :
    Integrable (fun y => φ y * f y) volume :=
  (integrableOn_iff_integrable_of_support_subset
    (fun _ hy => h.small (left_ne_zero_of_mul hy))).mp (h.int hf)

theorem obtain_cut : ∃ φ, Cut φ ∧ (∫ y in cup, φ y) = 1 := by
  let f : ContDiffBump (0 : U) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have h : Cut (f.normed volume) := ⟨f.contDiff_normed,
    by rw [f.support_normed_eq]; exact Metric.ball_subset_closedBall⟩
  exact ⟨_, h, (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ => h.off)).trans f.integral_normed⟩

theorem ibp {f : U → ℝ} (h : Cut φ) (hf : ∀ y ∈ cup, ContDiffAt ℝ 1 f y) (i : ι) :
    (∫ y in cup, φ y * pd i f y) = -∫ y in cup, pd i φ y * f y := by
  have hc : ContinuousOn f cup := fun _ hy => (hf _ hy).continuousAt.continuousWithinAt
  have hd : ContinuousOn (pd i f) cup := fun _ hy =>
    ((hf _ hy).pd (m := 0) i le_rfl).continuousAt.continuousWithinAt
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      ((h.diff i).full hc) (h.full hd) (h.full hc) (fun _ _ => h.cd.differentiable (by decide) _)
      (fun _ hy => (hf _ (closure_minimal h.small cup.compact.isClosed hy)).differentiableAt (by decide))
  · exact fun _ hy => by rw [(h.diff i).off hy, zero_mul]
  · exact fun _ hy => by rw [h.off hy, zero_mul]

end Cut
namespace Lens

def read (l : Lens) (φ f : U → ℝ) := ∫ y in cup, φ y * f (l.point y)

theorem cd (l : Lens) {n} : ContDiff ℝ n l.point :=
  contDiff_const.add (contDiff_id.const_smul l.r)

variable {l : Lens} {f : U → ℝ}

theorem diff (h : Cut φ) (hf : ∀ y ∈ cup, ContDiffAt ℝ 1 f (l.point y)) (i : ι) :
    l.r * l.read φ (pd i f) = - l.read (pd i φ) f := by
  rw [read, read, ← integral_const_mul]
  refine Eq.trans ?_ (h.ibp (f := f ∘ l.point) (fun y hy => (hf y hy).comp y l.cd.contDiffAt) i)
  refine setIntegral_congr_fun cup.compact.measurableSet fun y hy => ?_
  have hp : HasFDerivAt l.point (l.r • ContinuousLinearMap.id ℝ U) y :=
    ((hasFDerivAt_id y).const_smul l.r).const_add l.x
  have he := (((hf y hy).differentiableAt (by decide)).hasFDerivAt.comp y hp).fderiv
  simp only [pd, he, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  exact mul_left_comm ..

end Lens

/-- Evaluate property on the box. -/
def On (l : Hy Lens) (P : Hy (U → Prop)) :=
  ∀ y : Hy U, Ev (y ∈ cup) → Ev (P (l.point y))

theorem On.all {l : Hy Lens} {P : Hy (U → Prop)} (h : On l P) :
    Ev (∀ y ∈ cup, P (l.point y)) :=
  ev_forall.mpr fun _ => ev_imp.mpr (h _)

structure Weak (b : Budget) (l : Hy Lens) (A : Hy ℝ) (f : Hy (U → ℝ)) : Prop where
  cont : Ev (ContinuousOn (fun y => f (l.point y)) cup)
  test : ∀ {φ}, Cut φ → l.read φ f ≲[b] A

variable {b : Budget} {l : Hy Lens} {A B : Hy ℝ} {f g : Hy (U → ℝ)}

theorem cont_of (hc : On l (fun x => ContinuousAt f x)) :
    Ev (ContinuousOn (fun y => f (l.point y)) cup) :=
  hc.all.mono fun h _ hy => ((h _ hy).comp (l.cd (n := 0)).continuous.continuousAt).continuousWithinAt

namespace Weak

theorem mono (h : Weak b l A f) (hle : A ≲[b] B) : Weak b l B f :=
  ⟨h.cont, fun hc => (h.test hc).trans hle⟩

theorem integral_cost {X : Type} [MeasurableSpace X] [Nonempty X] {μ : Measure X}
    {F : Hy (X → ℝ)} {S : Set X} (hs : μ S < ⊤)
    (h : ∀ x : Hy X, Ev (x ∈ S) → F x ≲[b] A) :
    (∫ x in S, F x ∂μ) ≲[b] A := by
  obtain ⟨c, hc, _, hle⟩ := b.uniform (fun x => x ∈ S) F (fun _ => A) h
  have e : Ev (|∫ x in S, F x ∂μ| ≤ c * |A| * μ.real S) :=
    hle.mono fun e => norm_setIntegral_le_of_norm_le_const (f := F) hs e
  ugrow [e, hc]

theorem strong' (hc : Ev (ContinuousOn (fun y => f (l.point y)) cup))
    (h : ∀ y : Hy U, Ev (y ∈ cup) → f (l.point y) ≲[b] A) :
    Weak b l A f := by
  refine ⟨hc, fun {φ} hφ => integral_cost cup.compact.measure_lt_top (fun y hy => ?_)⟩
  obtain ⟨c, he⟩ := cup.compact.exists_bound_of_continuousOn hφ.cd.continuous.continuousOn
  have e : Ev (|φ y| ≤ c) := hy.mono fun hy => he y hy
  ugrow [h y hy, e]

theorem strong (hc : On l (fun x => ContinuousAt f x))
    (h : ∀ y : Hy U, Ev (y ∈ cup) → f (l.point y) ≲[b] A) :
    Weak b l A f := strong' (cont_of hc) h

theorem congr (hf : Weak b l A f) (he : On l (fun x => f x = g x)) :
    Weak b l A g := by
  refine ⟨(hf.cont.and he.all).mono fun h => h.1.congr (fun _ hy => (h.2 _ hy).symm), ?_⟩
  intro φ h
  refine Budget.Bound.trans (.of_ev_eq ?_) (hf.test h)
  exact he.all.mono fun e => setIntegral_congr_fun cup.compact.measurableSet
    (fun _ hy => by rw [e _ hy])

theorem const_iff {c : Hy ℝ} : Weak b l A (fun _ => c) ↔ c ≲[b] A := by
  constructor
  · intro h
    obtain ⟨φ, hφ, he⟩ := Cut.obtain_cut
    simpa only [Lens.read, integral_mul_const, he, one_mul] using h.test hφ
  · exact fun h => strong (fun _ _ => .of_forall (by intro; exact continuousAt_const)) fun _ _ => h

theorem add (hf : Weak b l A f) (hg : Weak b l A g) : Weak b l A (fun x => f x + g x) := by
  refine ⟨(hf.cont.and hg.cont).mono fun h => h.1.add h.2, fun {φ} h => ?_⟩
  refine Budget.Bound.trans (.of_ev_eq ?_) ((hf.test h).add (hg.test h))
  simp only [Lens.read, mul_add]
  exact (hf.cont.and hg.cont).mono fun e => integral_add (h.int e.1) (h.int e.2)

theorem sub (hf : Weak b l A f) (hg : Weak b l A g) : Weak b l A (fun x => f x - g x) := by
  refine ⟨(hf.cont.and hg.cont).mono fun h => h.1.sub h.2, fun {φ} h => ?_⟩
  refine Budget.Bound.trans (.of_ev_eq ?_) ((hf.test h).sub (hg.test h))
  simp only [Lens.read, mul_sub]
  exact (hf.cont.and hg.cont).mono fun e => integral_sub (h.int e.1) (h.int e.2)

theorem sum {I : Type} [Fintype I] {F : Hy (I → U → ℝ)}
    (hf : ∀ i : I, Weak b l A (F i)) : Weak b l A (fun x => ∑ i, F i x) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const_iff.mpr (by ugrow [])
  | @insert i s h ih => simp only [Finset.sum_insert h]; exact (hf i).add ih

theorem mul {c : Hy ℝ} (hc : c ≲[b] 1) (hf : Weak b l A f) :
    Weak b l A (fun x => c * f x) := by
  refine ⟨hf.cont.mono fun h => continuousOn_const.mul h, fun {φ} h => ?_⟩
  have e (c : ℝ) (y : U) (z : ℝ) : φ y * (c * z) = c * (φ y * z) := mul_left_comm ..
  simpa only [Lens.read, e, integral_const_mul, one_mul] using hc.mul (hf.test h)

theorem diff (hf : Weak b l A f) (hd : On l (fun x => ContDiffAt ℝ 1 f x)) (i)
    (hr : Ev (0 < l.r)) : Weak b l (A / l.r) (pd i f) := by
  refine ⟨cont_of (fun _ hy => (hd _ hy).mono fun h =>
    (h.pd (m := 0) i le_rfl).continuousAt), fun {φ} h => ?_⟩
  have he : Ev (l.r * l.read φ (pd i f) = - l.read (pd i φ) f) :=
    hd.all.mono fun e => Lens.diff h e i
  ugrow [he, hf.test (h.diff i), hr]

theorem fuzz (hg : Weak b l A g) (cd : On l (fun y => ContinuousAt f y))
    (h : ∀ y : Hy U, Ev (y ∈ cup) → f (l.point y) - g (l.point y) ≲[b] A) :
    Weak b l A f := by
  have q : Weak b l A (fun y => f y - g y) :=
    strong' (((cont_of cd).and hg.cont).mono fun p => p.1.sub p.2) h
  simpa only [sub_add_cancel] using q.add hg

theorem neg (hf : Weak b l A f) : Weak b l A (fun y => -f y) := by
  simpa only [neg_one_mul] using Weak.mul (.const (-1)) hf

end Weak

namespace Lens

/-- Homothety around p. -/
def zoom (l : Lens) (p : U) (t : ℝ) : Lens := ⟨p + t • (l.x - p), t * l.r⟩

def speed (l : Lens) (p : U) (φ f : U → ℝ) (t : ℝ) :=
  ∑ i, ((l.x i - p i) * (l.zoom p t).read φ (pd i f) +
    l.r * (l.zoom p t).read (fun y => φ y * y i) (pd i f))

section

variable {l : Lens} {p : U} {f : U → ℝ} {t : ℝ}

theorem point_zoom (y) : (l.zoom p t).point y = p + t • ((l.x - p) + l.r • y) := by
  simp only [point, zoom, smul_add, mul_smul, add_assoc]

theorem zoom_one : l.zoom p 1 = l := by simp [zoom]

theorem deriv (h : Cut φ)
    (hf : ∀ y ∈ cup, ContDiffAt ℝ 1 f ((l.zoom p t).point y)) :
    HasDerivAt (fun s => (l.zoom p s).read φ f) (l.speed p φ f t) t := by
  let F (s) (y) := φ y * f ((l.zoom p s).point y)
  have cd (y) (hy : y ∈ cup) : ContDiffAt ℝ 1 (fun z : ℝ × U => F z.1 z.2) (t, y) := by
    refine ((h.cd.of_le (by decide : (1:ℕ∞ω) ≤ ∞)).comp contDiff_snd).contDiffAt.mul ?_
    refine (hf y hy).comp (f := fun z : ℝ × U => (l.zoom p z.1).point z.2) _ ?_
    simp only [point_zoom]
    exact (contDiff_const.add (contDiff_fst.smul (contDiff_const.add (contDiff_snd.const_smul l.r)))).contDiffAt
  refine (hasDerivAt_setIntegral_compact (f := F) cup.compact cd).congr_deriv ?_
  let d i y := pd i f ((l.zoom p t).point y)
  have hc (i) : ContinuousOn (d i) cup := fun y hy =>
    (((hf y hy).pd (m := 0) i le_rfl).continuousAt.comp
      ((l.zoom p t).cd (n := 0)).continuous.continuousAt).continuousWithinAt
  calc
    _ = ∫ y in cup, ∑ i, ((l.x i - p i) * (φ y * d i y) +
          l.r * (φ y * y i * d i y)) := by
        refine setIntegral_congr_fun cup.compact.measurableSet (fun y hy => ?_)
        have dz : HasDerivAt (fun s => (l.zoom p s).point y) (l.x - p + l.r • y) t := by
          simp only [point_zoom]
          simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (l.x - p + l.r • y)).const_add p
        have eq := ((((hf y hy).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t dz).const_mul (φ y)).deriv
        refine eq.trans ?_
        rw [fderiv_apply_eq_sum_pd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    _ = _ := by
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_add ((h.int (hc i)).const_mul _) (((h.coord i).int (hc i)).const_mul _),
              integral_const_mul, integral_const_mul]
          rfl
        · exact fun i _ => ((h.int (hc i)).const_mul _).add (((h.coord i).int (hc i)).const_mul _)

end
end Lens

theorem step {F D : Hy (ℝ → ℝ)} {a z : Hy ℝ} (haz : Ev (a < z))
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc a z) → Ev (HasDerivAt F (D t) t))
    (hc : ∀ t : Hy ℝ, Ev (t ∈ Icc a z) → D t ≲[b] A) :
    F z - F a ≲[b] (z - a) * A := by
  have hd : Ev (∀ t ∈ Icc a z, HasDerivAt F (D t) t) :=
    ev_forall.mpr fun t => ev_imp.mpr (h t)
  have ex : Ev (∃ t ∈ Ioo a z, D t = (F z - F a) / (z - a)) :=
    (haz.and hd).mono fun ⟨haz, hd⟩ => exists_hasDerivAt_eq_slope F D haz
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t (Ioo_subset_Icc_self ht))
  obtain ⟨t, ht⟩ := ev_exists.mp ex
  have he : Ev (z - a ≠ 0) := haz.mono fun h => (sub_pos.mpr h).ne'
  ugrow [hc t (ht.mono fun h => Ioo_subset_Icc_self h.1), ht.right, he]

theorem sum_cost {I : Type} [Fintype I] {F : Hy (I → ℝ)}
    (h : ∀ i : I, F i ≲[b] A) : (∑ i, F i) ≲[b] A := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; ugrow []
  | @insert i s hx ih => simp only [Finset.sum_insert hx]; exact (h i).add ih

variable {p : Hy U}

theorem sweep {a z : Hy ℝ} (haz : Ev (a < z))
    (hp : ∀ i : ι, l.x i - p i ≲[b] l.r)
    (hd : ∀ t : Hy ℝ, Ev (t ∈ Icc a z) → On (l.zoom p t) (fun x => ContDiffAt ℝ 1 f x))
    (hc : ∀ t : Hy ℝ, Ev (t ∈ Icc a z) → ∀ i : ι, Weak b (l.zoom p t) A (pd i f))
    (h : Cut φ) :
    (l.zoom p z).read φ f - (l.zoom p a).read φ f ≲[b] (z - a) * (l.r * A) :=
  step (D := l.speed p φ f) haz
    (fun t ht => (hd t ht).all.mono fun he => Lens.deriv h he)
    (fun t ht => sum_cost fun i => ((hp i).mul ((hc t ht i).test h)).add
      (Budget.Bound.rfl.mul ((hc t ht i).test (h.coord i))))

/-- Recover a pointwise bound by zooming through two ranges. -/
theorem readout {R s : Hy ℝ} (hs : Ev (s ∈ Ioo (0:ℝ) 1))
    (hp : ∀ i : ι, l.x i - p i ≲[b] l.r)
    (hd : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) → On (l.zoom p t) (fun x => ContDiffAt ℝ 1 f x))
    (lo : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 s) → ∀ i : ι, Weak b (l.zoom p t) A (pd i f))
    (hi : ∀ t : Hy ℝ, Ev (t ∈ Icc s 1) → ∀ i : ι, Weak b (l.zoom p t) B (pd i f))
    (last : Weak b l R f)
    (hA : s * l.r * A ≲[b] R)
    (hB : l.r * B ≲[b] R) :
    f p ≲[b] R := by
  obtain ⟨φ, h, he⟩ := Cut.obtain_cut
  have hs0 := hs.mono fun h => h.1
  have hs1 := hs.mono fun h => h.2
  have a := sweep hs0 hp (fun t ht => hd t ((ht.and hs1).mono fun h =>
    ⟨h.1.1, h.1.2.trans h.2.le⟩)) lo h
  have z := sweep hs1 hp (fun t ht => hd t ((ht.and hs0).mono fun h =>
    ⟨h.2.le.trans h.1.1, h.1.2⟩)) hi h
  simp only [Lens.zoom_one] at z
  have start : Ev ((l.zoom p 0).read φ f = f p) :=
    .of_forall (by intro; simp only [Lens.read, Lens.point_zoom, zero_smul, add_zero, integral_mul_const, he, one_mul])
  ugrow [a, z, hA, hB, hs0, hs1, start, last.test h]

end

section

/-!
## A hypothetical bad ball

Set up an ultralimit for the local brightness criterion and record
size estimates (including first derivatives of the two connections).
-/

abbrev G := U → Mat 4 4

structure Valid (s : Scale) (g h : G) (x : U) : Prop where
  slow : IsMetricAt 4 g x
  fast : IsMetricAt 4 h x
  cost : jnorm 4 g x ≤ s.K
  invert : ‖(g x)⁻¹‖ ≤ s.K
  vac : ricci h x = 0
  test : Test s g h x

class Scene where
  m : Hy ℕ
  s : Hy Scale
  z : Hy U
  g₀ : Hy G
  g₁ : Hy G
  huge : Huge 0 m
  good : Ev (s.Good m)
  many : Ev (m ≤ s.K)
  ric : Ev (s.K⁻¹ ≤ ‖ricci g₀ z‖)
  ok : Ev (∀ x ∈ Metric.ball z s.K⁻¹, Valid s g₀ g₁ x)
  bad : Ev (¬ NoHomothety g₁ (Metric.ball z s.K⁻¹))

open Scene
variable [Scene]

def pay := Budget.poly 0 s.K

def τ : Hy ℝ := s.r ^ (0.01 : ℝ)
def δ : Hy ℝ := τ + Real.sqrt s.e

theorem big : Huge 0 s.K := huge.mono many

private theorem pinch {a : Hy ℝ} (ha : Ev (s.K ^ m * |a| < 1)) :
    a ≺[pay] 1 := by
  refine big.strict_poly_iff.mpr fun d hd => ?_
  filter_upwards [big.one_lt, huge d hd, ha] with _ hs hm h
  rw [abs_one]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) h
  simpa only [Real.rpow_natCast_mul, Real.rpow_natCast] using
    Real.rpow_le_rpow_of_exponent_le hs.le hm.le

theorem hr : Ev (0 < s.r) := good.mono fun h => h.r_pos

theorem tiny : s.r ≺[pay] 1 :=
  pinch <| good.mono fun h => by
    rw [abs_of_pos h.r_pos, mul_comm]
    exact h.gap.trans_le (h.η_le.trans
      (Real.rpow_le_one h.r_pos.le h.r_lt.le (by norm_num)))

theorem rate : Ev (0 < τ) ∧ τ ≺[pay] 1 ∧ s.r ≐[pay] τ ^ 100 := by
  unfold τ; ugrow [hr, tiny]

theorem loss : Ev (0 < δ) ∧ δ ≺[pay] 1 ∧ τ ≲[pay] δ ∧ s.e ≲[pay] δ ^ 2 := by
  have hp := good.mono fun h => h.e_pos
  have ht : s.e ≺[pay] 1 :=
    pinch <| good.mono fun h => by rw [abs_of_pos h.e_pos, mul_comm]; exact h.gain
  unfold δ; ugrow [hp, ht, rate]

theorem cap : s.K ≐[pay] 1 := big.same_poly

theorem eta : Ev (0 < s.η) ∧ s.η ≲[pay] τ ^ 99 := by
  have hp := good.mono fun h => h.η_pos
  ugrow [hp, good.mono fun h => h.η_le, rate, hr]

def Here (x : Hy U) := Ev (x ∈ Metric.ball z s.K⁻¹)

variable {x : Hy U}

theorem here (h : ‖x - z‖ ≺₀[pay] 1) : Here x := by
  simp only [Here, Metric.mem_ball, dist_eq_norm]
  ugrow [h, cap, big.pos]

namespace Here

theorem center : Here z := big.pos.mono fun h => Metric.mem_ball_self (inv_pos.mpr h)

variable (hx : Here x)
include hx

theorem valid : Ev (Valid s g₀ g₁ x) :=
  (ok.and hx).mono fun h => h.1 _ h.2

theorem slow : JetAt pay 4 1 g₀ x :=
  .of_bound cap.1 (hx.valid.mono fun h => ⟨h.slow.contDiffAt, h.cost⟩)

theorem invert : ‖(g₀ x)⁻¹‖ ≲[pay] 1 :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (hx.valid.mono fun h => h.invert)).trans cap.1

/-- This is what we use of `Single.jet`; we don't need 50 derivatives. -/
theorem jet : JetAt pay 2 1 (fun y => osc s g₀ g₁ (x + s.r • y)) 0 := by
  refine JetAt.of_bound cap.1 ?_
  filter_upwards [hx.valid] with _ h
  refine ⟨?_, (jnorm_mono (by decide) ..).trans h.test.osc.jet.le⟩
  refine ContDiffAt.comp (g := osc s g₀ g₁) _ ?_ (contDiffAt_const.add (contDiffAt_id.const_smul s.r))
  rw [smul_zero, add_zero]
  exact (((h.fast.contDiffAt.sub h.slow.contDiffAt).const_smul s.r⁻¹)).of_le (by decide)

theorem oscVal : ‖osc s g₀ g₁ x‖ ≲[pay] 1 := by
  simpa only [smul_zero, add_zero] using hx.jet.val

theorem diff : ‖g₁ x - g₀ x‖ ≲[pay] s.r := by
  have h := hx.oscVal
  simp only [osc, norm_smul, Real.norm_eq_abs] at h
  ugrow [h, hr]

omit hx in
theorem wide : Ev (1 ≤ s.r⁻¹) := by ugrow [hr, tiny]

theorem fast : ZoomAt pay 2 s.r⁻¹ g₁ x := by
  have h : ZoomAt pay 2 s.r⁻¹ (fun y => g₁ y - g₀ y) x := by
    refine (ZoomAt.iff_zoom wide).mpr ⟨hx.diff.trans tiny.bound, ?_⟩
    refine (hx.jet.sub (.const hx.oscVal)).congr (.of_forall ?_)
    intro; refine Eventually.of_forall fun y => ?_
    rw [ZoomAt.zoom, inv_inv, smul_sub]; rfl
  simpa only [sub_add_cancel] using h.add (.of_jet (hx.slow.of_le (.of_forall (by intro; decide))))

end Here

theorem Here.fast_invert (hx : Here x) :
    (‖(g₁ x)⁻¹‖ ≲[pay] 1) ∧ (‖(g₀ x)⁻¹ - (g₁ x)⁻¹‖ ≲[pay] s.r) := by
  let C := ‖(matrixMulB : Mat 4 4 →L[ℝ] Mat 4 4 →L[ℝ] Mat 4 4)‖
  have mul (A B : Mat 4 4) : ‖A * B‖ ≤ C * ‖A‖ * ‖B‖ := matrixMulB.le_opNorm₂ A B
  have h : Ev (‖(g₀ x)⁻¹ - (g₁ x)⁻¹‖ ≤
      C * (C * ‖(g₀ x)⁻¹‖ * ‖g₁ x - g₀ x‖) * ‖(g₁ x)⁻¹‖) := by
    filter_upwards [hx.valid] with _ h
    rw [Matrix.inv_sub_inv]
    · refine (mul ..).trans ?_
      gcongr; exact mul ..
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
      exact iff_of_true h.slow.isUnit_det h.fast.isUnit_det
  have tri : Ev (‖(g₁ x)⁻¹‖ ≤ ‖(g₀ x)⁻¹‖ + ‖(g₀ x)⁻¹ - (g₁ x)⁻¹‖) :=
    .of_forall (by intro; simpa only [sub_sub_cancel] using norm_sub_le (g₀ x)⁻¹ ((g₀ x)⁻¹ - (g₁ x)⁻¹))
  ugrow [tri, h, hx.diff, hx.invert, tiny]

variable {g : Hy G} {k : ℕ}

private theorem jet_mul {f : Hy G} (hf : JetAt pay k 1 f x) (hg : JetAt pay k 1 g x) :
    JetAt pay k 1 (fun y => f y * g y) x := by
  simpa only [matrixMulB_apply, one_mul] using hf.bilinear matrixMulB hg (.const k)

private theorem jet_inv (h : JetAt pay k 1 g x) (hd : Ev (IsUnit (g x).det))
    (hi : ‖(g x)⁻¹‖ ≲[pay] 1) : JetAt pay k 1 (fun y => (g y)⁻¹) x := by
  have fr : JetAt pay k 1 (fun _ => (g x)⁻¹) x := .const hi
  have one : JetAt pay k 1 (fun A : Mat 4 4 => A⁻¹) 1 :=
    .of_near (contDiffAt_matrix_inv (by simp)) tendsto_const_nhds
  have at_one : JetAt pay k 1 (fun A : Mat 4 4 => A⁻¹) ((g x)⁻¹ * g x) :=
    one.congr_point (hd.mono fun h => (Matrix.nonsing_inv_mul _ h).symm)
  have same := (jet_mul fr h).comp_left at_one (.const k)
  refine (jet_mul same fr).congr (hd.mono fun hd => Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hd, mul_assoc,
    Matrix.mul_nonsing_inv _ hd, mul_one]

def C (g : G) (i j k : ι) (x : U) := christ g x i j k
def B (g : G) (i j : ι) (x : U) := (g x)⁻¹ i j

private theorem jet_C {A : Hy ℝ} (hg : JetAt pay (k + 1) A g x)
    (hi : JetAt pay k 1 (fun y => (g y)⁻¹) x) (i j p) :
    JetAt pay k A (C g i j p) x := by
  have D (a b c : ι) : JetAt pay k A (fun y => pd a g y b c) x :=
    (hg.pd (k := k) a).map (entryL b c)
  have row (l) := (hi.map (entryL i l)).mul
    (((D j p l).add (D p j l)).sub (D l j p)) (.const k)
  have jc : JetAt pay k 1 (fun _ => (2:ℝ)⁻¹) x := .const (.const _)
  exact (jc.mul (.sum (fun l _ => row l)) (.const k)).mono (by ugrow [])

theorem val {k : ℕ} {f : Hy (U → ℝ)} {A} (h : JetAt pay k A f x) : f x ≲[pay] A := by
  have h := h.val
  simp only [Real.norm_eq_abs] at h
  ugrow [h]

def gap (i j : ι) : Hy (U → ℝ) := fun y => g₁ y i j - g₀ y i j

namespace Here
variable (hx : Here x)
include hx

theorem macrojet : JetAt pay 4 1 (fun y => (g₀ y)⁻¹) x :=
  jet_inv hx.slow (hx.valid.mono fun h => h.slow.isUnit_det) hx.invert

theorem inv (i j) : JetAt pay 4 1 (B g₀ i j) x :=
  hx.macrojet.map (entryL i j)

theorem micro : JetAt pay 1 1 g₁ x :=
  hx.fast.jet_one (.of_forall (by intro; decide))

theorem fine : JetAt pay 2 s.r⁻¹ g₁ x :=
  (hx.fast.jet' (j := 2) wide (.of_forall le_rfl)).mono (by simp; exact .rfl)

theorem microjet : JetAt pay 1 1 (fun y => (g₁ y)⁻¹) x :=
  jet_inv hx.micro (hx.valid.mono fun h => h.fast.isUnit_det) hx.fast_invert.1

theorem slowC (i j k) : JetAt pay 3 1 (C g₀ i j k) x :=
  jet_C hx.slow (hx.macrojet.of_le (.of_forall (by intro; decide))) i j k

theorem fastC (i j k) : JetAt pay 1 s.r⁻¹ (C g₁ i j k) x :=
  jet_C hx.fine hx.microjet i j k

theorem bounded (i j k) : C g₁ i j k x ≲[pay] 1 :=
  val (jet_C (k := 0) hx.micro (hx.microjet.of_le (.of_forall (by intro; decide))) i j k)

theorem gap1 (i j) : JetAt pay 1 1 (gap i j) x :=
  (hx.micro.sub (hx.slow.of_le (.of_forall (by intro; decide)))).map (entryL i j)

theorem gap2 (i j) : JetAt pay 2 s.r⁻¹ (gap i j) x :=
  (hx.fine.sub ((hx.slow.of_le (.of_forall (by intro; decide))).mono
    (by ugrow [hr, tiny]))).map (entryL i j)

theorem short (i j) : gap i j x ≲[pay] s.r :=
  Budget.Bound.trans (.of_abs_le (.of_forall
    (le_trans (Matrix.norm_entry_le_entrywise_sup_norm (g₁ x - g₀ x) (i := i) (j := j)) (le_abs_self _)))) hx.diff

end Here

def fragment (a b i j : ι) : Hy (U → ℝ) := fun y => B g₀ a b y * gap i j y

namespace Here

variable (hx : Here x)
include hx

theorem layer (a b i j) : JetAt pay 2 s.r⁻¹ (fragment a b i j) x :=
  (((hx.inv a b).of_le (.of_forall (by intro; decide))).mul (hx.gap2 i j) (.const 2)).mono (by ugrow [])

theorem small (a b i j) : fragment a b i j x ≲[pay] s.r := by
  simpa only [one_mul, fragment] using (val (hx.inv a b)).mul (hx.short i j)

private theorem drop (a b i j k) :
    B g₁ a b x * pd k g₁ x i j - B g₀ a b x * pd k g₀ x i j -
      pd k (fragment a b i j) x ≲[pay] s.r := by
  have e : B g₀ a b x - B g₁ a b x ≲[pay] s.r :=
    Budget.Bound.trans (.of_abs_le (.of_forall
      (le_trans (Matrix.norm_entry_le_entrywise_sup_norm ((g₀ x)⁻¹ - (g₁ x)⁻¹)
        (i := a) (j := b)) (le_abs_self _)))) hx.fast_invert.2
  have w : pd k g₁ x i j ≲[pay] 1 := val ((hx.micro.pd (k := 0) k).map (entryL i j))
  have p := (e.mul w).neg
  have q := (val ((hx.inv a b).pd (k := 3) k)).mul (hx.short i j)
  simp only [mul_one, one_mul] at p q
  refine Budget.Bound.trans (.of_ev_eq ?_) (p.sub q)
  filter_upwards [hx.micro.cd, hx.slow.cd, (hx.inv a b).cd, (hx.gap1 i j).cd] with _ h₁ h₀ hb hg
  have h := h₁.differentiableAt (by decide)
  have g := h₀.differentiableAt (by decide)
  unfold fragment
  rw [pd_fun_mul (hb.differentiableAt (by decide)) (hg.differentiableAt (by decide))]
  unfold gap
  rw [pd_fun_sub (h.matrix_elem i j) (g.matrix_elem i j), pd_matrix_elem h, pd_matrix_elem g]
  ring

end Here

def first (i j k : ι) : Hy (U → ℝ) :=
  fun y => 2⁻¹ * ∑ l,
    (pd j (fragment i l k l) y + pd k (fragment i l j l) y - pd l (fragment i l j k) y)

theorem Here.bill (hx : Here x) (i j k) :
    C g₁ i j k x - C g₀ i j k x - first i j k x ≲[pay] s.r := by
  simp only [C, christ, first, ← mul_sub, ← Finset.sum_sub_distrib]
  refine (Budget.Bound.mul (.const _) (sum_cost (A := s.r) (fun l => ?_))).trans (by ugrow [])
  have h := ((hx.drop i l k l j).add (hx.drop i l j l k)).sub (hx.drop i l j k l)
  exact Budget.Bound.trans (.of_ev_eq (.of_forall (by intro; unfold B; ring))) h

theorem Here.cd_first (hx : Here x) (i j k) :
    Ev (ContinuousAt (first i j k) x) := by
  have q a b c d p := (hx.layer a b c d).pd (k := 1) p
  have rows := JetAt.sum (s := Finset.univ) fun l _ =>
    ((q i l k l j).add (q i l j l k)).sub (q i l j k l)
  exact rows.cd.mono fun h => continuousAt_const.mul h.continuousAt

theorem weak_C {l : Hy Lens}
    (field : ∀ y : Hy U, Ev (y ∈ cup) → Here (l.point y))
    (hp : Ev (0 < l.r)) (hr : l.r ≲[pay] 1) (i j k : ι) :
    Weak pay l (s.r / l.r) (fun x => C g₁ i j k x - C g₀ i j k x) := by
  have piece (a b c d p) : Weak pay l (s.r / l.r) (pd p (fragment a b c d)) :=
    (Weak.strong (fun y hy => ((field y hy).layer a b c d).cd.mono fun h => h.continuousAt)
      (fun y hy => (field y hy).small a b c d)).diff (fun y hy =>
        ((field y hy).layer a b c d).cd.mono fun h => h.of_le (by decide)) p hp
  have main : Weak pay l (s.r / l.r) (first i j k) :=
    Weak.mul (.const _) (.sum fun n =>
      ((piece i n k n j).add (piece i n j n k)).sub (piece i n j k n))
  have err : Weak pay l s.r (fun x => C g₁ i j k x - C g₀ i j k x - first i j k x) := by
    refine Weak.strong (fun y hy => ?_) fun y hy => (field y hy).bill i j k
    have e := field y hy
    filter_upwards [(e.fastC i j k).cd, (e.slowC i j k).cd, e.cd_first i j k] with _ h g q
    exact (h.continuousAt.sub g.continuousAt).sub q
  simpa only [sub_add_cancel] using ((err.mono (by ugrow [hp, hr])).add main)

/-! ## Oscillation on a segment -/

omit [Scene] in
theorem along (f : U → ℝ) {x v : U} {t : ℝ} (hf : DifferentiableAt ℝ f (x + t • v)) :
    HasDerivAt (fun u : ℝ => f (x + u • v)) (fderiv ℝ f (x + t • v) v) t := by
  have e := ((hasDerivAt_id' t).smul_const v).const_add x
  rw [one_smul] at e
  exact hf.hasFDerivAt.comp_hasDerivAt t e

theorem coord {v : Hy U} {A : Hy ℝ} (h : ‖v‖ ≲[pay] A) (i : ι) : v i ≲[pay] A :=
  Budget.Bound.trans (.of_abs_le (.of_forall (le_trans (norm_le_pi_norm v i) (le_abs_self _)))) h

theorem travel {S : Hy (Set U)} {y : Hy U} {f : Hy (U → ℝ)} {A : Hy ℝ}
    (hs : Ev (Convex ℝ S)) (hx : Ev (x ∈ S)) (hy : Ev (y ∈ S))
    (h : ∀ z : Hy U, Ev (z ∈ S) →
      Ev (DifferentiableAt ℝ f z) ∧ ∀ i : ι, pd i f z ≲[pay] A) :
    f y - f x ≲[pay] ‖y - x‖*A := by
  have path (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 1)) : Ev (x + t • (y - x) ∈ S) := by
    filter_upwards [hs, hx, hy, ht] with _ hs hx hy ht
    have e := hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)
    rwa [sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc, ←smul_sub] at e
  have cost (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 1)) :
      fderiv ℝ f (x + t • (y - x)) (y - x) ≲[pay] ‖y - x‖*A := by
    simp only [fderiv_apply_eq_sum_pd, smul_eq_mul]
    exact sum_cost fun i => (coord .rfl i).mul ((h _ (path t ht)).2 i)
  simpa only [one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, one_mul] using step
    (F := fun t => f (x + t • (y - x))) (D := fun t => fderiv ℝ f (x + t • (y - x)) (y - x)) (.of_forall zero_lt_one)
    (fun t ht => (h _ (path t ht)).1.mono fun e => along _ e) cost

theorem link {n : ℕ} {f : Hy (U → ℝ)} {A : Hy ℝ} {y : Hy U}
    (h : ∀ z, Here z → JetAt pay (n + 1) A f z) (hx : Here x) (hy : Here y) :
    f y - f x ≲[pay] ‖y - x‖*A :=
  travel (S := Metric.ball Scene.z s.K⁻¹) (.of_forall (by intro; exact convex_ball ..)) hx hy fun z hz =>
    ⟨(h z hz).cd.mono fun e => e.differentiableAt (by simp), fun i => val ((h z hz).pd i)⟩

end

section

/-!
## The hypothetical field

Obtain an infinitesimal homothety X normalized on a box of radius
τ³² around the bright point; estimate its derivative. The critical
estimate is an improvement over naive interpolation between X and
its second derivatives. In weak testing, the Hessian costs only the
first derivative plus the connection times X over scale — by
preservation of the connection. We can use this from box scale down
to τ⁶⁵ (then resume pointwise estimates).
-/

section Normalizing

variable {g : G} {z : U} {r l q : ℝ}

def weight (X : U → U) (q : ℝ) (x : U) : ℝ := max ‖X x‖ (q * ‖jacmat X x‖)

structure Shot (g : G) (z : U) (l q : ℝ) (X : U → U) (p : U) (c : ℝ) : Prop where
  good : ∀ x ∈ Metric.closedBall z l, ContDiffAt ℝ 4 X x ∧
    (lieDeriv X g =ᶠ[𝓝 x] c • g) ∧ weight X q x ≤ 1
  loc : p ∈ Metric.closedBall z l
  top : weight X q p = 1

private theorem shot [KillingAPI]
    (hg : ∀ x ∈ Metric.ball z r, IsMetricAt 4 g x)
    (hb : ¬ NoHomothety g (Metric.ball z r)) (hl : 0 < l) (hr : l < r) :
    ∃ X p c, Shot g z l q X p c := by
  rw [noHomothety_iff] at hb
  push Not at hb
  obtain ⟨Y, c, hy, he, hn⟩ := hb
  have sub := Metric.closedBall_subset_ball (x := z) hr
  have hz := Metric.mem_closedBall_self (x := z) hl.le
  let X x := (g x)⁻¹ *ᵥ Y x
  have hx (x) (h : x ∈ Metric.ball z r) : ContDiffAt ℝ 4 X x :=
    ((hg x h).contDiffAt.matrix_inv (hg x h).det_ne).matrix_mulVec
      (KillingAPI.boot (n := 4) (hg x h) (hy x h) (he.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds h)))
  have lie (x) (h : x ∈ Metric.ball z r) : lieDeriv X g x = c • g x :=
    ((hg x h).of_le (by decide)).symgrad_eq_lieDeriv ((hy x h).differentiableAt
      (by decide)) |>.symm.trans (he h)
  have cont : ContinuousOn (weight X q) (Metric.closedBall z l) := by
    intro x h
    have cd := hx x (sub h)
    exact (cd.continuousAt.norm.sup ((continuousAt_const (y := q)).mul
      (cd.jacmat (r := 0) (by decide)).continuousAt.norm)).continuousWithinAt
  obtain ⟨p, hp, hmax⟩ := (isCompact_closedBall ..).exists_isMaxOn ⟨z, hz⟩ cont
  have nice : 0 < weight X q p := by
    by_contra! h
    have vanish : Y =ᶠ[𝓝 z] 0 := by
      filter_upwards [Metric.closedBall_mem_nhds z hl] with x hx
      have e : X x = 0 := norm_le_zero_iff.mp ((le_max_left ..).trans ((hmax hx).trans h))
      have f := congrArg (Matrix.mulVec (g x)) e
      unfold X at f
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hg x (sub hx)).isUnit_det,
        Matrix.one_mulVec, Matrix.mulVec_zero] at f
    exact hn (KillingAPI.propagate Metric.isOpen_ball (convex_ball ..).isPreconnected
      (fun x h => (hg x h).of_le (by decide)) hy he (sub hz) vanish.self_of_nhds
        (by rw [vanish.fderiv_eq]; simp))
  let a := (weight X q p)⁻¹
  have pos : 0 ≤ a := (inv_pos.mpr nice).le
  have jac (x) : jacmat (a • X) x = a • jacmat X x := by
    ext
    simp only [jacmat_apply, pd_const_smul]; rfl
  have chw (x) : weight (a • X) q x = a * weight X q x := by
    rw [weight, weight, Pi.smul_apply, jac, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg pos, mul_left_comm q, mul_max_of_nonneg _ _ pos]
  have top : weight (a • X) q p = 1 := by rw [chw]; exact inv_mul_cancel₀ nice.ne'
  refine ⟨a • X, p, a * c, ?_, hp, top⟩
  intro x h
  refine ⟨(hx x (sub h)).const_smul a, ?_, ?_⟩
  · filter_upwards [Metric.isOpen_ball.eventually_mem (sub h)] with y hy
    rw [Pi.smul_apply, mul_smul, ← lie y hy, lieDeriv, jac, Matrix.transpose_smul,
      smul_mul_assoc, mul_smul_comm, Pi.smul_apply, map_smul, ← smul_add, ← smul_add]; rfl
  · rw [← top, chw, chw]
    exact mul_le_mul_of_nonneg_left (hmax h) pos

end Normalizing

open Scene
variable [Scene]

def box : Hy Lens := ⟨z, τ ^ 32⟩
def Inside (x : Hy U) := Ev (x ∈ Metric.closedBall z (τ ^ 32))

theorem box_rate : Ev (0 < τ ^ 32) ∧ Ev (τ ^ 32 < s.K⁻¹) := by ugrow [rate, cap, big.pos]

class Ghost where
  X : Hy (U → U)
  peak : Hy U
  c : Hy ℝ
  shot : Ev (Shot g₁ z (τ ^ 32) (τ ^ 36) X peak c)

theorem ghost [KillingAPI] : Nonempty Ghost := by
  have ex : Ev (∃ X p c, Shot g₁ z (τ ^ 32) (τ ^ 36) X p c) := by
    filter_upwards [ok, bad, box_rate.1, box_rate.2] with _ ok bad h r
    exact shot (fun _ hx => (ok _ hx).fast) bad h r
  obtain ⟨X, h⟩ := ev_exists.mp ex
  obtain ⟨p, h⟩ := ev_exists.mp h
  obtain ⟨c, h⟩ := ev_exists.mp h
  exact ⟨X, p, c, h⟩

variable {x : Hy U}

theorem Inside.here (hx : Inside x) : Here x :=
  (box_rate.2.and hx).mono fun h => Metric.closedBall_subset_ball h.1 h.2

omit [Scene] in
theorem pd_C {g : G} {x : U} (h : IsMetricAt 4 g x) (a b c i) :
    pd i (C g a b c) x = pd i (christ g) x a b c := by
  have d := (h.christ_contDiffAt (s := 1) (by decide)).differentiableAt (by decide)
  have e := differentiableAt_pi.mp d a
  have f := differentiableAt_pi.mp e b
  unfold C
  rw [pd_apply f, pd_apply e, pd_apply d]

open Ghost
variable [Ghost]

def F (a : ι) : Hy (U → ℝ) := fun x => X x a
def J (a b : ι) : Hy (U → ℝ) := fun x => jacmat X x a b

namespace Inside
variable (hx : Inside x)
include hx

theorem data : Ev (ContDiffAt ℝ 4 X x ∧ (lieDeriv X g₁ =ᶠ[𝓝 x] c • g₁) ∧ weight X (τ ^ 36) x ≤ 1) :=
  (Ghost.shot.and hx).mono fun h => h.1.good x h.2

theorem field (a) : Ev (ContDiffAt ℝ 4 (F a) x) :=
  hx.data.mono fun h => contDiffAt_pi.mp h.1 a

theorem jac (a b) : Ev (ContDiffAt ℝ 3 (J a b) x) :=
  hx.data.mono fun h => (h.1.jacmat (r := 3) (by decide)).matrix_elem a b

theorem pdF (a b) : Ev (pd b (F a) x = J a b x) :=
  hx.data.mono fun h => pd_apply (h.1.differentiableAt (by decide)) a

theorem cost (a) : F a x ≲[pay] 1 :=
  coord (.of_le (.of_forall (norm_nonneg (X x))) (hx.data.mono fun h =>
    (le_max_left ..).trans h.2.2)) a

theorem raw (a b) : J a b x ≲[pay] (τ ^ 36)⁻¹ := by
  have e : Ev (τ ^ 36 * ‖jacmat X x‖ ≤ 1) :=
    hx.data.mono fun h => (le_max_right ..).trans h.2.2
  have h : Ev (|J a b x| ≤ ‖jacmat X x‖) :=
    .of_forall (Matrix.norm_entry_le_entrywise_sup_norm (jacmat X x) (i := a) (j := b))
  ugrow [rate, h, e]

/-- Infinitesimal preservation of the Levi-Civita connection. -/
theorem transport (a j k) :
    pd j (J a k) x + ∑ i, F i x * pd i (C g₁ a j k) x ≲[pay] (τ ^ 36)⁻¹ := by
  have C₁ := sum_cost fun i => (hx.raw a i).mul (hx.here.bounded i j k)
  have C₂ := sum_cost fun i => (hx.here.bounded a i k).mul (hx.raw i j)
  have C₃ := sum_cost fun i => (hx.here.bounded a j i).mul (hx.raw i k)
  simp only [mul_one, one_mul] at C₁ C₂ C₃
  refine Budget.Bound.trans (.of_ev_eq ?_) ((C₁.sub C₂).sub C₃)
  filter_upwards [hx.data, hx.here.valid] with _ h e
  have id := Killing.infinitesimal_christ (e.fast.of_le (by decide)) h.1 h.2.1 a j k
  simp only [fderiv_apply_eq_sum_pd (christ g₁), Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at id
  simp only [pd_C e.fast]
  unfold F J C
  rw [pd_matrix_elem ((h.1.jacmat (r := 1) (by decide)).differentiableAt (by decide)), id]
  abel

theorem hard (a j k) : pd j (J a k) x ≲[pay] s.r⁻¹ := by
  have h := sum_cost fun i => (hx.cost i).mul (val ((hx.here.fastC a j k).pd (k := 0) i))
  ugrow [h, hx.transport a j k, rate]

theorem soft (a j k) :
    pd j (J a k) x + ∑ i, pd i (fun y => F i y * C g₁ a j k y) x ≲[pay] (τ ^ 36)⁻¹ := by
  have h : (∑ i, (pd i (fun y => F i y * C g₁ a j k y) x - F i x * pd i (C g₁ a j k) x)) ≲[pay] (τ ^ 36)⁻¹ := by
    refine sum_cost fun i => ?_
    have p := (hx.raw i i).mul (hx.here.bounded a j k)
    simp only [mul_one] at p
    refine Budget.Bound.trans (.of_ev_eq ?_) p
    filter_upwards [hx.field i, hx.pdF i i, (hx.here.fastC a j k).cd] with _ hf h hc
    rw [pd_fun_mul (hf.differentiableAt (by decide)) (hc.differentiableAt (by decide)), h, add_sub_cancel_right]
  simp only [Finset.sum_sub_distrib] at h
  simpa only [add_assoc, add_sub_cancel] using (hx.transport a j k).add h

theorem cdF (a) : Ev (ContDiffAt ℝ 1 (F a) x) :=
  (hx.field a).mono fun h => h.of_le (by decide)

theorem cdJ (a k) : Ev (ContDiffAt ℝ 1 (J a k) x) :=
  (hx.jac a k).mono fun h => h.of_le (by decide)

theorem regular (a j k) : Ev (ContinuousAt (pd j (J a k)) x) :=
  (hx.cdJ a k).mono fun h => (h.pd (m := 0) j le_rfl).continuousAt

end Inside

variable {l : Hy Lens}

def Fits (l : Hy Lens) := ∀ y : Hy U, Ev (y ∈ cup) → Inside (l.point y)

theorem weak_hess (hl : Fits l) (size : Ev (τ ^ 65 ≤ l.r)) (a j k) :
    Weak pay l (τ ^ 65)⁻¹ (pd j (J a k)) := by
  have p (i) : Weak pay l (τ ^ 65)⁻¹ (pd i (fun y => F i y * C g₁ a j k y)) := by
    have cd : On l (fun y => ContDiffAt ℝ 1 (fun u => F i u * C g₁ a j k u) y) := by
      intro y hy
      have e := hl y hy
      filter_upwards [e.cdF i, (e.here.fastC a j k).cd] with _ hf hc using hf.mul hc
    exact ((Weak.strong (fun y hy => (cd y hy).mono fun h => h.continuousAt)
      (fun y hy => ((hl y hy).cost i).mul ((hl y hy).here.bounded a j k))).diff cd i
      (by ugrow [size, rate])).mono (by ugrow [size, rate])
  refine (Weak.sum p).neg.fuzz (fun y hy => (hl y hy).regular a j k) (fun y hy => ?_)
  simp only [sub_neg_eq_add]
  exact ((hl y hy).soft a j k).trans (by ugrow [rate])

omit [Ghost] in
theorem fit_box : Fits box := by
  intro y hy
  filter_upwards [hy, box_rate.1] with _ h p
  simp only [cup, Metric.mem_closedBall, dist_zero_right] at h
  simp only [box, Lens.point, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos p]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h p.le

omit [Ghost] in
theorem Fits.zoom (h : Fits l) (hx : Inside x) {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) :
    Fits (l.zoom x t) := by
  intro y hy
  filter_upwards [hx, ht, h y hy] with _ hx ht hy
  have e := convex_closedBall _ _ hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)
  rw [Lens.point_zoom]
  rwa [sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc, ←smul_sub, Lens.point,
    ← sub_add_eq_add_sub] at e

theorem last (a b) : Weak pay box (τ ^ 35)⁻¹ (J a b) := by
  have cd : On box (fun x => ContDiffAt ℝ 1 (F a) x) :=
    fun y hy => (fit_box y hy).cdF a
  have raw := (Weak.strong (fun y hy => (cd y hy).mono fun h => h.continuousAt)
    (fun y hy => (fit_box y hy).cost a)).diff cd b box_rate.1
  exact (raw.congr (fun y hy => (fit_box y hy).pdF a b)).mono (by simp only [box]; ugrow [rate])

omit [Ghost] in
theorem Inside.dist (hx : Inside x) : ‖z - x‖ ≲[pay] τ ^ 32 :=
  .of_le (.of_forall (norm_nonneg _)) (hx.mono fun h => by
    rw [←dist_eq_norm, dist_comm]; exact h)

theorem Inside.gain (hx : Inside x) (a b) : J a b x ≲[pay] (τ ^ 35)⁻¹ := by
  have hs : Ev (τ ^ 33 ∈ Ioo (0:ℝ) 1) := ev_and.mpr ⟨by ugrow [rate], by ugrow [rate]⟩
  refine readout (l := box) (A := s.r⁻¹) (B := (τ ^ 65)⁻¹) hs
    (fun i => coord hx.dist i)
    (fun t ht y hy => (fit_box.zoom hx ht y hy).cdJ a b) ?_ ?_ (last a b)
    (by simp only [box]; ugrow [rate]) (by simp only [box]; ugrow [rate])
  · intro t ht i
    have fit := fit_box.zoom hx (t := t) ((ht.and hs).mono fun h =>
      ⟨h.1.1, h.1.2.trans h.2.2.le⟩)
    exact Weak.strong (fun y hy => (fit y hy).regular a i b) (fun y hy => (fit y hy).hard a i b)
  · intro t ht i
    have fit := fit_box.zoom hx (t := t) ((ht.and hs).mono fun h =>
      ⟨h.2.1.le.trans h.1.1, h.1.2⟩)
    refine weak_hess fit ?_ a i b
    filter_upwards [ht, box_rate.1] with _ ht hp
    exact (pow_add τ 33 32).le.trans (mul_le_mul_of_nonneg_right ht.1 hp.le)

theorem spot : Inside peak := Ghost.shot.mono fun h => h.loc

def v : Hy U := X peak

omit [Ghost] in
theorem matrix {M : Hy (Mat 4 4)} {A} (h : ∀ i j : ι, M i j ≲[pay] A) :
    ‖M‖ ≲[pay] A := by
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    (sum_cost fun ij : ι × ι => (h ij.1 ij.2).abs)
  refine .of_forall ?_
  intro
  exact (Matrix.norm_le_iff (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i j =>
    Finset.single_le_sum (f := fun p : ι × ι => |M p.1 p.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))

theorem unit : Ev (‖v‖ = 1) := by
  have h : ‖jacmat X peak‖ ≲[pay] (τ ^ 35)⁻¹ := matrix spot.gain
  have e : Ev (τ ^ 36 * ‖jacmat X peak‖ < 1) := by ugrow [rate, h]
  filter_upwards [Ghost.shot, e] with _ g e
  have top := g.top
  unfold weight at top
  exact ((max_choice ‖X peak‖ _).resolve_right (by rw [top]; exact ne_of_gt e)).symm.trans top

theorem Inside.shift (hx : Inside x) (a) :
    F a x - v a ≲[pay] ‖x - peak‖ * (τ ^ 35)⁻¹ := by
  refine travel (S := Metric.closedBall z (τ ^ 32)) (.of_forall (by intro; exact convex_closedBall ..))
    spot hx ?_
  intro y hy
  change Inside y at hy
  exact ⟨(hy.cdF a).mono (fun h => h.differentiableAt (by decide)),
    fun i => Budget.Bound.trans (.of_ev_eq (hy.pdF a i)) (hy.gain a i)⟩

/-! ## Localize near the maximizer -/

def center : Hy U := peak + τ ^ 8 • (z - peak)
def scope : Hy Lens := ⟨center, τ ^ 42⟩

theorem margin : Ev (‖center - z‖ ≤ τ ^ 32 - τ ^ 40) := by
  have k : Ev (τ ^ 8 < 1) := by ugrow [rate]
  filter_upwards [spot, k] with _ h k
  have eq : center - z = (1 - τ ^ 8) • (peak - z) := by
    rw [center, sub_smul, one_smul, smul_sub, smul_sub]; abel
  have p := sub_nonneg.mpr k.le
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg p]
  rw [Metric.mem_closedBall, dist_eq_norm] at h
  refine (mul_le_mul_of_nonneg_left h p).trans ?_
  rw [sub_mul, one_mul, ←pow_add]

def Focus (x : Hy U) := ‖x - center‖ ≲[pay] τ ^ 42

theorem focus {y : Hy U} (hy : Ev (y ∈ cup)) : Focus (scope.point y) := by
  simp only [cup, Metric.mem_closedBall, dist_zero_right] at hy
  simp only [Focus, scope, Lens.point, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  ugrow [hy]

namespace Focus

variable (hx : Focus x)
include hx

theorem inside : Inside x := by
  unfold Focus at hx
  have h : Ev (‖x - center‖ ≤ τ ^ 40) := by ugrow [rate, hx]
  filter_upwards [margin, h] with _ h k
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub x center z).trans
    ((add_le_add k h).trans (by rw [add_sub_cancel]))

theorem near : ‖x - peak‖ ≲[pay] τ ^ 40 := by
  have h : ‖center - peak‖ ≲[pay] τ ^ 40 := by
    simp only [center, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    ugrow [spot.dist]
  exact Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le_norm_sub_add_norm_sub x center peak)))
    ((Budget.Bound.trans hx (by ugrow [rate])).add h)

theorem plus {u : Hy U} (hu : ‖u‖ ≲[pay] τ ^ 42) : Focus (x + u) := by
  simp only [Focus, ←sub_add_eq_add_sub]
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
    (Budget.Bound.add hx hu)

theorem here : Here x := hx.inside.here

theorem ray {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) : Focus (x + (t * s.η) • v) := by
  have h : t ≲[pay] 1 := .of_le (ht.mono fun h => h.1) (ht.mono fun h => h.2)
  refine hx.plus ?_
  simp only [norm_smul, Real.norm_eq_abs]
  ugrow [unit, h, eta, rate]

theorem beam (a j k) :
    s.η * (pd j (J a k) x + fderiv ℝ (C g₁ a j k) x v) ≲[pay] τ ^ 4 := by
  have h := sum_cost fun i => (hx.inside.shift i).mul (val ((hx.here.fastC a j k).pd (k := 0) i))
  simp only [sub_mul, Finset.sum_sub_distrib] at h
  simp only [fderiv_apply_eq_sum_pd, smul_eq_mul]
  have hh := hx.inside.transport a j k
  have r := ((hh.trans (show (τ ^ 36)⁻¹ ≲[pay] (τ ^ 95)⁻¹ by ugrow [rate])).sub
    (h.trans (by ugrow [hx.near, rate])))
  simp only [add_sub_assoc, sub_sub_cancel] at r
  ugrow [r, eta, rate]

end Focus

end

section

/-!
## The special direction on the smaller box

Average along short segments in this direction. Test stability gives
approximate agreement with the macro connection after averaging;
infinitesimal connection preservation gives a potential for the
oscillating part.
-/

open Scene Ghost MeasureTheory
variable [Scene]

local notation "I" => Icc (0:ℝ) 1

def RayCD (F : Hy (ℝ → ℝ)) :=
  ∀ t : Hy ℝ, Ev (t ∈ I) → Ev (ContinuousAt F t)

structure Light (A : Hy ℝ) (F : Hy (ℝ → ℝ)) : Prop where
  cd : RayCD F
  cost : (∫ t in (0:ℝ)..1, F t) ≲[pay] A

section
variable {A B : Hy ℝ} {f g : Hy (ℝ → ℝ)}

omit [Scene] in
theorem RayCD.int (h : RayCD f) : Ev (IntervalIntegrable f volume 0 1) := by
  have hc : Ev (∀ t ∈ I, ContinuousAt f t) := ev_forall.mpr fun t => ev_imp.mpr (h t)
  refine hc.mono fun h => ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => (h t ht).continuousWithinAt

theorem flux (h : ∀ t : Hy ℝ, Ev (t ∈ I) → f t ≲[pay] A) :
    (∫ t in (0:ℝ)..1, f t) ≲[pay] A := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact Weak.integral_cost measure_Ioc_lt_top fun t ht => h t (ht.mono fun h => Ioc_subset_Icc_self h)

namespace Light

theorem add (hf : Light A f) (hg : Light A g) : Light A (fun t => f t + g t) :=
  ⟨fun t ht => ((hf.cd t ht).and (hg.cd t ht)).mono fun h => h.1.add h.2,
    Budget.Bound.trans (.of_ev_eq ((hf.cd.int.and hg.cd.int).mono fun h =>
      intervalIntegral.integral_add h.1 h.2)) (hf.cost.add hg.cost)⟩

theorem sub (hf : Light A f) (hg : Light A g) : Light A (fun t => f t - g t) :=
  ⟨fun t ht => ((hf.cd t ht).and (hg.cd t ht)).mono fun h => h.1.sub h.2,
    Budget.Bound.trans (.of_ev_eq ((hf.cd.int.and hg.cd.int).mono fun h =>
      intervalIntegral.integral_sub h.1 h.2)) (hf.cost.sub hg.cost)⟩

theorem mono (hf : Light A f) (h : A ≲[pay] B) : Light B f := ⟨hf.cd, hf.cost.trans h⟩

theorem mul {u : Hy ℝ} (hu : u ≲[pay] B) (hf : Light A f) :
    Light (B * A) (fun t => u * f t) := by
  refine ⟨fun t ht => (hf.cd t ht).mono fun h => continuousAt_const.mul h, ?_⟩
  simpa only [intervalIntegral.integral_const_mul] using hu.mul hf.cost

theorem sum {F : Hy (ι → ℝ → ℝ)} (h : ∀ i : ι, Light A (F i)) :
    Light A (fun t => ∑ i, F i t) := by
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ _ => .of_forall (by intro; exact continuousAt_const),
      flux fun _ _ => by ugrow []⟩
  | @insert i u hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem fuzz (hf : Light A f) (cd : RayCD g)
    (h : ∀ t : Hy ℝ, Ev (t ∈ I) → g t - f t ≲[pay] A) :
    Light A g := by
  have err : Light A (fun t => g t - f t) :=
    ⟨fun t ht => ((cd t ht).and (hf.cd t ht)).mono fun p => p.1.sub p.2, flux h⟩
  simpa only [sub_add_cancel] using err.add hf

end Light
end

variable [Ghost]

def track (x : Hy U) : Hy (ℝ → U) := fun t => x + (t * s.η) • v

theorem track_cd (x : Hy U) : Ev (Continuous (track x)) :=
  .of_forall (by intro; unfold track; fun_prop)

variable {x : Hy U}

theorem safe (hx : Focus x) {t : Hy ℝ} (ht : Ev (t ∈ I)) :
    Focus (track x t) := hx.ray ht

theorem cd_track (hx : Focus x) {f : Hy (U → ℝ)}
    (hc : ∀ y : Hy U, Focus y → Ev (ContinuousAt f y)) :
    RayCD (fun t => f (track x t)) := by
  intro t ht
  change Ev (ContinuousAt (f ∘ track x) t)
  exact ((hc _ (safe hx ht)).and (track_cd x)).mono (by intro _ h; exact ContinuousAt.comp h.1 h.2.continuousAt)

theorem track_dist {t : Hy ℝ} (ht : Ev (t ∈ I)) :
    ‖track x t - x‖ ≲[pay] τ ^ 99 := by
  simp only [track, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  ugrow [ht.mono (fun h => h.1), ht.mono (fun h => h.2), eta, unit]

/-- Stable gives cancellation in the mean of a difference. -/
theorem light_gap (hx : Focus x) {d : Hy U} (hd : ‖d‖ ≲[pay] s.r) (i j) :
    Light (δ ^ 2 * s.r) (fun t => gap i j (track (x + d) t) - gap i j (track x t)) := by
  let u : Hy (U → ℝ) := fun y => osc s g₀ g₁ y i j
  have stable : Ev (|mean s u v (x + d) - mean s u v x| < s.e) := by
    have small : Ev (‖d‖ ≤ s.shiftRadius) := by unfold Scale.shiftRadius; ugrow [hd, hr, tiny]
    filter_upwards [hx.here.valid, unit, small] with _ h hv he using
      h.test.osc.stable i j v d hv.ge (hv.le.trans (by norm_num)) he
  have cd {y : Hy U} (hy : Focus y) : RayCD (fun t => gap i j (track y t)) :=
    cd_track hy (fun _ hy => (hy.here.gap1 i j).cd.mono fun h => h.continuousAt)
  have hn := cd (hx.plus (hd.trans (by ugrow [rate])))
  refine ⟨fun t ht => ((hn t ht).and (cd hx t ht)).mono fun h => h.1.sub h.2, ?_⟩
  have h : s.r * (mean s u v (x + d) - mean s u v x) ≲[pay] δ ^ 2 * s.r := by ugrow [stable, loss]
  refine Budget.Bound.trans (.of_ev_eq ?_) h
  filter_upwards [hn.int, (cd hx).int, hr] with _ ha hb hp
  rw [intervalIntegral.integral_sub ha hb, mul_sub]
  simp only [mean, track, u, osc, gap, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    intervalIntegral.integral_const_mul, mul_inv_cancel_left₀ hp.ne']

theorem light_fragment (hx : Focus x) {d : Hy U} (hd : ‖d‖ ≲[pay] s.r) (a b i j) :
    Light (δ ^ 2 * s.r) (fun t => fragment a b i j (track (x + d) t) - fragment a b i j (track x t)) := by
  have hp := hx.plus (hd.trans (by ugrow [rate]))
  have cd {y : Hy U} (hy : Focus y) : RayCD (fun t => fragment a b i j (track y t)) :=
    cd_track hy (fun _ hy => (hy.here.layer a b i j).cd.mono fun h => h.continuousAt)
  refine ((Light.mul (val (hx.here.inv a b)) (light_gap hx hd i j)).mono (by ugrow [])).fuzz
    (fun t ht => ((cd hp t ht).and (cd hx t ht)).mono fun h => h.1.sub h.2) ?_
  intro t ht
  have small {y : Hy U} (h : Focus y) :
      fragment a b i j y - B g₀ a b x * gap i j y ≲[pay] δ ^ 2 * s.r := by
    have step : ‖y - x‖ ≲[pay] τ ^ 42 := Budget.Bound.trans
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (by
        intro; rw [norm_sub_rev x center]; exact norm_sub_le_norm_sub_add_norm_sub y center x)))
      (Budget.Bound.add h hx)
    simp only [fragment, ← sub_mul]
    exact ((link (n := 3) (fun _ h => h.inv a b) hx.here h.here).mul (h.here.short i j)).trans
      (by ugrow [step, loss, rate])
  exact Budget.Bound.trans (.of_ev_eq (.of_forall (by intro; ring)))
    ((small (safe hp ht)).sub (small (safe hx ht)))

theorem light_diff (hx : Focus x) (a b i j k) :
    Light δ (fun t => pd k (fragment a b i j) (track x t)) := by
  let f : Hy (U → ℝ) := fragment a b i j
  let e : U := Pi.single k 1
  let h : Hy ℝ := δ * s.r
  have hp : Ev (0 < h) := by unfold h; ugrow [loss, hr]
  have cd : RayCD (fun t => pd k f (track x t)) :=
    cd_track hx (fun _ hy => ((hy.here.layer a b i j).pd (k := 1) k).cd.mono fun h => h.continuousAt)
  have low {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 h)) : ‖t • e‖ ≲[pay] h := by
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [ht.mono (fun h => h.1), ht.mono (fun h => h.2)]
  have dh : ‖h • e‖ ≲[pay] s.r :=
    (low (hp.mono fun hp => ⟨hp.le, le_rfl⟩)).trans (by unfold h; ugrow [loss])
  refine ((Light.mul (Budget.Bound.refl h⁻¹) (light_fragment hx dh a b i j)).mono
     (by unfold h; ugrow [loss, hr])).fuzz cd (fun t ht => ?_)
  let y : Hy U := track x t
  have hy : Focus y := safe hx ht
  have ok {u : Hy ℝ} (hu : Ev (u ∈ Icc 0 h)) : Here (y + u • e) :=
    (hy.plus ((low hu).trans (by unfold h; ugrow [rate, loss]))).here
  let D : Hy (ℝ → ℝ) := fun u => pd k f y - pd k f (y + u • e)
  let E : Hy (ℝ → ℝ) := fun u => u * pd k f y - f (y + u • e)
  have slope (u : Hy ℝ) (hu : Ev (u ∈ Icc 0 h)) : Ev (HasDerivAt E (D u) u) := by
    filter_upwards [((ok hu).layer a b i j).cd] with _ h
    have g := along f (h.differentiableAt (by decide))
    exact (show HasDerivAt (fun u => u * pd k f y) (pd k f y) u by
      simpa only [one_mul] using (hasDerivAt_id' u).mul_const (pd k f y)).sub g
  have size (u : Hy ℝ) (hu : Ev (u ∈ Icc 0 h)) : D u ≲[pay] δ := by
    have g := link (n := 0) (fun _ hx => (hx.layer a b i j).pd k) (ok hu) hy.here
    simp only [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg] at g
    exact g.trans (by have e := low hu; unfold h at e; ugrow [e])
  have rest := step hp slope size
  refine Budget.Bound.trans (.of_ev_eq ?_)
    (((Budget.Bound.refl h⁻¹).mul rest).trans (by ugrow [hp]))
  filter_upwards [hp] with _ hp
  have eq : track (x + h • e) t = y + h • e := add_right_comm ..
  rw [eq]; change pd k f y - h⁻¹ * (f _ - f y) = _
  simp only [E, zero_mul, zero_smul, add_zero]
  field_simp; ring

theorem light_C (hx : Focus x) (a j k) :
    Light δ (fun t => C g₁ a j k (track x t) - C g₀ a j k x) := by
  have h : Light δ (fun t => first a j k (track x t)) :=
    (Light.mul (.const _) (.sum fun l =>
      ((light_diff hx a l k l j).add (light_diff hx a l j l k)).sub
        (light_diff hx a l j k l))).mono (by ugrow [])
  refine h.fuzz (cd_track hx (f := fun y => C g₁ a j k y - C g₀ a j k x)
    (fun _ hy => (hy.here.fastC a j k).cd.mono fun e => e.continuousAt.sub continuousAt_const)) ?_
  intro t ht
  have hy := (safe hx ht).here
  have c := link (n := 2) (fun _ h => h.slowC a j k) hx.here hy
  exact Budget.Bound.trans (.of_ev_eq (.of_forall (by intro; abel)))
    (((hy.bill a j k).trans (by ugrow [rate, loss])).add (c.trans (by ugrow [track_dist (x := x) ht, rate, loss])))

def P (a k : ι) : Hy (U → ℝ) :=
  fun y => ∫ t in (0:ℝ)..1, ((1 - t) * s.η) * J a k (y + (t * s.η) • v)

theorem potential (hx : Focus x) (a k) : P a k x ≲[pay] τ ^ 64 := by
  refine flux fun t ht => ?_
  change ((1 - t) * s.η) * J a k (track x t) ≲[pay] τ ^ 64
  ugrow [ht.mono (fun h => h.1), ht.mono (fun h => h.2), eta, (safe hx ht).inside.gain a k]

theorem potential_data (hx : Focus x) (a k) : Ev (ContDiffAt ℝ 2 (P a k) x ∧
    ∀ j, pd j (P a k) x = ∫ t in (0:ℝ)..1, ((1 - t) * s.η) * pd j (J a k) (track x t)) := by
  let F : Hy (U → ℝ → ℝ) := fun y t => ((1 - t) * s.η) * J a k (y + (t * s.η) • v)
  have cd : Ev (∀ t ∈ I, ContDiffAt ℝ 2 (Function.uncurry F) (x, t)) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    filter_upwards [(safe hx ht).inside.jac a k] with _ h
    exact (((contDiff_const.sub contDiff_snd).mul contDiff_const).contDiffAt).mul
      ((h.of_le (by decide : (2:ℕ∞ω)≤3)).comp (g := J a k) (f := fun p : U × ℝ => p.1 + (p.2 * s.η)•v) (x, t)
        ((contDiff_fst.add ((contDiff_snd.mul contDiff_const).smul contDiff_const)).contDiffAt))
  filter_upwards [cd] with _ h
  unfold P
  simp only [intervalIntegral.integral_of_le zero_le_one, ←integral_Icc_eq_integral_Ioc]
  refine ⟨contDiffAt_setIntegral_compact (f := F) isCompact_Icc h (by decide), fun j => ?_⟩
  refine (pd_setIntegral_compact (f := F) isCompact_Icc
    (fun t ht => (h t ht).of_le (by decide)) j).trans ?_
  simp only [F, pd_const_mul]
  simp only [pd, fderiv_comp_add_right, track]

theorem Focus.emit (hx : Focus x) (a j k) :
    C g₁ a j k x - C g₀ a j k x - pd j (P a k) x ≲[pay] δ := by
  let f : Hy (U → ℝ) := C g₁ a j k
  let base : Hy ℝ := C g₀ a j k x
  let D : Hy (ℝ → ℝ) := fun t =>
    (f (track x t) - base) + (t - 1) * (s.η * fderiv ℝ f (track x t) v)
  let W : Hy (ℝ → ℝ) := fun t => ((1 - t) * s.η) * pd j (J a k) (track x t)
  have cdD : RayCD D := by
    intro t ht
    filter_upwards [((safe hx ht).here.fastC a j k).cd, track_cd x] with _ h g
    exact ((h.continuousAt.comp g.continuousAt).sub continuousAt_const).add
      ((continuousAt_id.sub continuousAt_const).mul (continuousAt_const.mul
        (((h.fderiv_right (show (0:ℕ∞ω) + 1 ≤ _ from le_rfl)).continuousAt.comp g.continuousAt).clm_apply
          continuousAt_const)))
  have cdW : RayCD W := by
    intro t ht
    filter_upwards [(safe hx ht).inside.regular a j k, track_cd x] with _ h g
    exact ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).mul (h.comp g.continuousAt)
  have h : Light δ (fun t => D t - W t) := by
    refine (light_C hx a j k).fuzz
      (fun t ht => ((cdD t ht).and (cdW t ht)).mono fun h => h.1.sub h.2) (fun t ht => ?_)
    have m : t - 1 ≲[pay] 1 := by ugrow [ht.mono (fun h => h.1), ht.mono (fun h => h.2)]
    exact Budget.Bound.trans (.of_ev_eq (.of_forall (by intro; unfold D W f base; ring)))
      ((m.mul ((safe hx ht).beam a j k)).trans (by ugrow [loss, rate]))
  let A : Hy (ℝ → ℝ) := fun t => (t - 1) * (f (track x t) - base)
  have diff : Ev (∀ t ∈ I, HasDerivAt A (D t) t) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    filter_upwards [((safe hx ht).here.fastC a j k).cd] with _ h
    have ray : HasDerivAt (track x) (s.η • v) t := by
      have p := ((((hasDerivAt_id' t).mul_const s.η).smul_const v).const_add x)
      rw [one_mul] at p
      exact p
    have slope := (h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t ray
    have q := (((hasDerivAt_id' t).sub_const 1).mul (slope.sub_const base))
    rw [map_smul, one_mul] at q
    exact q
  refine Budget.Bound.trans (.of_ev_eq ?_) h.cost
  filter_upwards [cdD.int, cdW.int, diff, potential_data hx a k] with _ hi hj hd hp
  rw [intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le zero_le_one]) hi, hp.2]
  simp only [A, sub_self, zero_mul, zero_sub, neg_mul, one_mul, neg_neg, track, zero_smul, add_zero]
  rfl

/-! ## Weak curvature -/

local notation "weak" => Weak pay scope δ

theorem Focus.freeze (hx : Focus x) {f : Hy (U → ℝ)} {n : ℕ}
    (h : ∀ y : Hy U, Here y → JetAt pay (n + 1) 1 f y) :
    f x - f z ≲[pay] δ := by
  have a := link h Here.center hx.here
  have e : Ev (‖x - z‖ = ‖z - x‖) := .of_forall (norm_sub_rev ..)
  ugrow [a, e, hx.inside.dist, loss, rate]

theorem Focus.trace (hx : Focus x) (i j k) :
    C g₁ i j k x - (C g₀ i j k z + pd j (P i k) x) ≲[pay] δ := by
  have d := hx.freeze (n := 2) (fun _ hy => hy.slowC i j k)
  exact Budget.Bound.trans (.of_ev_eq (.of_forall (by intro; abel))) ((hx.emit i j k).add d)

theorem Focus.paid (hx : Focus x) (i k j) : pd j (P i k) x ≲[pay] 1 := by
  ugrow [hx.emit i j k, hx.here.bounded i j k, val (hx.here.slowC i j k), loss]

theorem small_deriv {f : Hy (U → ℝ)}
    (h : ∀ x : Hy U, Focus x → Ev (ContDiffAt ℝ 1 f x) ∧ f x ≲[pay] τ ^ 64)
    (i) : weak (pd i f) := by
  have hd : On scope (fun x => ContDiffAt ℝ 1 f x) := fun y hy => (h _ (focus hy)).1
  exact ((Weak.strong (fun y hy => (hd y hy).mono fun h => h.continuousAt)
    (fun y hy => (h _ (focus hy)).2)).diff hd i (by simp only [scope]; ugrow [rate])).mono
      (by simp only [scope]; ugrow [rate, loss])

theorem exact_form (a b i) : weak (pd i (P a b)) :=
  small_deriv (fun _ h => ⟨(potential_data h a b).mono (fun e => e.1.of_le (by decide)),
    potential h a b⟩) i

theorem wedge (a b c d i j) :
    weak (fun y => pd i (P a b) y * pd j (P c d) y - pd j (P a b) y * pd i (P c d) y) := by
  have w (i j) : weak (pd i (fun y => P a b y * pd j (P c d) y)) := by
    refine small_deriv (fun x hx => ⟨?_, ?_⟩) i
    · filter_upwards [potential_data hx a b, potential_data hx c d] with _ h g using
        (h.1.of_le (by decide)).mul (g.1.pd j le_rfl)
    · simpa only [mul_one] using (potential hx a b).mul (hx.paid c d j)
  refine ((w i j).sub (w j i)).congr (fun y hy => ?_)
  filter_upwards [potential_data (focus hy) a b, potential_data (focus hy) c d] with _ h g
  have p := h.1.differentiableAt (by decide)
  have q (k) := (g.1.pd (m := 1) k le_rfl).differentiableAt (by decide)
  rw [pd_fun_mul p (q j), pd_fun_mul p (q i), pd_comm g.1]; abel

theorem product (a b i c d j) :
    weak (fun y => C g₁ a i b y * C g₁ c j d y -
      C g₀ a i b z * C g₀ c j d z - pd i (P a b) y * pd j (P c d) y) := by
  have p := val (Here.center.slowC a i b)
  have q := val (Here.center.slowC c j d)
  refine ((Weak.mul p (exact_form c d j)).add (Weak.mul q (exact_form a b i))).fuzz ?_ ?_
  · intro y hy
    have h := focus hy
    filter_upwards [(h.here.fastC a i b).cd, (h.here.fastC c j d).cd,
        potential_data h a b, potential_data h c d] with _ hf hg hp hq
    exact (((hf.continuousAt.mul hg.continuousAt).sub continuousAt_const).sub
      ((hp.1.pd (m := 1) i le_rfl).continuousAt.mul (hq.1.pd (m := 1) j le_rfl).continuousAt))
  · intro y hy
    have h := focus hy
    have r := (h.trace a i b).mul (h.here.bounded c j d)
    have s := (p.add (h.paid a b i)).mul (h.trace c j d)
    simp only [one_mul] at s
    simp only [mul_one] at r
    exact Budget.Bound.trans (.of_ev_eq (.of_forall (by intro; ring))) (r.add s)

theorem linear (a i b j) :
    weak (fun y => pd j (C g₁ a i b) y - pd j (C g₀ a i b) z) := by
  have hp : Ev (0 < scope.r) := by simp only [scope]; ugrow [rate]
  have e := weak_C (l := scope) (fun y hy => (focus hy).here) hp
    (by simp only [scope]; ugrow [rate]) a i b
  have cd : On scope (fun y => ContDiffAt ℝ 1 (fun t => C g₁ a i b t - C g₀ a i b t) y) := by
    intro y hy
    have h := (focus hy).here
    filter_upwards [(h.fastC a i b).cd, (h.slowC a i b).cd] with _ hf hg using hf.sub (hg.of_le (by decide))
  refine ((e.diff cd j hp).mono (by simp only [scope]; ugrow [loss, rate])).fuzz ?_ ?_
  · exact fun y hy => (((focus hy).here.fastC a i b).pd (k := 0) j).cd.mono fun h =>
      h.continuousAt.sub continuousAt_const
  · intro y hy
    have h := (focus hy).here
    refine Budget.Bound.trans (.of_ev_eq ?_)
      ((focus hy).freeze (n := 1) (fun _ h => (h.slowC a i b).pd j))
    filter_upwards [(h.fastC a i b).cd, (h.slowC a i b).cd] with _ hf hg
    rw [pd_fun_sub (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide))]
    abel

theorem curvature (i j k l) :
    weak (fun y => riemannUp g₁ y i j k l - riemannUp g₀ z i j k l) := by
  have quad (a) : weak (fun y =>
      (C g₁ i k a y * C g₁ a l j y - C g₁ i l a y * C g₁ a k j y) -
      (C g₀ i k a z * C g₀ a l j z - C g₀ i l a z * C g₀ a k j z)) :=
    (((product i a k a j l).sub (product i a l a j k)).add
      (wedge i a a j k l)).congr fun _ _ => .of_forall (by intro; abel)
  refine (((linear i l j k).sub (linear i k j l)).add (.sum quad)).congr (fun y hy => ?_)
  filter_upwards [(focus hy).here.valid, Here.center.valid] with _ hf hg
  simp only [pd_C hf.fast, pd_C hg.slow, C, riemannUp, Finset.sum_sub_distrib]
  abel

theorem contradiction : False := by
  have tiny_ric : ‖ricci g₀ z‖ ≲[pay] δ := by
    refine matrix fun i j => (Weak.const_iff (l := scope)).mp ?_
    refine (Weak.sum (fun a => curvature a i a j)).neg.congr (fun y hy => ?_)
    filter_upwards [(focus hy).here.valid] with _ hf
    rw [Finset.sum_sub_distrib]
    change -(ricci g₁ (scope.point y) i j - ricci g₀ z i j) = ricci g₀ z i j
    rw [hf.vac, Matrix.zero_apply, zero_sub, neg_neg]
  exact loss.2.1 (by ugrow [tiny_ric, ric, cap, big.pos])

omit [Scene] [Ghost] in
private theorem unbounded (k : ℕ) : ∃ m : Hy ℕ, Huge k ↑m :=
  ⟨_, huge_fresh⟩

omit [Scene] [Ghost] in
theorem provider [KillingAPI] : LocalBrightAPI := by
  suffices ∃ n, ∀ (p : Scale) (f g : G) (x : U),
      p.Good n → n ≤ p.K → p.K⁻¹ ≤ ‖ricci f x‖ →
      (∀ y ∈ Metric.ball x p.K⁻¹, Valid p f g y) →
      NoHomothety g (Metric.ball x p.K⁻¹) by
    obtain ⟨n, h⟩ := this
    refine ⟨n, fun hp he hv good => h _ _ _ _ hp he hv fun y hy => ?_⟩
    obtain ⟨a, b, c, d, e, r, u, v⟩ := good y hy
    exact ⟨⟨c, (Metric.isOpen_ball.eventually_mem hy).mono (fun _ h => (good _ h).1.isSymm),
        a.det_ne⟩,
      ⟨d, (Metric.isOpen_ball.eventually_mem hy).mono (fun _ h => (good _ h).2.1.isSymm),
        b.det_ne⟩, e, r, u, v⟩
  by_contra! h
  choose p f g y e a b d h using h
  obtain ⟨n, hn⟩ := unbounded 0
  let : Scene := ⟨n, p n, y n, f n, g n, hn, .of_forall (e n), .of_forall (a n),
    .of_forall (b n), .of_forall (d n), .of_forall (h n)⟩
  obtain ⟨_⟩ := ghost
  exact contradiction

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Kernel.Bright.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Bright

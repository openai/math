module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Fleet
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Signed seam hits

PRS I.D.3–6. Ordinary preliminaries for the gas solver.
We use the global flows from `Sphere.Adia` to have trajectories available
independently of all chamber and marking arguments.

* The gas defined by signed hits obeys transport everywhere it's
  differentiable (`transport`). A local bound on durations of actual
  populated hits suffices to know the solution is C¹ at z>0 (`Patrol.cd`).
  The solver is causal for the shear given segment containment (`agree`).
* Two estimates, `Chamber.growth` and `Chamber.cone`, to control
  **long** trajectories via scalar maximum principles.
* Energy marking at a station: within the deck every marked point (at
  positive momentum) hits; and there the hit solution agrees with the
  frozen solution. Here we assume two elementary bounds on the
  potential (verified later).
* At the frozen horizon, one-step differential of ray flow has norm
  at most exp(κ).

Besides time, use raw y and momentum z (the **square root** of the u
coordinate used in `Sphere.Adia`). We also use horizon-fitted x.
All our trajectories are parametrized by absolute time. With
p=((s, y), z), write

  ray(p, t) = ((t, Y), Z);    col(p)=x(s, y);    X=col(ray(p, t)).

We call p populated if root(p)≠0; this implies z>0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff FastInstances

open scoped RealArith

open Ultra
open Sphere Sphere.Adia Finish

namespace Drift

lemma max_deriv {f : ℝ → ℝ} {D a b : ℝ} (hab : a < b)
    (h : HasDerivAt f D a) (hm : ∀ r ∈ Icc a b, f r ≤ f a) :
    D ≤ 0 := by
  refine le_of_tendsto (h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)) ?_
  filter_upwards [Icc_mem_nhdsGT hab] with x hx
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm x hx)) (sub_nonneg.mpr hx.1)

/-- Upward-only level crossing. -/
lemma barrier {f f' : ℝ → ℝ} {c a b : ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t)
    (hs : ∀ t, f t = c → 0 < f' t)
    (hab : a < b) (ha : c ≤ f a) : c < f b := by
  have h : ∀ x ∈ Icc a b, c ≤ f x :=
    fun _ hx => image_le_of_deriv_right_lt_deriv_boundary
      (show ContinuousOn (fun _ => c) (Icc a b) from continuousOn_const)
      (fun _ _ => (hasDerivAt_const _ c).hasDerivWithinAt) ha hd
      (fun t _ ht => hs t ht.symm) hx
  refine (h b ⟨hab.le, le_rfl⟩).lt_of_ne fun e => (hs b e.symm).not_ge ?_
  refine le_of_tendsto ((hd b).tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)) ?_
  filter_upwards [Icc_mem_nhdsLT hab] with x hx
  rw [slope_def_field, ← e]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h x hx)) (sub_nonpos.mpr hx.2)

/-! ## Ray wrappers -/

variable (b : Drift)

def square (p : Phase) : Phase := (p.1, p.2 ^ 2)

lemma as_square {p : Phase} (h : 0 < p.2) :
    ∃ q, 0 < q.2 ∧ p = square q :=
  ⟨(p.1, √p.2), Real.sqrt_pos.mpr h, Prod.ext rfl (Real.sq_sqrt h.le).symm⟩

lemma square_cd : ContDiff ℝ 1 square :=
  contDiff_fst.prodMk (contDiff_snd.pow 2)

def col (p : Phase) : ℝ := b.x p.1.1 p.1.2

def point (s x z : ℝ) : Phase := ((s, b.y s x), z)

def Y (p : Phase) (t : ℝ) : ℝ := b.pot.Y (square p) t

def age (p : Phase) (t : ℝ) : ℝ := b.pot.age (square p) t

def Z (p : Phase) (t : ℝ) : ℝ := p.2 * Real.exp (b.age p t)

def ray (p : Phase) (t : ℝ) : Phase := ((t, b.Y p t), b.Z p t)

def X (p : Phase) (t : ℝ) : ℝ := b.col (b.ray p t)

def field (p : Phase) : Phase :=
  ((1, p.2^2/2 + b.pot.q p.1), -b.pot.k p.1 * p.2)

def vx (t x z : ℝ) : ℝ := b.speed t x + z^2/2 / b.h t
def vz (t x z : ℝ) : ℝ := -b.k t x * z

lemma x_zero (s) : b.x s 0 = 1 := by rw [x, zero_div, add_zero]
lemma y_one (s) : b.y s 1 = 0 := by rw [y, sub_self, mul_zero]
lemma y_zero (s) : b.y s 0 = -b.h s := by rw [y]; rarith

lemma Y_self (p) : b.Y p p.1.1 = p.1.2 := b.pot.Y_self (square p)

lemma age_self (p) : b.age p p.1.1 = 0 := b.pot.age_self (square p)

lemma Z_self (p) : b.Z p p.1.1 = p.2 := by rw [Z, age_self, Real.exp_zero, mul_one]

lemma ray_self (p) : b.ray p p.1.1 = p := by rw [ray, Y_self, Z_self]

lemma X_self (p) : b.X p p.1.1 = b.col p := by rw [X, ray_self]

variable {p : Phase} {s t r : ℝ}

lemma Z_pos_iff : 0 < b.Z p t ↔ 0 < p.2 :=
  mul_pos_iff_of_pos_right (Real.exp_pos _)

lemma Z_pos (hp : 0 < p.2) (t) : 0 < b.Z p t := b.Z_pos_iff.mpr hp

variable {b}

lemma root_pos_z (hp : b.root p ≠ 0) : 0 < p.2 := by
  by_contra hn
  apply hp
  rw [root, f, ite_eq_right hn]

lemma root_eq_zero (hn : ¬ ∃ t, b.Y p t = 0) : b.root p = 0 := by
  rw [root, f]
  split
  · exact dite_eq_right hn
  rfl

lemma hits (hp : b.root p ≠ 0) : ∃ t, b.Y p t = 0 := by
  by_contra hn
  exact hp (root_eq_zero hn)

lemma gas_square (b : Drift) (hp : 0 < p.2) :
    b.gas (square p) = b.root p / p.2 ^ 2 := by
  unfold gas square root
  dsimp only
  rw [Real.sqrt_sq hp.le]

lemma gas_zero (b : Drift) (hp : ¬0 < p.2) : b.gas p = 0 := by
  rw [gas, Real.sqrt_eq_zero_of_nonpos (not_lt.mp hp), sq, mul_zero, div_zero]

namespace Nice
variable (h : b.Nice)
include h

lemma good' : b.pot.Good h.good.choose := h.good.choose_spec

lemma xy (s a) : b.x s (b.y s a) = a := by
  rw [x, y, mul_div_cancel_left₀ _ (h.pos s).ne']; rarith

lemma yx (s a) : b.y s (b.x s a) = a := by
  rw [y, x, add_sub_cancel_left, mul_div_cancel₀ _ (h.pos s).ne']

lemma col_point (s x z) : b.col (b.point s x z) = x := h.xy s x

lemma y_col (p) : b.y p.1.1 (b.col p) = p.1.2 := h.yx ..

lemma point_col (p) : b.point p.1.1 (b.col p) p.2 = p := by rw [point, h.y_col]

lemma y_X (p t) : b.y t (b.X p t) = b.Y p t := h.y_col (b.ray p t)

lemma q_col (p) : b.q p.1.1 (b.col p) = b.pot.q p.1 := by rw [q, h.y_col]
lemma k_col (p) : b.k p.1.1 (b.col p) = b.pot.k p.1 := by rw [k, h.y_col]

lemma x_strict (s) : StrictMono (b.x s) :=
  fun _ _ ha => add_lt_add_right (div_lt_div_of_pos_right ha (h.pos s)) _

lemma y_strict (s) : StrictMono (b.y s) :=
  fun _ _ ha => mul_lt_mul_of_pos_left (sub_lt_sub_right ha _) (h.pos s)

lemma X_eq_one : b.X p t = 1 ↔ b.Y p t = 0 := by
  rw [← b.x_zero t]
  exact (h.x_strict t).injective.eq_iff

lemma X_le_one : b.X p t ≤ 1 ↔ b.Y p t ≤ 0 := by
  rw [← b.x_zero t]
  exact (h.x_strict t).le_iff_le

lemma cont_h : Continuous b.h :=
  continuous_iff_continuousAt.mpr fun s => (h.dh s).continuousAt

lemma cont_col : Continuous b.col :=
  continuous_const.add (continuous_fst.snd.div (h.cont_h.comp continuous_fst.fst)
    (fun _ => (h.pos _).ne'))

lemma Usq (p t) : b.pot.U (square p) t = b.Z p t ^ 2 := by
  rw [h.good'.U_eq, Z, two_mul, Real.exp_add, ← sq, mul_pow]
  rfl

lemma square_ray (p t) : square (b.ray p t) = b.pot.fly (square p) t := by
  rw [Pot.fly, h.Usq]
  rfl

lemma Y_ray (p t r) : b.Y (b.ray p t) r = b.Y p r := by
  rw [Y, h.square_ray, h.good'.Y_fly]
  rfl

lemma Z_ray (p t r) : b.Z (b.ray p t) r = b.Z p r := by
  rw [Z, age, h.square_ray, h.good'.age_fly]
  change (p.2 * Real.exp _) * Real.exp (b.age p r - b.age p t) = _
  rw [mul_assoc, ← Real.exp_add, add_sub_cancel, Z]

lemma ray_ray (p t r) : b.ray (b.ray p t) r = b.ray p r := by
  rw [ray, h.Y_ray, h.Z_ray]; rfl

lemma X_ray (p t r) : b.X (b.ray p t) r = b.X p r := by
  rw [X, h.ray_ray]; rfl

lemma dY (p t) :
    HasDerivAt (b.Y p) (b.Z p t ^ 2/2 + b.pot.q (t, b.Y p t)) t := by
  rw [add_comm, ← h.Usq]
  exact h.good'.deriv_Y ..

lemma dY' (p t) :
    HasDerivAt (b.Y p) (b.Z p t ^ 2/2 + b.q t (b.X p t)) t := by
  rw [q, h.y_X]; exact h.dY ..

lemma dage (p t) :
    HasDerivAt (b.age p) (-b.pot.k (t, b.Y p t)) t := h.good'.deriv_age ..

lemma dZ (p t) :
    HasDerivAt (b.Z p) (-b.pot.k (t, b.Y p t) * b.Z p t) t :=
  ((h.dage p t).exp.const_mul _).congr_deriv (by rw [Z]; rarith)

lemma dZ' (p t) :
    HasDerivAt (b.Z p) (b.vz t (b.X p t) (b.Z p t)) t := by
  rw [vz, k, h.y_X]; exact h.dZ ..

lemma dray (p t) :
    HasDerivAt (b.ray p) (b.field (b.ray p t)) t :=
  ((hasDerivAt_id' _).prodMk (h.dY p t)).prodMk (h.dZ p t)

lemma dX (p t) :
    HasDerivAt (b.X p) (b.vx t (b.X p t) (b.Z p t)) t := by
  refine (((h.dY' p t).div (h.dh t) (h.pos t).ne').const_add 1).congr_deriv ?_
  rw [vx, speed, ← h.y_X, y]
  field_simp [(h.pos t).ne']
  rarith

lemma speed_le (s x z) : b.speed s x ≤ b.vx s x z :=
  le_add_of_nonneg_right (div_nonneg (by positivity) (h.pos s).le)

lemma cont_X (p) : Continuous (b.X p) :=
  continuous_iff_continuousAt.mpr fun t => (h.dX p t).continuousAt

lemma cd_Y : ContDiff ℝ 1 (Function.uncurry b.Y) :=
  h.good'.cd_Y.comp ((square_cd.comp contDiff_fst).prodMk contDiff_snd)

lemma cd_age : ContDiff ℝ 1 (Function.uncurry b.age) :=
  h.good'.cd_age.comp ((square_cd.comp contDiff_fst).prodMk contDiff_snd)

lemma cd_Z : ContDiff ℝ 1 (Function.uncurry b.Z) :=
  contDiff_fst.snd.mul h.cd_age.exp

/-! ## Hits and transport -/

lemma transverse (ht : b.Y p t = 0) :
    0 < b.Z p t ^ 2/2 + b.pot.q (t, b.Y p t) := by
  rw [ht]
  exact add_pos_of_nonneg_of_pos (by positivity) (h.seam _)

lemma X_barrier (hrs : r < s) (hr : 1 ≤ b.X p r) : 1 < b.X p s :=
  barrier (h.dX p) (fun t et => by
    rw [et]; apply lt_of_lt_of_le _ (h.speed_le ..)
    rw [speed, q, y_one, sub_self, mul_zero, sub_zero]
    exact div_pos (h.seam _) (h.pos _)) hrs hr

lemma before (ht : b.Y p t = 0) : b.X p s ≤ 1 ↔ s ≤ t := by
  have ex := h.X_eq_one.mpr ht
  rcases lt_trichotomy s t with hst|rfl|hts
  · exact iff_of_true (le_of_not_gt fun hn => (h.X_barrier hst hn.le).not_ge ex.le) hst.le
  · exact iff_of_true ex.le le_rfl
  · exact iff_of_false (h.X_barrier hts ex.ge).not_ge hts.not_ge

lemma after (ht : b.Y p t = 0) : 1 ≤ b.X p s ↔ t ≤ s := by
  have ex := h.X_eq_one.mpr ht
  rcases lt_trichotomy s t with hst|rfl|hts
  · exact iff_of_false (fun hn => (h.X_barrier hst hn).not_ge ex.le) hst.not_ge
  · exact iff_of_true ex.ge le_rfl
  · exact iff_of_true (h.X_barrier hts ex.ge).le hts.le

lemma before' (ht : b.Y p t = 0) : b.col p ≤ 1 ↔ p.1.1 ≤ t := by
  rw [← X_self, h.before ht]

lemma after' (ht : b.Y p t = 0) : 1 ≤ b.col p ↔ t ≤ p.1.1 := by
  rw [← X_self, h.after ht]

lemma unique_hit (hs : b.Y p s = 0) (ht : b.Y p t = 0) : s = t :=
  le_antisymm ((h.before ht).mp (h.X_eq_one.mpr hs).le)
    ((h.after ht).mp (h.X_eq_one.mpr hs).ge)

lemma root_hit (hp : 0 < p.2) (ht : b.Y p t = 0) :
    b.root p = Real.exp (p.1.1-t) * b.feed (t, b.Z p t) := by
  have he : ∃ t, b.pot.Y (square p) t = 0 := ⟨t, ht⟩
  rw [root, f, ite_eq_left hp]
  refine (dite_eq_left he).trans ?_
  change Real.exp (p.1.1 - he.choose) * b.feed (he.choose, √(b.pot.U (square p) he.choose)) = _
  rw [h.unique_hit he.choose_spec ht, h.Usq, Real.sqrt_sq (b.Z_pos hp t).le]

lemma pop_feed (hp : b.root p ≠ 0) (ht : b.Y p t = 0) :
    b.feed (t, b.Z p t) ≠ 0 := by
  rw [h.root_hit (root_pos_z hp) ht] at hp
  exact right_ne_zero_of_mul hp

lemma root_nonneg (p) : 0 ≤ b.root p := by
  by_cases hp : b.root p = 0
  · exact hp.ge
  obtain ⟨t, ht⟩ := hits hp
  rw [h.root_hit (root_pos_z hp) ht]
  exact mul_nonneg (Real.exp_pos _).le (h.nonneg _ _ (b.Z_pos (root_pos_z hp) _))

lemma seam_value (s z) (hz : 0 < z) : b.f s 0 z = b.feed (s, z) := by
  let p : Phase := ((s, 0), z)
  change b.root p = _
  rw [h.root_hit (p := p) hz (b.Y_self p), Z_self, sub_self, Real.exp_zero, one_mul]

lemma flow (p t) :
    b.root p = Real.exp (p.1.1 - t) * b.root (b.ray p t) := by
  by_cases hp : 0 < p.2
  · by_cases he : ∃ s, b.Y p s = 0
    · obtain ⟨s, hs⟩ := he
      have hs' : b.Y (b.ray p t) s = 0 := (h.Y_ray ..).trans hs
      rw [h.root_hit hp hs, h.root_hit _ hs', h.Z_ray, ← mul_assoc, ← Real.exp_add,
        show (b.ray p t).1.1 = t from rfl, sub_add_sub_cancel]
      exact b.Z_pos hp _
    · have hn : ¬∃ s, b.Y (b.ray p t) s = 0 := by simp only [h.Y_ray]; exact he
      rw [root_eq_zero he, root_eq_zero hn, mul_zero]
  · have h1 : b.root p = 0 := by_contra fun hn => hp (root_pos_z hn)
    have h2 : b.root (b.ray p t) = 0 := by
      by_contra hn
      exact hp (b.Z_pos_iff.mp (root_pos_z hn))
    rw [h1, h2, mul_zero]

lemma root_ray (p t) :
    b.root (b.ray p t) = Real.exp (t-p.1.1) * b.root p := by
  rw [h.flow p t]
  rw [← mul_assoc, ← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero, one_mul]

lemma gas_flow (p t) :
    b.gas p = b.pot.factor 1 p t * b.gas (b.pot.fly p t) := by
  by_cases hp : 0 < p.2
  · obtain ⟨q, hq, rfl⟩ := as_square hp
    have hr : 0 < (b.ray q t).2 := b.Z_pos hq t
    rw [← h.square_ray, gas_square _ hq, gas_square _ hr, h.flow q t,
      ← mul_div_assoc]
    apply (div_eq_div_iff (pow_ne_zero _ hq.ne') (pow_ne_zero _ hr.ne')).mpr
    have hm := h.good'.mul_factor 1 (square q) t
    rw [one_mul, h.Usq] at hm
    change q.2^2 * _ = Real.exp (q.1.1-t) * (b.ray q t).2^2 at hm
    rarith [hm * b.root (b.ray q t)]
  · have hn : ¬0 < (b.pot.fly p t).2 := mt (h.good'.U_pos p t).mp hp
    rw [gas_zero _ hp, gas_zero _ hn, mul_zero]

lemma transport (hp : DifferentiableAt ℝ b.root p) :
    fderiv ℝ b.root p (b.field p) = b.root p := by
  have d := (show DifferentiableAt ℝ b.root (b.ray p p.1.1) by rwa [ray_self])
    |>.hasFDerivAt |>.comp_hasDerivAt p.1.1 (h.dray ..)
  rw [ray_self, Function.comp_def] at d
  simp only [h.root_ray] at d
  exact d.unique ((((hasDerivAt_id' _).sub_const _).exp.mul_const _).congr_deriv
    (by rw [sub_self, Real.exp_zero, one_mul, one_mul]))

lemma cd_hit (hp : 0 < p.2) (ht : b.Y p t = 0) : ContDiffAt ℝ 1 b.root p := by
  obtain ⟨u, hu, -, heu⟩ := implicit_real (x := p) (y := t) le_rfl
    h.cd_Y.contDiffAt ht (h.dY ..) (h.transverse ht).ne'
  have hZ : ContDiffAt ℝ 1 (fun q => b.Z q (u q)) p :=
    h.cd_Z.contDiffAt.comp p (contDiffAt_id.prodMk hu)
  refine (((contDiffAt_id.fst.fst.sub hu).exp).mul
    (h.feed.contDiffAt.comp p (hu.prodMk hZ))).congr_of_eventuallyEq ?_
  filter_upwards [heu, continuous_snd.continuousAt.eventually (lt_mem_nhds hp)] with q hq hz
  exact h.root_hit hz hq

end Nice

/-- Bounded duration away from the low-z tail. -/
def Patrol (b : Drift) (R M : ℝ) : Prop :=
  ∀ p t, b.col p < R → b.root p ≠ 0 → b.Y p t = 0 →
    p.2 * |t-p.1.1| ≤ M

/-- Containment needed for `Arrival.hit`. -/
def Inside (b : Drift) (d : Deck) (p : Phase) (t : ℝ) : Prop :=
  ∀ s ∈ uIcc p.1.1 t, b.X p s ∈ d.J ∧ b.Y p s ≤ max p.1.2 0

def Contains (b : Drift) (d : Deck) : Prop :=
  ∀ p t, b.col p ∈ d.J → b.root p ≠ 0 → b.Y p t = 0 → b.Inside d p t

variable {d : Deck} {R M : ℝ}

lemma Patrol.le (h : b.Patrol R M)
    (hc : b.col p < R) (hp : b.root p ≠ 0) (ht : b.Y p t = 0)
    {ε} (he : 0 < ε) (hε : ε ≤ p.2) : |t-p.1.1| ≤ M/ε :=
  (le_div_iff₀' he).mpr
    ((mul_le_mul_of_nonneg_right hε (abs_nonneg _)).trans (h p t hc hp ht))

lemma Patrol.cd (h : b.Patrol R M) (hb : b.Nice)
    (hc : b.col p < R) (hp : 0 < p.2) : ContDiffAt ℝ 1 b.root p := by
  by_cases he : ∃ t, b.Y p t = 0
  · obtain ⟨t, ht⟩ := he
    exact hb.cd_hit hp ht
  obtain ⟨ε, hε, hεp⟩ := exists_between hp
  let F (x : Phase × ℝ) := b.Y x.1 (x.2 + x.1.1.1)
  have c : Continuous F :=
    hb.cd_Y.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_fst.fst.fst))
  obtain ⟨u, v, hu, -, hpu, hv, e⟩ := generalized_tube_lemma (isCompact_singleton (x := p))
    (isCompact_Icc (a := -(M/ε)) (b := M/ε)) (isOpen_ne_fun c (continuous_const (y := 0))) (by
      rintro ⟨q, t⟩ ⟨(rfl : q = p), -⟩
      exact fun hh => he ⟨_, hh⟩)
  refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [hu.mem_nhds (hpu (mem_singleton p)),
    hb.cont_col.continuousAt.eventually (gt_mem_nhds hc),
    continuous_snd.continuousAt.eventually (lt_mem_nhds hεp)] with q huq hcq hzq
  by_contra hq
  obtain ⟨t, ht⟩ := hits hq
  have ha := h.le hcq hq ht hε (le_of_lt hzq)
  have hn : b.Y q ((t-q.1.1)+q.1.1) ≠ 0 := @e (q, t-q.1.1) ⟨huq, hv (abs_le.mp ha)⟩
  rw [sub_add_cancel] at hn
  exact hn ht

lemma arrival (hb : b.Nice) (hR : d.right < R)
    (h : b.Patrol R M) (hi : b.Contains d)
    (hl : ∀ s x, x ∈ d.J → ContinuousAt (Function.uncurry b.load) (s, x)) :
    Arrival d b where
  feed := hb.seam_value
  nonneg s y z := hb.root_nonneg ((s, y), z)
  flow := hb.gas_flow
  smooth _ _ _ hx hz := h.cd hb (hx.2.trans_lt hR) hz
  transport s y z hx hz := hb.transport
    ((h.cd (p := ((s, y), z)) hb (hx.2.trans_lt hR) hz).differentiableAt one_ne_zero)
  load := hl
  hit ε he := by
    refine ⟨M/√ε, ?_⟩
    intro s y u hx hu q hg
    let p : Phase := ((s, y), √u)
    have e : q = square p := Prod.ext rfl (Real.sq_sqrt (he.le.trans hu)).symm
    have hz : 0 < p.2 := Real.sqrt_pos.mpr (he.trans_le hu)
    rw [e] at hg ⊢
    rw [gas_square _ hz] at hg
    have hp : b.root p ≠ 0 := by intro h0; rw [h0, zero_div] at hg; exact hg rfl
    obtain ⟨t, ht⟩ := hits hp
    exact ⟨t, h.le (p := p) (hx.2.trans_lt hR) hp ht (Real.sqrt_pos.mpr he) (Real.sqrt_le_sqrt hu),
      ht, hi p t hx hp ht⟩

lemma contains (ha : Arrival d b) (hb : b.Nice) : b.Contains d := by
  intro p t hx hp ht
  have hz := root_pos_z hp
  have hg : b.gas (square p) ≠ 0 := by
    rw [gas_square _ hz]
    exact div_ne_zero hp (pow_ne_zero _ hz.ne')
  obtain ⟨_, hh⟩ := ha.hit _ (pow_pos hz 2)
  obtain ⟨s, -, hs, hi⟩ := hh p.1.1 p.1.2 _ hx le_rfl hg
  rw [hb.unique_hit ht hs]
  exact hi

lemma diff_root (ha : Arrival d b) (hx : b.col p ∈ d.J) (hp : 0 < p.2) :
    DifferentiableAt ℝ b.root p :=
  (ha.smooth _ _ _ hx hp).differentiableAt one_ne_zero

/-! ## Causality
Given two solvers satisfying `Arrival`, on a segment to a hit
the shear doesn't go below its initial value. Thus if in the region
of agreement at the start, the two transports use the same vector
field on that segment. This shows the solvers agree at the start
if the segment stays in the deck, as guaranteed for populated hits.
-/

variable {D : ℝ}

lemma shear_le (hD : 0 < D) (s x) : shear D s x ≤ s :=
  sub_le_self _ (mul_nonneg hD.le (le_max_right _ _))

lemma shear_ray (hD : 0 < D) (hb : b.Nice) (hs : Steep d D b)
    (ht : b.Y p t = 0) (hi : b.Inside d p t) (hr : r ∈ uIcc p.1.1 t) :
    shear D p.1.1 (b.col p) ≤ shear D r (b.X p r) := by
  rcases le_total p.1.1 t with h|h
  · rw [uIcc_of_le h] at hr
    refine (shear_le hD ..).trans ?_
    rw [shear, max_eq_right (sub_nonpos.mpr ((hb.before ht).mpr hr.2)), mul_zero, sub_zero]
    exact hr.1
  rw [uIcc_of_ge h] at hr
  have pos (u) (hu : t ≤ u) : 1 ≤ b.X p u := (hb.after ht).mpr hu
  obtain ⟨u, hu, e⟩ := mvt _ _ r p.1.1 (fun u _ => hb.dX p u)
  rw [uIcc_of_le hr.2] at hu
  have hx := hr.1.trans hu.1
  have hx' := pos u hx
  have hu' : u ∈ uIcc p.1.1 t := by rw [uIcc_of_ge h]; exact ⟨hx, hu.2⟩
  have he : 1 ≤ D * b.vx u (b.X p u) (b.Z p u) :=
    (hs u _ (hi u hu').1 hx').le.trans (mul_le_mul_of_nonneg_left (hb.speed_le ..) hD.le)
  rw [← X_self, shear, shear, max_eq_left (sub_nonneg.mpr (pos _ h)),
    max_eq_left (sub_nonneg.mpr (pos _ hr.1))]
  rarith [e * D, he * hr.2]

variable {c : Drift}

lemma field_eq (hb : b.Nice) (hc : c.Nice)
    (hD : 0 < D) (h : Agree d D r b c)
    (hx : b.col p ∈ d.J) (hr : r ≤ shear D p.1.1 (b.col p)) :
    c.col p = b.col p ∧ b.field p = c.field p := by
  have e : c.col p = b.col p := by
    unfold col x; rw [h.h _ (hr.trans (shear_le hD ..))]
  obtain ⟨eq, ek⟩ := h.pot _ _ hx hr
  refine ⟨e, ?_⟩
  rw [field, field, ← hb.q_col, ← hb.k_col, eq, ek, ← e, hc.q_col, hc.k_col]

lemma agree_le (hD : 0 < D) (hb : b.Nice) (hc : c.Nice)
    (ab : Arrival d b) (ac : Arrival d c)
    (hs : Steep d D b) (h : Agree d D r b c)
    (hx : b.col p ∈ d.J) (hr : r ≤ shear D p.1.1 (b.col p)) :
    b.root p ≤ c.root p := by
  by_cases hp : b.root p = 0
  · rw [hp]; exact hc.root_nonneg p
  obtain ⟨t, ht⟩ := hits hp
  have hi := contains ab hb p t hx hp ht
  have hz := root_pos_z hp
  have hr' (s) (hs' : s ∈ uIcc p.1.1 t) := hr.trans (shear_ray hD hb hs ht hi hs')
  have e := exp_ode (s := t) (t := p.1.1) (f := fun s => c.root (b.ray p s))
    (fun _ => 1) (b := fun s => s-t) (fun s hs => by
      rw [uIcc_comm] at hs
      have hx' : b.col (b.ray p s) ∈ d.J := (hi s hs).1
      obtain ⟨ex, ef⟩ := field_eq hb hc hD h hx' (hr' s hs)
      have hd := diff_root ac (ex.symm ▸ hx' : c.col (b.ray p s) ∈ d.J) (b.Z_pos hz s)
      rw [one_mul, ← hc.transport hd, ← ef]
      exact hd.hasFDerivAt.comp_hasDerivAt _ (hb.dray ..))
    (fun s _ => (hasDerivAt_id' s).sub_const _) (sub_self _)
  have rt := (hr' t right_mem_uIcc).trans (shear_le hD ..)
  have es : c.root (b.ray p t) = c.feed (t, b.Z p t) := by
    rw [ray, ht]
    exact hc.seam_value _ _ (b.Z_pos hz t)
  rw [ray_self, es, mul_comm] at e
  rw [hb.root_hit hz ht, h.feed t rt, ← e]

lemma agree (hD : 0 < D) (hb : b.Nice) (hc : c.Nice)
    (ab : Arrival d b) (ac : Arrival d c)
    (sb : Steep d D b) (sc : Steep d D c) (h : Agree d D r b c)
    (s x) (hx : x ∈ d.J) (hr : r ≤ shear D s x) :
    b.fit s x = c.fit s x := by
  have h' : Agree d D r c b :=
    ⟨fun t ht => (h.h t ht).symm, fun t ht z => (h.feed t ht z).symm,
      fun t y hy ht => ⟨(h.pot t y hy ht).1.symm, (h.pot t y hy ht).2.symm⟩⟩
  funext z
  change b.root (b.point s x z) = c.root (c.point s x z)
  have e : b.point s x z = c.point s x z := by
    unfold point y; rw [h.h s (hr.trans (shear_le hD ..))]
  apply le_antisymm
  · rw [← e]
    exact agree_le hD hb hc ab ac sb h (by rwa [hb.col_point]) (by rw [hb.col_point]; exact hr)
  · rw [e]
    exact agree_le hD hc hb ac ab sc h' (by rwa [hc.col_point]) (by rw [hc.col_point]; exact hr)

/-! ## Collar
If q>0, speed>m>0 on the collar [1,R], trajectories there hit in
bounded backward time, staying in the collar and with y bounded above
by its initial value.
-/

structure Collar (b : Drift) (R m : ℝ) : Prop where
  nice : b.Nice
  pos : 0 < m
  speed : ∀ t x, x ∈ Icc 1 R → m < b.speed t x
  q : ∀ t x, x ∈ Icc 1 R → 0 < b.q t x

namespace Collar
variable {m : ℝ} (h : b.Collar R m)
include h

lemma vx (t x z) (hx : x ∈ Icc 1 R) : m < b.vx t x z :=
  (h.speed t x hx).trans_le (h.nice.speed_le ..)

lemma upper (hp : b.col p ∈ Icc 1 R) (hs : s ≤ p.1.1) : b.X p s ≤ b.col p := by
  rcases hs.eq_or_lt with rfl|hs
  · exact (b.X_self p).le
  by_contra! hn
  have := barrier (h.nice.dX p) (fun _ e => by rw [e]; exact h.pos.trans (h.vx _ _ _ hp))
    hs hn.le
  rw [X_self] at this
  exact lt_irrefl _ this

lemma duration (hp : b.col p ∈ Icc 1 R) (hs : s ≤ p.1.1) (hx : 1 ≤ b.X p s) :
    p.1.1 - s ≤ (R-1)/m := by
  obtain ⟨u, hu, e⟩ := mvt _ _ s p.1.1 (fun u _ => h.nice.dX p u)
  rw [X_self] at e
  rw [uIcc_of_le hs] at hu
  have lo : 1 ≤ b.X p u :=
    hu.1.eq_or_lt.elim (fun e => e ▸ hx) fun h' => (h.nice.X_barrier h' hx).le
  apply (le_div_iff₀ h.pos).mpr
  rarith [e, hp.2, hx, h.vx u _ (b.Z p u) ⟨lo, (h.upper hp hu.2).trans hp.2⟩ * hs]

lemma hit (hp : b.col p ∈ Icc 1 R) : ∃ t, b.Y p t = 0 := by
  obtain ⟨s, hs⟩ := exists_lt (min p.1.1 (p.1.1-(R-1)/m))
  obtain ⟨hs, hlt⟩ := lt_min_iff.mp hs
  have lo : b.X p s ≤ 1 := le_of_not_gt fun hn => by
    rarith [hlt, h.duration hp hs.le hn.le]
  obtain ⟨t, ht⟩ := intermediate_value_univ s p.1.1 (h.nice.cont_X p)
    ⟨lo, (b.X_self p).symm ▸ hp.1⟩
  exact ⟨_, h.nice.X_eq_one.mp ht⟩

lemma duration_hit (hp : b.col p ∈ Icc 1 R) (ht : b.Y p t = 0) :
    |t - p.1.1| ≤ (R-1)/m := by
  have ts := (h.nice.after' ht).mp hp.1
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ts)]
  exact h.duration hp ts (h.nice.X_eq_one.mpr ht).ge

lemma inside (hp : b.col p ∈ Icc 1 R) (hd : b.col p ∈ d.J)
    (ht : b.Y p t = 0) : b.Inside d p t := by
  intro s hs
  rw [uIcc_of_ge ((h.nice.after' ht).mp hp.1)] at hs
  refine ⟨⟨d.one_mem.1.trans ((h.nice.after ht).mpr hs.1), (h.upper hp hs.2).trans hd.2⟩,
    le_max_of_le_left ?_⟩
  obtain ⟨u, hu, e⟩ := mvt _ _ s p.1.1 (fun u _ => h.nice.dY' p u)
  rw [uIcc_of_le hs.2] at hu
  rw [← sub_nonneg, ← b.Y_self p, e]
  exact mul_nonneg (add_nonneg (by positivity) (h.q _ _
    ⟨(h.nice.after ht).mpr (hs.1.trans hu.1), (h.upper hp hu.2).trans hp.2⟩).le)
    (sub_nonneg.mpr hs.2)

end Collar

lemma Nice.inside (h : b.Nice) (hp : b.col p ≤ 1) (ht : b.Y p t = 0)
    (hl : ∀ s ∈ Icc p.1.1 t, d.left ≤ b.X p s) :
    b.Inside d p t := by
  intro s hs
  rw [uIcc_of_le ((h.before' ht).mp hp)] at hs
  have lo := (h.before ht).mpr hs.2
  exact ⟨⟨hl s hs, lo.trans d.one_mem.2⟩, le_max_of_le_right (h.X_le_one.mp lo)⟩

/-! ## Chamber estimates

Two maximum principles for ray stretches lying within the deck.
The hypotheses here are ordinary inequalities on the potential,
robust around station limits (as we'll see).
Write g for the horizon displacement gap; we have

    g' = αg + z²/2,    z' = -kz,
    α > m,    α ≃ -k up to relative error L |g|.

For g ≤ 0 assume also -k > m.
-/

def gap (b : Drift) (s y : ℝ) : ℝ := y + b.h s
def alpha (b : Drift) (s y : ℝ) : ℝ :=
  if b.gap s y = 0 then -b.pot.k (s, y)
  else (b.pot.q (s, y) + b.hd s) / b.gap s y
def G (b : Drift) (p : Phase) (t : ℝ) : ℝ := b.gap t (b.Y p t)

structure ChamberAt (b : Drift) (m L s y : ℝ) : Prop where
  rate : m < b.alpha s y
  neg : b.gap s y ≤ 0 → m < -b.pot.k (s, y)
  err : |b.alpha s y + b.pot.k (s, y)| ≤ L * b.alpha s y * |b.gap s y|

structure Chamber (b : Drift) (d : Deck) (m L : ℝ) : Prop where
  nice : b.Nice
  mpos : 0 < m
  lpos : 0 < L
  field : ∀ s y, b.x s y ∈ d.J → b.ChamberAt m L s y

lemma gap_y (b : Drift) (s x) : b.gap s (b.y s x) = b.h s * x := by
  rw [gap, y]; rarith

namespace Nice
variable (h : b.Nice)
include h

lemma gap_eq (s y) : b.gap s y = b.h s * b.x s y := by rw [← gap_y, h.yx]

lemma G_eq (p t) : b.G p t = b.h t * b.X p t := h.gap_eq ..

lemma fit' (s) : b.pot.q (s, -b.h s) = -b.hd s := by
  rw [← y_zero]; exact h.fit _

lemma rate (s y) :
    b.pot.q (s, y) + b.hd s = b.alpha s y * b.gap s y := by
  rw [alpha]
  split
  next e =>
    rw [e, mul_zero]
    rw [gap] at e
    rw [show y = -b.h s by rarith [e], h.fit', neg_add_cancel]
  next e => rw [div_mul_cancel₀ _ e]

lemma alpha_eq (s y) :
    ∃ w ∈ uIcc (-b.h s) y, b.alpha s y = -b.pot.k (s, w) := by
  by_cases e : b.gap s y = 0
  · exact ⟨y, right_mem_uIcc, ite_eq_left e⟩
  obtain ⟨w, hw, eq⟩ := mvt _ _ (-b.h s) y (fun w _ => h.good'.dq s w)
  refine ⟨w, hw, mul_right_cancel₀ e ?_⟩
  rw [← h.rate, gap]
  rw [h.fit'] at eq
  rarith [eq]

lemma dG (p t) :
    HasDerivAt (b.G p) (b.alpha t (b.Y p t) * b.G p t + b.Z p t^2 / 2) t :=
  ((h.dY p t).add (h.dh t)).congr_deriv (by rw [G]; rarith [h.rate t (b.Y p t)])

lemma cont_G (p) : Continuous (b.G p) :=
  continuous_iff_continuousAt.mpr fun t => (h.dG p t).continuousAt

end Nice

namespace Chamber

variable {m L : ℝ} (h : b.Chamber d m L)
include h

/-- Paying a bounded terminal cost, exponential growth of z.
Maximize `log z + L*g₊ + m*(t-.)`: the compensation via positive
displacement handles potential losses on the positive side. -/
lemma growth (hp : 0 < p.2) (hst : s ≤ t)
    (hi : ∀ r ∈ Icc s t, b.X p r ∈ d.J) :
    b.Z p s * Real.exp (m*(t-s)) ≤ b.Z p t * Real.exp (L * |b.G p t|) := by
  let a r := b.age p r + m*(t-r)
  have da (r) : HasDerivAt a (-b.pot.k (r, b.Y p r) - m) r :=
    ((h.nice.dage p r).add (((hasDerivAt_id' r).const_sub t).const_mul m)).congr_deriv
      (by rarith)
  let V r := a r + L * max (b.G p r) 0
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun r => (da r).continuousAt
  have cv : Continuous V :=
    ca.add (continuous_const.mul ((h.nice.cont_G p).max continuous_const))
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) cv.continuousOn
  have bot (u) : a u ≤ V u :=
    le_add_of_nonneg_right (mul_nonneg h.lpos.le (le_max_right _ _))
  suffices e : r = t by
    subst r
    rw [Z, Z, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (((bot s).trans (hm ⟨le_rfl, hst⟩)).trans ?_)) hp.le
    unfold V a
    rw [sub_self, mul_zero, add_zero]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (max_le (le_abs_self _) (abs_nonneg _)) h.lpos.le)
  by_contra ne
  have rt := hr.2.lt_of_ne ne
  have vm (u) (hu : u ∈ Icc r t) : V u ≤ V r := hm ⟨hr.1.trans hu.1, hu.2⟩
  have hg := h.field r (b.Y p r) (hi r hr)
  rcases le_total (b.G p r) 0 with hn|hp
  · have e : V r = a r := by unfold V; rw [max_eq_right hn, mul_zero, add_zero]
    have := max_deriv rt (da r) (fun u hu => ((bot _).trans (vm u hu)).trans_eq e)
    rarith [this, hg.neg hn]
  · have hd := (da r).fun_add ((h.nice.dG p r).const_mul L)
    have := max_deriv rt hd (fun u hu => by
      refine le_trans (show a u + L * b.G p u ≤ V u from add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_max_left _ _) h.lpos.le)) ((vm u hu).trans ?_)
      unfold V; rw [max_eq_left hp])
    have he := (abs_le.mp hg.err).2
    change _ ≤ _ * |b.G p r| at he
    rw [abs_of_nonneg hp] at he
    rarith [this, hg.rate, he, h.lpos * sq_nonneg (b.Z p r)]

lemma dabs (ne : b.G p r ≠ 0) :
    ∃ D, HasDerivAt (fun u => |b.G p u|) D r ∧
      b.alpha r (b.Y p r) * |b.G p r| - b.Z p r^2/2 ≤ D := by
  have hc := (h.nice.cont_G p).continuousAt (x := r)
  have hd := h.nice.dG p r
  rcases ne.lt_or_gt with hr|hr
  · refine ⟨_, hd.neg.congr_of_eventuallyEq ((hc.eventually (gt_mem_nhds hr)).mono
      fun u hu => abs_of_neg hu), ?_⟩
    rw [abs_of_neg hr]; rarith
  · refine ⟨_, hd.congr_of_eventuallyEq ((hc.eventually (lt_mem_nhds hr)).mono
      fun u hu => abs_of_pos hu), ?_⟩
    rw [abs_of_pos hr]; rarith [sq_nonneg (b.Z p r)]

/-- Cone `|g| ≲ z` propagates backwards with bounded loss.
Maximize (u/z) exp(Au), u=|g|, A=L+1. Before the end, maximality gives
0 ≥ u'(1+Au) + ku (unless u=0). Substituting u'≥αu-z²/2 and
k≥-α-Lαu gives αu²≤(z²/2)(1+Au). Thus u/z is controlled since
u is bounded in our application. -/
lemma cone (hp : 0 < p.2) (hst : s ≤ t)
    (hi : ∀ r ∈ Icc s t, b.X p r ∈ d.J) :
    ∃ r ∈ Icc s t,
      |b.G p s| / b.Z p s ≤
        |b.G p r| / b.Z p r * Real.exp ((L+1)*|b.G p r|) ∧
      (r = t ∨ (|b.G p r| / b.Z p r)^2 ≤ (1+(L+1)*|b.G p r|) / 2 / m) := by
  let U r := |b.G p r|
  let A := L+1
  have un (r) : 0 ≤ U r := abs_nonneg _
  have ap : 0 < A := add_pos h.lpos zero_lt_one
  have zp := b.Z_pos hp
  let V r := U r * Real.exp (A * U r) / b.Z p r
  have cu : Continuous U := (h.nice.cont_G p).abs
  have cv : Continuous V :=
    (cu.mul (continuous_const.mul cu).rexp).div
      (continuous_iff_continuousAt.mpr fun r => (h.nice.dZ p r).continuousAt)
      (fun r => (zp r).ne')
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) cv.continuousOn
  refine ⟨r, hr, ?_, ?_⟩
  · rw [div_mul_eq_mul_div]
    refine le_trans ?_ (hm ⟨le_rfl, hst⟩)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (un _)
      (Real.one_le_exp (mul_nonneg ap.le (un _)))) (zp _).le
  rcases hr.2.eq_or_lt with e|rt
  · exact .inl e
  right
  rw [div_pow]
  apply (div_le_div_iff₀ (pow_pos (zp r) _) h.mpos).mpr
  by_cases ne : b.G p r = 0
  · rw [ne, abs_zero]; rarith [sq_nonneg (b.Z p r)]
  obtain ⟨D, dU, lo⟩ := h.dabs ne
  change HasDerivAt U _ _ at dU
  have hd := (dU.fun_mul (dU.const_mul A).exp).fun_div (h.nice.dZ p r) (zp r).ne'
  have dn := max_deriv rt hd (fun u hu => hm ⟨hr.1.trans hu.1, hu.2⟩)
  have e : D * (1 + A * U r) + b.pot.k (r, b.Y p r) * U r ≤ 0 := by
    apply le_of_not_gt
    intro hn
    rarith [(div_le_iff₀ (pow_pos (zp r) 2)).mp dn, hn * zp r * Real.exp_pos (A*U r)]
  have hg := h.field r (b.Y p r) (hi r hr)
  have he := (abs_le.mp hg.err).1
  change -(_ * U r) ≤ _ at he
  have nn := mul_nonneg ap.le (un r)
  unfold A at e nn
  rarith [e, lo, lo * nn, he * un r, hg.rate * sq_nonneg (U r)]

end Chamber
end Drift

namespace Fleet

open Drift

/-! ## Frozen station

Exponential growth forces a hit for each marked point in-deck before
the seam (here z>0):
marking is propagated, preventing a crossing of the left deck endpoint;
also bounds z. This is impossible on a ray going on forever before the
seam. Then the hit solver solution recovers the given station profile
because marked hits inside the deck are exact links
(`Sphere.Adia.Link`), and if unmarked both values are zero.
-/

structure Station (d : Deck) where
  S : Shore
  v : Pot
  ref_ok : Reference d S v

variable {d : Deck}

namespace Marked

variable {q z : ℝ}

lemma energy_iff (hz : 0 < z) : Marked q z ↔ |Radial.energy q z| ≤ 2 := by
  rw [Radial.energy, abs_div, abs_of_pos hz, div_le_iff₀ hz]
  rfl

lemma pos (hq : 0 < q) (h : Marked q z) : 0 < z := by
  have hz : 0 ≤ z := by rarith [(abs_nonneg _).trans h]
  refine hz.lt_of_ne ?_
  rintro rfl
  rarith [hq, abs_le.mp h]

lemma lower (h : Marked q z) : -2 ≤ q := by rarith [abs_le.mp h, sq_nonneg (z-2)]

lemma upper (h : Marked q z) : z ≤ 5 + q := by rarith [abs_le.mp h, sq_nonneg (z-3)]

lemma closed {E : Type} [TopologicalSpace E] {q z : E → ℝ}
    (hq : Continuous q) (hz : Continuous z) :
    IsClosed {x | Marked (q x) (z x)} :=
  isClosed_le (((hz.pow 2).div_const _).sub hq).abs (continuous_const.mul hz)

lemma of_pop {S : Shore} {y z : ℝ} (hy : y ∈ S.chart) (hz : S.r.f y z ≠ 0) :
    Marked (S.r.q y) z :=
  let hp := ((S.frozen hy).support _ hz).1
  (energy_iff hp).mpr (S.f_band hy hp hz)

end Marked

namespace Station

variable (T : Station d)

def b : Drift where
  h _ := T.S.h
  hd _ := 0
  pot := T.v
  feed p := T.S.r.f 0 p.2

def mark (p : Phase) : Prop := Marked (T.v.q p.1) p.2

lemma seam_q (s) : T.v.q (s, 0) = T.S.r.q 0 := by
  rw [← T.S.y_one]; exact (T.ref_ok.pot _ _ d.one_mem).1

lemma root_q (s) : T.v.q (s, -T.S.h) = 0 := by
  rw [← T.S.y_zero, (T.ref_ok.pot _ _ d.zero_mem).1, T.S.y_zero, T.S.q_root]

lemma q_stat (s y) : T.v.q (s, y) = T.v.q (0, y) :=
  congrArg Prod.fst (T.ref_ok.stationary s y)

lemma k_stat (s y) : T.v.k (s, y) = T.v.k (0, y) :=
  congrArg (fun p => p.2.1) (T.ref_ok.stationary s y)

lemma nice : T.b.Nice where
  pos _ := T.S.h_pos
  dh _ := hasDerivAt_const ..
  c_hd := continuous_const
  fit s := by
    rw [q, y_zero]
    change T.v.q (s, -T.S.h) = -0
    rw [T.root_q, neg_zero]
  good := T.ref_ok.good
  seam s := (T.seam_q s).symm ▸ T.S.q_seam
  feed := by
    refine contDiff_iff_contDiffAt.mpr fun p => ?_
    by_cases hp : 0 < p.2
    · exact (T.S.f_one T.S.zero_mem hp).comp (f := fun p : ℝ × ℝ => ((0:ℝ), p.2)) p
        (contDiffAt_const.prodMk contDiffAt_id.snd)
    · have hn : ¬Marked (T.S.r.q 0) p.2 := mt (Marked.pos T.S.q_seam) hp
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(Marked.closed continuous_const continuous_snd).isOpen_compl.mem_nhds hn]
        with w hw
      exact by_contra fun hh => hw (Marked.of_pop T.S.zero_mem hh)
  nonneg _ _ _ := (T.S.frozen T.S.zero_mem).f_nonneg _

lemma good : T.v.Good T.ref_ok.good.choose := T.ref_ok.good.choose_spec

lemma closed : IsClosed {p | T.mark p} :=
  Marked.closed (T.good.cont_q.comp continuous_fst) continuous_snd

lemma y_col (p) : T.S.y (T.b.col p) = p.1.2 := T.nice.y_col p

variable {p : Phase} {s t m L : ℝ}

lemma chart (hx : T.b.col p ∈ d.J) : p.1.2 ∈ T.S.chart :=
  T.y_col p ▸ T.ref_ok.safe.mem hx

lemma pot (hx : T.b.col p ∈ d.J) :
    T.v.q p.1 = T.S.r.q p.1.2 ∧ T.v.k p.1 = T.S.r.k p.1.2 := by
  have h := T.ref_ok.pot p.1.1 _ hx
  rw [T.y_col] at h
  exact h

lemma mark_iff (hx : T.b.col p ∈ d.J) :
    T.mark p ↔ Marked (T.S.r.q p.1.2) p.2 := by rw [mark, (T.pot hx).1]

lemma avoids_left (hm : T.mark p) : T.b.col p ≠ d.left := by
  intro e
  have hx : T.b.col p ∈ d.J := by rw [e]; exact ⟨le_rfl, d.one_mem.1.trans d.one_mem.2⟩
  apply (Marked.lower ((T.mark_iff hx).mp hm)).not_gt
  apply T.S.q_deep
  rw [← T.y_col p, e]
  exact T.ref_ok.safe.deep.le.trans (by norm_num)

/-- Conservation even through the extension. -/
lemma energy (hp : 0 < p.2) (t) :
    Radial.energy (T.v.q (t, T.b.Y p t)) (T.b.Z p t) = Radial.energy (T.v.q p.1) p.2 := by
  let q s := T.v.q (s, T.b.Y p s)
  have dq (s) : HasDerivAt q
      (-T.v.k (s, T.b.Y p s) * (T.b.Z p s ^ 2/2 + q s)) s := by
    rw [T.k_stat]
    exact ((T.good.dq 0 _).comp s (T.nice.dY p s)).congr_of_eventuallyEq
      (.of_forall fun r => T.q_stat ..)
  obtain ⟨_, _, e⟩ := mvt (fun s => Radial.energy (q s) (T.b.Z p s)) (fun _ => 0)
    p.1.1 t fun s _ => by
      have dz : HasDerivAt (T.b.Z p) (-T.v.k (s, T.b.Y p s) * T.b.Z p s) s := T.nice.dZ ..
      simp only [Radial.energy, sq]
      exact ((((dz.fun_mul dz).div_const 2).fun_sub (dq s)).fun_div dz
        (T.b.Z_pos hp s).ne').congr_deriv (by rarith)
  unfold q at e
  rw [zero_mul, sub_eq_zero, Y_self, Z_self] at e
  exact e

lemma mark_ray (hp : 0 < p.2) (t) : T.mark (T.b.ray p t) ↔ T.mark p := by
  change Marked (T.v.q (t, T.b.Y p t)) (T.b.Z p t) ↔ Marked _ _
  rw [Marked.energy_iff hp, Marked.energy_iff (T.b.Z_pos hp t), T.energy hp]

lemma mark_pop (hp : T.b.root p ≠ 0) : T.mark p := by
  obtain ⟨t, ht⟩ := hits hp
  apply (T.mark_ray (root_pos_z hp) t).mp
  change Marked (T.v.q (t, T.b.Y p t)) (T.b.Z p t)
  rw [ht, T.seam_q]
  exact Marked.of_pop T.S.zero_mem (T.nice.pop_feed hp ht)

lemma above_left (hp : 0 < p.2) (hm : T.mark p) (hx : T.b.col p ∈ d.J)
    (t) : d.left < T.b.X p t := by
  by_contra! hn
  obtain ⟨s, hs⟩ := intermediate_value_univ t p.1.1 (T.nice.cont_X p)
    ⟨hn, (T.b.X_self p).symm ▸ hx.1⟩
  exact T.avoids_left ((T.mark_ray hp s).mpr hm) hs

lemma hit_of_bounds {a} (hc : T.b.Collar d.right a) (hg : T.b.Chamber d m L)
    (hp : 0 < p.2) (hm : T.mark p) (hx : T.b.col p ∈ d.J) :
    ∃ t, T.b.Y p t = 0 := by
  rcases le_total 1 (T.b.col p) with h|h
  · exact hc.hit ⟨h, hx.2⟩
  by_contra he
  have hi (t) : T.b.X p t ∈ d.J := by
    refine ⟨(T.above_left hp hm hx t).le, le_trans ?_ d.one_mem.2⟩
    by_contra! hn
    obtain ⟨s, hs⟩ := intermediate_value_univ p.1.1 t (T.nice.cont_X p)
      ⟨(T.b.X_self p).symm ▸ h, hn.le⟩
    exact he ⟨s, T.nice.X_eq_one.mp hs⟩
  let f (x : ℝ) := (5 + T.v.q (0, T.S.y x)) * Real.exp (L * |T.S.h * x|)
  have cy : Continuous T.S.y :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have cf : Continuous f :=
    (continuous_const.add (T.good.cont_q.comp (continuous_const.prodMk cy))).mul
      (continuous_const.mul (continuous_const.mul continuous_id).abs).rexp
  obtain ⟨x, -, mx⟩ := d.compact.exists_isMaxOn ⟨_, d.one_mem⟩ cf.continuousOn
  obtain ⟨t, ht⟩ := exists_gt (max p.1.1 (p.1.1 + f x / p.2 / m))
  obtain ⟨ht, ht'⟩ := max_lt_iff.mp ht
  have gl := hg.growth hp ht.le fun r _ => hi r
  rw [Z_self, T.nice.G_eq] at gl
  have lt : f x < p.2 * Real.exp (m*(t-p.1.1)) := by
    apply (div_lt_iff₀' hp).mp
    refine lt_of_lt_of_le ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    apply (div_lt_iff₀' hg.mpos).mp
    rarith [ht']
  apply lt.not_ge
  refine gl.trans (le_trans ?_ (mx (hi t)))
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [← T.q_stat t, show T.S.y (T.b.X p t) = _ from T.nice.y_X p t]
  exact Marked.upper ((T.mark_ray hp t).mpr hm)

lemma match_hit (hp : 0 < p.2) (ht : T.b.Y p t = 0) (hi : T.b.Inside d p t) :
    T.b.root p = T.S.r.f p.1.2 p.2 := by
  have h := T.nice.good'.link (p := square p) (t := t) (r := T.S.r) (pow_pos hp 2)
    fun s hs => by
      have hx : T.b.col (T.b.ray p s) ∈ d.J := (hi s hs).1
      exact ⟨T.S.frozen (T.chart hx), T.pot hx⟩
  rw [T.nice.Usq, Real.sqrt_sq (T.b.Z_pos hp t).le] at h
  have he := h.ampl
  change T.S.r.f (T.b.Y p t) _ = Real.exp (t-p.1.1) * T.S.r.f p.1.2 (√(p.2^2)) at he
  rw [ht, Real.sqrt_sq hp.le] at he
  rw [T.nice.root_hit hp ht]
  change _ * T.S.r.f 0 (T.b.Z p t) = _
  rw [he, ← mul_assoc, ← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero, one_mul]

lemma match_of_bounds {a} (hc : T.b.Collar d.right a) (hg : T.b.Chamber d m L)
    (hx : T.b.col p ∈ d.J) :
    T.b.root p = T.S.r.f p.1.2 p.2 := by
  by_cases h : 0 < p.2 ∧ T.mark p
  · obtain ⟨t, ht⟩ := T.hit_of_bounds hc hg h.1 h.2 hx
    apply T.match_hit h.1 ht
    rcases le_total (T.b.col p) 1 with hl|hr
    · exact T.nice.inside hl ht fun s _ => (T.above_left h.1 h.2 hx s).le
    · exact hc.inside ⟨hr, hx.2⟩ hx ht
  apply Eq.trans (b := 0)
  · exact by_contra fun hn => h ⟨root_pos_z hn, T.mark_pop hn⟩
  · symm
    by_contra hn
    apply h
    exact ⟨((T.S.frozen (T.chart hx)).support _ hn).1,
      (T.mark_iff hx).mpr (Marked.of_pop (T.chart hx) hn)⟩

end Station
end Fleet

/-! ## One-step differential at the frozen horizon

Computed at a horizon point (z=0). Advancing by one log-time unit, the
linearized changes are particularly simple: y and z components multiplied
by exp(κ). For y we use `FlowAPI.horizon` and the dependence through z²
(z variations give 0); for z use the explicit formula z exp(age).
-/

namespace Drift

/-- Advance by one log-time unit. -/
def step (b : Drift) (p : Phase) : Phase := b.ray p (p.1.1 + 1)

def jacStep (b : Drift) (p : Phase) := fderiv ℝ b.step p

lemma Nice.cd_step {b : Drift} (h : b.Nice) : ContDiff ℝ 1 b.step :=
  ((contDiff_snd.prodMk h.cd_Y).prodMk h.cd_Z).comp
    (contDiff_id.prodMk (contDiff_id.fst.fst.add contDiff_const))

lemma Nice.has_step {b : Drift} (h : b.Nice) (p) :
    HasFDerivAt b.step (b.jacStep p) p :=
  (h.cd_step.differentiable one_ne_zero p).hasFDerivAt

end Drift

namespace Fleet.Station

open Drift

variable {d : Deck} (T : Station d)

def horizon (s : ℝ) : Phase := ((s, -T.S.h), 0)

def κ : ℝ := T.S.p.κ T.S.i

lemma κ_pos : 0 < T.κ := T.S.valid.κ_pos _

lemma κ_le : T.κ ≤ 1 := T.S.valid.κ_le _

lemma root_k (s) : T.v.k (s, -T.S.h) = -T.κ := by
  rw [← T.S.y_zero, (T.ref_ok.pot _ _ d.zero_mem).2, T.S.y_zero, T.S.k_root, κ]

lemma point_horizon (s) : T.b.point s 0 0 = T.horizon s := by
  rw [point, y_zero]; rfl

lemma col_horizon (s) : T.b.col (T.horizon s) = 0 := by
  rw [← T.point_horizon, T.nice.col_point]

variable [FlowAPI]

lemma ray_horizon (s t) :
    T.b.ray (T.horizon s) t = T.horizon t ∧
    T.b.age (T.horizon s) t = T.κ * (t-s) := by
  obtain ⟨e, -, a⟩ := FlowAPI.unique (y := fun _ => -T.S.h) (u := fun _ => 0)
    (a := fun r => T.κ * (r-s)) (s := s) (t := t) T.good (by rw [sub_self, mul_zero])
    (fun r _ => by
      rw [T.root_q, T.root_k, zero_div, add_zero, mul_zero, neg_neg]
      exact ⟨hasDerivAt_const .., hasDerivAt_const ..,
        (((hasDerivAt_id' r).sub_const _).const_mul _).congr_deriv (mul_one _)⟩)
  have es : square (T.horizon s) = ((s, -T.S.h), 0) := by
    simp [square, horizon]
  rw [age, ray, Y, es]
  exact ⟨Prod.ext (Prod.ext rfl e.symm) (zero_mul _), a.symm⟩

lemma jac_t (s) : T.b.jacStep (T.horizon s) ((1, 0), 0) = ((1, 0), 0) := by
  have dh (u) : HasDerivAt T.horizon ((1, 0), 0) u :=
    ((hasDerivAt_id' u).prodMk (hasDerivAt_const u (-T.S.h))).prodMk (hasDerivAt_const u (0:ℝ))
  have hd := (T.nice.has_step _).comp_hasDerivAt s (dh s)
  rw [show T.b.step ∘ T.horizon = T.horizon ∘ (· + 1) from
    funext fun u => (T.ray_horizon u (u+1)).1] at hd
  exact hd.unique (((dh _).scomp s ((hasDerivAt_id' s).add_const _)).congr_deriv (one_smul ..))

lemma jac_y (s) :
    T.b.jacStep (T.horizon s) ((0, 1), 0) = ((0, Real.exp T.κ), 0) := by
  have dy := FlowAPI.horizon T.good T.root_q T.root_k s (s+1)
  rw [add_sub_cancel_left, mul_one] at dy
  let p (y : ℝ) : Phase := ((s, y), 0)
  have dp : HasDerivAt p ((0, 1), 0) (-T.S.h) :=
    ((hasDerivAt_const (-T.S.h) s).prodMk (hasDerivAt_id' (-T.S.h))).prodMk
      (hasDerivAt_const (-T.S.h) (0:ℝ))
  apply ((T.nice.has_step _).comp_hasDerivAt _ dp).unique
  have e : T.b.step ∘ p = fun y => ((s+1, T.v.Y ((s, y), 0) (s+1)), 0) := by
    funext y
    simp [p, step, ray, Y, Z, square, b]
  rw [e]
  exact ((hasDerivAt_const (-T.S.h) (s+1)).prodMk dy).prodMk (hasDerivAt_const (-T.S.h) (0:ℝ))

lemma jac_z (s) :
    T.b.jacStep (T.horizon s) ((0, 0), 1) = ((0, 0), Real.exp T.κ) := by
  let p (z : ℝ) : Phase := ((s, -T.S.h), z)
  have dp : HasDerivAt p ((0, 0), 1) 0 :=
    (hasDerivAt_const (0:ℝ) (s, -T.S.h)).prodMk (hasDerivAt_id' (0:ℝ))
  have ds : HasDerivAt (fun z => (square (p z), s+1)) 0 0 := by
    have d : HasDerivAt (fun z : ℝ => z^2) 0 0 := by
      simp only [sq]
      exact ((hasDerivAt_id' (0:ℝ)).mul (hasDerivAt_id' (0:ℝ))).congr_deriv (by rarith)
    exact ((hasDerivAt_const (0:ℝ) (s, -T.S.h)).prodMk d).prodMk (hasDerivAt_const (0:ℝ) (s+1))
  apply ((T.nice.has_step _).comp_hasDerivAt _ dp).unique
  have dy : HasDerivAt (fun z => T.b.Y (p z) (s+1)) 0 0 :=
    ((T.nice.good'.cd_Y.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ ds)
      |>.congr_deriv (map_zero _)
  have da : HasDerivAt (fun z => T.b.age (p z) (s+1)) 0 0 :=
    ((T.nice.good'.cd_age.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ ds)
      |>.congr_deriv (map_zero _)
  have dz : HasDerivAt (fun z => T.b.Z (p z) (s+1)) (Real.exp T.κ) 0 :=
    ((hasDerivAt_id' (0:ℝ)).mul da.exp).congr_deriv (by
      rw [zero_mul, add_zero, one_mul, show p 0 = _ from Eq.refl (T.horizon s),
        (T.ray_horizon ..).2, add_sub_cancel_left, mul_one])
  exact ((hasDerivAt_const _ (s+1)).prodMk dy).prodMk dz

lemma jac_diag (s u y z) :
    T.b.jacStep (T.horizon s) ((u, y), z) = ((u, y*Real.exp T.κ), z*Real.exp T.κ) := by
  rw [show ((u, y), z) = u • (((1, 0), 0) : Phase) +
    y • (((0, 1), 0) : Phase) + z • (((0, 0), 1) : Phase) by simp]
  rw [map_add, map_add, map_smul, map_smul, map_smul, T.jac_t, T.jac_y, T.jac_z]
  simp

lemma jac_bound (s) :
    ‖T.b.jacStep (T.horizon s)‖ ≤ Real.exp T.κ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le ?_
  rintro ⟨⟨u, y⟩, z⟩
  rw [T.jac_diag]
  simp only [Prod.norm_def, abs_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [mul_comm (Real.exp _), max_mul_of_nonneg _ _ (Real.exp_pos _).le,
    max_mul_of_nonneg _ _ (Real.exp_pos _).le]
  exact max_le_max (max_le_max (le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp T.κ_pos.le)) le_rfl) le_rfl

end Fleet.Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam

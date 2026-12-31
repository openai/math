module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Radar.Radar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Combining chart estimates on the torus

[V] L2.1, infinitesimal time interval. A single global positive weight
comparable to the minimum of soft distances avoids partitioning the subsequent
commutator argument. For any point in physical coordinates, there's a good
chart covering the point (mod periods) whose radius weight is comparable
to this global one (`Cover.pick`).

We prove uniform coefficient perturbation bounds (`Cover.red_all`).
We combine the chart inequalities, charging cutoff errors to ordinary
energy. By absorption this gives (`energy`):

* uniform propagation,
* also a Hardy inequality (take initial = final),
* bulk estimate with the inverse-distance weight up to subpower losses.

For sufficiently regular solutions here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Radar

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive
open Set Filter Topology

open scoped Dominance Price

open Wave Mor Torus MeasureTheory
open scoped Real

/-! ## The weight -/

/-- Soft periodic distance to zero. -/
def gap (k : ℝ) (x : X 3) :=
  √(k⁻¹ ^ 2 + ∑ i, Real.sin (x i / 2) ^ 2)

lemma gap_lb {k : ℝ} (hk : 0 < k) (x) : k⁻¹ ≤ gap k x := by
  rw [gap, Real.le_sqrt (by positivity) (by positivity)]
  exact le_add_of_nonneg_right (by positivity)

lemma gap_pos {k : ℝ} (hk : 0 < k) (x) : 0 < gap k x :=
  (inv_pos.mpr hk).trans_le (gap_lb hk x)

lemma gap_per (k) : Per (gap k) := by
  intro x n
  unfold gap
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (x + step n) i / 2 = x i / 2 + n i * π by simp [step, lat]; ring,
    Real.sin_add_int_mul_pi]
  rw [mul_pow, ← sq_abs ((-1:ℝ) ^ _), abs_zpow]; simp

lemma gap_sin (k : ℝ) (x) (i) : |Real.sin (x i / 2)| ≤ gap k x := by
  rw [gap, Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]
  exact (Finset.single_le_sum (f := fun i => Real.sin (x i / 2) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))

lemma gap_lower {k : ℝ} (hk : 0 < k) {x} (hx : x ∈ cube 3) : ‖x‖ ≤ π * gap k x := by
  have := gap_pos hk x
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h : |x i / 2| ≤ π / 2 := by price [hx i]
  have hi := (Real.mul_abs_le_abs_sin h).trans (gap_sin k x i)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), show 2 / π * (|x i| / 2) = |x i| / π by ring,
    div_le_iff₀ Real.pi_pos, mul_comm] at hi
  exact hi

lemma gap_upper {k : ℝ} (hk : 0 < k) (x) : gap k x ≤ k⁻¹ + ‖x‖ := by
  rw [gap, Real.sqrt_le_left (by positivity)]
  have he (i) : Real.sin (x i / 2) ^ 2 ≤ (‖x‖/2)^2 :=
    Real.sin_sq_le_sq.trans (by price [norm_le_pi_norm x i])
  have := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at this
  price! [inv_pos.mpr hk]

lemma gap_c {k : ℝ} (hk : 0 < k) (x) : CAt ⊤ (gap k) x := by
  unfold gap
  apply ContDiffAt.sqrt
  · fun_prop
  · positivity

lemma shift (x z : ℋ (X 3)) : ∃ n : ℋ (Torus.Z 3), Ev (x + step n - z ∈ cube 3) :=
  (Ev.exists_iff (r := fun n => x + step n - z ∈ cube 3)).mp (Ev.all (by
    intro
    obtain ⟨n, hn⟩ := (existsUnique_cube (x-z)).exists
    exact ⟨n, by rwa [add_sub_right_comm]⟩))

lemma gap_one (K : Scale) (x : ℋ (X 3)) : ordinary.Dom (gap K.val x) 1 := by
  obtain ⟨n, hn⟩ := shift x 0
  refine ⟨1 + π, ?_⟩
  evt [hn]
  rw [sub_zero] at hn
  rw [← gap_per K.val x n, Real.norm_of_nonneg (gap_pos K.pos _).le, abs_one, mul_one]
  exact (gap_upper K.pos _).trans (add_le_add (inv_le_one_of_one_le₀ K.one_lt.le) (norm_le_of_mem_cube hn))

lemma gap_dom (K : Scale) {x : ℋ (X 3)} (hx : Ev (x ∈ cube 3)) :
    ordinary.Dom x (gap K.val x) :=
  ⟨π, hx.mono fun h => by rw [abs_of_pos (gap_pos K.pos _)]; exact gap_lower K.pos h⟩

lemma gap_floor (K : Scale) (x : ℋ (X 3)) : ordinary.Dom K.val⁻¹ (gap K.val x) :=
  .of_le (Ev.all (by intro; price [gap_lb K.pos x, inv_pos.mpr K.pos]))

section Weights

variable [Cur] (K : Scale) (S : Finset Patch) (t : ℝ)

/-- Global weight. -/
def wt (x : X 3) :=
  (1 + ∑ P ∈ S, (gap K.val (x - P.z t))⁻¹)⁻¹

lemma wt_range (x) : wt K S t x ∈ Ioc 0 1 := by
  have h : 1 ≤ 1 + ∑ P ∈ S, (gap K.val (x - P.z t))⁻¹ :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (gap_pos K.pos _).le)
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le h), inv_le_one_of_one_le₀ h⟩

lemma wt_gap (x) {P} (hp : P ∈ S) : wt K S t x ≤ gap K.val (x - P.z t) := by
  rw [← inv_le_inv₀ (gap_pos K.pos _) (wt_range K S t x).1, wt, inv_inv]
  exact (Finset.single_le_sum (f := fun P : Patch => (gap K.val (x - P.z t))⁻¹)
    (fun _ _ => inv_nonneg.mpr (gap_pos K.pos _).le) hp).trans (le_add_of_nonneg_left zero_le_one)

lemma wt_per : Per (wt K S t) := by
  intro x n
  simp [wt, add_sub_right_comm, gap_per K.val _ n]

end Weights

variable {S : Finset Patch}

lemma wt_min (K : Scale) (hs : S.Nonempty) (t : ℋ ℝ) (x : ℋ (X 3)) :
    ∃ P ∈ S, ordinary.Dom (gap K.val (x - P.z t)) (wt K S t x) := by
  have : Ev (∃ P ∈ S, ∀ Q ∈ S, gap K.val (x - P.z t) ≤ gap K.val (x - Q.z t)) :=
    Ev.all (S.exists_min_image _ hs)
  obtain ⟨P, hp, hm⟩ := (Ev.exists_mem_finite S.finite_toSet).mp this
  have hz : Ev (gap K.val (x - P.z t) ≠ 0) := Ev.all (gap_pos K.pos _).ne'
  have h : ordinary.Dom (wt K S t x)⁻¹ (gap K.val (x - P.z t))⁻¹ := by
    simp only [wt, inv_inv]
    refine .add (by simpa using (gap_one K _).inv_real hz) (.sum _ fun Q hq => ?_)
    refine Gauge.Dom.inv_real (.of_le ?_) hz
    evt [hm]
    rw [Real.norm_of_nonneg (gap_pos K.pos _).le]
    exact (hm Q hq).trans (le_abs_self _)
  exact ⟨P, hp, by simpa using h.inv_real (Ev.all (inv_ne_zero (wt_range K S t x).1.ne'))⟩

/-! ### Regularity of the weight

Spatial derivatives cost reciprocal weight. In particular it is
uniformly Lipschitz and higher derivatives grow at most polynomially.
-/

private lemma sin_unit (x z : ℋ (X 3)) (i) :
    ordinary.Sym ⊤ (fun y => Real.sin ((y - z) i / 2)) x (fun _ => 1) 1 := by
  have hd : ordinary.Drift ⊤ (fun y => (y - z) i) x (fun _ => 1) 1 :=
    .sub (.coord_self i (by simp only [one_mul]; exact .refl))
      (.const _)
  let L := (2:ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  simp only [div_eq_inv_mul, ← Complex.exp_ofReal_mul_I_im]
  exact (hd.clm L).phase.clm Complex.imCLM

private lemma gap_sym (K : Scale) (x z : ℋ (X 3)) :
    ordinary.Sym ⊤ (fun y => gap K.val (y - z)) x
      (fun _ => (gap K.val (x - z))⁻¹) (gap K.val (x - z)) := by
  let r : ℋ ℝ := gap K.val (x - z)
  have he : Ev (r ≠ 0) := Ev.all (gap_pos K.pos _).ne'
  have hi : ordinary.Dom (1 : ℋ ℝ) r⁻¹ := by simpa using (gap_one ..).inv_real he
  have hs (i) : ordinary.Sym ⊤ (fun y => Real.sin ((y-z) i / 2)) x (fun _ => r⁻¹) r := by
    have h := sin_unit x z i
    -- Zoom from unit size/cost: still controls every positive-order derivative.
    refine Gauge.Drift.sym (.of_pd_top h.uc fun j => ?_)
      (.of_le (Ev.all ((gap_sin ..).trans (le_abs_self _))))
    refine ((h.pd j le_top).cost (fun _ => hi)).mono
      (Gauge.Dom.refl.congr_right (he.mono fun h => ?_))
    rw [one_mul, mul_inv_cancel₀ h]
  have hk : ordinary.Dom K.val⁻¹ r := gap_floor ..
  let f : ℋ (X 3 → ℝ) := fun y => K.val⁻¹ ^ 2 + ∑ i, Real.sin ((y-z) i / 2) ^ 2
  have hf : ordinary.Sym ⊤ f x (fun _ => r⁻¹) (r^2) :=
    .add (.const (hk.pow 2)) (.sum Finset.univ fun i _ => (hs i).pow 2)
  have hp : Ev (0 < f x) := Ev.all (by intro; have := K.pos; unfold f; positivity)
  exact hf.drift.sqrt (Gauge.Dom.refl.congr (hp.mono fun h => (Real.sq_sqrt h.le).symm)) hp

private lemma wt_sym (K : Scale) (S : Finset Patch) (t : ℋ ℝ) (x : ℋ (X 3)) :
    ordinary.Sym ⊤ (wt K S t) x (fun _ => (wt K S t x)⁻¹) (wt K S t x) := by
  let r : ℋ ℝ := wt K S t x
  let f : ℋ (X 3 → ℝ) := fun y => 1 + ∑ P ∈ S, (gap K.val (y - P.z t))⁻¹
  have he : Ev (0 < r) := Ev.all (wt_range ..).1
  have h1 : ordinary.Dom (1 : ℋ ℝ) r⁻¹ := .of_le (he.mono fun h => by
    rw [norm_one]
    exact ((one_le_inv₀ h).mpr (wt_range ..).2).trans (le_abs_self _))
  have hf : ordinary.Sym ⊤ f x (fun _ => r⁻¹) r⁻¹ := by
    refine .add (.const h1) (.sum S fun P hp => ?_)
    have hd : ordinary.Dom (gap K.val (x - P.z t))⁻¹ r⁻¹ :=
      Gauge.Dom.inv_real (.of_le (he.mono fun h => by
        rw [Real.norm_of_nonneg h.le]
        exact (wt_gap K S t x hp).trans (le_abs_self _))) (he.mono fun h => h.ne')
    have hs := (gap_sym K x (P.z t)).inv (.of_le (Ev.all (le_abs_self _)))
      (Ev.all (gap_pos K.pos _).ne')
    exact (hs.mono hd).cost (fun _ => hd)

  have hd : ordinary.Dom r⁻¹ ‖f x‖ :=
    .of_le (Ev.all (by intro; rw [show r⁻¹ = f x from inv_inv _]; exact le_abs_self _))
  simpa only [inv_inv] using! hf.inv hd (he.mono fun h => (inv_pos.mp h).ne')

lemma wt_comp {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [Cur]
    (K : Scale) (S : Finset Patch) (t : D → ℝ) {x : D → X 3} {j q}
    (hx : CAt j x q) (hz : ∀ P ∈ S, CAt j (P.z ∘ t) q) :
    CAt j (fun y => wt K S (t y) (x y)) q := by
  refine ContDiffAt.inv (contDiffAt_const.add (ContDiffAt.sum fun P hp =>
    (((gap_c K.pos _).lower le_top).chain (hx.sub (hz P hp))).inv (gap_pos K.pos _).ne')) ?_
  exact (inv_pos.mp (wt_range K S (t q) (x q)).1).ne'

lemma wt_smooth [Cur] (K : Scale) (S : Finset Patch) (t) :
    COn ⊤ (wt K S t) univ :=
  fun _ _ => wt_comp K S (fun _ => t) contDiffAt_id (fun _ _ => contDiffAt_const)

lemma wt_lip (K : Scale) (S : Finset Patch) :
    ∃ C : ℝ, Ev (∀ t x, ‖fderiv ℝ (wt K S t) x‖ ≤ C) := by
  obtain ⟨C, -, hc⟩ := Gauge.Dom.uniform_ordinary_one (p := fun _ => True)
    (x := fun p : ℝ × X 3 => fderiv ℝ (wt K S p.1) p.2) (fun p _ =>
      ((wt_sym K S p.1 p.2).drift.d1 le_top).congr_right
        (Ev.all (mul_inv_cancel₀ (wt_range ..).1.ne')))
  exact ⟨C, hc.mono fun h t x => h (t, x) trivial⟩

def costWt [Cur] (K : Scale) (S : Finset Patch) : ℝ := 1 + ∑ _P ∈ S, K.val

lemma wt_inverse [Cur] (K : Scale) (S : Finset Patch) (t x) :
    (wt K S t x)⁻¹ ≤ costWt K S := by
  rw [wt, inv_inv]
  exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ =>
    (inv_le_comm₀ (gap_pos K.pos _) K.pos).mpr (gap_lb K.pos _))

lemma costWt_poly (K : Scale) (S : Finset Patch) : K.Modt (costWt K S) := by
  simp only [costWt, Finset.sum_const, nsmul_eq_mul]
  dominance

lemma wt_bd (K : Scale) (S : Finset Patch) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (∀ t, Torus.Bd 5 (wt K S t) M) := by
  obtain ⟨C, -, hc⟩ := torus_bd_contDiff ℝ 3 5
  let r : ℋ ℝ := K.val * costWt K S ^ 5
  have hj : Ev (∀ w : List (Fin 3), w.length ≤ 5 → ∀ t x,
      ‖pds w (wt K S t) x‖ ≤ r) := by
    refine Ev.forall_words fun w hn => Ev.forall_iff.mpr fun t => Ev.forall_iff.mpr fun x => ?_
    obtain ⟨B, hB⟩ := (wt_sym K S t x).bound w le_top
    evt [hB, K.large B] with hB h
    have hw := wt_range K S t x
    have hi : 1 ≤ (wt K S t x)⁻¹ := (one_le_inv₀ hw.1).mpr hw.2
    rw [show w.map (fun _ => (wt K S t x)⁻¹) = _ from List.map_const,
      List.prod_replicate, abs_of_nonneg (mul_nonneg hw.1.le (by positivity))] at hB

    refine hB.trans (mul_le_mul h ?_ (mul_nonneg hw.1.le (by positivity)) K.pos.le)
    exact (mul_le_of_le_one_left (by positivity) hw.2).trans
      ((pow_le_pow_right₀ hi hn).trans (pow_le_pow_left₀ (by positivity) (wt_inverse ..) _))
  refine ⟨C*r, by unfold r; have := costWt_poly K S; dominance, hj.mono fun h t => ?_⟩
  apply hc (wt_per K S t)
  · exact contDiff_iff_contDiffAt.mpr fun x => (wt_smooth K S t x trivial).lower le_top
  · intro w hw x _
    exact h w hw t x

/-! ## Covering -/

variable {ι : Type} [Fintype ι] {K : Scale} {I : ℋ (Set ℝ)}
variable {a : ℋ (LinearEq ι)} {L : LinearEq ι}
variable {t₀ : ℝ}

/-- A spatial covering by fixed neighborhoods. -/
structure Cover (K : Scale) (I : ℋ (Set ℝ)) (a : ℋ (LinearEq ι))
    (L : LinearEq ι) (t₀ : ℝ) (S : Finset Patch) : Prop where
  valid (P) : P ∈ S → Valid K I a L t₀ P
  full (x : X 3) : ‖x‖ ≤ π → ∃ P ∈ S, ‖P.B (x - P.y)‖ < P.r / 16

lemma cover (h : Singular K I a L) (t₀ : ℝ) : ∃ S, Cover K I a L t₀ S := by
  classical
  choose P hp he using build h t₀
  let U y := {x | ‖(P y).B (x - (P y).y)‖ < (P y).r / 16}
  have ho y : IsOpen (U y) := isOpen_lt (by fun_prop) continuous_const
  have hx x : x ∈ ⋃ y, U y :=
    mem_iUnion.mpr ⟨x, by simpa [U, he] using (hp x).radius⟩
  obtain ⟨s, hs⟩ := (isCompact_closedBall 0 π).elim_finite_subcover U ho (fun x _ => hx x)
  refine ⟨s.image P, ⟨?_, fun x hx => ?_⟩⟩
  · simp [hp]
  · obtain ⟨y, hy, he⟩ := mem_iUnion₂.mp (hs (show x ∈ Metric.closedBall 0 π by simpa using hx))
    exact ⟨P y, Finset.mem_image_of_mem P hy, he⟩

lemma Cover.nonempty (h : Cover K I a L t₀ S) : S.Nonempty :=
  (h.full 0 (by simpa using Real.pi_pos.le)).imp fun _ => And.left

/-- Put `x` (modulo periods) in the core of a good patch realizing the weight up to constants.
Away from all spines use ordinary covering. Else take a closest spine. -/
lemma Cover.pick (h : Cover K I a L t₀ S)
    {t : ℋ ℝ} (ht : Cv t t₀) (x : ℋ (X 3)) :
    ∃ P ∈ S, ∃ n : ℋ (Torus.Z 3),
      Ev (‖P.B (x + step n - P.z t)‖ < P.r / 16) ∧
      ordinary.Dom (gap K.val (x + step n - P.z t)) (wt K S t x) := by
  by_cases hw : ordinary.Dom (1 : ℋ ℝ) (wt K S t x)
  · obtain ⟨n, hn⟩ := shift x 0
    simp only [sub_zero] at hn
    obtain ⟨x₀, hx, hc⟩ := exists_cv_mem (isCompact_closedBall ..)
      (hn.mono (fun h => cube_subset_ball _ h))
    obtain ⟨P, hp, he⟩ := h.full x₀ (by simpa using hx)
    refine ⟨P, hp, n, ?_, (gap_one ..).trans hw⟩
    have hz : Cv (P.z t) P.y := (h.valid P hp).spine.has _ ht
    exact (hc.sub hz) (P.B.continuous.norm.continuousAt (gt_mem_nhds he))
  · obtain ⟨P, hp, hd⟩ := wt_min K h.nonempty t x
    obtain ⟨n, hn⟩ := shift x (P.z t)
    rw [show (fun [Cur] => gap K.val (x - P.z t)) = fun [Cur] => gap K.val (x + step n - P.z t) from
      funext fun _ => by rw [add_sub_right_comm, gap_per _ _ _]] at hd
    refine ⟨P, hp, n, ?_, hd⟩
    have hx : Cv (x + step n - P.z t) 0 := by
      rw [cv_zero_iff]
      exact fun hh => hw (hh.trans ((gap_dom K hn).norm.trans hd))
    exact hx (P.B.continuous.norm.continuousAt (gt_mem_nhds (by
      rw [map_zero, norm_zero]; have := (h.valid P hp).radius; positivity)))

/-! ### Coefficient perturbation budgets -/

/-- At a point, principal perturbation budget and derivative/lower
budget discounted by the weight. -/
structure Red (p : LinearEq ι) (q : X 4) (w d : ℝ) : Prop where
  wp : ‖(p q).p‖ ≤ d
  grad : w * ‖fderiv ℝ p.wp q‖ ≤ d
  low : w * ‖(p q).low‖ ≤ d

section
variable {p : LinearEq ι} {w d t : ℝ} {q : X 4}

lemma Red.mono (h : Red p q w d) {d'} (hd : d ≤ d') : Red p q w d' :=
  ⟨h.wp.trans hd, h.grad.trans hd, h.low.trans hd⟩

lemma Red.dt (h : Red p q w d) (hw : 0 < w) : w * ‖pd 0 p.wp q‖ ≤ d := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hw.le) h.grad
  simpa [pd, axis_zero, X.norm_cons] using (fderiv ℝ p.wp q).le_opNorm (axis (X 4) 0)

lemma Red.dx {x} (h : Red p (X.cons t x) w d) (hw : 0 < w) (hp : CAt 1 p.wp (X.cons t x)) :
    w * ‖fderiv ℝ (slice p.wp t) x‖ ≤ d := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hw.le) h.grad
  change ‖fderiv ℝ (p.wp ∘ X.cons t) x‖ ≤ _
  rw [fderiv_comp _ hp.diff1 (cAt_cons _ _).diff1]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y => ?_)
  have he : fderiv ℝ (X.cons t) x y = X.cons 0 y := by
    simpa using X.fderiv_cons (differentiableAt_const (x := x) t) differentiableAt_id y
  rw [ContinuousLinearMap.comp_apply, he]
  simpa only [X.norm_cons, norm_zero, max_eq_right (norm_nonneg _)] using
    (fderiv ℝ p.wp (X.cons t x)).le_opNorm (X.cons 0 y)

private lemma Red.shift {J : Set ℝ} {x n}
    (hu : UniqueDiffOn ℝ J) (hc : COn 1 p.wp (slab J))
    (hp : ∀ t ∈ J, Per (slice p t)) (ht : t ∈ J)
    (h : Red p (X.cons t (x + step n)) w d) :
    Red p (X.cons t x) w d := by
  have hp' : ∀ t ∈ J, Per (slice p.wp t) := fun t ht x n => congrArg Prod.fst (hp _ ht x n)
  have hd (i) : pd i p.wp (X.cons t (x + step n)) = pd i p.wp (X.cons t x) :=
    per_slice_pd hu hc hp' i t ht x n
  have he : fderiv ℝ p.wp (X.cons t (x + step n)) = fderiv ℝ p.wp (X.cons t x) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [fderiv_eq_sum, hd]
  have hz : p (X.cons t (x + step n)) = p (X.cons t x) := hp t ht x n
  exact ⟨hz ▸ h.wp, he ▸ h.grad, hz ▸ h.low⟩

end

private lemma Box.red {k a B z r q w} (hb : Box k a L B z r q)
    (ha : DifferentiableAt ℝ a.wp q) (hl : DifferentiableAt ℝ L.wp q)
    (hw : w ≤ wrad k z q) :
    Red (a-L) q w (k ^ (-r)) := by
  have ed : fderiv ℝ (a-L).wp q = fderiv ℝ a.wp q - fderiv ℝ L.wp q :=
    fderiv_sub ha hl
  have he := hb.node
  simp only [coeff, Prod.mk_sub_mk, ← ed, norm_smul, Prod.norm_def] at he
  have hw' : w ≤ ‖wrad k z q‖ := hw.trans (le_abs_self _)
  exact ⟨hb.wp,
    (mul_le_mul hw' (le_max_left ..) (norm_nonneg _) (norm_nonneg _)).trans he,
    (mul_le_mul hw' (le_max_right ..) (norm_nonneg _) (norm_nonneg _)).trans he⟩

lemma diff_reg (h : Singular K I a L) : Ev (COn 1 (a-L).wp {x | x 0 ∈ I}) := by
  evt [h.cost.smooth] with ha
  exact fun x hx => ((ha x hx).lower (by decide : (1:ℕ∞) ≤ 5)).fst.sub
    (((h.ref.smooth x trivial).lower (by decide : (1:ℕ∞) ≤ 101)).fst)

/-- Coefficient perturbations are power-small, allowing inverse-weight loss on
derivative and lower coefficients. Use the chart bounds, shifting by periods;
hence the unique-differentiability assumption. -/
lemma Cover.red_all (h : Cover K I a L t₀ S) (hu : Ev (UniqueDiffOn ℝ I))
    {J : ℋ (Set ℝ)} (hj : ∀ t : ℋ ℝ, Ev (t ∈ J) → Cv t t₀ ∧ Ev (t ∈ I)) :
    ∃ r : ℝ, 0 < r ∧ Ev (∀ t ∈ J, ∀ x, Red (a-L) (X.cons t x) (wt K S t x) (K.val ^ (-r))) := by
  obtain ⟨Q, hq, hmin⟩ := S.exists_min_image Patch.r h.nonempty
  refine ⟨Q.r, (h.valid Q hq).radius, Ev.forall_imp.mpr fun t hjt =>
    Ev.forall_iff.mpr fun x => ?_⟩
  obtain ⟨ht, hi⟩ := hj _ hjt
  obtain ⟨P, hp, n, hn, -⟩ := h.pick ht x
  let q : ℋ (X 4) := X.cons t (x + step n)
  have hv := h.valid P hp
  have hn' : Ev (‖rel P.B P.z q‖ ≤ P.r) := by
    evt [hn]
    simpa only [rel, q, X.tail_cons, X.cons_zero] using hn.le.trans (show _ ≤ P.r by price [hv.radius])
  have sg := hv.base
  evt [hi, hu, sg.cost.smooth, sg.cost.per, diff_reg sg,
    hv.region q ht hi hn'] with hi hu ha hp' hc hb
  have hw : wt K S t x ≤ wrad K.val P.z q := by
    rw [← wt_per K S t x n]
    simpa only [q, wrad, X.tail_cons, X.cons_zero] using
      (wt_gap K S t (x + step n) hp).trans (gap_upper K.pos _)
  refine Red.shift (n := n) hu hc (fun t ht x n => ?_) hi ?_
  · exact congrArg₂ (· - ·) (hp' t ht x n) (sg.ref.per t x n)
  exact (hb.red ((ha q hi).fst.differentiableAt (by decide))
    ((sg.ref.smooth _ trivial).fst.differentiableAt (by decide)) hw).mono
      (Real.rpow_le_rpow_of_exponent_le K.one_lt.le (neg_le_neg (hmin _ hp)))

/-! ## Energy estimate -/

/-! ### Roll a chart quantity onto the torus -/

/-- An energy density in chart coordinates (we need regularity at the slice in question). -/
structure Bill (P : Patch) (τ : ℝ) (d : X 4 → ℝ) : Prop where
  pos (x) : 0 ≤ d x
  reg : RowReg 0 τ d
  off (x) : P.r < ‖x.tail‖ → d x = 0

lemma frame_cov (B : Frame) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : X 3 → ℝ, Integrable f →
      Integrable (f ∘ B) ∧ (∫ x, f (B x)) = c * ∫ x, f x := by
  let c := |(LinearMap.det B.toLinearEquiv.toLinearMap)⁻¹|
  have hd := B.toLinearEquiv.isUnit_det'.ne_zero
  have hc : 0 < c := abs_pos.mpr (inv_ne_zero hd)
  have he : Measure.map B volume = ENNReal.ofReal c • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd
  have hB : MeasurableEmbedding B := B.toHomeomorph.measurableEmbedding
  refine ⟨c, hc, fun f hf => ⟨?_, ?_⟩⟩
  · rw [← hB.integrable_map_iff, he]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  · rw [← hB.integral_map, he, integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]

/-- Roll a bill onto the physical torus. -/
def charge [Cur] (P : Patch) (σ τ : ℝ) (d : X 4 → ℝ) (x : X 3) :=
  Torus.roll (fun y => d (X.cons τ (P.B y))) (x - P.z (σ*τ))

variable {P : Patch} {σ : ℝ} {τ : ℋ ℝ}

/-- A density in chart coordinates and its rolled charge encode the same integral budget.
On the right, L¹ cost in probe form; useful to compare densities pointwise. -/
lemma ticket {G : Gauge} {r : ℋ ℝ} {d : ℋ (X 4 → ℝ)} (σ) (h : Ev (Bill P τ d)) :
    G.Dom (row d τ) r ↔ G.OneProbe (μ 3) (charge P σ τ d) r := by
  obtain ⟨c, hc, hb⟩ := frame_cov P.B
  have he : Ev ((∫ x, charge P σ τ d x ∂μ 3) = cvol 3 * c * row d τ) := by
    evt [h]
    obtain ⟨hi, he⟩ := hb _ h.reg.integrable
    simp only [Function.comp_def] at hi
    simp only [charge, sub_eq_add_neg]
    rw [(per_roll _).integral_add, integral_roll hi, smul_eq_mul, he, ← mul_assoc]
    rfl
  constructor
  · intro hr
    refine .of_nonneg ?_ ?_ ((hr.const_mul _).congr (he.mono Eq.symm))
    · exact h.mono fun h x => roll_nonneg (fun y => h.pos _) _
    · evt [h]
      unfold charge
      simpa only [sub_eq_add_neg, Function.comp_def] using
        (per_roll _).integrable_add (integrable_roll (hb _ h.reg.integrable).1) (-P.z (σ*τ))
  · intro hr
    refine (hr.integral.const_mul (cvol 3 * c)⁻¹).congr ?_
    evt [he]
    rw [he, inv_mul_cancel_left₀ (mul_pos (cvol_pos 3) hc).ne']

/-- The chart position corresponding to a point in physical space. -/
def seat [Cur] (P : Patch) (σ τ : ℝ) (x : X 3) :=
  X.cons τ (P.B (x - P.z (σ*τ)))

lemma out_seat [Cur] (P : Patch) (σ τ : ℝ) (x : X 3) :
    P.out σ (seat P σ τ x) = X.cons (σ*τ) x := by simp [seat, Patch.out, back]

lemma Valid.cube (hp : Valid K I a L t₀ P)
    {y} (hy : ‖P.B y‖ ≤ P.r) : y ∈ cube 3 := by
  have h : ‖y‖ ≤ 1 := by simpa using hp.small hy
  exact mem_cube_of_lt (h.trans_lt (by linarith only [Real.two_le_pi]))

lemma seat_charge [Cur] (hp : Valid K I a L t₀ P)
    {τ d} (hd : Bill P τ d) {x n} (hx : x + step n - P.z (σ*τ) ∈ cube 3) :
    charge P σ τ d x = d (seat P σ τ (x + step n)) := by
  have hs : Function.support (fun y => d (X.cons τ (P.B y))) ⊆ cube 3 :=
    fun y hy => hp.cube (not_lt.mp fun hn => hy (hd.off _ (by simpa using hn)))
  rw [charge, ← per_roll _ _ n, ← add_sub_right_comm, roll_eqOn_cube hs hx]
  rfl

/-! ### Energies in physical coordinates -/

/-- Lightest energy: plain first jet. -/
def light (u : WaveField ι) (t) := ∫ x, slice (plain u) t x ∂μ 3

lemma light_pos (u : WaveField ι) (t) : 0 ≤ light u t :=
  integral_nonneg (fun _ => plain_nonneg)

lemma slice_integral_cont {t : ℝ} {f : X 4 → ℝ} (hf : ∀ x, CAt 0 f (X.cons t x)) :
    ContinuousAt (fun t => ∫ x, f (X.cons t x) ∂μ 3) t :=
  (intJet_compact_measure (isCompact_closedBall 0 π)
    ((ae_cube 3).mono fun _ h => cube_subset_ball 3 h)
    (fun x _ => (hf x).chain (x := (t, x)) (f := fun p => X.cons p.1 p.2)
      X.contDiff_cons.contDiffAt)).reg.continuousAt

namespace AtTime
variable {a : LinearEq ι} {u : WaveField ι} {t : ℝ} (h : AtTime a u t)
include h

lemma jet_per (r) : Per (slice (jetSq r u) t) := by
  have he (x n) : u (X.cons t (x + step n)) = u (X.cons t x) := h.per x n
  have hd (x n i) : pd i u (X.cons t (x + step n)) = pd i u (X.cons t x) := h.per_d i x n
  intro x n
  simp [slice, jetSq, he, hd]

lemma plain_int : Integrable (slice (plain u) t) (μ 3) :=
  integrable_μ (continuous_iff_continuousAt.mpr fun _ =>
    (cAt_slice (plain_reg (h.reg _ rfl))).continuousAt)

lemma light_c : ContinuousAt (light u) t :=
  slice_integral_cont (fun _ => plain_reg (h.reg _ rfl))

end AtTime

section
variable [Cur] (K : Scale) (S : Finset Patch) (u : WaveField ι)

def gainFn (t x) := jetSq (wt K S t x) u (X.cons t x)

/-- Enhanced endpoint energy: `u` itself divided by weight. -/
def gain (t) := ∫ x, gainFn K S u t x ∂μ 3

/-- Strengthen density with reciprocal weight (for spacetime bulk). -/
def rich (t) := ∫ x, (wt K S t x)⁻¹ * gainFn K S u t x ∂μ 3

lemma plain_gain (t x) : slice (plain u) t x ≤ gainFn K S u t x := by
  obtain ⟨hw, hw'⟩ := wt_range K S t x
  unfold slice plain gainFn jetSq
  gcongr

lemma rich_pos (t) : 0 ≤ rich K S u t := integral_nonneg fun _ =>
  mul_nonneg (inv_nonneg.mpr (wt_range K S _ _).1.le) (jetSq_nonneg ..)

variable {u} {a : LinearEq ι} {t}

lemma AtTime.gain_cont (h : AtTime a u t) : Continuous (gainFn K S u t) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hw : CAt 0 (fun y : X 4 => wt K S t y.tail) (X.cons t x) :=
    wt_comp K S _ X.contDiff_tail.contDiffAt (fun _ _ => contDiffAt_const)
  have hc := (cAt_slice (jet_reg (h.reg _ rfl) hw (wt_range ..).1.ne')).continuousAt
  unfold slice at hc
  simpa only [X.tail_cons] using! hc

lemma AtTime.light_gain (h : AtTime a u t) : light u t ≤ gain K S u t :=
  integral_mono h.plain_int (integrable_μ (h.gain_cont ..)) (plain_gain K S u t)

end

lemma Cover.rich_c (h : Cover K I a L t₀ S) {t : ℋ ℝ} (ht : Cv t t₀)
    {u : ℋ (WaveField ι)} (hu : Ev (AtTime a u t)) :
    Ev (ContinuousAt (rich K S u) t) := by
  have hz : Ev (∀ P ∈ S, CAt 2 P.z t) :=
    (Ev.forall_mem_finite S.finite_toSet).mpr fun P hp => (h.valid P hp).spine.reg _ ht
  evt [hz, hu]
  let w (y : X 4) := wt K S (y 0) y.tail
  have hc x : CAt 0 (fun y => (w y)⁻¹ * jetSq (w y) u y) (X.cons t x) := by
    have hw : CAt 0 w (X.cons t x) := wt_comp K S _ X.contDiff_tail.contDiffAt
      (fun P hp => ((hz P hp).lower (by decide)).chain (x := X.cons t x) (f := fun y => y 0)
        (contDiff_apply ℝ ℝ _).contDiffAt)
    have he : w (X.cons t x) ≠ 0 := (wt_range ..).1.ne'
    exact (hw.inv he).mul (jet_reg (hu.reg _ rfl) hw he)
  simpa only [w, X.cons_zero, X.tail_cons] using! slice_integral_cont hc

/-! ### Slice comparisons -/

/-- At a given (chart) time with our wave, have covering, etc. -/
structure Frozen (K : Scale) (I : ℋ (Set ℝ)) (a : ℋ (LinearEq ι)) (L : LinearEq ι)
    (t₀ : ℝ) (S : Finset Patch) (σ : ℝ) (u : ℋ (WaveField ι)) (τ : ℋ ℝ) : Prop where
  cover : Cover K I a L t₀ S
  sign : σ^2 = 1
  time : Cv (σ*τ) t₀
  mem : Ev (σ*τ ∈ I)
  wave : Ev (AtTime a u (σ*τ))

variable {u : ℋ (WaveField ι)}

namespace Frozen

variable (h : Frozen K I a L t₀ S σ u τ)
include h

lemma bills (hp : P ∈ S) :
    Ev (Bill P τ (strong K.val (P.cut σ u))) ∧
    Ev (Bill P τ (sink K.val (P.cut σ u))) ∧
    Ev (Bill P τ (plain (P.cut σ u))) ∧
    Ev (Bill P τ (P.force σ u)) := by
  have hv := h.cover.valid P hp
  simp only [← Ev.and_iff]
  evt [hv.row τ h.time h.mem h.wave] with h

  have hk := K.one_lt.le
  have he x (hx : P.r < ‖x.tail‖) (r) : jetSq r (P.cut σ u) x = 0 :=
    Coord.jet_zero (u := P.cut σ u) (x := x) (P.cut_zero σ hv.radius (by price [hv.radius])) r
  refine ⟨⟨fun _ => strong_nonneg, h.r_strong hk, fun x hx => he x hx (R K.val x)⟩,
    ⟨fun _ => sink_nonneg hk, h.r_sink hk, fun x hx => by rw [sink, strong, he x hx, mul_zero]⟩,
    ⟨fun _ => plain_nonneg, h.r_plain, fun x hx => he x hx 1⟩,
    ⟨h.nn, h.source, fun x hx => ?_⟩⟩
  simp [Patch.force, bump_zero hv.radius hx.le]

/-- Bills for chart input are paid by light. -/
lemma income (hp : P ∈ S) {d : ℋ (X 4 → ℝ)} (hd : Ev (Bill P τ d))
    (hf : ∀ (y : ℋ (X 4)) b, Here K I a L t₀ P σ u y b →
      ordinary.Dom (d y) (plain u (P.out σ y))) :
    ordinary.Dom (row d τ) (light u (σ*τ)) := by
  have hz : ordinary.OneProbe (μ 3) (slice (plain u) (σ*τ)) (light u (σ*τ)) :=
    .of_nonneg (Ev.all fun _ => plain_nonneg) (h.wave.mono AtTime.plain_int) .refl
  refine (ticket σ hd).mpr (Eventually.mono hz fun p hb => Gauge.Dom.trans ?_ hb)
  let x : ℋ (X 3) := p.x
  obtain ⟨n, hn⟩ := shift x (P.z (σ*τ))
  let y : ℋ (X 4) := seat P σ τ (x + step n)
  have he : Ev (d y = charge P σ τ d x) := by
    evt [hd, hn]
    exact (seat_charge (h.cover.valid P hp) hd hn).symm
  refine Gauge.Dom.congr ?_ he

  by_cases hy : Ev (‖y.tail‖ ≤ P.r)
  · obtain ⟨b, hb⟩ := (h.cover.valid P hp).here (y := y) h.sign h.time h.mem h.wave hy
    refine (hf y b hb).congr_right (h.wave.mono fun hu => ?_)
    rw [show P.out σ y = _ from out_seat ..]
    exact hu.jet_per 1 x n
  · refine .of_le ?_
    evt [Ev.not_iff.mpr hy, hd] with hy hd
    rw [hd.off _ (not_le.mp hy), norm_zero]
    exact abs_nonneg _

lemma entry (hp : P ∈ S) : ordinary.Dom (row (plain (P.cut σ u)) τ) (light u (σ*τ)) :=
  h.income hp (h.bills hp).2.2.1 (fun _ _ => Here.plain_cut)

lemma cost (hp : P ∈ S) :
    ordinary.Dom (row (P.force σ u) τ) (light u (σ*τ)) :=
  h.income hp (h.bills hp).2.2.2 (fun _ _ => Here.source)

/-- Chart outputs pay for both target physical densities. -/
lemma both (x : ℋ (X 3)) :
    ∃ P ∈ S,
      ordinary.Dom (gainFn K S u (σ*τ) x) (charge P σ τ (strong K.val (P.cut σ u)) x) ∧
      ordinary.Dom ((wt K S (σ*τ) x)⁻¹ * gainFn K S u (σ*τ) x)
        (charge P σ τ (sink K.val (P.cut σ u)) x) := by
  obtain ⟨P, hp, n, hx, hd⟩ := h.cover.pick h.time x
  let y : ℋ (X 4) := seat P σ τ (x + step n)
  let d : ℋ (X 3) := x + step n - P.z (σ*τ)
  have hv := h.cover.valid P hp
  have hn : Ev (‖P.B d‖ ≤ P.r) := hx.mono fun hx => hx.le.trans (by price [hv.radius])
  have hi : Ev (‖y.tail‖ < P.r/16) := by simpa only [y, seat, X.tail_cons] using hx
  have hc := hn.mono hv.cube
  have eqn (f : ℋ (X 4 → ℝ)) (hf : Ev (Bill P τ f)) : Ev (f y = charge P σ τ f x) := by
    evt [hc, hf]
    exact (seat_charge hv hf hc).symm
  have ey : Ev (P.B d = y.tail) := Ev.all (X.tail_cons ..).symm
  obtain ⟨b, hb⟩ := hv.here (y := y) h.sign h.time h.mem h.wave (by
    simpa only [y, seat, X.tail_cons] using hn)

  have hr : ordinary.Dom (R K.val y) (wt K S (σ*τ) x) :=
    (R_rel K P.B y d ey).trans (((gap_floor K d).add (gap_dom K hc).norm).trans hd)
  have hw := hr.inv_real (Ev.all (R_pos K.one_lt.le _).ne')
  have hg : ordinary.Dom (gainFn K S u (σ*τ) x) (strong K.val (P.cut σ u) y) :=
    (hb.reverse hi hr).congr (h.wave.mono fun hu => by
      rw [show P.out σ y = _ from out_seat ..]; exact hu.jet_per _ x n)
  exact ⟨P, hp, hg.congr_right (eqn _ (h.bills hp).1),
    (hw.mul hg).congr_right (eqn _ (h.bills hp).2.1)⟩

lemma exit {r : ℋ ℝ}
    (hr : ∀ P ∈ S, ordinary.Dom (row (strong K.val (P.cut σ u)) τ) r) :
    ordinary.Dom (gain K S u (σ*τ)) r := by
  apply Gauge.OneProbe.integral
  filter_upwards [S.eventually_all.mpr (fun P hp => (ticket σ (h.bills hp).1).mp (hr P hp))] with z hz
  obtain ⟨P, hp, he, -⟩ := h.both z.x
  exact he.trans (hz P hp)

lemma bulk {r : ℋ ℝ}
    (hr : ∀ P ∈ S, K.g.Dom (row (sink K.val (P.cut σ u)) τ) r) :
    K.g.Dom (rich K S u (σ*τ)) r := by
  apply Gauge.OneProbe.integral
  filter_upwards [S.eventually_all.mpr (fun P hp => (ticket σ (h.bills hp).2.1).mp (hr P hp))] with z hz
  obtain ⟨P, hp, -, he⟩ := h.both z.x
  exact he.of_ordinary.trans (hz P hp)

end Frozen

/-! ### Combining -/

variable {s t : ℋ ℝ}

lemma reach :
    ∀ᶠ z in lProbe (volume.restrict (Ioc s t)), Ev (z.x ∈ Icc s t) :=
  LProbe.ae (Ev.all ((ae_restrict_mem measurableSet_Ioc).mono
    fun _ h => Ioc_subset_Icc_self h))

section
variable (hl : Ev (s ≤ t))
variable (h : ∀ τ : ℋ ℝ, Ev (τ ∈ Icc s t) → Frozen K I a L t₀ S σ u τ)
include hl h

/-- Apply each chart estimate, charging any forcing costs to slab length times peak light. -/
lemma segment (M : ℋ ℝ) (h0 : Ev (0 ≤ M))
    (hm : ∀ τ : ℋ ℝ, Ev (τ ∈ Icc s t) → ordinary.Dom (light u (σ*τ)) M) :
    let cost : ℋ ℝ := |light u (σ*s)| ⊔ |(t-s)*M|
    ordinary.Dom (gain K S u (σ*t)) cost ∧
    K.g.Dom (∫ τ in s..t, rich K S u (σ*τ)) cost := by
  intro cost
  have hs := h s (hl.mono left_mem_Icc.mpr)
  have ht := h t (hl.mono right_mem_Icc.mpr)
  have const : ordinary.OneProbe (volume.restrict (Ioc s t)) (fun _ => M) ((t-s)*M) := by
    refine .of_nonneg (h0.mono fun h _ => h) (Ev.all (integrable_const M)) (.of_le ?_)
    evt [hl]
    rw [← intervalIntegral.integral_of_le hl, intervalIntegral.integral_const]
    exact le_rfl
  have est (P) (hp : P ∈ S) :
      ordinary.Dom (row (strong K.val (P.cut σ u)) t) cost ∧
      K.g.OneProbe (volume.restrict (Ioc s t)) (row (sink K.val (P.cut σ u))) cost := by
    obtain ⟨he, hd⟩ := chart_estimate (hs.cover.valid P hp) hs.sign hl
      (fun τ hz => ⟨(h τ hz).time, (h τ hz).mem, (h τ hz).wave⟩)
    have hf : ordinary.Dom (∫ τ in Ioc s t, row (P.force σ u) τ) ((t-s)*M) := by
      apply Gauge.OneProbe.integral
      filter_upwards [reach, const] with z hz hconst
      exact ((h _ hz).cost hp).trans ((hm _ hz).trans hconst)
    have bound := (hs.entry hp).add_max hf
    refine ⟨he.trans bound, .of_nonneg (Ev.all fun _ =>
      integral_nonneg (fun _ => sink_nonneg K.one_lt.le)) ?_ (hd.trans bound.of_ordinary)⟩
    have hc : Ev (ContinuousOn (row (sink K.val (P.cut σ u))) (Icc s t)) :=
      Ev.forall_imp.mpr fun τ hz => ((h τ hz).bills hp).2.1.mono fun hd =>
        hd.reg.row_cont.continuousWithinAt
    exact hc.mono fun hc => hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

  refine ⟨ht.exit (fun P hp => (est P hp).1), Gauge.Dom.congr (Gauge.OneProbe.integral ?_)
    (hl.mono fun h => (intervalIntegral.integral_of_le h).symm)⟩
  filter_upwards [reach, S.eventually_all.mpr (fun P hp => (est P hp).2)] with z hz hd
  exact (h z.x hz).bulk hd

/-- Absorb, using the peak time. -/
lemma sweep :
    ordinary.Dom (gain K S u (σ*t)) (light u (σ*s)) ∧
    K.g.Dom (∫ τ in s..t, rich K S u (σ*τ)) (light u (σ*s)) := by
  have hs := h s (hl.mono left_mem_Icc.mpr)
  have ht := h t (hl.mono right_mem_Icc.mpr)
  have hp : Ev (∃ τ ∈ Icc s t, ∀ r ∈ Icc s t, light u (σ*r) ≤ light u (σ*τ)) := by
    have hc : Ev (ContinuousOn (fun τ => light u (σ*τ)) (Icc s t)) :=
      Ev.forall_imp.mpr fun τ hz => (h τ hz).wave.mono fun hu =>
        (hu.light_c.comp (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    evt [hl, hc]
    obtain ⟨τ, hz, he⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hl) hc
    exact ⟨τ, hz, fun _ hr => he hr⟩
  obtain ⟨τ, hz, hmax⟩ := Ev.exists_and.mp hp
  let M : ℋ ℝ := light u (σ*τ)
  have h0 : Ev (0 ≤ M) := Ev.all (light_pos ..)
  have hm (r : ℋ ℝ) (hr : Ev (r ∈ Icc s t)) : ordinary.Dom (light u (σ*r)) M := by
    refine .of_le ?_
    evt [hr, hmax]
    rw [Real.norm_of_nonneg (light_pos ..)]
    exact (hmax _ hr).trans (le_abs_self _)

  have bound : ordinary.Dom M (light u (σ*s)) := by
    have sub (r : ℋ ℝ) (hr : Ev (r ∈ Icc s τ)) : Ev (r ∈ Icc s t) := by
      evt [hr, hz]
      exact Icc_subset_Icc_right hz.2 hr
    have he := (segment (hz.mono fun h => h.1) (fun r hr => h r (sub r hr)) M h0
      (fun r hr => hm r (sub r hr))).1
    have hw : ordinary.Dom M (gain K S u (σ*τ)) :=
      .of_le ((h τ hz).wave.mono fun hu => by
        rw [Real.norm_of_nonneg (light_pos ..)]
        exact (hu.light_gain K S).trans (le_abs_self _))
    have hi := cv_zero_iff.mp (span hs.sign hs.time (h _ hz).time)
    dominance only [hw.trans he, hi]

  obtain ⟨hg, hd⟩ := segment hl h M h0 hm
  have hi := (span hs.sign hs.time ht.time).dom
  have hc : ordinary.Dom (|(light u (σ*s))| ⊔ |(t-s)*M|) (light u (σ*s)) := by
    dominance only [hi, bound]
  exact ⟨hg.trans hc, hd.trans hc.of_ordinary⟩

end

/-- Global estimate on an infinitesimal slab in either direction. -/
lemma energy (h : Cover K I a L t₀ S)
    (hu : ∀ τ : ℋ ℝ, Ev (τ ∈ uIcc s t) → Cv τ t₀ ∧ Ev (τ ∈ I) ∧ Ev (AtTime a u τ)) :
    ordinary.Dom (gain K S u t) (light u s) ∧
    K.g.Dom (∫ τ in s..t, rich K S u τ) (light u s) := by
  by_cases hl : Ev (s ≤ t)
  · have hr (τ : ℋ ℝ) (ht : Ev (τ ∈ Icc s t)) : Frozen K I a L t₀ S 1 u τ := by
      obtain ⟨hc, hi, he⟩ := hu (1*τ) (by evt [hl, ht]; rwa [uIcc_of_le hl, one_mul])
      exact ⟨h, by norm_num, hc, hi, he⟩
    simpa using sweep hl hr
  · have hl' : Ev (t ≤ s) := (Ev.not_iff.mpr hl).mono fun h => (not_le.mp h).le
    have hr (τ : ℋ ℝ) (ht : Ev (τ ∈ Icc (-s) (-t))) : Frozen K I a L t₀ S (-1) u τ := by
      obtain ⟨hc, hi, he⟩ := hu (-1*τ) (by
        evt [hl', ht]
        rw [uIcc_of_ge hl']
        constructor <;> price [ht.1, ht.2])
      exact ⟨h, by norm_num, hc, hi, he⟩

    obtain ⟨he, hd⟩ := sweep (hl'.mono neg_le_neg) hr
    simp only [neg_one_mul, intervalIntegral.integral_comp_neg, neg_neg] at he hd
    exact ⟨he, hd.neg.congr (Ev.all (intervalIntegral.integral_symm t s).symm)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Radar

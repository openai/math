module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Rates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Word estimates

Quantitative calculus for Weyl words, shared by the calibration/join and replay
arguments of Cl.

In particular, we account for scaled monomials individually before contracting
with words, not using a large a priori operator norm. And while the product is
not assumed to be continuous, we can always localize in depth to take derivatives.

Conventions:

* `bound_word_*` refer to general budget estimates.
* `cost_word_*` refer to `CPU.sub` costs.
* `Jet.word_*` include derivatives.
* For **products**, use depth hypotheses; for jets this requires them nearby.
  `Shallow` is a convenient predicate here (but the actual applications generally
  track depth in addition to jet costs).
* Use `ScalePrice` for the scaling surcharge in jets; or `SpotPrice` in value
  estimates. Constructors:
  - `.small`: if we know a bound on the argument;
  - `.gain`: if we know the scale is forward by `q` and we have gain at least
    `g`, getting `q * g`;
  - `.depth`: trivial loss in either direction;
  - `.of_gain`: more general.
  When tracking costs we charge by **adding**, i.e. a loss is a *negative*
  surcharge.
* `WordClose` is a convenient bundle for coherence estimates in `powb`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra Param Weyl Filter
open scoped Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

lemma Weyl.Mono.abs_gain_le (z : Mono) (w : V 3) :
    |z.gain w| ≤ z.depth * ‖w‖ := by
  unfold Mono.depth Mono.gain
  rw [← Finset.sum_add_distrib, Nat.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul ?_ (norm_le_pi_norm w i) (abs_nonneg _) (Nat.cast_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [Nat.cast_add, abs_of_nonneg (Nat.cast_nonneg _)]
  simp

namespace CPU

lemma std_mono_iff {k : ℕ} (z : Hy Mono) :
    Std k z ↔ Std k z.depth := by
  refine ⟨fun h => h.map _, fun h => ?_⟩
  exact (h.map (fun n => {r : Mono | r.depth ≤ n})).of_mem_finite
    (.of_forall (Mono.finite_box _)) (.of_forall (Nat.le_refl _))

variable {m n l : Type}

/-! ## Word estimates by coefficient -/

section Coeff
variable [Fintype m] [Fintype n]
variable {U : Hy (WOp m n)} {M : Hy ℝ} {u : Budget}

private theorem exists_coeff_bound (w : WOp m n) :
    ∃ z, ‖w‖ ≤ ‖w.coeff z‖ := by
  obtain ⟨z, _, h⟩ := Finset.exists_max_image (insert 0 w.support) (fun z => ‖w.coeff z‖)
    (Finset.insert_nonempty ..)
  refine ⟨z, WOp.norm_le.mpr fun r => ?_⟩
  by_cases hr : w.coeff r = 0
  · rw [hr, norm_zero]
    apply norm_nonneg
  · exact h _ (Finset.mem_insert_of_mem ((WOp.mem_support ..).mpr hr))

lemma bound_word_iff_coeff :
    ‖U‖ ≲[u] M ↔ ∀ z : Hy Mono, ‖U.coeff z‖ ≲[u] M := by
  apply Iff.intro
  · intro h z
    exact (u.of_bound (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (U.norm_coeff_le z)))).trans h
  · intro h
    obtain ⟨z, hz⟩ := ev_exists.mp (.of_forall (exists_coeff_bound U))
    exact (u.of_bound (.of_le (.of_forall (norm_nonneg _)) hz)).trans (h z)

lemma cost_word_iff_coeff [Scale] :
    ‖U‖ ≲[sub] M ↔ ∀ z : Hy Mono, ‖U.coeff z‖ ≲[sub] M :=
  bound_word_iff_coeff

lemma strict_word_iff_coeff :
    ‖U‖ ≺[u] M ↔ ∀ z : Hy Mono, ‖U.coeff z‖ ≺[u] M := by
  apply Iff.intro
  · intro h z g
    exact h (g.trans (u.of_bound (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (U.norm_coeff_le z)))))
  · intro h g
    obtain ⟨z, hz⟩ := ev_exists.mp (.of_forall (exists_coeff_bound U))
    exact h z (g.trans (u.of_bound (.of_le (.of_forall (norm_nonneg _)) hz)))

end Coeff

/-! ## Depth localization -/

variable {E : Type}

section Shallow
variable [TopologicalSpace E]

/-- Uniformly within standard depth in an internal neighborhood. -/
def Shallow (W : Hy (E → WOp m n)) (x : Hy E) : Prop :=
  ∃ d : Hy ℕ, Std YY d ∧ Ev (∀ᶠ y in 𝓝 x, (W y).depth ≤ d)

variable {x : Hy E} {W U : Hy (E → WOp m n)}

lemma Shallow.std (h : Shallow W x) : Std YY (W x).depth := by
  obtain ⟨d, hd, b⟩ := h
  exact hd.of_le (b.mono fun g => g.self_of_nhds)

lemma Shallow.const {w : Hy (WOp m n)} (hw : Std YY w.depth) (x : Hy E) :
    Shallow (fun _ => w) x :=
  ⟨_, hw, .of_forall (.of_forall fun _ => le_rfl)⟩

lemma Shallow.of_le {r : Type} {U : Hy (E → WOp r l)} (h : Shallow W x)
    (hu : Ev (∀ᶠ y in 𝓝 x, (U y).depth ≤ (W y).depth)) : Shallow U x := by
  obtain ⟨d, hd, b⟩ := h
  refine ⟨d, hd, ?_⟩
  filter_upwards [hu, b] with i h g
  filter_upwards [h, g] with _ h g using h.trans g

lemma Shallow.add (hw : Shallow W x) (hu : Shallow U x) : Shallow (fun y => W y + U y) x := by
  obtain ⟨d, hd, b⟩ := hw
  obtain ⟨e, he, c⟩ := hu
  refine ⟨max d e, hd.map₂ he _, ?_⟩
  filter_upwards [b, c] with i h g
  filter_upwards [h, g] with y h g
  exact WOp.depth_add_le (le_max_of_le_left h) (le_max_of_le_right g)

lemma Shallow.neg (h : Shallow W x) : Shallow (fun y => -W y) x :=
  h.of_le (.of_forall (.of_forall fun _ => (WOp.depth_neg _).le))

lemma Shallow.sub (hw : Shallow W x) (hu : Shallow U x) : Shallow (fun y => W y - U y) x := by
  simpa only [sub_eq_add_neg] using hw.add hu.neg

lemma Shallow.smul (h : Shallow W x) (c : Hy (E → ℝ)) : Shallow (fun y => c y • W y) x :=
  h.of_le (.of_forall (.of_forall fun _ => WOp.depth_smul ..))

lemma Shallow.cut (h : Shallow W x) (P : Hy (Mono → Prop)) :
    Shallow (fun y => WOp.cut P (W y)) x :=
  h.of_le (.of_forall (.of_forall fun _ => WOp.depth_cut ..))

lemma Shallow.single {z : Hy Mono} (hz : Std YY z.depth)
    (A : Hy (E → Matrix m n ℝ)) (x : Hy E) :
    Shallow (fun y => WOp.single z (A y)) x :=
  ⟨_, hz, .of_forall (.of_forall fun _ => WOp.depth_single ..)⟩

lemma Shallow.C (A : Hy (E → Matrix m n ℝ)) (x : Hy E) :
    Shallow (fun y => WOp.C (A y)) x :=
  Shallow.single (z := 0) (.const _) A x

lemma Shallow.mul [Fintype n] {V : Hy (E → WOp n l)}
    (hw : Shallow W x) (hv : Shallow V x) :
    Shallow (fun y => W y * V y) x := by
  obtain ⟨d, hd, b⟩ := hw
  obtain ⟨e, he, c⟩ := hv
  refine ⟨d + e, hd.map₂ he _, ?_⟩
  filter_upwards [b, c] with i h g
  filter_upwards [h, g] with y h g
  exact (WOp.depth_mul_le ..).trans (add_le_add h g)

lemma Shallow.scale (hw : Shallow W x) (v : Hy (E → V 3)) :
    Shallow (fun y => (W y).scale (v y)) x :=
  hw.of_le (.of_forall (.of_forall fun _ => (WOp.depth_scale ..).le))

variable (r : Hy Frame.Rates) (t : Hy (E → ℝ))
local notation "T" => Fin 2

lemma Shallow.moveIn [Fintype m] {W : Hy (E → WOp m T)} (hw : Shallow W x) :
    Shallow (fun y => r.moveIn (t y) (W y)) x :=
  hw.of_le (.of_forall (.of_forall fun _ => (r.depth_moveIn ..).le))

lemma Shallow.moveOut [Fintype m] {W : Hy (E → WOp T m)} (hw : Shallow W x) :
    Shallow (fun y => r.moveOut (t y) (W y)) x :=
  hw.of_le (.of_forall (.of_forall fun _ => (r.depth_moveOut ..).le))

lemma Shallow.move {W : Hy (E → WOp T T)} (hw : Shallow W x) :
    Shallow (fun y => r.move (t y) (W y)) x :=
  hw.of_le (.of_forall (.of_forall fun _ => (r.depth_move ..).le))

end Shallow
end CPU

namespace Weyl.WOp

variable {m n l : Type} [Fintype m] [Fintype n]
variable {W : ℝ → WOp m n} {t : ℝ} {P : Mono → Prop} {d : ℕ}

lemma on_iteratedDeriv (h : ∀ᶠ y in 𝓝 t, (W y).On P) (k : ℕ) :
    (iteratedDeriv k W t).On P := by
  induction k generalizing t with
  | zero => rw [iteratedDeriv_zero]; exact h.self_of_nhds
  | succ _ ih =>
    rw [iteratedDeriv_succ]
    exact on_deriv (h.eventually_nhds.mono fun _ hy => ih hy)

lemma depth_iteratedDeriv (h : ∀ᶠ y in 𝓝 t, (W y).depth ≤ d) (k : ℕ) :
    (iteratedDeriv k W t).depth ≤ d :=
  depth_le.mpr (on_iteratedDeriv (h.mono fun _ hy => depth_le.mp hy) k)

private lemma clm_iteratedDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : WOp m n →L[ℝ] E) {k : ℕ} (h : ContDiffAt ℝ k W t) :
    f (iteratedDeriv k W t) = iteratedDeriv k (f ∘ W) t := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    f.iteratedFDeriv_comp_left h le_rfl]
  rfl

lemma coeff_iteratedDeriv {k : ℕ} (h : ContDiffAt ℝ k W t) (z : Mono) :
    (iteratedDeriv k W t).coeff z = iteratedDeriv k (fun y => (W y).coeff z) t :=
  clm_iteratedDeriv (coeffL z) h

lemma iteratedDeriv_linearMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (h : ContDiffAt ℝ k W t) (hd : ∀ᶠ y in 𝓝 t, (W y).depth ≤ d)
    (f : WOp m n →ₗ[ℝ] E) :
    iteratedDeriv k (fun y => f (W y)) t = f (iteratedDeriv k W t) := by
  rw [← boxL_eq f (depth_iteratedDeriv hd k), clm_iteratedDeriv _ h]
  exact EventuallyEq.iteratedDeriv_eq k (hd.mono fun _ hy => (boxL_eq f hy).symm)

lemma iteratedDeriv_scale_const {k : ℕ} (h : ContDiffAt ℝ k W t)
    (hd : ∀ᶠ y in 𝓝 t, (W y).depth ≤ d) (v : V 3) :
    iteratedDeriv k (fun y => (W y).scale v) t = (iteratedDeriv k W t).scale v :=
  iteratedDeriv_linearMap h hd (scaleₗ v)

lemma iteratedDeriv_mul_const [Fintype l] {k : ℕ} (h : ContDiffAt ℝ k W t)
    (hd : ∀ᶠ y in 𝓝 t, (W y).depth ≤ d) (A : WOp n l) :
    iteratedDeriv k (fun y => W y * A) t = iteratedDeriv k W t * A :=
  iteratedDeriv_linearMap h hd (mulₗ.flip A)

lemma norm_C (A : Matrix m n ℝ) : ‖C A‖ = ‖A‖ :=
  norm_single _ A

end Weyl.WOp

namespace CPU
open scoped Ultra.Grow

variable {m n l : Type}

lemma Shallow.iteratedDeriv [Fintype m] [Fintype n]
    {W : Hy (ℝ → WOp m n)} {t : Hy ℝ} (h : Shallow W t) (k : Hy ℕ) :
    Shallow (iteratedDeriv k W) t := by
  obtain ⟨d, hd, b⟩ := h
  refine ⟨d, hd, b.mono fun g => ?_⟩
  exact g.eventually_nhds.mono fun _ hy => WOp.depth_iteratedDeriv hy _

/-! ## Accounting for scaling at a point -/

section Price
open SmoothBranching.Frame Ultra.Frame

variable [Scale] {r : Hy Rates} {k : Hy ℕ} {t q : Hy ℝ}

/-- Exact cost of scaling a monomial, including losses at negative gain. -/
lemma scaling_cost (ok : Scale.Ok) (hr : Ev (r.Valid k))
    (hq : Real.exp (t * r.κ) ≐[sub] hh ^ (-q))
    {z : Hy Mono} (hz : Std YY z.depth) :
    Real.exp (-(z.gain (t • r.speed))) ≐[sub] hh ^ (q * z.gain r.weight) := by
  have hz' : Std YY ⌈|-(z.gain r.weight)|⌉₊ := hz.of_le (hr.mono fun h =>
    Nat.ceil_le.mpr ((abs_neg _).le.trans (h.abs_gain_le z)))
  have e := hq.rpow' sub_powers hz' (.of_forall (Real.exp_pos _)) (ok.rpow_pos _)
  have a : Ev (Real.exp (-(z.gain (t • r.speed))) =
      Real.exp (t * r.κ) ^ (-(z.gain r.weight))) := by
    filter_upwards [hr] with i h
    have g : r.κ • r.weight = r.speed := funext (h.κ_mul_weight)
    rw [← g, smul_smul, Mono.smul_gain, ← Real.exp_mul, mul_neg]
  have b : Ev ((hh ^ (-q)) ^ (-(z.gain r.weight)) = hh ^ (q * z.gain r.weight)) := by
    filter_upwards [ok.pos] with i p
    rw [← Real.rpow_mul p.le, neg_mul_neg]
  ugrow [a, b, e]

variable {z : Hy Mono} {v : Hy (V 3)} {d : Hy ℕ} {e : Hy ℝ}

lemma scaling_cost_small (ok : Scale.Ok) (hv : Ev (‖v‖ ≤ e * L))
    (hz : Ev (z.depth ≤ d)) :
    Real.exp (-(z.gain v)) ≲[sub] hh ^ (-(d : ℝ) * e) := by
  refine sub.of_bound (.of_le (.of_forall (Real.exp_pos _).le) ?_)
  filter_upwards [ok.pos, hv, hz] with i p h g
  rw [Real.rpow_def_of_pos p, Real.exp_le_exp]
  calc
    _ ≤ |z.gain v| := neg_le_abs _
    _ ≤ z.depth * ‖v‖ := z.abs_gain_le _
    _ ≤ d * (e * L) := mul_le_mul (Nat.cast_le.mpr g) h (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by rw [L, Real.log_inv]; ring

variable {E : Type} [TopologicalSpace E]
variable {W : Hy (E → WOp m n)} {x : Hy E} {c c' : Hy ℝ}

/-- Cost lower bound on scaling factors for the relevant monomials. -/
def ScalePrice (c : Hy ℝ) (v : Hy (V 3)) (W : Hy (E → WOp m n)) (x : Hy E) :=
  ∀ z : Hy Mono, Std YY z.depth →
    Ev (∃ᶠ y in 𝓝 x, (W y).coeff z ≠ 0) →
      Real.exp (-(z.gain v)) ≲[sub] hh ^ c

lemma ScalePrice.mono (h : ScalePrice c v W x) (ok : Scale.Ok) (hc : Ev (c' ≤ c)) :
    ScalePrice c' v W x :=
  fun z hz nz => (h z hz nz).trans (ok.rpow_le hc)

lemma ScalePrice.small (ok : Scale.Ok) (hv : Ev (‖v‖ ≤ e * L))
    (hd : Ev (∀ᶠ y in 𝓝 x, (W y).depth ≤ d)) :
    ScalePrice (-(d : ℝ) * e) v W x := by
  intro z _ nz
  apply scaling_cost_small ok hv
  filter_upwards [nz, hd] with i h g
  obtain ⟨y, hy, gy⟩ := (h.and_eventually g).exists
  exact (WOp.le_depth hy).trans gy

lemma ScalePrice.of_gain (ok : Scale.Ok) (hr : Ev (r.Valid k))
    (hq : Real.exp (t * r.κ) ≐[sub] hh ^ (-q))
    (hw : Ev (∀ᶠ y in 𝓝 x, (W y).On (fun z => c ≤ q * z.gain r.weight))) :
    ScalePrice c (t • r.speed) W x := by
  intro z hz nz
  refine (scaling_cost ok hr hq hz).1.trans (ok.rpow_le ?_)
  filter_upwards [nz, hw] with i h g
  obtain ⟨y, hy, gy⟩ := (h.and_eventually g).exists
  exact gy z hy

lemma ScalePrice.gain (ok : Scale.Ok) (hr : Ev (r.Valid k))
    (hq : Real.exp (t * r.κ) ≐[sub] hh ^ (-q)) (hq0 : Ev (0 ≤ q))
    (hw : Ev (∀ᶠ y in 𝓝 x, (W y).On (fun z => c ≤ z.gain r.weight))) :
    ScalePrice (q * c) (t • r.speed) W x := by
  apply of_gain ok hr hq
  filter_upwards [hq0, hw] with i h g
  exact g.mono fun _ gy => gy.mono fun _ hz => mul_le_mul_of_nonneg_left hz h

lemma ScalePrice.depth (ok : Scale.Ok) (hr : Ev (r.Valid k))
    (hq : Real.exp (t * r.κ) ≐[sub] hh ^ (-q))
    (hw : Ev (∀ᶠ y in 𝓝 x, (W y).depth ≤ d)) :
    ScalePrice (-(d : ℝ) * |q|) (t • r.speed) W x := by
  apply of_gain ok hr hq
  filter_upwards [hr, hw] with i h g
  filter_upwards [g] with y gy
  intro z hz
  have hzd := (WOp.le_depth hz).trans gy
  rw [neg_mul, mul_comm (d : ℝ)]
  exact neg_le.mp ((neg_le_abs _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((h.abs_gain_le z).trans (Nat.cast_le.mpr hzd))
      (abs_nonneg _)))

end Price

/-! ## Coherence estimates on the scaling factors -/

section Coherence
variable [Scale]

lemma moderate_exp (ok : Scale.Ok) {x : Hy ℝ} (hx : x ≲[Budget.level YY] L) :
    Real.exp x ≲[powb] 1 := by
  obtain ⟨c, hc, _, g⟩ := hx
  obtain ⟨d, hd, cd⟩ := Budget.ok_level_iff.mp hc
  apply ok.powb_iff.mpr
  refine ⟨-d, hd.map _, ?_⟩
  filter_upwards [g, cd, ok.pos, ok.L_pos] with i h hcd p pL
  rw [abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos p, Real.exp_le_exp]
  rw [abs_of_pos pL] at h
  calc
    _ ≤ c * L := (le_abs_self _).trans h
    _ ≤ d * L := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hcd) pL.le
    _ = _ := by rw [L, Real.log_inv, mul_neg, mul_neg, mul_comm]

lemma negl_exp {x y : Hy ℝ} (hx : Real.exp x ≲[powb] 1) (e : x - y ≺[powb] 1) :
    Real.exp x - Real.exp y ≺[powb] 1 := by
  have h : Ev (|Real.exp x - Real.exp y| ≤ Real.exp x * (2 * |x - y|)) := by
    filter_upwards [e.strict.lt] with i h
    rw [abs_one, abs_sub_comm] at h
    rw [abs_sub_comm x y]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le h.le)
      (Real.exp_pos _).le)
    rw [← abs_of_pos (Real.exp_pos x), ← abs_mul, abs_of_pos (Real.exp_pos x),
      mul_sub, ← Real.exp_add, add_sub_cancel, mul_one, abs_sub_comm]
  ugrow [h, hx, e]

omit [Scale] in
private lemma speed_bound (r : Frame.Rates) : ‖r.speed‖ ≤ ‖r‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Frame.Rates.speed_zero]
    exact le_max_left (‖r.1‖) _
  · rw [Frame.Rates.speed_succ]
    exact (norm_le_pi_norm r.2.1 j).trans
      ((le_max_left _ (‖r.2.2‖)).trans (le_max_right (‖r.1‖) _))

variable {r s : Hy Frame.Rates}

omit [Scale] in
lemma bound_speed {u : Budget} (r : Hy Frame.Rates) : ‖r.speed‖ ≲[u] ‖r‖ :=
  u.of_bound (.of_le (.of_forall (norm_nonneg _)) (.of_forall (speed_bound _)))

lemma negl_speed (e : ‖r - s‖ ≺[powb] 1) : ‖r.speed - s.speed‖ ≺[powb] 1 := by
  have h : Ev (‖r.speed - s.speed‖ ≤ ‖r - s‖) := .of_forall (by
    intro
    have f : (r - s).speed = r.speed - s.speed :=
      map_sub (txCLE 2) (r.κ, r.b) (s.κ, s.b)
    rw [← f]
    exact speed_bound _)
  ugrow [h, e]

variable {z : Hy Mono} {v w : Hy (V 3)}

lemma moderate_scaling (ok : Scale.Ok) (hv : ‖v‖ ≲[Budget.level YY] L) (hz : Std YY z.depth) :
    Real.exp (-(z.gain v)) ≲[powb] 1 := by
  apply moderate_exp ok
  have h : Ev (|z.gain v| ≤ z.depth * ‖v‖) := .of_forall (z.abs_gain_le _)
  ugrow [h, hv, (hz.map (Nat.cast (R := ℝ))).level_bound]

lemma negl_gain (hz : Std YY z.depth) (e : ‖v - w‖ ≺[powb] 1) :
    z.gain v - z.gain w ≺[powb] 1 := by
  have h : Ev (|z.gain v - z.gain w| ≤ z.depth * ‖v - w‖) := .of_forall (by
    intro
    rw [sub_eq_add_neg (z.gain v), ← Mono.neg_gain, ← Mono.add_gain, ← sub_eq_add_neg]
    exact z.abs_gain_le _)
  ugrow [h, e, (hz.map (Nat.cast (R := ℝ))).level_bound.mono level_le_powb]

lemma negl_scaling (ok : Scale.Ok) (hv : ‖v‖ ≲[Budget.level YY] L)
    (hz : Std YY z.depth) (e : ‖v - w‖ ≺[powb] 1) :
    Real.exp (-(z.gain v)) - Real.exp (-(z.gain w)) ≺[powb] 1 := by
  apply negl_exp (moderate_scaling ok hv hz)
  simp only [neg_sub_neg]
  suffices -(z.gain v - z.gain w) ≺[powb] 1 by simpa only [neg_sub] using this
  ugrow [negl_gain hz e]

end Coherence

/-! ## General product estimate -/

open SmoothBranching.Frame Ultra.Frame

variable {E : Type}

/-- Standard product depth. -/
lemma std_word_mul [Fintype n] {X : Hy (WOp m n)} {Y : Hy (WOp n l)} {k : ℕ}
    (dx : Std k X.depth) (dy : Std k Y.depth) :
    Std k (X * Y).depth :=
  (dx.map₂ dy (· + ·)).of_le (.of_forall (WOp.depth_mul_le ..))

lemma std_word_sub {X Y : Hy (WOp m n)} {k : ℕ}
    (dx : Std k X.depth) (dy : Std k Y.depth) :
    Std k (X - Y).depth :=
  (dx.map₂ dy max).of_le (.of_forall (WOp.depth_sub_le (le_max_left ..) (le_max_right ..)))

lemma std_word_C (A : Hy (Matrix m n ℝ)) {k : ℕ} :
    Std k (WOp.C A).depth := by
  simp only [WOp.depth_C]
  exact .const _

variable [Fintype m] [Fintype n] [Fintype l]

section Mul
variable {k : ℕ} {u : Budget}
variable {X : Hy (WOp m n)} {Y : Hy (WOp n l)} {a b : Hy ℝ}

lemma bound_word_C (A : Hy (Matrix m n ℝ)) :
    ‖WOp.C A‖ ≲[u] ‖A‖ :=
  .of_ev_eq (.of_forall (WOp.norm_C _))

private lemma bound_boxMul {d e : Hy ℕ} (hd : Std k d) (he : Std k e) :
    ‖WOp.boxMul (l := m) (m := n) (n := l) d e‖ ≲[Budget.level k] 1 := by
  apply Std.level_bound
  exact hd.map₂ he (fun i j => ‖WOp.boxMul (l := m) (m := n) (n := l) i j‖)

lemma bound_word_mul (dx : Std k X.depth) (dy : Std k Y.depth) :
    ‖X * Y‖ ≲[Budget.level k] ‖X‖ * ‖Y‖ := by
  have h : Ev (‖X * Y‖ ≤
      ‖WOp.boxMul (l := m) (m := n) (n := l) X.depth Y.depth‖ * ‖X‖ * ‖Y‖) :=
    .of_forall (by
      intro
      rw [← WOp.boxMul_eq le_rfl le_rfl]
      exact ContinuousLinearMap.le_opNorm₂ _ _ _)
  ugrow [h, bound_boxMul (m := m) (n := n) (l := l) dx dy]

lemma bound_word_mul' (r : Budget.level k ≤ u)
    (hx : ‖X‖ ≲[u] a) (hy : ‖Y‖ ≲[u] b)
    (dx : Std k X.depth) (dy : Std k Y.depth) :
    ‖X * Y‖ ≲[u] a * b := by
  ugrow [(bound_word_mul dx dy).mono r, hx, hy]

variable [Scale]

lemma cost_word_mul (ok : Scale.Ok)
    (hx : ‖X‖ ≲[sub] hh ^ a) (hy : ‖Y‖ ≲[sub] hh ^ b)
    (dx : Std YY X.depth) (dy : Std YY Y.depth) :
    ‖X * Y‖ ≲[sub] hh ^ (a + b) :=
  (bound_word_mul' level_le_sub hx hy dx dy).trans
    (.of_ev_eq (ok.pos.mono fun h => (Real.rpow_add h _ _).symm))

lemma moderate_word_mul
    (hx : ‖X‖ ≲[powb] 1) (hy : ‖Y‖ ≲[powb] 1)
    (dx : Std YY X.depth) (dy : Std YY Y.depth) :
    ‖X * Y‖ ≲[powb] 1 := by
  simpa using bound_word_mul' level_le_powb hx hy dx dy

omit [Scale] in
private lemma moderate_near {F : Type} [NormedAddCommGroup F] {x y : Hy F} {u : Budget}
    (hx : ‖x‖ ≲[u] 1) (e : ‖x - y‖ ≺[u] 1) :
    ‖y‖ ≲[u] 1 := by
  have h : Ev (‖y‖ ≤ ‖x‖ + ‖x - y‖) :=
    .of_forall (by
      intro
      simpa only [sub_sub_cancel] using norm_sub_le x (x - y))
  ugrow [h, hx, e]

lemma negl_word_mul {X' : Hy (WOp m n)} {Y' : Hy (WOp n l)}
    (dx : Std YY X.depth) (dy : Std YY Y.depth)
    (dx' : Std YY X'.depth) (dy' : Std YY Y'.depth)
    (hx : ‖X‖ ≲[powb] 1) (hy : ‖Y‖ ≲[powb] 1)
    (ex : ‖X - X'‖ ≺[powb] 1) (ey : ‖Y - Y'‖ ≺[powb] 1) :
    ‖X * Y - X' * Y'‖ ≺[powb] 1 := by
  have h : Ev (‖X * Y - X' * Y'‖ ≤ ‖(X - X') * Y‖ + ‖X' * (Y - Y')‖) :=
    .of_forall (by
      intro
      rw [WOp.sub_mul, WOp.mul_sub]
      exact norm_sub_le_norm_sub_add_norm_sub ..)
  ugrow [h, ex, ey, hy, moderate_near hx ex,
    (bound_word_mul (std_word_sub dx dx') dy).mono level_le_powb,
    (bound_word_mul dx' (std_word_sub dy dy')).mono level_le_powb]

end Mul

/-! ## Coherence estimates (stability modulo negligible errors) -/

variable [Scale]

section ScaleStability
variable {X Y : Hy (WOp m n)} {v w : Hy (V 3)}

omit [Fintype m] [Fintype n] [Scale] in
private lemma zero_coeff {z : Hy Mono} (nz : ¬ Std YY z.depth) (dx : Std YY X.depth) :
    Ev (X.coeff z = 0) := by
  by_contra h
  have := ev_not.mpr h
  exact nz (dx.of_le (this.mono fun h => WOp.le_depth h))

lemma moderate_word_scale (ok : Scale.Ok) (dx : Std YY X.depth) (hx : ‖X‖ ≲[powb] 1)
    (hv : ‖v‖ ≲[Budget.level YY] L) :
    ‖X.scale v‖ ≲[powb] 1 := by
  apply bound_word_iff_coeff.mpr
  intro z
  simp only [WOp.coeff_scale, norm_smul]
  by_cases hz : Std YY z.depth
  · ugrow [moderate_scaling ok hv hz, bound_word_iff_coeff.mp hx z]
  · have h : Ev (‖X.coeff z‖ = 0) :=
      (zero_coeff hz dx).mono fun h => by rw [h, norm_zero]
    ugrow [h]

private lemma negl_act {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : Hy F} {a b : Hy ℝ}
    (hx : ‖x‖ ≲[powb] 1) (ha : a ≲[powb] 1)
    (ex : ‖x - y‖ ≺[powb] 1) (ea : a - b ≺[powb] 1) :
    ‖a • x - b • y‖ ≺[powb] 1 := by
  have h : Ev (‖a • x - b • y‖ ≤ ‖a‖ * ‖x - y‖ + ‖a - b‖ * ‖y‖) :=
    .of_forall (by
      intro
      rw [← norm_smul, ← norm_smul, smul_sub, sub_smul]
      exact norm_sub_le_norm_sub_add_norm_sub ..)
  ugrow [h, ex, ea, ha, moderate_near hx ex]

lemma negl_word_scale (ok : Scale.Ok)
    (dx : Std YY X.depth) (dy : Std YY Y.depth)
    (hx : ‖X‖ ≲[powb] 1) (hv : ‖v‖ ≲[Budget.level YY] L)
    (ex : ‖X - Y‖ ≺[powb] 1) (evw : ‖v - w‖ ≺[powb] 1) :
    ‖X.scale v - Y.scale w‖ ≺[powb] 1 := by
  apply strict_word_iff_coeff.mpr
  intro z
  by_cases hz : Std YY z.depth
  · simp only [WOp.coeff_sub, WOp.coeff_scale]
    exact negl_act (bound_word_iff_coeff.mp hx z) (moderate_scaling ok hv hz)
      (strict_word_iff_coeff.mp ex z) (negl_scaling ok hv hz evw)
  · have h : Ev (‖(X.scale v - Y.scale w).coeff z‖ = 0) := by
      filter_upwards [zero_coeff hz dx, zero_coeff hz dy] with i a b
      simp [a, b]
    ugrow [h]

end ScaleStability

local notation "T" => Fin 2
variable {r s : Hy Rates} {t : Hy ℝ}

lemma negl_R {a b : Hy ℝ} (e : a - b ≺[powb] 1) :
    ‖Rotate.R a - Rotate.R b‖ ≺[powb] 1 := by
  have h : Ev (‖Rotate.R a - Rotate.R b‖ ≤ |a - b|) := .of_forall (by
    intro
    refine (Matrix.norm_le_iff (abs_nonneg _)).mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [Real.abs_cos_sub_cos_le, Real.abs_sin_sub_sin_le]
    rw [abs_sub_comm, add_comm, ← sub_eq_add_neg]
    exact Real.abs_sin_sub_sin_le ..)
  ugrow [e, h]

lemma negl_rot (ht : t ≲[powb] 1) (e : r.ω - s.ω ≺[powb] 1) :
    ‖r.rot t - s.rot t‖ ≺[powb] 1 := by
  apply negl_R
  simp only [← sub_mul, ← mul_sub]
  ugrow [e, ht]

omit [Scale] in
lemma bound_rate_ω {u : Budget} (r : Hy Rates) : ‖r.ω‖ ≲[u] ‖r‖ :=
  u.of_bound (.of_le (.of_forall (norm_nonneg _)) (.of_forall
    ((le_max_right ‖r.2.1‖ ‖r.2.2‖).trans (le_max_right ‖r.1‖ _))))

omit [Scale] in
private lemma rotC {u : Budget} (r : Hy Rates) (t : Hy ℝ) :
    ‖WOp.C (r.rot t)‖ ≲[u] 1 :=
  (bound_word_C _).trans (u.of_bound (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (r.norm_rot_le t))))

/-- Standard-depth words, moderate and close. -/
structure WordClose (X X' : Hy (WOp m n)) : Prop where
  depth : Std YY X.depth
  depth' : Std YY X'.depth
  bound : ‖X‖ ≲[powb] 1
  near : ‖X - X'‖ ≺[powb] 1

namespace WordClose

variable {X X' : Hy (WOp m n)}

lemma refl (dx : Std YY X.depth) (hx : ‖X‖ ≲[powb] 1) : WordClose X X :=
  ⟨dx, dx, hx, by simp; ugrow []⟩

lemma mul {Y Y' : Hy (WOp n l)}
    (hx : WordClose X X') (hy : WordClose Y Y') :
    WordClose (X * Y) (X' * Y') where
  depth := std_word_mul hx.depth hy.depth
  depth' := std_word_mul hx.depth' hy.depth'
  bound := moderate_word_mul hx.bound hy.bound hx.depth hy.depth
  near := negl_word_mul hx.depth hy.depth hx.depth' hy.depth' hx.bound hy.bound hx.near hy.near

lemma rot (ht : t ≲[powb] 1) (e : ‖r - s‖ ≺[powb] 1) :
    WordClose (WOp.C (r.rot t)) (WOp.C (s.rot t)) where
  depth := std_word_C _
  depth' := std_word_C _
  bound := rotC ..
  near := by
    simp only [← map_sub, WOp.norm_C]
    have h : ‖r.ω - s.ω‖ ≲[powb] ‖r - s‖ := bound_rate_ω (r - s)
    exact negl_rot ht (by ugrow [h, e])

private lemma mod_t (ok : Scale.Ok) (ht : t ≲[Budget.level YY] L) : t ≲[powb] 1 :=
  (ht.mono level_le_powb).trans (ok.L_sub.1.mono sub_le_powb)

lemma scale (ok : Scale.Ok) (hx : WordClose X X')
    (ht : t ≲[Budget.level YY] L) (hr : Lim ‖r‖) (e : ‖r - s‖ ≺[powb] 1) :
    WordClose (X.scale (t • r.speed)) (X'.scale (t • s.speed)) := by
  have hv : ‖t • r.speed‖ ≲[Budget.level YY] L := by
    simp only [norm_smul]
    unfold Lim at hr
    ugrow [ht, hr, bound_speed (u := Budget.level YY) r]
  have evw : ‖t • r.speed - t • s.speed‖ ≺[powb] 1 := by
    simp only [← smul_sub, norm_smul]
    ugrow [mod_t ok ht, negl_speed e]
  refine ⟨?_, ?_, moderate_word_scale ok hx.depth hx.bound hv,
    negl_word_scale ok hx.depth hx.depth' hx.bound hv hx.near evw⟩
  · simpa using hx.depth
  · simpa using hx.depth'

lemma moveIn (ok : Scale.Ok) {X X' : Hy (WOp m T)}
    (hx : WordClose X X') (ht : t ≲[Budget.level YY] L) (hr : Lim ‖r‖) (e : ‖r - s‖ ≺[powb] 1) :
    WordClose (r.moveIn t X) (s.moveIn t X') :=
  (scale ok hx ht hr e).mul (rot (by ugrow [mod_t ok ht]) e)

lemma moveOut (ok : Scale.Ok) {X X' : Hy (WOp T m)}
    (hx : WordClose X X') (ht : t ≲[Budget.level YY] L) (hr : Lim ‖r‖) (e : ‖r - s‖ ≺[powb] 1) :
    WordClose (r.moveOut t X) (s.moveOut t X') :=
  (rot (mod_t ok ht) e).mul (scale ok hx ht hr e)

lemma move (ok : Scale.Ok) {X X' : Hy (WOp T T)}
    (hx : WordClose X X') (ht : t ≲[Budget.level YY] L) (hr : Lim ‖r‖) (e : ‖r - s‖ ≺[powb] 1) :
    WordClose (r.move t X) (s.move t X') :=
  (moveOut ok hx ht hr e).mul (rot (by ugrow [mod_t ok ht]) e)

end WordClose

/-! ## Jet estimates -/

section
variable [Fact Scale.Ok]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : Hy ℕ} {p a b : Hy ℝ} {x : Hy E}
variable {W : Hy (E → WOp m n)}

section Basic

private lemma jet_contraction {F G : Type}
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ F] [NormedSpace ℝ G]
    (M : Hy (F →L[ℝ] G)) (h : Ev (∀ x, ‖M x‖ ≤ ‖x‖))
    {f : Hy (E → F)} (hf : Jet k p a f x) :
    Jet k p a (fun y => M (f y)) x :=
  hf.clm (sub.of_bound (.of_le (.of_forall (norm_nonneg _))
    (h.mono fun g => M.opNorm_le_bound zero_le_one (fun y => (g y).trans (one_mul _).ge))))

lemma Jet.word_coeff (hw : Jet k p a W x) (z : Hy Mono) :
    Jet k p a (fun y => (W y).coeff z) x :=
  jet_contraction (WOp.coeffL z) (.of_forall (fun _ => WOp.norm_coeff_le ..)) hw

variable {A : Hy (E → Matrix m n ℝ)}

lemma Jet.word_single (h : Jet k p a A x) (z : Hy Mono) :
    Jet k p a (fun y => WOp.single z (A y)) x :=
  jet_contraction (WOp.singleL z) (.of_forall (fun _ => (WOp.norm_single ..).le)) h

lemma Jet.word_C (h : Jet k p a A x) :
    Jet k p a (fun y => WOp.C (A y)) x :=
  h.word_single 0

lemma Jet.word_cut (hw : Jet k p a W x) (P : Hy (Mono → Prop)) :
    Jet k p a (fun y => WOp.cut P (W y)) x :=
  jet_contraction (WOp.cutL P) (.of_forall (WOp.norm_cut _)) hw

lemma jet_word_of_coeff {d : Hy ℕ} (hd : Std YY d)
    (bd : Ev (∀ᶠ y in 𝓝 x, (W y).depth ≤ d))
    (h : ∀ z : Hy Mono, Ev (z.depth ≤ d) → Jet k p a (fun y => (W y).coeff z) x) :
    Jet k p a W x := by
  have hs : ↑(Mono.box d).card ≲[sub] hh ^ (0 : ℝ) := by
    simpa only [Real.rpow_zero] using
      (hd.map (fun i => ((Mono.box i).card : ℝ))).level_bound.mono level_le_sub
  have js := Jet.sum (f := fun z y => WOp.single z ((W y).coeff z))
    (fun z hz => (h z (hz.mono fun g => Mono.mem_box.mp g)).word_single z) hs
  apply (js.congr_cost (.of_forall (add_zero _))).congr
  exact bd.mono fun g => g.mono fun _ hy => (WOp.sum_box hy).symm

lemma jet_word_of_shallow (sw : Shallow W x)
    (h : ∀ z : Hy Mono, Std YY z.depth →
      Ev (∃ᶠ y in 𝓝 x, (W y).coeff z ≠ 0) → Jet k p a (fun y => (W y).coeff z) x) :
    Jet k p a W x := by
  obtain ⟨d, hd, bd⟩ := sw
  apply jet_word_of_coeff hd bd
  intro z hz
  by_cases hn : Ev (∃ᶠ y in 𝓝 x, (W y).coeff z ≠ 0)
  · exact h z (hd.of_le hz) hn
  · apply Jet.zero.congr
    exact (ev_not.mpr hn).mono fun g => (not_frequently.mp g).mono fun _ h' => not_ne_iff.mp h'

lemma jet_word_iff_coeff (sw : Shallow W x) :
    Jet k p a W x ↔ ∀ z : Hy Mono, Jet k p a (fun y => (W y).coeff z) x :=
  ⟨Jet.word_coeff, fun h => jet_word_of_shallow sw fun z _ _ => h z⟩

lemma Jet.word_mul {V : Hy (E → WOp n l)}
    (hw : Jet k p a W x) (hv : Jet k p b V x) (hk : Std YY k)
    (sw : Shallow W x) (sv : Shallow V x) :
    Jet k p (a + b) (fun y => W y * V y) x := by
  obtain ⟨d, hd, bd⟩ := sw
  obtain ⟨e, he, be⟩ := sv
  apply ((hw.clm ((bound_boxMul hd he).mono level_le_sub)).clm_apply hv hk).congr
  filter_upwards [bd, be] with i h g
  filter_upwards [h, g] with y h g
  exact (WOp.boxMul_eq h g).symm

end Basic

section Scaling

private lemma jet_center_std {F G : Type}
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ F] [NormedSpace ℝ G]
    {f : Hy (E → F)} (hf : Jet k p 0 (fun y => f y - f x) x)
    {g : Hy (F → G)} (sg : Std YY g) (hk : Std YY k) (hg : Ev (ContDiff ℝ k g)) :
    Jet k p 0 (fun y => g (f y - f x)) x := by
  have wz : Warm (fun _ => True) (0 : Hy F) :=
    .of_std (.const _) (.of_forall trivial)
  have jg := wz.jet sg hk (hg.mono fun h _ _ => h.contDiffAt)
  exact Jet.comp (jg.congr_point (.of_forall (sub_self _).symm)) hf hk

lemma jet_exp_of_centered
    {f : Hy (E → ℝ)} (hf : Jet k p 0 (fun y => f y - f x) x)
    (hk : Std YY k) (hv : Real.exp (f x) ≲[sub] hh ^ a) :
    Jet k p a (fun y => Real.exp (f y)) x := by
  have h := jet_center_std hf (.const Real.exp) hk (.of_forall Real.contDiff_exp)
  apply ((h.const_smul_cost hv).congr_cost (.of_forall (add_zero _))).congr
  refine .of_forall (.of_forall fun _ => ?_)
  beta_reduce
  rw [smul_eq_mul, ← Real.exp_add, add_sub_cancel]

private def gainL (z : Mono) : V 3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := z.gain
    map_add' := Mono.add_gain z
    map_smul' := Mono.smul_gain z
  }

variable {v : Hy (E → V 3)}

lemma Jet.mono_gain {z : Hy Mono} (hv : Jet k p a v x) (hz : Std YY z.depth) :
    Jet k p a (fun y => z.gain (v y)) x :=
  hv.clm ((((std_mono_iff _).mpr hz).map (fun z => ‖gainL z‖)).level_bound.mono level_le_sub)

lemma jet_scaling
    (hv : Jet k p 0 (fun y => v y - v x) x) (hk : Std YY k)
    {z : Hy Mono} (hz : Std YY z.depth)
    (h : Real.exp (-(z.gain (v x))) ≲[sub] hh ^ a) :
    Jet k p a (fun y => Real.exp (-(z.gain (v y)))) x := by
  refine jet_exp_of_centered ?_ hk h
  simpa only [sub_eq_add_neg, Mono.add_gain, Mono.neg_gain, neg_add] using (hv.mono_gain hz).neg

lemma Jet.word_scale
    (hw : Jet k p a W x) (sw : Shallow W x) (hk : Std YY k)
    (hv : Jet k p 0 (fun y => v y - v x) x)
    (hb : ScalePrice b (v x) W x) :
    Jet k p (a + b) (fun y => (W y).scale (v y)) x := by
  apply jet_word_of_shallow (sw.scale _)
  intro z hz hn
  simp only [WOp.coeff_scale]
  have h : Ev (∃ᶠ y in 𝓝 x, (W y).coeff z ≠ 0) :=
    hn.mono fun g => g.mono fun _ h' e => h' (by simp [e])
  exact ((jet_scaling hv hk hz (hb z hz h)).smul (hw.word_coeff z) hk).congr_cost
    (.of_forall (add_comm _ _))

end Scaling

lemma jet_matrix_mul {A : Hy (E → Matrix m n ℝ)} {B : Hy (E → Matrix n l ℝ)}
    (ha : Jet k p a A x) (hb : Jet k p b B x) (hk : Std YY k) :
    Jet k p (a + b) (fun y => A y * B y) x := by
  simpa only [← WOp.C_mul, WOp.coeff_C, ite_true] using
    (ha.word_C.word_mul hb.word_C hk (.C ..) (.C ..)).word_coeff 0

section Moving

variable {τ : Hy (E → ℝ)}

lemma jet_rotateR (ht : Jet k p 0 (fun y => τ y - τ x) x) (hk : Std YY k) :
    Jet k p 0 (fun y => Rotate.R (τ y)) x := by
  have g : Jet k p 0 (fun _ => Rotate.R (τ x)) x := by
    apply Jet.const
    simp only [Real.rpow_zero]
    exact sub.of_bound (.of_le (.of_forall (norm_nonneg _)) (.of_forall (Rotate.norm_R_le _)))
  have j := jet_center_std ht (.const Rotate.R) hk (.of_forall Rotate.contDiff_R)
  simpa only [add_zero, ← Rotate.R_add, sub_add_cancel] using jet_matrix_mul j g hk

lemma jet_rot (hω : r.ω ≲[sub] 1) (ht : Jet k p 0 (fun y => τ y - τ x) x) (hk : Std YY k) :
    Jet k p 0 (fun y => r.rot (τ y)) x := by
  apply jet_rotateR _ hk
  simp only [← mul_sub]
  exact ht.const_smul (c := 2 * r.ω) (by ugrow [hω])

lemma jet_shift_speed (hr : ‖r‖ ≲[sub] 1) (ht : Jet k p 0 (fun y => τ y - τ x) x)
    (hk : Std YY k) :
    Jet k p 0 (fun y => τ y • r.speed - τ x • r.speed) x := by
  have j : Jet k p 0 (fun _ => r.speed) x := by
    apply Jet.const
    simp only [Real.rpow_zero]
    exact (bound_speed r).trans hr
  simpa only [add_zero, sub_smul] using ht.smul j hk

lemma Jet.word_scale_speed
    (hw : Jet k p a W x) (sw : Shallow W x) (hk : Std YY k)
    (hr : ‖r‖ ≲[sub] 1) (ht : Jet k p 0 (fun y => τ y - τ x) x)
    (hb : ScalePrice b (τ x • r.speed) W x) :
    Jet k p (a + b) (fun y => (W y).scale (τ y • r.speed)) x :=
  hw.word_scale sw hk (jet_shift_speed hr ht hk) hb

private lemma jet_rot_aux (hr : ‖r‖ ≲[sub] 1) (ht : Jet k p 0 (fun y => τ y - τ x) x)
    (hk : Std YY k) : Jet k p 0 (fun y => r.rot (τ y)) x :=
  jet_rot (by ugrow [hr, bound_rate_ω (u := sub) r]) ht hk

private lemma jet_mul_rot {W : Hy (E → WOp m T)}
    (hw : Jet k p a W x) (sw : Shallow W x) (hk : Std YY k)
    (hr : ‖r‖ ≲[sub] 1) (ht : Jet k p 0 (fun y => τ y - τ x) x) :
    Jet k p a (fun y => W y * WOp.C (r.rot (-τ y))) x := by
  have j : Jet k p 0 (fun y => r.rot (-τ y)) x :=
    jet_rot_aux hr (by simpa only [neg_sub, neg_sub_neg] using ht.neg) hk
  exact (hw.word_mul j.word_C hk sw (.C ..)).congr_cost (.of_forall (add_zero _))

lemma Jet.word_moveIn {W : Hy (E → WOp m T)}
    (hw : Jet k p a W x) (sw : Shallow W x) (hk : Std YY k)
    (hr : ‖r‖ ≲[sub] 1) (ht : Jet k p 0 (fun y => τ y - τ x) x)
    (hb : ScalePrice b (τ x • r.speed) W x) :
    Jet k p (a + b) (fun y => r.moveIn (τ y) (W y)) x :=
  jet_mul_rot (hw.word_scale_speed sw hk hr ht hb) (sw.scale _) hk hr ht

lemma Jet.word_moveOut {W : Hy (E → WOp T m)}
    (hw : Jet k p a W x) (sw : Shallow W x) (hk : Std YY k)
    (hr : ‖r‖ ≲[sub] 1) (ht : Jet k p 0 (fun y => τ y - τ x) x)
    (hb : ScalePrice b (τ x • r.speed) W x) :
    Jet k p (a + b) (fun y => r.moveOut (τ y) (W y)) x :=
  ((jet_rot_aux hr ht hk).word_C.word_mul
    (hw.word_scale_speed sw hk hr ht hb) hk (.C ..) (sw.scale _)).congr_cost
      (.of_forall (zero_add _))

lemma Jet.word_move {W : Hy (E → WOp T T)}
    (hw : Jet k p a W x) (sw : Shallow W x) (hk : Std YY k)
    (hr : ‖r‖ ≲[sub] 1) (ht : Jet k p 0 (fun y => τ y - τ x) x)
    (hb : ScalePrice b (τ x • r.speed) W x) :
    Jet k p (a + b) (fun y => r.move (τ y) (W y)) x :=
  jet_mul_rot (hw.word_moveOut sw hk hr ht hb) (sw.moveOut r τ) hk hr ht

end Moving

end

/-! ### Estimates without derivatives -/

variable {a b c : Hy ℝ}

/-- Cost of scaling in the absence of derivatives. -/
abbrev SpotPrice (c : Hy ℝ) (v : Hy (V 3)) (X : Hy (WOp m n)) :=
  ScalePrice c v (fun _ => X) (0 : Hy ℝ)

section
omit [Fintype m] [Fintype n]

variable {X : Hy (WOp m n)} {d k : Hy ℕ} {e q : Hy ℝ} {v : Hy (V 3)}

lemma spotPrice_iff :
    SpotPrice c v X ↔
      ∀ z : Hy Mono, Std YY z.depth → Ev (X.coeff z ≠ 0) →
        Real.exp (-(z.gain v)) ≲[sub] hh ^ c := by
  simp only [SpotPrice, ScalePrice, frequently_const]

lemma SpotPrice.mono (h : SpotPrice b v X) (ok : Scale.Ok) (hc : Ev (c ≤ b)) :
    SpotPrice c v X :=
  ScalePrice.mono h ok hc

lemma SpotPrice.small (ok : Scale.Ok) (hv : Ev (‖v‖ ≤ e * L))
    (hd : Ev (X.depth ≤ d)) :
    SpotPrice (-(d : ℝ) * e) v X :=
  ScalePrice.small ok hv (hd.mono fun h => .of_forall fun _ => h)

lemma SpotPrice.of_gain (ok : Scale.Ok) (hr : Ev (r.Valid k))
    (hq : Real.exp (t * r.κ) ≐[sub] hh ^ (-q))
    (hw : Ev (X.On (fun z => c ≤ q * z.gain r.weight))) :
    SpotPrice c (t • r.speed) X :=
  ScalePrice.of_gain ok hr hq (hw.mono fun h => .of_forall fun _ => h)

lemma SpotPrice.gain (ok : Scale.Ok) (hr : Ev (r.Valid k))
    (hq : Real.exp (t * r.κ) ≐[sub] hh ^ (-q)) (hq0 : Ev (0 ≤ q))
    (hw : Ev (X.On (fun z => c ≤ z.gain r.weight))) :
    SpotPrice (q * c) (t • r.speed) X :=
  ScalePrice.gain ok hr hq hq0 (hw.mono fun h => .of_forall fun _ => h)

lemma SpotPrice.depth (ok : Scale.Ok) (hr : Ev (r.Valid k))
    (hq : Real.exp (t * r.κ) ≐[sub] hh ^ (-q))
    (hw : Ev (X.depth ≤ d)) :
    SpotPrice (-(d : ℝ) * |q|) (t • r.speed) X :=
  ScalePrice.depth ok hr hq (hw.mono fun h => .of_forall fun _ => h)

end

lemma cost_word_scale (ok : Scale.Ok) {X : Hy (WOp m n)} {v : Hy (V 3)}
    (hx : ‖X‖ ≲[sub] hh ^ a) (dx : Std YY X.depth)
    (hb : SpotPrice b v X) :
    ‖X.scale v‖ ≲[sub] hh ^ (a + b) := by
  have := ok.fact
  have j : Jet 0 0 0 (fun _ => v - v) (0 : Hy ℝ) := by simp only [sub_self]; exact .zero
  exact ((Jet.const hx).word_scale (.const dx _) (.const _) (v := fun _ => v) j hb).val

private lemma mul_rot {X : Hy (WOp m T)}
    (hx : ‖X‖ ≲[sub] a) (dx : Std YY X.depth) :
    ‖X * WOp.C (r.rot t)‖ ≲[sub] a := by
  simpa only [mul_one] using bound_word_mul' level_le_sub hx (rotC r t) dx (std_word_C _)

lemma cost_word_moveIn (ok : Scale.Ok) {X : Hy (WOp m T)}
    (hx : ‖X‖ ≲[sub] hh ^ a) (dx : Std YY X.depth)
    (hb : SpotPrice b (t • r.speed) X) :
    ‖r.moveIn t X‖ ≲[sub] hh ^ (a + b) :=
  mul_rot (cost_word_scale ok hx dx hb) (by simpa)

lemma cost_word_moveOut (ok : Scale.Ok) {X : Hy (WOp T m)}
    (hx : ‖X‖ ≲[sub] hh ^ a) (dx : Std YY X.depth)
    (hb : SpotPrice b (t • r.speed) X) :
    ‖r.moveOut t X‖ ≲[sub] hh ^ (a + b) := by
  simp only [Rates.moveOut_def]
  simpa only [one_mul] using bound_word_mul' level_le_sub (rotC r t)
    (cost_word_scale ok hx dx hb) (std_word_C _) (by simpa)

lemma cost_word_move (ok : Scale.Ok) {X : Hy (WOp T T)}
    (hx : ‖X‖ ≲[sub] hh ^ a) (dx : Std YY X.depth)
    (hb : SpotPrice b (t • r.speed) X) :
    ‖r.move t X‖ ≲[sub] hh ^ (a + b) :=
  mul_rot (cost_word_moveOut ok hx dx hb) (by simpa)

end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

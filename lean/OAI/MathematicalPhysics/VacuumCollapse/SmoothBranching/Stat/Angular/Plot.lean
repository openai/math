module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.ModalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra

/-!
# Angular plot lemmas

Some estimates for normalized directions. We are especially interested in
the **difference** of two directions; sometimes need jet control at its
own scale.

Also: inserting a cutoff on angular separation to go between angular jets
and ordinary symbol jets.

These are used for V.D (normal form, short approximation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.Grow Ultra.JGrow

open Ultra Micro
open scoped Topology ContDiff FastInstances FastInstances.Elementwise

variable {n : ℕ} {σ τ : Bool}
variable {b : Budget} {q r A B D : Hy ℝ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : Hy X}

/-! ## Euclidean norm -/

theorem sqrt_jet {a : Hy (X → ℝ)} (h : AllJetAt b (a x) a x)
    (pos : Ev (0 < a x)) :
    AllJetAt b (Real.sqrt (a x)) (fun y => Real.sqrt (a y)) x := by
  have u : AllJetAt b 1 (fun y => (a x)⁻¹ * a y) x := by jgrow [h]
  have v : AllJetAt b 1 Real.sqrt ((a x)⁻¹ * a x) := by
    refine .of_compact (s := {1}) isCompact_singleton ?_
      (pos.mono fun g => inv_mul_cancel₀ g.ne')
    rintro _ rfl
    exact contDiffAt_id.sqrt one_ne_zero
  have w : AllJetAt b (Real.sqrt (a x))
      (fun y => Real.sqrt (a x) * Real.sqrt ((a x)⁻¹ * a y)) x := by
    jgrow [u.comp_left v]
  refine w.congr (pos.mono fun g => Filter.Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [← Real.sqrt_mul g.le, mul_inv_cancel_left₀ g.ne']

theorem eucl_le (v : V n) : eucl v ≤ Real.sqrt n * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [eucl_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have e (i) : (v i)^2 ≤ ‖v‖^2 := sq_le_sq.mpr ((norm_le_pi_norm v i).trans (le_abs_self _))
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => e i

theorem eucl_same (v : Hy (V n)) : eucl v ≐ ‖v‖ := by
  refine ⟨?_, .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_eucl _))⟩
  have h := Bound.of_le (.of_forall (eucl_nonneg v)) (.of_forall (eucl_le v))
  ugrow [h]

theorem eucl_pos {v : V n} (h : v ≠ 0) : 0 < eucl v :=
  (norm_pos_iff.mpr h).trans_le (norm_le_eucl v)

theorem cont_eucl : Continuous (eucl (n := n)) :=
  Continuous.sqrt (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)

/-- An annular frequency plot at some nonzero scale. -/
structure Radial (b : Budget) (q : Hy ℝ) (u : Hy (X → V n)) (x : Hy X) : Prop where
  nz : Ev (q ≠ 0)
  size : ‖u x‖ ≐[b] q
  jet : AllJetAt b q u x

namespace Radial

variable {u : Hy (X → V n)}

theorem ne (hu : Radial b q u x) : Ev (u x ≠ 0) := by
  have h : Ev (‖u x‖ ≠ 0) := by ugrow [hu.size, hu.nz]
  exact h.mono fun h => norm_ne_zero_iff.mp h

theorem size' (hu : Radial b q u x) : eucl (u x) ≐[b] q := by
  ugrow [hu.size, eucl_same (u x)]

theorem pos (hu : Radial b q u x) : Ev (0 < eucl (u x)) :=
  hu.ne.mono fun h => eucl_pos h

theorem length (hu : Radial b q u x) :
    AllJetAt b q (fun y => eucl (u y)) x := by
  have h : AllJetAt b (q^2) (fun y => eucl (u y) ^ 2) x := by
    simp only [eucl_sq]
    exact .sum (f := fun i y => (u y i)^2) (fun i _ => by jgrow [hu.jet.apply i])
  have h' := sqrt_jet (h.mono (by ugrow [hu.size'])) (by ugrow [hu.pos])
  simp only [Real.sqrt_sq (eucl_nonneg _)] at h'
  exact h'.mono hu.size'.1

theorem length_sub {v : Hy (X → V n)}
    (hu : Radial b q u x) (hv : Radial b q v x)
    (h : AllJetAt b B (fun y => u y - v y) x) :
    AllJetAt b B (fun y => eucl (u y) - eucl (v y)) x := by
  have hd : AllJetAt b (B*q) (fun y => eucl (u y) ^ 2 - eucl (v y) ^ 2) x := by
    simp only [eucl_sq, ← Finset.sum_sub_distrib, sq_sub_sq]
    refine .sum (f := fun i y => (u y i + v y i) * (u y i - v y i)) fun i _ => ?_
    have hi : AllJetAt b B (fun y => u y i - v y i) x := h.apply i
    jgrow [hi, hu.jet.apply i, hv.jet.apply i]
  have hp : AllJetAt b B
      (fun y => (eucl (u y) ^ 2 - eucl (v y) ^ 2) / (eucl (u y) + eucl (v y))) x := by
    jgrow [hd, hu.length, hv.length, hu.size', hu.pos, hv.pos]
  refine hp.congr (.of_forall (Filter.Eventually.of_forall fun y => ?_))
  beta_reduce
  rw [sq_sub_sq]
  by_cases w : eucl (u y) + eucl (v y) = 0
  · obtain ⟨a, c⟩ := (add_eq_zero_iff_of_nonneg (eucl_nonneg _) (eucl_nonneg _)).mp w
    simp [a, c]
  · rw [mul_div_cancel_left₀ _ w]

theorem center (hu : Radial b q u x) :
    Radial b q (fun _ => u x) x := ⟨hu.nz, hu.size, .const hu.size.1⟩

theorem of_var (hn : Ev (q ≠ 0)) (hs : ‖u x‖ ≐[b] q)
    (h : AllJetAt b q (fun y => u y - u x) x) :
    Radial b q u x :=
  ⟨hn, hs, by simpa only [sub_add_cancel] using h.add (.const hs.1)⟩

theorem near (hu : Radial b q u x) :
    Ev (∀ᶠ y in 𝓝 x, 0 < eucl (u y)) := by
  filter_upwards [hu.pos, (hu.length 0).cd] with _ a c
  exact c.continuousAt.eventually (lt_mem_nhds a)

end Radial

/-! ## Directions -/

theorem length_direction (σ : Bool) (u : V 3) :
    eucl u • direction σ u = sgn σ • u := by
  by_cases e : u = 0
  · simp [e, direction]
  rw [direction, smul_smul, mul_div_cancel₀ _ (eucl_pos e).ne']

theorem abs_sgn (σ : Bool) : |sgn σ| = 1 := by cases σ <;> simp [sgn]

theorem eucl_direction (σ : Bool) {u : V 3} (h : u ≠ 0) :
    eucl (direction σ u) = 1 := by
  rw [direction, eucl_smul, abs_div, abs_sgn, abs_of_pos (eucl_pos h),
      div_mul_cancel₀ _ (eucl_pos h).ne']

theorem directional (σ : Bool) (u : V 3) :
    direction true (direction σ u) = direction σ u := by
  by_cases h : u = 0
  · simp [direction, h]
  rw [direction, eucl_direction σ h]
  simp [sgn]

theorem direction_fast (σ : Bool) {u : V 3} (h : u ≠ 0)
    (S : V 3 →L[ℝ] V 3) :
    direction σ (S u) = direction true (S (direction σ u)) := by
  unfold direction
  rw [map_smul, eucl_smul,
    abs_div, abs_sgn, abs_of_pos (eucl_pos h), smul_smul]
  congr 1
  change _ = 1 / _ * _
  have := eucl_pos h
  by_cases a : eucl (S u) = 0
  · rw [a, mul_zero, div_zero, div_zero, zero_mul]
  field_simp

namespace Radial

variable {u v : Hy (X → V 3)}

theorem dir (hu : Radial b q u x) (σ : Bool) :
    AllJetAt b 1 (fun y => direction σ (u y)) x := by
  unfold direction
  jgrow [hu.jet, hu.length, hu.size', hu.pos]

theorem dir_sub (hu : Radial b q u x) (hv : Radial b q v x) (σ : Bool)
    (h : AllJetAt b B (fun y => u y - v y) x) :
    AllJetAt b (B / q) (fun y => direction σ (u y) - direction σ (v y)) x := by
  have g : AllJetAt b (B / q)
      (fun y => (eucl (u y))⁻¹ •
        (sgn σ • (u y - v y) -
          (eucl (u y) - eucl (v y)) • direction σ (v y))) x := by
    jgrow [h, hu.length_sub hv h, hv.dir σ, hu.length, hu.pos, hu.size']
  refine g.congr (hu.near.mono fun w => w.mono fun y e => ?_)
  beta_reduce
  rw [smul_sub (sgn σ), ← length_direction, sub_smul, length_direction σ (v y),
    sub_sub_sub_cancel_right, ← smul_sub, inv_smul_smul₀ e.ne']

end Radial

/-! ## Joint deformation -/

private theorem unit (σ : Bool) (u : Hy (V 3)) (h : Ev (u ≠ 0)) :
    ‖direction σ u‖ ≐ 1 := by
  have e := eucl_same (direction σ u)
  have w : Ev (eucl (direction σ u) = 1) := h.mono fun g => eucl_direction σ g
  ugrow [e, w]

section
variable {S : Hy (X → V 3 →L[ℝ] V 3)}
  (hs : AllJetAt b 1 S x) (hc : Ev (∀ v, S x v = v))

include hs hc

theorem Radial.linear {u : Hy (V 3)} (hn : Ev (q ≠ 0)) (h : ‖u‖ ≐[b] q) :
    Radial b q (fun y => S y u) x := by
  refine ⟨hn, ?_, by jgrow [hs, h]⟩
  ugrow [h, show Ev (‖S x u‖ = ‖u‖) from hc.mono fun g => congrArg _ (g _)]

private theorem moved (σ : Bool) (u : Hy (V 3)) (h : Ev (u ≠ 0)) :
    Radial b 1 (fun y => S y (direction σ u)) x :=
  Radial.linear hs hc (.of_forall one_ne_zero) (by ugrow [unit σ u h])

/-- Jet cost for a direction difference, under common deformation,
is given by the size of the difference itself. -/
theorem dir_moved (σ τ : Bool) {u v : Hy (V 3)} (hu : Ev (u ≠ 0)) (hv : Ev (v ≠ 0)) :
    AllJetAt b ‖direction σ u - direction τ v‖
      (fun y => direction σ (S y u) - direction τ (S y v)) x := by
  have g : AllJetAt b ‖direction σ u - direction τ v‖
      (fun y => S y (direction σ u) - S y (direction τ v)) x := by
    simp only [← map_sub]
    jgrow [hs]
  have h := (moved hs hc σ u hu).dir_sub (moved hs hc τ v hv) true g
  simp only [div_one] at h
  refine h.congr ?_
  filter_upwards [hu, hv] with _ hu hv
  exact Filter.Eventually.of_forall fun y =>
    congrArg₂ _ (direction_fast _ hu _) (direction_fast _ hv _)

end

theorem angle_width (σ τ : Bool) (u v : Hy (V 3)) (s : Hy ℝ) :
    ‖direction σ u - direction τ v‖ ≲ width σ τ s u v :=
  .of_le (.of_forall (norm_nonneg _))
    (.of_forall (le_add_of_nonneg_left (by positivity)))

namespace WarmPlot

variable {u v : Hy (X → V 3)}

/-- A common linear deformation gives an angular plot. -/
theorem motion (hu : Radial b q u x) (hv : Radial b r v x)
    {S : Hy (X → V 3 →L[ℝ] V 3)}
    (hs : AllJetAt b 1 S x) (hc : Ev (∀ w, S x w = w))
    (mu : Ev (∀ᶠ y in 𝓝 x, u y = S y (u x)))
    (mv : Ev (∀ᶠ y in 𝓝 x, v y = S y (v x))) :
    WarmPlot b σ τ q r u v x := by
  refine ⟨hu.size, hv.size, hu.jet, hv.jet, ?_⟩
  have h := dir_moved hs hc σ τ hu.ne hv.ne
  refine (h.mono (b.of_bound (angle_width ..))).congr ?_
  filter_upwards [mu, mv] with _ a c
  filter_upwards [a, c] with y ay cy
  rw [ay, cy]

/-- Independent variation of size `D` times each radius, where
`D` is bounded by the natural width. -/
theorem independent (hu : Radial b q u x) (hv : Radial b r v x)
    (du : AllJetAt b (D * q) (fun y => u y - u x) x)
    (dv : AllJetAt b (D * r) (fun y => v y - v x) x)
    (hd : D ≲[b] width σ τ (min q r) (u x) (v x)) :
    WarmPlot b σ τ q r u v x := by
  refine ⟨hu.size, hv.size, hu.jet, hv.jet, ?_⟩
  have hu' := (hu.dir_sub hu.center σ du).mono
    ((show D * q / q ≲[b] D by ugrow []).trans hd)
  have hv' := (hv.dir_sub hv.center τ dv).mono
    ((show D * r / r ≲[b] D by ugrow []).trans hd)
  have h := (hu'.sub hv').add (.const (b.of_bound (angle_width ..)))
  refine h.congr (.of_forall (Filter.Eventually.of_forall fun y => ?_))
  beta_reduce
  rw [sub_sub_sub_comm, sub_add_cancel]

theorem microscopic (hu : Radial b q u x) (hv : Radial b r v x)
    (du : AllJetAt b (D * q) (fun y => u y - u x) x)
    (dv : AllJetAt b (D * r) (fun y => v y - v x) x)
    (hd : D ≲[b] (Real.sqrt (min q r))⁻¹) :
    WarmPlot b σ τ q r u v x := by
  refine independent hu hv du dv ?_
  unfold width
  ugrow [hd]

end WarmPlot

/-! ## Cutting off narrow angles -/

/-- Low-pass cutoff on a frequency plot; it suffices to control the
argument through jets at scale `D` near transition. -/
theorem lpLow_jet {w : Hy (X → V n)}
    (hd : Ev (0 < D))
    (hc : Ev (ContinuousAt w x))
    (g : ‖w x‖ ≲[b] D → AllJetAt b D w x) :
    AllJetAt b 1 (fun y => lpLowSym D (w y)) x := by
  by_cases h : Ev (‖w x‖ ≤ 2 * D)
  · have hw := g (by ugrow [h])
    have hv : AllJetAt b 1 (fun y => D⁻¹ • w y) x := by jgrow [hw]
    have ht : AllJetAt b 1 (lpLowSym 1) (D⁻¹ • w x) := by
      refine .of_compact (isCompact_closedBall 0 2)
        (fun _ _ => (contDiff_lpLowSym _).contDiffAt) ?_
      filter_upwards [hd, h] with _ a c
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr a), inv_mul_le_iff₀ a, mul_comm]
      exact c
    exact (hv.comp_left ht).congr (.of_forall (Filter.Eventually.of_forall
      fun y => lpLowSym_dilate ..))
  · apply AllJetAt.zero.congr
    filter_upwards [hd, hc, ev_not.mpr h] with _ hd hc h
    exact (hc.norm.eventually (lt_mem_nhds (not_le.mp h))).mono fun _ e =>
      lpLowSym_eq_zero hd ((le_of_lt e).trans (norm_le_eucl _))

/-- Cutoff retaining all but the narrow angles (of width `d`). -/
def retain (σ τ : Bool) (d : ℝ) (u v : V 3) : ℝ :=
  1 - lpLowSym d (direction σ u - direction τ v)

theorem retain_bounds (d : ℝ) (u v : V 3) :
    0 ≤ retain σ τ d u v ∧ retain σ τ d u v ≤ 1 :=
  ⟨sub_nonneg.mpr (lpLowSym_le_one ..), sub_le_self _ (lpLowSym_nonneg ..)⟩

theorem retain_zero {d : ℝ} {u v : V 3} (hd : 0 < d)
    (h : eucl (direction σ u - direction τ v) ≤ d) :
    retain σ τ d u v = 0 :=
  sub_eq_zero.mpr (lpLowSym_eq_one hd h).symm

theorem retain_one {d : ℝ} {u v : V 3} (hd : 0 < d)
    (h : 2 * d ≤ ‖direction σ u - direction τ v‖) :
    retain σ τ d u v = 1 := by
  rw [retain, lpLowSym_eq_zero hd (h.trans (norm_le_eucl _)), sub_zero]

attribute [irreducible] retain

theorem WarmPlot.retain_jet {u v : Hy (X → V 3)}
    (hp : WarmPlot b σ τ q r u v x)
    (hd : Ev (0 < D))
    (hs : (Real.sqrt (min q r))⁻¹ ≲[b] D) :
    AllJetAt b 1 (fun y => retain σ τ D (u y) (v y)) x := by
  unfold retain
  exact AllJetAt.sub (.const (.const _))
    (lpLow_jet hd ((hp.directions 0).cd.mono fun g => g.continuousAt)
      fun h => hp.directions.mono (hs.add h))

section Warm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Hy (ℝ → V 3 → V 3 → V 3 → E)}

/-- Inserting the cutoff preserves angular jets. -/
theorem Warm.retained (hw : Warm b σ τ q r A c)
    (hd : Ev (0 < D))
    (hs : (Real.sqrt (min q r))⁻¹ ≲[b] D) :
    Warm b σ τ q r A (fun t z u v => retain σ τ D u v • c t z u v) := by
  intro _ _ _ _ t z u v y ht hz hp
  have h₁ := hp.retain_jet hd hs
  have h₂ := hw t z u v y ht hz hp
  simpa only [one_mul] using h₁.smul h₂

variable [FiniteDimensional ℝ X] {u v : Hy (X → V 3)}
  {t : Hy (X → ℝ)} {z : Hy (X → V 3)}

/-- After inserting the cutoff, ordinary frequency jets are controlled at
relative scale `D`, not just at relative scale `1/√s`. -/
theorem Warm.truncated (hw : Warm b σ τ q r A c)
    (hd : Ev (0 < D))
    (hs : (Real.sqrt (min q r))⁻¹ ≲[b] D)
    (ht : AllJetAt b 1 (fun y => t y - t x) x)
    (hz : AllJetAt b 1 (fun y => z y - z x) x)
    (hu : Radial b q u x)
    (hv : Radial b r v x)
    (du : AllJetAt b (D * q) (fun y => u y - u x) x)
    (dv : AllJetAt b (D * r) (fun y => v y - v x) x) :
    AllJetAt b A (fun y => retain σ τ D (u y) (v y) • c (t y) (z y) (u y) (v y)) x := by
  by_cases h : Ev (D ≤ eucl (direction σ (u x) - direction τ (v x)))
  · refine hw.retained hd hs t z u v x ht hz (.independent hu hv du dv ?_)
    unfold width
    ugrow [hd, h, eucl_same (direction σ (u x) - direction τ (v x))]
  · apply AllJetAt.zero.congr
    filter_upwards [hd, ev_not.mpr h, (hu.dir σ 0).cd, (hv.dir τ 0).cd] with _ hd h a e
    have g := (cont_eucl.continuousAt.comp (a.continuousAt.sub e.continuousAt)).eventually
      (gt_mem_nhds (not_le.mp h))
    filter_upwards [g] with y hy
    rw [retain_zero hd (show eucl (direction σ (u y) - direction τ (v y)) ≤ D
      from le_of_lt hy), zero_smul]

end Warm

/-! ## Triads -/

namespace Triad
open scoped Extensions.Matrix

open scoped Matrix.Norms.Elementwise
sb_fix_matrix

variable {I J K : Type}

/-- Short version of the division symbol (`V.D`). -/
def shortCore (σ τ : Bool) (d : Triad I J K) (δ t : ℝ) (x u v : V 3) :
    TriMatrix I J K :=
  retain σ τ δ u v • d.core t x u v

variable [Fintype I] [Fintype J] [Fintype K] [Freq]
  {d : Hy (Triad I J K)} {a c : Mode}
  {t : Hy (X → ℝ)} {z u v : Hy (X → V 3)}

omit [Freq] in
private theorem ct {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (X → E)} (h : AllJetAt b B (fun y => f y - f x) x) :
    Ev (ContinuousAt f x) :=
  (h 0).cd.mono fun g => by simpa only [sub_add_cancel] using
    (g.continuousAt.add_const (f x))

namespace Good

theorem of_locus (hd : Good b a c τ d A)
    (ht : AllJetAt b 1 (fun y => t y - t x) x)
    (hz : AllJetAt b 1 (fun y => z y - z x) x)
    (du : AllJetAt b d.q (fun y => u y - u x) x)
    (dv : AllJetAt b d.r (fun y => v y - v x) x)
    {g : Hy (X → TriMatrix I J K)}
    (off : Ev (∀ y, d.core (t y) (z y) (u y) (v y) = 0 → g y = 0))
    (h : Radial b d.q u x → Radial b d.r v x → AllJetAt b B g x) :
    AllJetAt b B g x := by
  by_cases w : Ev ((t x, z x, v x - u x, u x, v x) ∈ locus d.m)
  · obtain ⟨-, h₁, h₂⟩ := hd.vertex.supp w
    exact h (.of_var (hd.hq.pos.mono fun g => g.ne') h₁ du)
      (.of_var (hd.hr.pos.mono fun g => g.ne') h₂ dv)
  refine AllJetAt.zero.congr ?_
  filter_upwards [ev_not.mpr w, off, ct ht, ct hz, ct du, ct dv] with _ w off ht hz hu hv
  unfold locus at w
  have cw := ht.prodMk (hz.prodMk ((hv.sub hu).prodMk (hu.prodMk hv)))
  have hw := cw.eventually (notMem_tsupport_iff_eventuallyEq.mp w)
  filter_upwards [hw] with y hy
  change d.m (t y) (z y) (v y - u y) (u y) (v y) = 0 at hy
  exact off y (by rw [Triad.core, hy, smul_zero])

variable [FiniteDimensional ℝ X]

theorem core_jet (hd : Good b a c τ d A)
    (hw : Warm b c.orient τ d.q d.r B d.core)
    (ht : AllJetAt b 1 (fun y => t y - t x) x)
    (hz : AllJetAt b 1 (fun y => z y - z x) x)
    (du : AllJetAt b (D * d.q) (fun y => u y - u x) x)
    (dv : AllJetAt b (D * d.r) (fun y => v y - v x) x)
    (hs : D ≲[b] (Real.sqrt d.s)⁻¹)
    (hd' : D ≲[b] 1) :
    AllJetAt b B (fun y => d.core (t y) (z y) (u y) (v y)) x :=
  hd.of_locus ht hz (du.mono (hd'.mul_left .rfl)) (dv.mono (hd'.mul_left .rfl))
    (.of_forall fun _ => id)
    (fun hu hv => hw t z u v x ht hz (.microscopic hu hv du dv hs))

variable [ModalAPI]

theorem shortCore_jet (hd : Good b a c τ d A)
    (ht : AllJetAt b 1 (fun y => t y - t x) x)
    (hz : AllJetAt b 1 (fun y => z y - z x) x)
    (du : AllJetAt b (D * d.q) (fun y => u y - u x) x)
    (dv : AllJetAt b (D * d.r) (fun y => v y - v x) x)
    (hs : (Real.sqrt d.s)⁻¹ ≲[b] D)
    (hd' : D ≲[b] 1)
    (pos : Ev (0 < D)) :
    AllJetAt b (A / d.s)
      (fun y => shortCore c.orient τ d D (t y) (z y) (u y) (v y)) x :=
  hd.of_locus ht hz (du.mono (hd'.mul_left .rfl)) (dv.mono (hd'.mul_left .rfl))
    (.of_forall fun y h => by rw [shortCore, h, smul_zero])
    (fun hu hv => Warm.truncated hd.estimates.warm pos hs ht hz hu hv du dv)

theorem shortCore_motion (hd : Good b a c τ d A)
    (ht : AllJetAt b 1 (fun y => t y - t x) x)
    (hz : AllJetAt b 1 (fun y => z y - z x) x)
    (du : AllJetAt b d.q (fun y => u y - u x) x)
    (dv : AllJetAt b d.r (fun y => v y - v x) x)
    {S : Hy (X → V 3 →L[ℝ] V 3)}
    (hs : AllJetAt b 1 S x) (hc : Ev (∀ w, S x w = w))
    (mu : Ev (∀ᶠ y in 𝓝 x, u y = S y (u x)))
    (mv : Ev (∀ᶠ y in 𝓝 x, v y = S y (v x)))
    (hD : (Real.sqrt d.s)⁻¹ ≲[b] D)
    (pos : Ev (0 < D)) :
    AllJetAt b (A / d.s)
      (fun y => shortCore c.orient τ d D (t y) (z y) (u y) (v y)) x :=
  hd.of_locus ht hz du dv
    (.of_forall fun y h => by rw [shortCore, h, smul_zero])
    (fun hu hv => Warm.retained hd.estimates.warm pos hD t z u v x ht hz
      (.motion hu hv hs hc mu mv))

end Good

end Triad

/-! ## Counting a narrow sector -/

theorem norm_dir (σ : Bool) (u : V 3) : ‖direction σ u‖ ≤ 1 := by
  by_cases h : u = 0
  · simp [direction, h]
  exact (norm_le_eucl _).trans (eucl_direction _ h).le

theorem sector_dist {u v e : V 3} {R δ W : ℝ}
    (ru : eucl u ≤ R)
    (du : ‖direction σ u - e‖ ≤ δ)
    (dv : ‖direction σ v - e‖ ≤ δ)
    (rw' : |eucl u - eucl v| ≤ W) :
    ‖u - v‖ ≤ R * (δ + δ) + W := by
  have a : ‖sgn σ • (u - v)‖ = ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_sgn, one_mul]
  rw [← a, smul_sub, ← length_direction, ← length_direction]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (eucl u • direction σ v) _).trans
    (add_le_add ?_ ?_)
  · have g := norm_sub_le_norm_sub_add_norm_sub (direction σ u) e (direction σ v)
    rw [norm_sub_rev e] at g
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (eucl_nonneg _)]
    exact mul_le_mul ru (g.trans (add_le_add du dv)) (norm_nonneg _) ((eucl_nonneg _).trans ru)
  · rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_dir _ _)).trans rw'

private theorem bucket_le {a b W : ℝ} (hb : 0 ≤ b) (hw : 0 < W)
    (h : ⌊a/W⌋₊ = ⌊b/W⌋₊) : a - b ≤ W := by
  rw [← div_le_one hw, sub_div, sub_le_iff_le_add, add_comm 1]
  have g := Nat.lt_floor_add_one (a/W)
  rw [h] at g
  exact g.le.trans (add_le_add (Nat.floor_le (div_nonneg hb hw.le)) le_rfl)

section
variable {I : Type}

private theorem card_diam [Fintype I] {s : Finset (Port I)} {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ i ∈ s, ∀ j ∈ s, ‖freq i.1 - freq j.1‖ ≤ R) :
    (s.card : ℝ) ≤ (R+1)^3 * Fintype.card I := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
  · rw [Finset.card_empty, Nat.cast_zero]
    positivity
  have hh : s.card ≤ (freqBall 3 R ×ˢ (Finset.univ : Finset I)).card := by
    refine Finset.card_le_card_of_injOn (fun i => (i.1-j.1, i.2)) (fun i hi => ?_) ?_
    · exact Finset.mem_product.mpr
        ⟨mem_freqBall.mpr (by simpa only [freq_sub] using h i hi j hj), Finset.mem_univ _⟩
    · intro i _ k _ e
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      exact Prod.ext (sub_left_inj.mp e₁) e₂
  rw [Finset.card_product, Finset.card_univ] at hh
  apply (Nat.cast_le (α := ℝ)).mpr hh |>.trans
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (card_freqBall_le hr) (Nat.cast_nonneg _)

theorem sector_count_real [Fintype I] {s : Finset (Port I)} {y e : V 3} {R δ W : ℝ}
    (hr : 0 ≤ R) (hd : 0 ≤ δ) (hw : 0 < W)
    (radius : ∀ i ∈ s, eucl (freq i.1 + y) ≤ R)
    (angle : ∀ i ∈ s, ‖direction σ (freq i.1 + y) - e‖ ≤ δ) :
    (s.card : ℝ) ≤ (R / W + 1) * ((R * (δ+δ) + W + 1)^3 * Fintype.card I) := by
  let bucket (i : Port I) := ⌊eucl (freq i.1 + y)/W⌋₊
  let t := Finset.range (⌊R/W⌋₊ + 1)
  have hb : Set.MapsTo bucket (s : Set (Port I)) (t : Set ℕ) :=
    fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (radius i hi) hw.le)))
  have ht : (t.card : ℝ) ≤ R / W + 1 := by
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (div_nonneg hr hw.le)) le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity))
  rw [Finset.card_eq_sum_card_fiberwise hb, Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun l _ => card_diam (by positivity) ?_
  intro i hi j hj
  obtain ⟨hi, ei⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj, ej⟩ := Finset.mem_filter.mp hj
  rw [← add_sub_add_right_eq_sub _ _ y]
  refine sector_dist (radius i hi) (angle i hi) (angle j hj) ?_
  exact abs_sub_le_iff.mpr ⟨bucket_le (eucl_nonneg _) hw (ei.trans ej.symm),
    bucket_le (eucl_nonneg _) hw (ej.trans ei.symm)⟩

/-- Number of port indices in a narrow sector (also with a frequency shift). -/
theorem sector_count [Finite I] {s : Hy (Finset (Port I))} {y e : Hy (V 3)}
    (hd : D ≲[b] 1) (h : 1 ≲[b] r * D)
    (radius : ∀ i : Hy (Port I), Ev (i ∈ s) → ‖freq i.1 + y‖ ≲[b] r)
    (angle : ∀ i : Hy (Port I), Ev (i ∈ s) → ‖direction σ (freq i.1 + y) - e‖ ≲[b] D) :
    (fun [UIdx] => (s.card : ℝ)) ≲[b] r^3 * D^2 := by
  let := Fintype.ofFinite I
  have rad : ∀ i : Hy (Port I), Ev (i ∈ s) → eucl (freq i.1 + y) ≲[b] r := fun i hi =>
    (b.of_bound (eucl_same _).1).trans (radius i hi)
  obtain ⟨R, hr, hr₀, rle⟩ := Testable.uniformOn_const (fun i => i ∈ s)
    (fun i => eucl (freq i.1 + y)) r rad
  obtain ⟨δ, hδ, hδ₀, dle⟩ := Testable.uniformOn_const (fun i => i ∈ s)
    (fun i => ‖direction σ (freq i.1 + y) - e‖) D angle
  let W : Hy ℝ := |r * D|
  have hw : Ev (0 < W) := by unfold W; ugrow [h]
  have count : Ev ((s.card : ℝ) ≤ (R / W + 1) * ((R * (δ+δ) + W + 1)^3 * Fintype.card I)) := by
    filter_upwards [hr₀, hδ₀, hw, rle, dle] with _ hr₀ hδ₀ hw rle dle
    exact sector_count_real hr₀ hδ₀ hw
      (fun i hi => (le_abs_self _).trans (rle i hi))
      (fun i hi => (le_abs_self _).trans (dle i hi))
  refine (Budget.Bound.of_le (.of_forall (Nat.cast_nonneg _)) count).trans ?_
  have g₁ : R / W + 1 ≲[b] D⁻¹ := by unfold W; ugrow [hr, h, hd]
  have g₂ : R * (δ+δ) + W + 1 ≲[b] r * D :=
    ((hr.mul (hδ.add hδ)).add (.abs .rfl)).add h
  refine (g₁.mul ((g₂.pow 3).mul_right (.const _))).trans ?_
  ugrow [h]

private theorem l1_sq {s : Finset I} {u : Arr I} {a : ℝ} (hu : Ball 1 u a) :
    (∑ i ∈ s, ‖u i‖)^2 ≤ (s.card : ℝ) * a^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => 1) (fun i => ‖u i‖)
  simp only [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have g := hu.bound s
  simp only [Wt.one_apply, one_mul] at g
  exact h.trans (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _))

theorem l1_of_count {s : Hy (Finset I)} {u : Hy (Arr I)}
    (hu : OBall b 1 u A)
    (h : (fun [UIdx] => (s.card : ℝ)) ≲[b] B^2) :
    (∑ i ∈ s, ‖u i‖) ≲[b] A*B := by
  obtain ⟨a, ha, e⟩ := hu
  have g : Ev ((∑ i ∈ s, ‖u i‖)^2 ≤ (s.card : ℝ) * a^2) :=
    ha.mono fun i => l1_sq i
  ugrow [g, e, h]

variable [Finite I] {s : Hy (Finset (Port I))} {y : Hy (V 3)}
  {u : Hy (FSeq 3 I)}

theorem sector_l1 {e : Hy (V 3)}
    (hu : OBall b 1 u A)
    (hr : Ev (0 ≤ r)) (hd : D ≲[b] 1) (h : 1 ≲[b] r * D)
    (radius : ∀ i : Hy (Port I), Ev (i ∈ s) → ‖freq i.1 + y‖ ≲[b] r)
    (angle : ∀ i : Hy (Port I), Ev (i ∈ s) → ‖direction σ (freq i.1 + y) - e‖ ≲[b] D) :
    (∑ i ∈ s, ‖u i‖) ≲[b] A * (bern r * D) :=
  l1_of_count hu ((sector_count hd h radius angle).trans (by unfold bern; ugrow [hr]))

theorem port_l1 (hu : OBall b 1 u A)
    (hr : Ev (0 ≤ r)) (h : 1 ≲[b] r)
    (radius : ∀ i : Hy (Port I), Ev (i ∈ s) → ‖freq i.1‖ ≲[b] r) :
    (∑ i ∈ s, ‖u i‖) ≲[b] A * bern r := by
  suffices (∑ i ∈ s, ‖u i‖) ≲[b] A * (bern r * 1) by simpa only [mul_one]
  refine sector_l1 (σ := true) (e := 0) (y := 0) hu hr .rfl (by simpa only [mul_one]) ?_ ?_
  · simpa only [add_zero]
  · simp only [sub_zero]
    exact fun _ _ => .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_dir ..))

/-- Inserting the narrow-angle multiplier at a pair of frequencies,
paying summation in the first frequency. -/
theorem narrow_l1 (σ τ : Bool) (hu : OBall b 1 u A)
    (hr : Ev (0 ≤ r)) (hd : D ≲[b] 1) (h : 1 ≲[b] r * D)
    (pos : Ev (0 < D))
    (radius : ∀ i : Hy (Port I), Ev (i ∈ s) → ‖freq i.1 + y‖ ≲[b] r) :
    (∑ i ∈ s, |1 - retain σ τ D y (freq i.1 + y)| * ‖u i‖) ≲[b] A * (bern r * D) := by
  let m : Hy (Port I → ℝ) := fun i => retain σ τ D y (freq i.1 + y)
  let t : Hy (Finset (Port I)) := s.filter fun i => m i ≠ 1
  have g : Ev ((∑ i ∈ s, |1 - m i| * ‖u i‖) ≤ ∑ i ∈ t, ‖u i‖) := by
    apply Ev.of_forall
    intro
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    split
    · have hm : 0 ≤ m i ∧ m i ≤ 1 := retain_bounds ..
      rw [abs_of_nonneg (sub_nonneg.mpr hm.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hm.1)
    · rename_i hi
      rw [not_ne_iff.mp hi, sub_self, abs_zero, zero_mul]
  refine (Budget.Bound.of_le (.of_forall (by intros; positivity)) g).trans ?_
  refine sector_l1 (σ := τ) (e := direction σ y) (y := y) hu hr hd h ?_ ?_
  · exact fun i hi => radius i (hi.mono fun e => (Finset.mem_filter.mp e).1)
  · intro i hi
    have w : Ev (‖direction τ (freq i.1 + y) - direction σ y‖ ≤ 2 * D) := by
      filter_upwards [hi, pos] with _ hi pos
      rw [norm_sub_rev]
      exact (not_le.mp fun g => (Finset.mem_filter.mp hi).2 (retain_one pos g)).le
    ugrow [w]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular

module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.tralBoundsOnCylinder
public import OAI.Analysis.VectorCalculus.ScopedInstances
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bounds and identities for finite projection

The finite projector reproduces every low atom by quadrature orthogonality;
each coefficient has its expected exponential bound, and the remainder
is exponentially small. These bounds lift through vertical differences,
and the cost of a horizontal derivative on a low-frequency function is comparable
to the cost bound for the projection itself.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.VortexLayer.Spec

open Filter
open scoped Topology FastVector ContDiff
open scoped Real RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {w : Weight} {A : ℝ}

section Horizontal

variable {f g : R2 → E} {k l : R2}

namespace Weight

theorem size_pos (w : Weight) : 0 < w.size := one_pos.trans_le w.one_le_size

theorem card_add_one_le_size (w : Weight) : w.low.card + 1 ≤ w.size := by
  rw [add_comm, size]
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

theorem card_le_size (w : Weight) : w.low.card ≤ w.size :=
  (le_add_of_nonneg_right zero_le_one).trans w.card_add_one_le_size

private theorem norm_le_sup (hk : k ∈ w.low) : ‖k‖ ≤ (w.low.sup nnnorm).toReal :=
  Finset.le_sup (f := nnnorm) hk

theorem norm_le_size (hk : k ∈ w.low) : ‖k‖ ≤ w.size :=
  (norm_le_sup hk).trans <| (le_add_of_nonneg_left zero_le_one).trans <|
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))

theorem sum_cost_le_size (w : Weight) :
    ∑ k ∈ w.low, (1 + ‖k‖) ≤ w.size := by
  apply (Finset.sum_le_card_nsmul _ _ _
    (fun k hk => add_le_add le_rfl (norm_le_sup hk))).trans
  rw [nsmul_eq_mul, size]
  gcongr
  exact le_add_of_nonneg_left zero_le_one

theorem neg_mem (hk : k ∈ w.low) : -k ∈ w.low := by
  rwa [w.mem_low, w.cost_neg, ← w.mem_low]

theorem add_sums (hk : k ∈ w.low) (hl : l ∈ w.low) : k + l ∈ w.sums := by
  classical
  exact Finset.add_mem_add hk hl

/-! ### Exact quadrature identities -/

theorem mode_testCoeff (w : Weight) (k : R2) (f : R2 → E) (x : R2) :
    w.mode k f x = w.testCoeff k (-⟪k, x⟫) f := by
  unfold mode testCoeff
  rw [smul_comm (wave _ 0 _), smul_comm (wave _ (π / 2) _), ← smul_add,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  simp only [wave, add_zero, Real.cos_add_pi_div_two, ← sub_eq_add_neg, Real.cos_sub]
  ring

private theorem quad_avg (hk : k ∈ w.sums) (φ : ℝ) :
    (Fintype.card w.quad.Index : ℝ)⁻¹ * ∑ i, wave k φ (w.quad.pt i) =
      if k = 0 then Real.cos φ else 0 := by
  split_ifs with h
  · subst k
    simp only [wave, inner_zero_left, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero) _
  · rw [w.quad.cancels _ hk h, mul_zero]

theorem testCoeff_plane (hk : k ∈ w.low) (hl : l ∈ w.low) (φ ψ : ℝ) (u : E) :
    w.testCoeff k φ (fun y => wave l ψ y • u) =
      (((if k = -l then Real.cos (φ + ψ) else 0) +
         (if k = l then Real.cos (φ - ψ) else 0)) / 2) • u := by
  simp only [testCoeff, smul_smul, wave_mul, ← Finset.sum_smul,
    ← Finset.sum_div, Finset.sum_add_distrib]
  have hm : k - l ∈ w.sums := add_sums hk (neg_mem hl)
  rw [← mul_div_assoc, mul_add, quad_avg (add_sums hk hl), quad_avg hm]
  simp only [add_eq_zero_iff_eq_neg, sub_eq_zero]

theorem mode_plane (hk : k ∈ w.low) (hl : l ∈ w.low) (ψ : ℝ) (u : E) (x : R2) :
    w.mode k (fun y => wave l ψ y • u) x =
      (((if k = -l then wave l ψ x else 0) + if k = l then wave l ψ x else 0) / 2) • u := by
  rw [mode_testCoeff, testCoeff_plane hk hl]
  congr 3
  · split_ifs with h
    · rw [h, inner_neg_left, neg_neg]; rfl
    · rfl
  · split_ifs with h
    · rw [h, sub_eq_add_neg, ← neg_add, Real.cos_neg]; rfl
    · rfl

end Weight

theorem project_plane (hl : l ∈ w.low) (ψ : ℝ) (u : E) (x : R2) :
    project w (fun y => wave l ψ y • u) x = wave l ψ x • u := by
  unfold project
  rw [Finset.sum_congr rfl (fun k hk => Weight.mode_plane hk hl ψ u x)]
  rw [← Finset.sum_smul, ← Finset.sum_div, Finset.sum_add_distrib]
  simp [hl, Weight.neg_mem hl, add_div]

/-- The sampling kernel. -/
def Weight.kernel (w : Weight) (x : R2) (i : w.quad.Index) : ℝ :=
  ∑ k ∈ w.low, ((Fintype.card w.quad.Index : ℝ)⁻¹ * wave k (-⟪k, x⟫) (w.quad.pt i))

theorem project_kernel (w : Weight) (f : R2 → E) (x : R2) :
    project w f x = ∑ i, w.kernel x i • f (w.quad.pt i) := by
  simp only [project, Weight.mode_testCoeff, Weight.testCoeff, Weight.kernel,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

theorem project_add (w : Weight) (f g : R2 → E) :
    project w (fun x => f x + g x) = fun x => project w f x + project w g x := by
  funext x
  simp only [project_kernel, smul_add, Finset.sum_add_distrib]

theorem project_sum {I : Type*} (w : Weight) (s : Finset I) (f : I → R2 → E) :
    project w (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, project w (f i) x := by
  funext x
  simp only [project_kernel, Finset.smul_sum]
  exact Finset.sum_comm

theorem project_shift_project (w : Weight) (f : R2 → E) (y : R2) :
    project w (fun x => project w f (x + y)) = (fun x => project w f (x + y)) := by
  conv_lhs => arg 2; ext x; rw [project]
  rw [project_sum]
  funext x
  exact Finset.sum_congr rfl fun k hk => by
    simp only [Weight.mode, wave_shift, project_add, project_plane hk]

theorem project_idem (w : Weight) (f : R2 → E) :
    project w (project w f) = project w f := by
  simpa only [add_zero] using project_shift_project w f 0

/-! ### Projection channels

For uniform handling of coefficient queries and residual queries.
Normalize residuals by the list-size budget. Thus each is a contraction on
sup norms by its finite stencil (`formula`); each annihilates low frequencies
of a different price.
-/

/-- A coefficient query, or a remainder query. -/
inductive Channel (w : Weight)
  | coeff (k : R2) (hk : k ∈ w.low) (φ : ℝ)
  | rest (y : R2)

namespace Channel

def cost : Channel w → ℝ
  | coeff k _ _ => w.cost k
  | rest _ => w.cap

lemma nonneg : ∀ c : Channel w, 0 ≤ c.cost
  | coeff k _ _ => w.cost_nonneg k
  | rest _ => w.cap_nonneg

def probe (c : Channel w) (u : R2 → E) : E :=
  match c with
  | coeff k _ φ => w.testCoeff k φ u
  | rest y => w.size⁻¹ • (u y - project w u y)

lemma residual {x : R2} (h : ‖(rest (w := w) x).probe f‖ ≤ A) :
    ‖f x - project w f x‖ ≤ w.size * A := by
  rwa [probe, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr w.size_pos.le),
    inv_mul_le_iff₀ w.size_pos] at h

lemma formula (c : Channel w) :
    ∃ (I : Type) (_ : Fintype I) (y : I → R2) (a : I → ℝ), ∑ i, |a i| ≤ 1 ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : R2 → E),
        c.probe u = ∑ i, a i • u (y i) := by
  let m : ℝ := Fintype.card w.quad.Index
  let y := w.quad.pt
  have hm : 0 < m := by unfold m; positivity
  have single k φ : ∑ i, |m⁻¹ * wave k φ (y i)| ≤ 1 := by
    apply (Finset.sum_le_card_nsmul _ _ m⁻¹ (fun i _ => ?_)).trans
    · rw [Finset.card_univ, nsmul_eq_mul]
      exact (mul_inv_cancel₀ hm.ne').le
    · rw [abs_mul, abs_of_pos (inv_pos.mpr hm)]
      exact mul_le_of_le_one_right (by positivity) (abs_wave_le ..)
  cases c with
  | coeff k _ φ =>
    refine ⟨_, inferInstance, y, fun i => m⁻¹ * wave k φ (y i),
      single k φ, fun u => ?_⟩
    simp only [probe, Weight.testCoeff, Finset.smul_sum, smul_smul, m, y]
  | rest z =>
    refine ⟨_, inferInstance, fun i => Option.elim i z y,
      fun i => w.size⁻¹ * Option.elim i 1 (fun j => -w.kernel z j), ?_, fun u => ?_⟩
    · simp only [abs_mul, abs_of_pos (inv_pos.mpr w.size_pos)]
      rw [← Finset.mul_sum, inv_mul_le_iff₀ w.size_pos, mul_one, Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, abs_one, abs_neg]
      rw [add_comm]
      refine (add_le_add_left ?_ _).trans w.card_add_one_le_size
      unfold Weight.kernel
      apply (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs ..)).trans
      rw [Finset.sum_comm]
      apply (Finset.sum_le_card_nsmul _ _ 1 (fun _ _ => single ..)).trans
      rw [nsmul_eq_mul, mul_one]
    · simp only [mul_smul, ← Finset.smul_sum]
      simp [probe, project_kernel, Fintype.sum_option, y, sub_eq_add_neg]

theorem distance (c : Channel w) (ha : ∀ x, ‖f x - g x‖ ≤ A) :
    ‖c.probe f - c.probe g‖ ≤ A := by
  obtain ⟨I, _, y, a, hs, he⟩ := c.formula
  rw [he, he, ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans ?_
    (mul_le_of_le_one_left ((norm_nonneg _).trans (ha 0)) hs))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_left (ha _) (abs_nonneg _)

private theorem kills (c : Channel w) (hl : l ∈ w.low)
    (h : c.cost ≠ w.cost l) (ψ : ℝ) (u : E) :
    c.probe (fun x => wave l ψ x • u) = 0 := by
  cases c with
  | rest x => rw [probe, project_plane hl, sub_self, smul_zero]
  | coeff k hk φ =>
    simp only [cost] at h
    have hn : k ≠ -l := fun he => h (by rw [he, w.cost_neg])
    have hd : k ≠ l := fun he => h (by rw [he])
    simp [probe, Weight.testCoeff_plane hk hl, hn, hd]

private theorem on_atom (c : Channel w) (hf : Atom w A f) :
    ‖c.probe f‖ ≤ A * Real.exp (-c.cost) := by
  have crude {g : R2 → E} (hg : ∀ x, ‖g x‖ ≤ A * Real.exp (-c.cost)) :
      ‖c.probe g‖ ≤ A * Real.exp (-c.cost) := by
    obtain ⟨_, _, _, _, -, he⟩ := c.formula
    have hz : c.probe (fun _ => (0 : E)) = 0 := by simp [he]
    rw [← sub_zero (c.probe g), ← hz]
    exact c.distance (by simpa)
  have ha := hf.nonneg
  refine hf.low_cases ?_ ?_
  · intro g hg
    have hc : c.cost ≤ w.cap := by
      cases c
      · exact w.cost_le _
      · exact le_rfl
    exact crude fun x => (hg x).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hc)) ha)
  · intro l hl ψ u hu
    by_cases h : c.cost = w.cost l
    · refine crude fun x => ?_
      exact (norm_smul ..).le.trans
        ((mul_le_of_le_one_left (norm_nonneg _) (abs_wave_le ..)).trans (h.symm ▸ hu))
    rw [c.kills hl h, norm_zero]
    positivity

theorem charge (c : Channel w) (hf : (Hor w).Bounds f A) :
    ‖c.probe f‖ ≤ A * Real.exp (-c.cost) := by
  obtain ⟨I, _, x, a, -, he⟩ := c.formula
  rw [he]
  exact SheetBound.norm_test hf x a (Real.exp_pos _).le
    (fun {B g} hg => (he g ▸ c.on_atom hg))

end Channel

theorem Gauge.Bounds.hor_coeff (hf : (Hor w).Bounds f A) (hk : k ∈ w.low) (φ : ℝ) :
    ‖w.testCoeff k φ f‖ ≤ A * Real.exp (-w.cost k) :=
  (Channel.coeff k hk φ).charge hf

theorem Gauge.Bounds.hor_residual (hf : (Hor w).Bounds f A) (x : R2) :
    ‖f x - project w f x‖ ≤ w.size * Real.exp (-w.cap) * A := by
  rw [mul_assoc, mul_comm _ A]
  exact Channel.residual ((Channel.rest x).charge hf)

end Horizontal

/-! ### Identities on the cylinder -/

variable {f g : R3 → E} {q : ℕ} {d : ℝ}

theorem slice_lowpass (w : Weight) (f : R3 → E) (z : ℝ) :
    slice (lowpass w f) z = project w (slice f z) := by
  funext x
  rw [slice, lowpass, hor_put, put_2]

theorem low_iff : Low w f ↔ ∀ z, project w (slice f z) = slice f z :=
  ⟨fun h z => by rw [← slice_lowpass, show lowpass w f = f from h], fun h =>
    funext fun x => by rw [lowpass, h, slice, put_hor]⟩

theorem low_lowpass (w : Weight) (f : R3 → E) : Low w (lowpass w f) :=
  low_iff.mpr fun z => by rw [slice_lowpass, project_idem]

theorem lowpass_kernel (w : Weight) (f : R3 → E) (x : R3) :
    lowpass w f x = ∑ i, w.kernel (hor x) i • f (put (w.quad.pt i) (x 2)) :=
  project_kernel w (slice f (x 2)) (hor x)

theorem lowpass_add (w : Weight) (f g : R3 → E) :
    lowpass w (fun x => f x + g x) = fun x => lowpass w f x + lowpass w g x :=
  funext fun x => congrFun (project_add w (slice f (x 2)) (slice g (x 2))) _

theorem lowpass_sub (w : Weight) (f g : R3 → E) :
    lowpass w (fun x => f x - g x) = fun x => lowpass w f x - lowpass w g x :=
  funext fun _ => by simp only [lowpass_kernel, smul_sub, Finset.sum_sub_distrib]

theorem lowpass_smul (w : Weight) (c : ℝ) (f : R3 → E) :
    lowpass w (fun x => c • f x) = fun x => c • lowpass w f x :=
  funext fun _ => by simp only [lowpass_kernel, Finset.smul_sum, smul_comm _ c]

theorem lowpass_map (w : Weight) (L : E →L[ℝ] F) (f : R3 → E) :
    lowpass w (fun x => L (f x)) = fun x => L (lowpass w f x) :=
  funext fun _ => by simp only [lowpass_kernel, map_sum, map_smul]

theorem tendsto_lowpass (w : Weight) {I : Type*} {l : Filter I} {u : I → R3 → E}
    (hu : ∀ x, Tendsto (u · x) l (𝓝 (f x))) (x : R3) :
    Tendsto (fun i => lowpass w (u i) x) l (𝓝 (lowpass w f x)) := by
  simp only [lowpass_kernel]
  exact tendsto_finsetSum _ fun _ _ => tendsto_const_nhds.smul (hu _)

namespace Low

theorem eq (h : Low w f) : lowpass w f = f := h

theorem add (h : Low w f) (h' : Low w g) : Low w (fun x => f x + g x) := by
  rw [Low, lowpass_add, h.eq, h'.eq]

theorem sub (h : Low w f) (h' : Low w g) : Low w (fun x => f x - g x) := by
  rw [Low, lowpass_sub, h.eq, h'.eq]

theorem smul (h : Low w f) (c : ℝ) : Low w (fun x => c • f x) := by
  rw [Low, lowpass_smul, h.eq]

theorem limit {I : Type*} {l : Filter I} [l.NeBot] {u : I → R3 → E}
    (hl : ∀ᶠ i in l, Low w (u i)) (hu : ∀ x, Tendsto (u · x) l (𝓝 (f x))) :
    Low w f := funext fun x => tendsto_nhds_unique_of_eventuallyEq (tendsto_lowpass w hu x)
      (hu x) (hl.mono fun _ hi => congrFun hi.eq x)

theorem shift (h : Low w f) (y : R3) : Low w (fun x => f (x + y)) := by
  rw [← h.eq, low_iff]
  intro z
  have he : slice (fun x => lowpass w f (x + y)) z =
      fun x => project w (slice f (z + y 2)) (x + hor y) := by
    funext x
    simp [slice, lowpass]
  rw [he, project_shift_project]

end Low

/-! ### Finite synthesis estimates

The projection and its first horizontal derivative are instances of
`synth`, a simple multiplier on the low-mode coefficients: read a mode
with phase `t`, synthesize it with a new phase and transformed amplitude.
-/

section Synthesis

variable (phase : ℝ → ℝ) (L : R2 → E →L[ℝ] F)

private def synth (w : Weight) (f : R2 → E) (x : R2) : F :=
  ∑ k ∈ w.low, (wave k (phase 0) x • L k (w.testCoeff k 0 f) +
    wave k (phase (π / 2)) x • L k (w.testCoeff k (π / 2) f))

private theorem synth_hor {f : R2 → E} (hA : 0 ≤ A)
    (hf : ∀ {k}, k ∈ w.low → ∀ φ, ‖w.testCoeff k φ f‖ ≤ A * Real.exp (-w.cost k))
    (hL : ∀ k, ‖L k‖ ≤ 1 + ‖k‖) :
    (Hor w).Bounds (synth phase L w f) (2 * w.size * A) := by
  have bit k (hk : k ∈ w.low) φ :=
    (Atom.plane (A := (1 + ‖k‖) * A) k (phase φ) _ (by
      rw [mul_assoc]
      exact ((L k).le_opNorm _).trans <|
        mul_le_mul (hL k) (hf hk φ) (norm_nonneg _) (by positivity))).bounds
  refine ((Hor w).sum (fun k hk => (bit k hk 0).add (bit k hk (π / 2)))).mono ?_
  rw [Finset.sum_add_distrib, ← two_mul, ← Finset.sum_mul, ← mul_assoc]
  gcongr
  exact w.sum_cost_le_size

private theorem synth_vert (hf : (Vert w d q).Bounds f A) (hL : ∀ k, ‖L k‖ ≤ 1 + ‖k‖)
    {g : R3 → F} (h : ∀ z, slice g z = synth phase L w (slice f z)) :
    (Vert w d q).Bounds g (2 * w.size * A) := by
  induction q generalizing f g with
  | zero =>
    rw [vert_zero] at hf ⊢
    intro z
    rw [h z]
    exact synth_hor phase L (hf z).nonneg (hf z).hor_coeff hL
  | succ q ih =>
    rw [vert_succ] at hf ⊢
    refine ⟨ih hf.1 h, fun t => ih (hf.2 t) fun z => ?_⟩
    -- Commutation with vertical differences
    funext x
    rw [vdiff_slice, h, h]
    simp only [synth, Weight.testCoeff, vdiff_slice]
    -- push d/t out the left
    simp only [smul_comm _ (d / t), ← Finset.smul_sum, map_smul, ← smul_add]
    congr 1
    simp only [smul_sub, Finset.sum_sub_distrib, map_sub, sub_add_sub_comm]

end Synthesis

private lemma id_rate (k : R2) :
    ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 + ‖k‖ :=
  ContinuousLinearMap.norm_id_le.trans (le_add_of_nonneg_right (norm_nonneg _))

theorem project_of_coeff {f : R2 → E} (hA : 0 ≤ A)
    (hf : ∀ {k}, k ∈ w.low → ∀ φ, ‖w.testCoeff k φ f‖ ≤ A * Real.exp (-w.cost k)) :
    (Hor w).Bounds (project w f) (2 * w.size * A) :=
  (synth_hor id (fun _ => ContinuousLinearMap.id ℝ E) hA hf id_rate).congr fun x => by
    simp only [synth, id_eq, ContinuousLinearMap.id_apply, project, Weight.mode]

namespace Gauge.Bounds

theorem vert_lowpass (hf : (Vert w d q).Bounds f A) :
    (Vert w d q).Bounds (lowpass w f) (2 * w.size * A) :=
  synth_vert id _ hf id_rate (slice_lowpass w f)

theorem vert_residual (hf : (Vert w d q).Bounds f A) (x : R3) :
    ‖f x - lowpass w f x‖ ≤ w.size * Real.exp (-w.cap) * A := by
  simpa only [lowpass, slice, put_hor] using (hf.vert_slice (x 2)).hor_residual (hor x)

end Gauge.Bounds

/-! ### Derivatives of low fields -/

/-- Derivative in scaled coordinates. -/
def fderivD (d : ℝ) (f : R3 → E) (x : R3) : R3 →L[ℝ] E :=
  (fderiv ℝ f x).comp (vertScale d)

theorem contDiff_fderivD {n m : ℕ∞ω} (hd : ContDiff ℝ n f)
    (hle : m + 1 ≤ n) (d : ℝ) :
    ContDiff ℝ m (fderivD d f) :=
  (hd.fderiv_right hle).clm_comp contDiff_const

private theorem tendsto_deriv (hd : Differentiable ℝ f) (v x : R3) :
    Tendsto (fun c : ℝ => c • (f (x + c⁻¹ • v) - f x)) atTop
      (𝓝 (fderiv ℝ f x v)) :=
  (hd x).hasFDerivAt.lim _ (tendsto_atTop_mono (fun x => le_abs_self x) tendsto_id)

theorem Low.fderiv_apply (hf : Low w f) (hd : Differentiable ℝ f) (v : R3) :
    Low w (fun x => fderiv ℝ f x v) :=
  .limit (.of_forall fun _ => ((hf.shift _).sub hf).smul _) (tendsto_deriv hd v)

theorem Low.of_apply {g : R3 → E →L[ℝ] F}
    (hg : ∀ y, Low w (fun x => g x y)) : Low w g :=
  funext fun x => ContinuousLinearMap.ext fun y => by
    let L : (E →L[ℝ] F) →L[ℝ] F := .apply ℝ F y
    change L (lowpass w g x) = _
    rw [← congrFun (lowpass_map w L g) x]
    exact congrFun (hg y).eq x

theorem Low.fderivD (hf : Low w f) (hd : Differentiable ℝ f) (d : ℝ) :
    Low w (fderivD d f) :=
  .of_apply fun _ => hf.fderiv_apply hd _

private lemma rank_one (p : R3 →L[ℝ] ℝ) :
    ‖ContinuousLinearMap.smulRightL ℝ R3 E p‖ ≤ ‖p‖ := by
  -- Direct for performance (vs norm_smulRightL_le)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  change ‖p x • y‖ ≤ _
  rw [norm_smul, mul_right_comm ‖p‖]
  exact mul_le_mul_of_nonneg_right (p.le_opNorm _) (norm_nonneg _)

-- Horizontal differentiation after projection as `synth`:
-- shift each phase and map the amplitude into a rank-one derivative.
private theorem Gauge.Bounds.horizontal (hf : (Vert w d q).Bounds f A) (hl : Low w f)
    (hd : Differentiable ℝ f) :
    (Vert w d q).Bounds (fderivD 0 f) (2 * w.size * A) := by
  let Λ k := (innerSL ℝ k).comp hor
  let L k := ContinuousLinearMap.smulRightL ℝ R3 E (Λ k)
  refine synth_vert (· + π / 2) L hf ?_ (fun z => ?_)
  · intro k
    have : ‖Λ k‖ ≤ ‖k‖ := by
      apply (ContinuousLinearMap.opNorm_comp_le ..).trans
      rw [innerSL_apply_norm]
      exact mul_le_of_le_one_right (norm_nonneg _) norm_hor_le_one
    exact (rank_one _).trans (this.trans (le_add_of_nonneg_left zero_le_one))
  · suffices aux : ∀ x, fderivD 0 f (put (hor x) z) =
        synth (· + π / 2) L w (slice f z) (hor x) by
      funext X; simpa only [slice, hor_put] using aux (put X z)
    intro x
    have line : HasFDerivAt (fun y => put (hor y) z) (vertScale 0) x := by
      simpa only [vertScale_apply, zero_mul, ← put_add_right, zero_add] using
        (vertScale 0).hasFDerivAt.add_const (z • ez)
    refine ((hd _).hasFDerivAt.comp x line).unique ?_
    change HasFDerivAt (fun y => slice f z (hor y)) _ x
    have bit k φ (u : E) :
        HasFDerivAt (fun y => wave k φ (hor y) • u) (wave k (φ + π / 2) (hor x) • L k u) x := by
      refine (((Λ k).hasFDerivAt.add_const φ).cos.smul_const u).congr_fderiv ?_
      rw [wave, ← add_assoc, Real.cos_add_pi_div_two]
      refine ContinuousLinearMap.ext fun v => ?_
      exact mul_smul _ _ _
    nth_rw 1 [← low_iff.mp hl z]
    exact HasFDerivAt.fun_sum fun k _ => (bit k _ _).add (bit k _ _)

theorem Gauge.Bounds.vert_derivAt {f' : R3 → E} (hf : (Vert w d (q + 1)).Bounds f A)
    (hd : ∀ X z, HasDerivAt (fun t => f (put X t)) (f' (put X z)) z) :
    (Vert w d q).Bounds (fun x => d • f' x) A := by
  refine (Vert w d q).limit_const (l := 𝓝[≠] (0 : ℝ)) (.of_forall hf.vert_diff) fun x => ?_
  have h := tendsto_const_nhds (x := d) |>.smul
    (hasDerivAt_iff_tendsto_slope_zero.mp (hd (hor x) (x 2)))
  simpa only [vdiff_apply, put_add_right, put_hor, smul_smul, ← div_eq_mul_inv] using h

/-- Same (conveniently padded) cost as `Gauge.Bounds.fderivD` below, differentiating
only horizontally; no loss of vertical order. -/
theorem Gauge.Bounds.fderivD_zero (hf : (Vert w d q).Bounds f A) (hl : Low w f)
    (hd : Differentiable ℝ f) :
    (Vert w d q).Bounds (fderivD 0 f) (9 * w.size * A) := by
  exact (hf.horizontal hl hd).mono (by
    have := hf.nonneg
    have := w.size_pos
    gcongr; norm_num)

/-- The cost of the scaled full derivative on low fields. -/
theorem Gauge.Bounds.fderivD (hf : (Vert w d (q + 1)).Bounds f A) (hl : Low w f)
    (hd : Differentiable ℝ f) :
    (Vert w d q).Bounds (fderivD d f) (9 * w.size * A) := by
  let p : R3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hp : ‖p‖ ≤ 1 := p.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]; exact PiLp.norm_apply_le ..
  have line X z : HasDerivAt (put X) ez z := by
    simpa only [← put_add_right, zero_add, one_smul] using
      ((hasDerivAt_id' z).smul_const ez).const_add (put X 0)
  have v := hf.vert_derivAt (f' := fun x => fderiv ℝ f x ez) (fun X z =>
    (hd _).hasFDerivAt.comp_hasDerivAt _ (line X z))
  refine (((hf.vert_le (Nat.le_succ q)).horizontal hl hd).add
    (v.map_one _ ((rank_one _).trans hp))).congr ?_ |>.mono ?_
  · intro x
    refine ContinuousLinearMap.ext fun y => ?_
    change fderiv ℝ f x (vertScale 0 y) + y 2 • d • _ = fderiv ℝ f x (vertScale d y)
    rw [smul_smul, ← map_smul, ← map_add]
    simp [vertScale_apply, ← put_add_right, mul_comm d]
  · rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [w.one_le_size]) hf.nonneg

end VorticityPreparation.VortexLayer.Spec

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ClosedMotion.Stencil
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Split.Lead
import OAI.Analysis.VectorCalculus.Identities

/-!
# Two-scale expansion of a single compressed displacement

Paper I §2. Freeze the fast phase: in these coordinates everything is
smooth on a fixed compact set. After differencing the seed one-form with
its trapezoidal gauge, all fast growth is confined to an explicit vertical
term; its leading value is independent of phase by the sine-cosine
form at leading order (no need for literal circles).
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

namespace VorticityPreparation.ClosedMotion

open Set Metric _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff FastVector

open Split (dd smooth_dd dd_sub hasDerivAt_dd)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma dd_const [CompleteSpace F] {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f)
    (s : ℝ) (x : E) (c : F) (h : ∀ t, f (t, x) = c) :
    dd f (s, x) = 0 := by
  by_cases hs : s = 0
  · subst s
    rw [← (hasDerivAt_dd hf x).deriv]
    simp [h]
  · exact (smul_eq_zero_iff_right hs).mp (by rw [← dd_sub hf, h, h, sub_self])

end

/-! ## Frozen calculus -/

/-- Slow travel time `s`, frozen phase, spatial variable. -/
abbrev Variables := ℝ × Phase × R3

def osc (e : Fin 3) (s k : ℝ) (x : R3) : Variables := (s, mode e k x, x)

lemma smooth_osc (e s k) : ContDiff ℝ ∞ (osc e s k) :=
  contDiff_const.prodMk ((mode_sm ..).prodMk contDiff_id)

variable {e : Fin 3} {S : Set R3}

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dx (f : Variables → E) (p : Variables) :=
  fderiv ℝ (fun x => f (p.1, p.2.1, x)) p.2.2

def dθ (f : Variables → E) (p : Variables) :=
  fderiv ℝ (fun z => f (p.1, z, p.2.2)) p.2.1 (tangent p.2.1)

variable {f : Variables → E}

lemma smooth_dx (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dx f) := by
  refine ContDiff.fderiv (m := ∞) ?_ contDiff_snd.snd (by simp)
  exact hf.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd))

lemma smooth_dθ (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dθ f) := by
  refine (ContDiff.fderiv (m := ∞) ?_ contDiff_snd.fst (by simp)).clm_apply
    (tangent_sm.comp contDiff_snd.fst)
  exact hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd.snd))

lemma deriv_osc (hf : ContDiff ℝ ∞ f) (e s k x v) :
    fderiv ℝ (fun x => f (osc e s k x)) x v =
      dx f (osc e s k x) v + (k * v e) • dθ f (osc e s k x) := by
  have h p := (hf.differentiable (by simp) p).hasFDerivAt
  have hx := (h _).comp x ((hasFDerivAt_const s x).prodMk
    ((hasFDerivAt_const (mode e k x) x).prodMk (hasFDerivAt_id x)))
  have hz := (h _).comp (mode e k x) ((hasFDerivAt_const s _).prodMk
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const x _)))
  have h' := (h _).comp x ((hasFDerivAt_const s x).prodMk
    ((((mode_sm e k).differentiable (by simp)) x).hasFDerivAt.prodMk (hasFDerivAt_id x)))
  simp only [Function.comp_def, id_eq] at hx hz h'
  simp [dx, dθ, osc, h'.fderiv, hx.fderiv, hz.fderiv, mode_deriv, ← map_smul, ← map_add]

end

/-- Abstract displacement family. Constructed later as the frozen flow;
here only its smooth first-order expansion matters. -/
structure Front (d : Stencil e S) where
  pos : Variables → R3
  smooth : ContDiff ℝ ∞ pos
  init : ∀ z x, pos (0, z, x) = x
  velocity : ∀ z x, HasDerivAt (fun s => pos (s, z, x)) (d.frozen z x) 0
  fixed : ∀ s z x, x ∉ S → pos (s, z, x) = x

namespace Front

variable {d : Stencil e S} (F : Front d)

def travel (s k : ℝ) (x : R3) := F.pos (osc e s k x)

lemma travel_sm (s k) : ContDiff ℝ ∞ (F.travel s k) :=
  F.smooth.comp (smooth_osc ..)

/-- Normalized displacement. -/
def Y := dd F.pos

lemma Y_sm : ContDiff ℝ ∞ F.Y := smooth_dd F.smooth

lemma Y_init (z x) : F.Y (0, z, x) = d.frozen z x :=
  (hasDerivAt_dd F.smooth _).unique (F.velocity z x)

lemma travel_sub (s k x) :
    F.travel s k x - x = s • F.Y (osc e s k x) := by
  simpa only [F.init, travel, Y, osc] using dd_sub F.smooth s (mode e k x, x)

lemma travel_deriv (s k x v) :
    fderiv ℝ (F.travel s k) x v =
      v + s • (dx F.Y (osc e s k x) v + (k * v e) • dθ F.Y (osc e s k x)) := by
  have h := F.Y_sm.comp (smooth_osc e s k)
  have h' := (((h.differentiable (by simp)) x).hasFDerivAt.const_smul s).add
    (hasFDerivAt_id x)
  have he : F.travel s k = s • (F.Y ∘ osc e s k) + id :=
    funext fun x => sub_eq_iff_eq_add.mp (F.travel_sub s k x)
  rw [he, h'.fderiv]
  simp [Function.comp_def, deriv_osc F.Y_sm, add_comm]

/-- Gauge: trapezoidal rule for the one-form along the displacement segment. -/
def gauge (s k : ℝ) (x : R3) :=
  (1 / 2 : ℝ) * ⟪F.travel s k x - x, d.a x + d.a (F.travel s k x)⟫

lemma gauge_sm (s k) : ContDiff ℝ ∞ (F.gauge s k) :=
  contDiff_const.mul (((F.travel_sm ..).sub contDiff_id).inner ℝ
    (d.a_smooth.add (d.a_smooth.comp (F.travel_sm ..))))

lemma gauge_supp (s k) : Function.support (F.gauge s k) ⊆ S := by
  refine Function.support_subset_iff'.mpr fun x he => ?_
  simp [gauge, travel, osc, F.fixed _ _ _ he]

/-- Normalized seed difference. -/
def bend := dd (d.a ∘ F.pos)

/-- Each endpoint contributes a defect: the same seed difference quotient,
corrected by the endpoint transpose derivative applied to displacement.
Both agree at order zero with `da • frozen` (`da` applied to the velocity). -/
def localDefect (p : Variables) :=
  F.bend p - transp (fderiv ℝ d.a p.2.2) (F.Y p)

def defect (p : Variables) :=
  F.bend p - transp (fderiv ℝ d.a (F.pos p)) (F.Y p)

/-- Regular and vertical terms in the expansion. -/
def regular (p : Variables) :=
  (1 / 2 : ℝ) • (F.localDefect p + F.defect p +
    p.1 • transp (dx F.Y p) (F.defect p))

def area (p : Variables) :=
  (1 / 2 : ℝ) * ⟪dθ F.Y p, F.defect p⟫

lemma bend_sm : ContDiff ℝ ∞ F.bend :=
  smooth_dd (d.a_smooth.comp F.smooth)

lemma bend_eq (s k x) :
    d.a (F.travel s k x) = d.a x + s • F.bend (osc e s k x) := by
  unfold bend osc travel
  rw [← dd_sub (d.a_smooth.comp F.smooth)]
  simp [F.init, osc]

lemma defect_sm : ContDiff ℝ ∞ F.defect := by
  have h := (transpCLM ℝ).contDiff.comp (d.a_smooth.fderiv_right (m := ∞) (by simp))
  exact F.bend_sm.sub ((h.comp F.smooth).clm_apply F.Y_sm)

lemma regular_sm : ContDiff ℝ ∞ F.regular := by
  have h := (transpCLM ℝ).contDiff.comp (d.a_smooth.fderiv_right (m := ∞) (by simp))
  have hl : ContDiff ℝ ∞ F.localDefect :=
    F.bend_sm.sub ((h.comp contDiff_snd.snd).clm_apply F.Y_sm)
  exact (contDiff_const (c := (1 / 2 : ℝ))).smul ((hl.add F.defect_sm).add
    (contDiff_fst.smul (((transpCLM ℝ).contDiff.comp (smooth_dx F.Y_sm)).clm_apply F.defect_sm)))

lemma area_sm : ContDiff ℝ ∞ F.area :=
  contDiff_const.mul ((smooth_dθ F.Y_sm).inner ℝ F.defect_sm)

lemma outside (s z x) (hx : x ∉ S) :
    F.regular (s, z, x) = 0 ∧ F.area (s, z, x) = 0 := by
  have h₁ : F.Y (s, z, x) = 0 :=
    dd_const F.smooth s _ x (fun t => F.fixed t z x hx)
  have h₂ : F.bend (s, z, x) = 0 :=
    dd_const (d.a_smooth.comp F.smooth) s _ (d.a x) (fun t => congrArg d.a (F.fixed t z x hx))
  simp [regular, area, localDefect, defect, h₁, h₂]

lemma bend_init (z x) : F.bend (0, z, x) = fderiv ℝ d.a x (d.frozen z x) := by
  rw [bend, ← (hasDerivAt_dd (d.a_smooth.comp F.smooth) _).deriv]
  have h := ((d.a_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    _ (F.velocity z x)).deriv
  rw [F.init] at h
  exact h

lemma defect_init (z x) : F.defect (0, z, x) = d.da x (d.frozen z x) := by
  rw [defect, F.init, F.bend_init, F.Y_init]
  rfl

lemma regular_init (k x) : F.regular (osc e 0 k x) = d.da x (d.wave k x) := by
  have hl (z) : F.localDefect (0, z, x) = d.da x (d.frozen z x) := by
    rw [localDefect, F.bend_init, F.Y_init]
    rfl
  unfold regular osc Stencil.wave
  rw [hl, F.defect_init, zero_smul, add_zero, ← two_smul ℝ, smul_smul]
  norm_num

lemma area_init (k x) : F.area (osc e 0 k x) = (1 / 2) * d.ψ x := by
  simp only [area, osc, F.defect_init, dθ, F.Y_init, d.frozen_deriv_phase]
  exact congrArg _ (d.circular_area x k)

/-! ## The gauge identity -/

private lemma gauge_deriv (s k x v) :
    fderiv ℝ (F.gauge s k) x v =
      (1 / 2) * (
        ⟪fderiv ℝ d.a x v +
            fderiv ℝ d.a (F.travel s k x) (fderiv ℝ (F.travel s k) x v), F.travel s k x - x⟫ +
        ⟪fderiv ℝ (F.travel s k) x v - v, d.a x + d.a (F.travel s k x)⟫) := by
  have ht := ((F.travel_sm s k).differentiable (by simp) x).hasFDerivAt
  have ha x := (d.a_smooth.differentiable (by simp) x).hasFDerivAt
  have h := ((ht.sub (hasFDerivAt_id x)).inner ℝ
    ((ha x).add ((ha _).comp x ht))).const_mul (1 / 2)
  rw [← real_inner_comm _ (F.travel s k x - x)]
  exact DFunLike.congr_fun h.fderiv v

private lemma gauge_defect (s k x v) :
    ⟪v, transp (fderiv ℝ (F.travel s k) x) (d.a (F.travel s k x))⟫ -
        fderiv ℝ (F.gauge s k) x v =
      ⟪v, d.a x⟫ + (1 / 2) * s * (⟪v, F.localDefect (osc e s k x)⟫ +
        ⟪fderiv ℝ (F.travel s k) x v, F.defect (osc e s k x)⟫) := by
  rw [inner_transp, F.gauge_deriv, F.travel_sub, F.bend_eq]
  simp only [localDefect, defect, travel, osc, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_right, inner_transp]
  ring

/-- Two-scale expansion of pullback of the seed modulo gradients. -/
lemma expansion (s k x) :
    transp (fderiv ℝ (F.travel s k) x) (d.a (F.travel s k x)) -
        grad (F.gauge s k) x =
      d.a x + s • F.regular (osc e s k x) +
        (s ^ 2 * k * F.area (osc e s k x)) • unitVec e := by
  refine ext_inner_left ℝ fun v => ?_
  rw [inner_sub_right, ← dot_eq_inner v (grad ..), dot_comm v, dot_grad_real]
  rw [F.gauge_defect, F.travel_deriv]
  simp only [regular, area, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, inner_transp]
  rw [← dot_eq_inner _ (unitVec e), dot_unitVec_right]
  unfold osc
  ring

end Front

/-! ## Rates

Write `h = scale`, `k = freq`. Use power choices:
* seed factor `h`, travel times `±h^8`, frequency `h^(-17)`; thus
  geometric area factor `h * k * (h^8)^2 = 1`.
* worst-case amplification per pullback `O(h^-9)`.
* diffusion length `≈ h^16`; many waves per diffusion length.
* At that length the perturbative NS correction for bounded L⁸ velocities
  costs only `O(h^10)` in L⁸ itself.
This last slack lets us use just one low-norm space (L² ∩ L⁸) throughout.
-/

structure Scale where
  val : ℝ
  pos : 0 < val
  le_one : val ≤ 1

namespace Scale

def freq (h : Scale) := h.val ^ (-17 : ℤ)

def step (h : Scale) := h.val ^ 8

def dwell (h : Scale) := h.val ^ 32

lemma step_pos (h : Scale) : 0 < h.step := pow_pos h.pos _

lemma dwell_pos (h : Scale) : 0 < h.dwell := pow_pos h.pos _

lemma step_le (h : Scale) : h.step ≤ 1 :=
  pow_le_one₀ h.pos.le h.le_one

lemma area (h : Scale) (s : ℝ) (hs : |s| = h.step) :
    h.val * (s ^ 2 * h.freq) = 1 := by
  rw [← sq_abs, hs]
  have := h.pos
  unfold step freq
  norm_num
  field_simp

end Scale

section

variable {ι κ : Type} {E F : Type} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- Bound by a power of the small parameter, uniformly in auxiliary indices.
This is a global big-O (all indices, not filtering to small parameters),
with a short calculus tuned to the products of powers and domain restrictions
below. -/
def Rate (h : ι → Scale) (n : ℤ) (f : ι → E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i, ‖f i‖ ≤ C * (h i).val ^ n

namespace Rate
variable {h : ι → Scale} {n m : ℤ} {f g : ι → E}

lemma mk {C : ℝ} (hc : ∀ i, ‖f i‖ ≤ C * (h i).val ^ n) : Rate h n f :=
  ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right ..), fun i =>
    (hc i).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (zpow_pos (h i).pos _).le)⟩

lemma comp (hf : Rate h n f) (k : κ → ι) :
    Rate (fun j => h (k j)) n (fun j => f (k j)) := by
  obtain ⟨_, _, hf⟩ := hf
  exact mk fun _ => hf _

lemma mono (hf : Rate h m f) (le : n ≤ m) : Rate h n f := by
  obtain ⟨_, hc, hf⟩ := hf
  exact mk fun i => (hf i).trans (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right_of_le_one₀ (h i).pos (h i).le_one le) hc.le)

lemma of_le (hf : Rate h n f) {g : ι → F} (le : ∀ i, ‖g i‖ ≤ ‖f i‖) : Rate h n g := by
  obtain ⟨_, _, hf⟩ := hf
  exact mk fun i => (le i).trans (hf i)

lemma congr (hf : Rate h n f) (he : ∀ i, g i = f i) : Rate h n g := by
  rw [funext he]; exact hf

lemma bounded {C : ℝ} (le : ∀ i, ‖f i‖ ≤ C) : Rate h 0 f :=
  mk (C := C) (by simpa using le)

lemma const (h : ι → Scale) (a : E) : Rate h 0 (fun _ => a) :=
  bounded fun _ => le_rfl

lemma zero : Rate h n (fun _ => (0 : E)) :=
  mk (C := 0) (by simp)

lemma add (hf : Rate h n f) (hg : Rate h n g) : Rate h n (fun i => f i + g i) := by
  obtain ⟨C, _, hf⟩ := hf
  obtain ⟨D, _, hg⟩ := hg
  exact mk (C := C + D) fun i =>
    (norm_add_le ..).trans ((add_le_add (hf i) (hg i)).trans_eq (add_mul ..).symm)

lemma neg (hf : Rate h n f) : Rate h n (fun i => -f i) := hf.of_le (by simp)

lemma sub (hf : Rate h n f) (hg : Rate h n g) : Rate h n (fun i => f i - g i) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma bil {G : Type} [SeminormedAddCommGroup G] {g : ι → F} {a : ι → G}
    (hf : Rate h n f) (hg : Rate h m g) (le : ∀ i, ‖a i‖ ≤ ‖f i‖ * ‖g i‖) :
    Rate h (n + m) a := by
  obtain ⟨C, _, hf⟩ := hf
  obtain ⟨D, _, hg⟩ := hg
  refine mk (C := C * D) fun i => ?_
  rw [zpow_add₀ (h i).pos.ne', mul_mul_mul_comm]
  exact (le i).trans (mul_le_mul (hf i) (hg i) (norm_nonneg _)
    ((norm_nonneg _).trans (hf i)))

lemma smul [SMulZeroClass E F] [IsBoundedSMul E F] {g : ι → F}
    (hf : Rate h n f) (hg : Rate h m g) : Rate h (n + m) (fun i => f i • g i) :=
  hf.bil hg fun _ => norm_smul_le ..

lemma mul {f g : ι → ℝ} (hf : Rate h n f) (hg : Rate h m g) :
    Rate h (n + m) (fun i => f i * g i) := hf.smul hg

lemma of_mul_le (hf : Rate h n f) {g : ι → F} {C : ℝ}
    (le : ∀ i, ‖g i‖ ≤ C * ‖f i‖) : Rate h n g := by
  rw [← zero_add n]
  exact (const h C).bil hf fun i => (le i).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))

lemma power (h : ι → Scale) (n : ℤ) : Rate h n (fun i => (h i).val ^ n) := by
  refine mk (C := 1) fun i => ?_
  rw [one_mul, Real.norm_of_nonneg (zpow_pos (h i).pos _).le]

lemma scale (h : ι → Scale) : Rate h 1 (fun i => (h i).val) := by
  simpa using power h 1

lemma freq (h : ι → Scale) : Rate h (-17) (fun i => (h i).freq) := power h _

lemma step {s : ι → ℝ} (hs : ∀ i, |s i| ≤ (h i).step) : Rate h 8 s := by
  refine mk (C := 1) fun i => ?_
  rw [one_mul]; exact hs i

lemma cases (P : ι → Prop)
    (hp : Rate (fun i : {i // P i} => h i) n (fun i => f i))
    (hn : Rate (fun i : {i // ¬P i} => h i) n (fun i => f i)) :
    Rate h n f := by
  obtain ⟨C, _, hp⟩ := hp
  obtain ⟨D, _, hn⟩ := hn
  refine mk (C := max C D) fun i => ?_
  have := (zpow_pos (h i).pos n).le
  by_cases hi : P i
  · exact (hp ⟨i, hi⟩).trans (mul_le_mul_of_nonneg_right (le_max_left ..) this)
  · exact (hn ⟨i, hi⟩).trans (mul_le_mul_of_nonneg_right (le_max_right ..) this)

lemma sum {g : κ → ι → E} (s : Finset κ) (hg : ∀ j, Rate h n (g j)) :
    Rate h n (fun i => ∑ j ∈ s, g j i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j _ hj ih => simp only [Finset.sum_insert hj]; exact (hg j).add ih

lemma cover [Finite κ] (P : κ → ι → Prop) (hc : ∀ i, ∃ j, P j i)
    (hp : ∀ j, Rate (fun i : {i // P j i} => h i) n (fun i => f i)) :
    Rate h n f := by
  choose C _ hp using hp
  obtain ⟨D, hD⟩ := (finite_range C).bddAbove
  refine mk (C := D) fun i => ?_
  obtain ⟨j, hj⟩ := hc i
  exact (hp j ⟨i, hj⟩).trans (mul_le_mul_of_nonneg_right
    (hD (mem_range_self _)) (zpow_pos (h i).pos _).le)

variable {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

lemma map (hf : Rate h n f) (A : E →L[𝕜] F) : Rate h n (fun i => A (f i)) :=
  hf.of_mul_le fun _ => A.le_opNorm _

lemma apply {A : ι → E →L[𝕜] F} (hA : Rate h n A) (hf : Rate h m f) :
    Rate h (n + m) (fun i => A i (f i)) :=
  hA.bil hf fun i => (A i).le_opNorm _

lemma op {A : ι → E →L[𝕜] F}
    (ha : Rate (fun i : ι × {v : E // ‖v‖ = 1} => h i.1) n (fun i => A i.1 i.2)) :
    Rate h n A := by
  obtain ⟨C, hc, ha⟩ := ha
  exact mk fun i => ContinuousLinearMap.opNorm_le_of_unit_norm
    (mul_pos hc (zpow_pos (h i).pos _)).le (fun v hv => ha (i, ⟨v, hv⟩))

end Rate
end

/-! ## Scaled expansion -/

section
variable {ι : Type} {h : ι → Scale} {s : ι → ℝ}

namespace Rate
variable {E : Type} [NormedAddCommGroup E] {f : Variables → E}

lemma on_compact {α : Type} [TopologicalSpace α] {g : α → E} (hg : Continuous g)
    {K : Set α} (hK : IsCompact K) {x : ι → α} (hx : ∀ i, x i ∈ K) :
    Rate h 0 (fun i => g (x i)) := by
  obtain ⟨_, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact bounded fun i => hC _ (hx i)

lemma compact_supp {a : R3 → E} (ha : Continuous a) (hc : IsCompact S)
    (hs : Function.support a ⊆ S) (x : ι → R3) :
    Rate h 0 (fun i => a (x i)) := by
  obtain ⟨_, hC⟩ := ha.bounded_above_of_compact_support
    (.of_support_subset_isCompact hc hs)
  exact bounded fun _ => hC _

lemma on_osc (e) (hf : Continuous f) (hs : ∀ i, |s i| ≤ (h i).step)
    (hc : IsCompact S) {x : ι → R3} (hx : ∀ i, x i ∈ S) :
    Rate h 0 (fun i => f (osc e (s i) (h i).freq (x i))) :=
  on_compact hf ((isCompact_Icc (a := -(1 : ℝ)) (b := 1)).prod
    ((isCompact_closedBall 0 1).prod hc)) fun i =>
      ⟨abs_le.mp ((hs i).trans (h i).step_le), mode_mem .., hx i⟩

lemma osc_supp (e) (hf : Continuous f) (hs : ∀ i, |s i| ≤ (h i).step)
    (hc : IsCompact S) (hz : ∀ t z x, x ∉ S → f (t, z, x) = 0) (x : ι → R3) :
    Rate h 0 (fun i => f (osc e (s i) (h i).freq (x i))) := by
  apply cases (fun i => x i ∈ S)
  · apply on_osc e hf _ hc
    · exact fun i => i.prop
    · exact fun i => hs i
  · exact zero.congr fun i => hz _ _ _ i.prop

lemma osc_sub [NormedSpace ℝ E] [CompleteSpace E] (e) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ i, |s i| ≤ (h i).step) (hc : IsCompact S)
    (hz : ∀ t z x, x ∉ S → f (t, z, x) = 0) (x : ι → R3) :
    Rate h 8 (fun i => f (osc e (s i) (h i).freq (x i)) -
                       f (osc e 0 (h i).freq (x i))) :=
  ((step hs).smul (osc_supp e (smooth_dd hf).continuous hs hc
    (fun t z x hx => dd_const hf t _ 0 (fun _ => hz _ z x hx)) x)).congr
      fun _ => dd_sub hf ..

end Rate

namespace Front
variable {d : Stencil e S} (F : Front d)

lemma travel_rate (hs : ∀ i, |s i| ≤ (h i).step) (x : ι → R3) :
    Rate h 8 (fun i => F.travel (s i) (h i).freq (x i) - x i) :=
  ((Rate.step hs).smul (Rate.osc_supp e F.Y_sm.continuous hs d.compact
    (fun t z y hy => dd_const F.smooth t _ y (fun _ => F.fixed _ z y hy)) x)).congr
      fun _ => F.travel_sub ..

lemma travel_deriv_rate (hs : ∀ i, |s i| ≤ (h i).step) {x : ι → R3} (hx : ∀ i, x i ∈ S) :
    Rate h (-9) (fun i => fderiv ℝ (F.travel (s i) (h i).freq) (x i)) := by
  apply Rate.op
  let H (i : ι × {v : R3 // ‖v‖ = 1}) := h i.1
  have hv : Rate H 0 (fun i => i.2.val) := .bounded fun i => i.2.prop.le
  simp_rw [F.travel_deriv]
  have hdx := (Rate.on_osc e (smooth_dx F.Y_sm).continuous hs d.compact hx).comp
    (fun i : ι × {v : R3 // ‖v‖ = 1} => i.1)
  have hdθ := (Rate.on_osc e (smooth_dθ F.Y_sm).continuous hs d.compact hx).comp
    (fun i : ι × {v : R3 // ‖v‖ = 1} => i.1)
  have fast := ((Rate.freq H).mul (hv.map (EuclideanSpace.proj e))).smul hdθ
  exact (hv.mono (by decide)).add
    (((Rate.step hs).comp Prod.fst).smul (((hdx.apply hv).mono (by decide)).add fast))

/-- For a full trip (`s = ± step`), the image of `h • a` modulo gradients.
It converges uniformly to `half`, but the regular vs vertical errors
will play very different roles during the return trip. -/
def profile (h : Scale) (s : ℝ) (x : R3) : R3 :=
  h.val • (d.a x + s • F.regular (osc e s h.freq x)) +
  F.area (osc e s h.freq x) • unitVec e

lemma profile_sm (h s) : ContDiff ℝ ∞ (F.profile h s) :=
  ((contDiff_const (c := h.val)).smul (d.a_smooth.add
    ((contDiff_const (c := s)).smul (F.regular_sm.comp (smooth_osc e s h.freq))))).add
      ((F.area_sm.comp (smooth_osc e s h.freq)).smul (contDiff_const (c := (unitVec e : R3))))

lemma profile_supp (h s) : Function.support (F.profile h s) ⊆ S := by
  refine Function.support_subset_iff'.mpr fun x he => ?_
  obtain ⟨hr, hv⟩ := F.outside s (mode e h.freq x) x he
  simp [profile, osc, Function.support_subset_iff'.mp d.a_supp x he, hr, hv]

lemma profile_eq (h : Scale) (s) (hs : |s| = h.step) (x) :
    h.val • (transp (fderiv ℝ (F.travel s h.freq) x) (d.a (F.travel s h.freq x)) -
       grad (F.gauge s h.freq) x) =
      F.profile h s x := by
  rw [F.expansion, smul_add, smul_smul, ← mul_assoc, h.area s hs, one_mul]
  rfl

lemma area_sub_rate (hs : ∀ i, |s i| ≤ (h i).step) (x : ι → R3) :
    Rate h 8 (fun i => F.area (osc e (s i) (h i).freq (x i)) - (1 / 2) * d.ψ (x i)) := by
  simpa only [area_init] using Rate.osc_sub e F.area_sm hs d.compact
    (fun _ _ _ hy => (F.outside _ _ _ hy).2) x

end Front

namespace Stencil
variable (d : Stencil e S)

/-- One half of the packet impulse. -/
def half (x : R3) : R3 := ((1 / 2) * d.ψ x) • unitVec e

lemma half_sm : ContDiff ℝ ∞ d.half :=
  (contDiff_const.mul d.ψ_smooth).smul contDiff_const

lemma half_supp : Function.support d.half ⊆ S :=
  fun _ hx => d.ψ_supp fun h => hx (by simp [half, h])

end Stencil

lemma Front.profile_sub_rate {d : Stencil e S} (F : Front d)
    (hs : ∀ i, |s i| ≤ (h i).step) (x : ι → R3) :
    Rate h 1 (fun i => F.profile (h i) (s i) (x i) - d.half (x i)) := by
  have ha := Rate.compact_supp (h := h) d.a_smooth.continuous d.compact d.a_supp x
  have hr := (Rate.step hs).smul (Rate.osc_supp e F.regular_sm.continuous hs d.compact
    (fun _ _ _ hy => (F.outside _ _ _ hy).1) x)
  have hv := (F.area_sub_rate hs x).smul (Rate.const _ (unitVec e : R3))
  refine (((Rate.scale h).smul (ha.add (hr.mono (by decide)))).add
    (hv.mono (by decide))).congr ?_
  intro i
  rw [profile, Stencil.half, add_sub_assoc, sub_smul]

end

end VorticityPreparation.ClosedMotion

end

end

end OAI.MathematicalPhysics.NavierStokes

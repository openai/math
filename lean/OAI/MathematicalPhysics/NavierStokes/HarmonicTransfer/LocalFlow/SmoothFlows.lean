module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Statement
public import OAI.Analysis.VectorCalculus.Identities
public import OAI.Analysis.Calculus.JetBounds.Derivative
import OAI.Analysis.NormEstimates.Triangle
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Smooth flows with localized curl and forcing

Basic setup for the proof of Paper II, Prescribed local flows.
We write Euler using total head and use a fixed spatial weight
to track energy and all required smallness in Sobolev norms.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LocalFlow

open Set Filter Metric
open scoped ContDiff Topology
open scoped FastNormed FastVector

section

abbrev Q := ℝ × R3
abbrev times : Set ℝ := Icc 0 1
abbrev slab : Set Q := times ×ˢ univ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Partial derivatives of space-time fields. -/

def dt (f : Q → E) (z : Q) : E := deriv (fun t ↦ f (t, z.2)) z.1

def gradX (f : Q → ℝ) (z : Q) : R3 := grad (fun x ↦ f (z.1, x)) z.2
def curlX (f : Q → R3) (z : Q) : R3 := curl (fun x ↦ f (z.1, x)) z.2
def divX (f : Q → R3) (z : Q) : ℝ := coordDivergence (fun x ↦ f (z.1, x)) z.2

/-- Smoothness on the slab including derivatives through the endpoints.
The field need not be smooth on a single larger slab. -/
def Smooth (f : Q → E) : Prop := ∀ z ∈ slab, ContDiffAt ℝ ∞ f z

/-- No curl or forcing, uniformly over our time interval. -/
def Vacuous (u g : Q → R3) (S : Set R3) : Prop :=
  ∀ z ∈ times ×ˢ S, curlX u z = 0 ∧ g z = 0

theorem Vacuous.subset {u g} {S T : Set R3} (h : Vacuous u g T) (hST : S ⊆ T) :
    Vacuous u g S :=
  fun z hz ↦ h z ⟨hz.1, hST hz.2⟩

/-- Smooth forced Euler flow in total-head formulation (`P` is pressure plus
half squared speed), with curl and forcing `g` supported in a fixed ball.
The velocity may include a uniform stream; decay and size constraints are
tracked separately (`Light`, `Tails`). -/
structure Flow where
  u : Q → R3
  P : Q → ℝ
  g : Q → R3
  smooth_u : Smooth u
  smooth_P : Smooth P
  smooth_g : Smooth g
  div : ∀ z ∈ slab, divX u z = 0
  momentum : ∀ z ∈ slab, dt u z + cross (curlX u z) (u z) + gradX P z = g z
  supp : ∃ R, Vacuous u g {x | R < ‖x‖}

def mass (r : ℝ) : ℝ := r ^ (7 / 4 : ℝ)

/-- An L² weight with decay slower than inverse square. -/
def weight (x : R3) : ℝ := (mass (1 + ‖x‖))⁻¹

/-- Space-time jets of order `k` with spatial decay. Here (and in the rest
of the argument) we're working to arbitrary fixed order, not trying to control
a full Gevrey class; we take jet parameter 2 for convenience with `Bog`. -/
def Light (k : ℕ) (f : Q → E) (A : ℝ) : Prop :=
  ∀ z ∈ slab, JetBoundAt k 2 1 f z (A * weight z.2)

/-- Decay to all orders. -/
def Tails (f : Q → E) : Prop := ∀ k, ∃ A, Light k f A

end

/-! ## Joint jets and first-order operators -/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f h : Q → E} {z : Q} {k : ℕ} {A : ℝ}

theorem Smooth.of_contDiff (hf : ContDiff ℝ ∞ f) : Smooth f :=
  fun _ _ ↦ hf.contDiffAt

theorem Smooth.diff (hf : Smooth f) (hz : z ∈ slab) : DifferentiableAt ℝ f z :=
  (hf z hz).differentiableAt (by simp)

theorem Smooth.space (hf : Smooth f) {t} (ht : t ∈ times) :
    ContDiff ℝ ∞ (fun x ↦ f (t, x)) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (hf (t, x) ⟨ht, trivial⟩).comp x (by fun_prop)

theorem Smooth.add (hf : Smooth f) (hh : Smooth h) :
    Smooth (fun z ↦ f z + h z) :=
  fun _ hz ↦ (hf _ hz).add (hh _ hz)

theorem Smooth.sub (hf : Smooth f) (hh : Smooth h) :
    Smooth (fun z ↦ f z - h z) :=
  fun _ hz ↦ (hf _ hz).sub (hh _ hz)

theorem Smooth.cross {u v : Q → R3} (hu : Smooth u) (hv : Smooth v) :
    Smooth (fun z ↦ cross (u z) (v z)) :=
  fun _ hz ↦ (contDiffAt_cross (hu _ hz)) (hv _ hz)

theorem Smooth.const (c : E) : Smooth (fun _ ↦ c) :=
  .of_contDiff contDiff_const

/-- Cost of a first-order operator passing from order `k+1` to `k`. -/
def tax (k : ℕ) : ℝ := 3 * (k + 1 : ℝ) ^ 2

theorem tax_pos (k : ℕ) : 0 < tax k := by unfold tax; positivity

/-- Common bound for the first-order operators we use (including `dt`). -/
def First (D : (Q → E) → Q → F) : Prop :=
  ∃ L : (Q →L[ℝ] E) →L[ℝ] F, ‖L‖ ≤ 3 ∧
    ∀ f z, DifferentiableAt ℝ f z → D f z = L (fderiv ℝ f z)

namespace First

variable {D : (Q → E) → Q → F} (hD : First D)
include hD

theorem contDiffAt (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (D f) z := by
  obtain ⟨L, -, hL⟩ := hD
  refine (L.contDiff.contDiffAt.comp z (hf.fderiv_right (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [(hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)]
    with w hw using hL _ _ (hw.differentiableAt (by simp))

theorem smooth (hf : Smooth f) : Smooth (D f) :=
  fun _ hz ↦ hD.contDiffAt (hf _ hz)

theorem jet (hf : JetBoundAt (k + 1) 2 1 f z A) :
    JetBoundAt k 2 1 (D f) z (tax k * A) := by
  obtain ⟨L, hb, hL⟩ := hD
  have hm := (hf.fderiv one_pos).map L
  norm_num at hm
  rw [tax, mul_assoc]
  apply (hm.weaken (mul_le_mul_of_nonneg_right hb
    (mul_nonneg (sq_nonneg _) hf.nonneg))).congr
  filter_upwards [hf.smooth.eventually (by simp)] with w hw using
    hL _ _ (hw.differentiableAt (by simp))

theorem add (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) :
    D (fun z ↦ f z + h z) z = D f z + D h z := by
  obtain ⟨L, -, hL⟩ := hD
  rw [hL (fun z ↦ f z + h z) _ (hf.add hh), hL _ _ hf, hL _ _ hh, fderiv_fun_add hf hh, map_add]

theorem sub (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) :
    D (fun z ↦ f z - h z) z = D f z - D h z := by
  obtain ⟨L, -, hL⟩ := hD
  rw [hL (fun z ↦ f z - h z) _ (hf.sub hh), hL _ _ hf, hL _ _ hh,
    fderiv_fun_sub hf hh, map_sub]

theorem const (c : E) (z : Q) : D (fun _ ↦ c) z = 0 := by
  obtain ⟨L, -, hL⟩ := hD
  simp [hL _ _ (differentiableAt_const c)]

end First

theorem first_dt : First (dt (E := E)) := by
  refine ⟨ContinuousLinearMap.apply ℝ E (1, 0),
    (norm_clm_apply_le ..).trans (by norm_num [Prod.norm_def]), fun f z hf ↦ ?_⟩
  exact fderiv_left_eq (f := fun t x ↦ f (t, x)) (p := z.1) (x := z.2) hf 1

def opX (D : (R3 → E) → R3 → F) (f : Q → E) (z : Q) : F :=
  D (fun x ↦ f (z.1, x)) z.2

theorem first_opX {D : (R3 → E) → R3 → F} {B : Fin 3 → E →L[ℝ] F}
    (hD : IsDiffOp D B) : First (opX D) := by
  refine ⟨diffCLMRight ℝ B, ?_, fun f z ↦ hD.clm_right (f := fun t x ↦ f (t, x))⟩
  simpa using hD.norm_diffCLMRight ℝ

theorem first_grad : First gradX := first_opX grad_op
theorem first_div : First divX := first_opX coordDivergence_op
theorem first_curl : First curlX := first_opX curl_op

theorem grad_dt {p} (hp : Smooth p) (hz : z ∈ slab) :
    gradX (dt p) z = dt (gradX p) z := by
  have h := hasDerivAt_fderiv (f := fun t x ↦ p (t, x)) (g := fun x ↦ dt p (z.1, x))
    ((hp _ hz).of_le (by decide))
    (Eventually.of_forall fun y ↦
      ((hp.diff (z := (z.1, y)) ⟨hz.1, trivial⟩).comp z.1 (by fun_prop)).hasDerivAt)
  unfold gradX dt
  simp_rw [grad_op.clm_eq]
  exact ((diffCLM _).hasFDerivAt.comp_hasDerivAt z.1 h).deriv.symm

/- Equality on the slab lets us transfer jet bounds through the endpoints. -/

theorem unique_slab : UniqueDiffOn ℝ slab :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

theorem jet_transfer {σ r : ℝ} (hz : z ∈ slab)
    (hf : JetBoundAt k σ r f z A) (hh : ContDiffAt ℝ ∞ h z)
    (he : h =ᶠ[𝓝[slab] z] f) :
    JetBoundAt k σ r h z A := by
  refine ⟨hh.of_le (nat_le_infty _), le_trans (le_of_eq ?_) hf.le⟩
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv unique_slab (hh.of_le (nat_le_infty _)) hz,
    he.iteratedFDerivWithin_eq (he.self_of_nhdsWithin hz),
    iteratedFDerivWithin_eq_iteratedFDeriv unique_slab
      (hf.smooth.of_le (by exact_mod_cast hi')) hz]

theorem near_slab {p : Q → Prop} {S : Set R3} (hS : S ∈ 𝓝 z.2)
    (hp : ∀ y ∈ times ×ˢ S, p y) : ∀ᶠ y in 𝓝[slab] z, p y := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt hS)] with y h₁ h₂ using hp y ⟨h₁.1, h₂⟩

theorem jet_zero (hf : Smooth f) {S : Set R3} (hz : z ∈ slab) (hS : S ∈ 𝓝 z.2)
    (h : ∀ y ∈ times ×ˢ S, f y = 0) :
    JetBoundAt k 2 1 f z 0 :=
  jet_transfer hz .zero (hf _ hz) (near_slab hS h)

end

/-! ## Jets with spatial decay -/

section

theorem mass_pos {r} (hr : 0 < r) : 0 < mass r := Real.rpow_pos_of_pos hr _

theorem weight_pos (x : R3) : 0 < weight x := by unfold weight mass; positivity

theorem weight_le (x : R3) : weight x ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_rpow (by simp) (by norm_num))

theorem local_weight {x : R3} {R : ℝ} (h : ‖x‖ ≤ R) :
    1 ≤ mass (1 + R) * weight x := by
  unfold weight mass
  rw [← div_eq_mul_inv, one_le_div (by positivity)]
  gcongr

theorem weight_weak (x : R3) (A : ℝ) :
    A / (1 + ‖x‖) ^ 2 ≤ |A| * weight x := by
  unfold weight mass
  rw [← div_eq_mul_inv, ← Real.rpow_two]
  exact div_le_div₀ (abs_nonneg _) (le_abs_self _) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (by simp) (by norm_num))

theorem shift_weight {x y : R3} {R : ℝ} (hr : 0 ≤ R)
    (h : 1 + ‖x‖ ≤ R * (1 + ‖y‖)) :
    weight y ≤ mass R * weight x := by
  have hm : mass (1 + ‖x‖) ≤ mass R * mass (1 + ‖y‖) := by
    unfold mass
    rw [← Real.mul_rpow hr (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h (by norm_num)
  unfold mass at hm
  unfold weight mass
  field_simp
  exact hm.trans_eq (mul_comm ..)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem jet_compact {f : E → F} {S : Set E} (hS : IsCompact S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ∃ A, 0 < A ∧ JetBoundOn k 2 1 f S A := by
  obtain ⟨A, hA⟩ := bcOn_of_compact hS (fun x hx ↦ (hf x hx).of_le (nat_le_infty k))
  exact ⟨max A 1, by positivity,
    (hA.weaken (le_max_left ..)).mono le_rfl (by norm_num) le_rfl⟩

variable {f h : Q → E} {k l : ℕ} {A B : ℝ}

namespace Light

theorem weaken (hf : Light k f A) (h : A ≤ B) : Light k f B :=
  fun _ hz ↦ (hf _ hz).weaken (mul_le_mul_of_nonneg_right h (weight_pos _).le)

theorem order (hf : Light k f A) (h : l ≤ k) : Light l f A :=
  fun _ hz ↦ (hf _ hz).order h

theorem add (hf : Light k f A) (hh : Light k h B) :
    Light k (fun z ↦ f z + h z) (A + B) := by
  intro z hz
  rw [add_mul]
  exact (hf z hz).add (hh z hz)

theorem nonneg (hf : Light k f A) : 0 ≤ A :=
  nonneg_of_mul_nonneg_left (hf (0, 0) ⟨left_mem_Icc.mpr zero_le_one, trivial⟩).nonneg
    (weight_pos _)

theorem jetOn (hf : Light k f A) : JetBoundOn k 2 1 f slab A :=
  fun _ hz ↦ (hf _ hz).weaken (mul_le_of_le_one_right hf.nonneg (weight_le _))

theorem of_support {K : Set R3} (hK : IsClosed K) {R : ℝ} (hr : 0 ≤ R)
    (hb : ∀ x ∈ K, ‖x‖ ≤ R)
    (hf : Smooth f) (hs : ∀ z ∈ times ×ˢ Kᶜ, f z = 0)
    (ha : 0 ≤ A) (h : JetBoundOn k 2 1 f (times ×ˢ K) A) :
    Light k f (A * mass (1 + R)) := by
  intro z hz
  by_cases hx : z.2 ∈ K
  · rw [mul_assoc]
    exact (h z ⟨hz.1, hx⟩).weaken (le_mul_of_one_le_right ha (local_weight (hb _ hx)))
  · have := mass_pos (by linarith : 0 < 1 + R)
    exact (jet_zero hf hz (hK.isOpen_compl.mem_nhds hx) hs).weaken
      (mul_nonneg (by positivity) (weight_pos _).le)

theorem of_ball {R : ℝ} (hr : 0 ≤ R)
    (hf : Smooth f) (hs : ∀ z ∈ slab, R < ‖z.2‖ → f z = 0)
    (h : JetBoundOn k 2 1 f (times ×ˢ closedBall 0 R) A) :
    Light k f (A * mass (1 + R)) :=
  of_support isClosed_closedBall hr (fun _ ↦ mem_closedBall_zero_iff.mp) hf
    (fun z hz ↦ hs z ⟨hz.1, trivial⟩ (by simpa using hz.2))
    (h (0, 0) ⟨by simp [times], by simpa⟩).nonneg h

end Light

theorem Tails.bound (hf : Tails f) (k : ℕ) : ∃ A, 0 < A ∧ Light k f A := by
  obtain ⟨A, hA⟩ := hf k
  exact ⟨max A 1, by positivity, hA.weaken (le_max_left ..)⟩

theorem Tails.add (hf : Tails f) (hh : Tails h) :
    Tails (fun z ↦ f z + h z) := by
  intro k
  obtain ⟨A, hA⟩ := hf k
  obtain ⟨B, hB⟩ := hh k
  exact ⟨_, hA.add hB⟩

theorem Tails.of_support {K : Set R3} (hK : IsCompact K)
    (hf : Smooth f) (hs : ∀ z ∈ times ×ˢ Kᶜ, f z = 0) :
    Tails f := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  intro k
  obtain ⟨A, ha, h⟩ := jet_compact (isCompact_Icc.prod hK)
    (fun z hz ↦ hf z ⟨hz.1, trivial⟩) k
  exact ⟨_, Light.of_support hK.isClosed (le_max_left 0 R)
    (fun x hx ↦ (hR x hx).trans (le_max_right ..)) hf hs ha.le h⟩

end

/-! ## Superposition -/

namespace Flow

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {z : Q}
variable (B C : Flow) (v : R3)

def mergedU (z : Q) : R3 := B.u z - v + C.u z

/-- Increment of forcing: pay two interactions as in (balls:cross). -/
def increment (z : Q) : R3 :=
  C.g z + cross (curlX B.u z) (C.u z - v) + cross (curlX C.u z) (B.u z - v)

theorem smooth_increment : Smooth (B.increment C v) :=
  (C.smooth_g.add ((first_curl.smooth B.smooth_u).cross (C.smooth_u.sub (.const v)))).add
    ((first_curl.smooth C.smooth_u).cross (B.smooth_u.sub (.const v)))

private theorem merged_op {D : (Q → R3) → Q → F} (hD : First D) (hz : z ∈ slab) :
    D (B.mergedU C v) z = D B.u z + D C.u z := by
  exact (hD.add ((B.smooth_u.sub (.const v)).diff hz)
    (C.smooth_u.diff hz)).trans (by
      rw [hD.sub (B.smooth_u.diff hz) (differentiableAt_const _), hD.const, sub_zero])

theorem merged_vac {S} (h : Vacuous B.u B.g S) (hc : Vacuous C.u C.g S) :
    Vacuous (B.mergedU C v) (fun z ↦ B.g z + B.increment C v z) S := by
  intro z hz
  rw [merged_op _ _ _ first_curl ⟨hz.1, trivial⟩]
  simp [increment, (h _ hz).1, (h _ hz).2, (hc _ hz).1, (hc _ hz).2]

/-- Superposition, subtracting a common stream. -/
def merge : Flow where
  u := B.mergedU C v
  P z := B.P z + C.P z
  g z := B.g z + B.increment C v z
  smooth_u := (B.smooth_u.sub (.const v)).add C.smooth_u
  smooth_P := B.smooth_P.add C.smooth_P
  smooth_g := B.smooth_g.add (B.smooth_increment C v)
  div z hz := by rw [merged_op _ _ _ first_div hz, B.div _ hz, C.div _ hz, zero_add]
  momentum z hz := by
    rw [merged_op _ _ _ first_dt hz, merged_op _ _ _ first_curl hz, mergedU, increment,
      first_grad.add (B.smooth_P.diff hz) (C.smooth_P.diff hz),
      ← B.momentum _ hz, ← C.momentum _ hz]
    simp only [cross_add_left, cross_add_right, cross_sub_right]
    abel
  supp := by
    obtain ⟨R, h⟩ := B.supp
    obtain ⟨S, hc⟩ := C.supp
    exact ⟨max R S, B.merged_vac C v
      (h.subset fun _ hx ↦ lt_of_le_of_lt (le_max_left R S) hx)
      (hc.subset fun _ hx ↦ lt_of_le_of_lt (le_max_right R S) hx)⟩

end Flow

/-! ## From weighted jets to Sobolev norms -/

section

/-- Kinetic energy per unit mass. -/
def KE (u : Q → R3) (z : Q) : ℝ := dot (u z) (u z) / 2

theorem Smooth.ke {u} (hu : Smooth u) : Smooth (KE u) :=
  fun _ hz ↦ (contDiffAt_dot (hu _ hz) (hu _ hz)).div_const _

theorem adv_energy {u : Q → R3} (hu : Smooth u) {t} (ht : t ∈ times) (x : R3) :
    advect (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x =
      cross (curlX u (t, x)) (u (t, x)) + gradX (KE u) (t, x) :=
  advect_self ((hu.space ht).differentiable (by simp) x)

theorem Flow.solution (B : Flow) :
    SmoothFlow (fun t x ↦ B.u (t, x)) (fun t x ↦ B.P (t, x) - KE B.u (t, x))
      (fun t x ↦ B.g (t, x)) times where
  u_smooth _ ht _ := B.smooth_u _ ⟨ht, trivial⟩
  p_smooth _ ht _ := B.smooth_P.sub B.smooth_u.ke _ ⟨ht, trivial⟩
  f_smooth _ ht _ := B.smooth_g _ ⟨ht, trivial⟩
  div t ht x := B.div (t, x) ⟨ht, trivial⟩
  momentum t ht x := by
    have hz : (t, x) ∈ slab := ⟨ht, trivial⟩
    change dt B.u (t, x) + _ + gradX (fun z ↦ B.P z - KE B.u z) (t, x) = _
    rw [adv_energy B.smooth_u ht, first_grad.sub
      (B.smooth_P.diff hz) (B.smooth_u.ke.diff hz), ← B.momentum _ hz]
    abel

variable {f : Q → R3}

theorem Tails.energy (hf : Tails f) : FiniteEnergy (fun t x ↦ f (t, x)) times := by
  obtain ⟨A, h⟩ := hf 0
  exact .of_decay (C := A) (s := 7 / 4) (by norm_num) fun t ht x ↦
    (h (t, x) ⟨ht, trivial⟩).norm_le.trans_eq (div_eq_mul_inv ..).symm

private def mixed (l : List (Fin 3)) (j : ℕ) (f : Q → R3) (z : Q) : R3 :=
  iteratedPartialDeriv l (fun x ↦ iteratedDeriv j (fun t ↦ f (t, x)) z.1) z.2

private theorem mixed_bound {N : ℕ} {z : Q} {A : ℝ} (hf : JetBoundAt N 2 1 f z A)
    (l : List (Fin 3)) (j : ℕ) {k : ℕ} (hk : l.length + j + k ≤ N) :
    JetBoundAt k 2 1 (mixed l j f) z (tax N ^ (l.length + j) * A) := by
  have step {D : (Q → R3) → Q → R3} (hD : First D)
      {k} (hk : k ≤ N) {g m} (hg : JetBoundAt (k + 1) 2 1 g z (tax N ^ m * A)) :
      JetBoundAt k 2 1 (D g) z (tax N ^ (m + 1) * A) := by
    rw [pow_succ', mul_assoc]
    exact (hD.jet hg).weaken (mul_le_mul_of_nonneg_right
      (by unfold tax; gcongr) hg.nonneg)
  induction l generalizing k with
  | nil =>
    induction j generalizing k with
    | zero =>
      rw [show mixed [] 0 f = f by funext; simp [mixed]]
      simpa using hf.order (by simpa using hk)
    | succ j ih =>
      rw [show mixed [] (j + 1) f = dt (mixed [] j f) by
        funext; simp [mixed, dt, iteratedDeriv_succ]]
      exact step first_dt (by omega) (ih (by omega))
  | cons i l ih =>
    rw [List.length_cons] at hk ⊢
    rw [add_right_comm _ 1 j]
    exact step (first_opX (partialDeriv_op ℝ i)) (by omega) (ih (by omega))

open _root_.MeasureTheory

/-- Mixed norm as in the statement. -/
def forceNorm (k : ℕ) (f : Q → R3) : ENNReal :=
  ⨆ t ∈ times, ⨆ j ≤ k, hNorm k (fun x ↦ iteratedDeriv j (fun s ↦ f (s, x)) t)

/-- It suffices to find flows with arbitrarily small force in `Light` at fixed
(high enough) order. -/
theorem small_forceNorm (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f, Light (2 * k) f δ → forceNorm k f < ENNReal.ofReal ε := by
  obtain ⟨B, hB, h⟩ := eLpNorm_of_decay (s := 7 / 4) (by norm_num)
  let T := tax (2 * k) ^ (2 * k)
  have ht : 0 ≤ T := pow_nonneg (tax_pos _).le _
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε
    (∑ n ∈ Finset.range (k + 1), ∑ _ : Fin n → Fin 3, T * B)
  refine ⟨δ, hδ, fun f hf ↦ lt_of_le_of_lt ?_
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hδε)⟩
  refine iSup_le fun t ↦ iSup_le fun ht' ↦ iSup_le fun j ↦ iSup_le fun hj ↦ ?_
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  refine Finset.sum_le_sum fun is _ ↦ ?_
  rw [mul_right_comm]
  apply h
  intro x
  have hk : (List.ofFn is).length + j ≤ 2 * k := by
    rw [List.length_ofFn]
    rw [Finset.mem_range] at hn
    omega
  have hz := hf (t, x) ⟨ht', trivial⟩
  refine (mixed_bound (k := 0) hz _ _ hk).norm_le.trans ?_
  rw [div_eq_mul_inv, mul_assoc T]
  have ht1 : 1 ≤ tax (2 * k) :=
    one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by simp))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht1 hk) hz.nonneg

end

end HarmonicTransfer.LocalFlow

end

end OAI.MathematicalPhysics.NavierStokes

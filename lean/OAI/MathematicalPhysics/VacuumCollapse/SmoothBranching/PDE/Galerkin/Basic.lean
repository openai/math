module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevFourier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymEnergy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Energy algebra

For a fixed positive definite symmetrizer, its L² pairing, orthogonality of the Fourier
projection, and the crucial integration by parts estimate. Then define higher energies on trigonometric
polynomials and their recursion, including testing an arbitrary field by first projecting it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Galerkin

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ContDiff

local notation "X" => Fin 3 → ℝ

abbrev Bil (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : Bil E} {u v w : X → E}

lemma coercivity [FiniteDimensional ℝ E] (hB : IsEnergy B) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, ‖x‖ ^ 2 ≤ c * B x x := by
  have pos (x : E) (hx : x ∈ sphere 0 1) : 0 < B x x := by
    refine hB.2 x ?_
    rintro rfl
    simpa using (mem_sphere_zero_iff_norm.mp hx)
  obtain ⟨a, ha, low⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le'
    (B.continuous.clm_apply continuous_id).continuousOn pos
  refine ⟨a⁻¹, inv_pos.mpr ha, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h)]
    exact inv_mul_cancel₀ h.ne'
  have eq : ‖x‖ • y = x := smul_inv_smul₀ h.ne' _
  rw [le_inv_mul_iff₀ ha, mul_comm]
  calc
    _ ≤ ‖x‖ ^ 2 * B y y := mul_le_mul_of_nonneg_left (low y hy) (sq_nonneg _)
    _ = B (‖x‖ • y) (‖x‖ • y) := by
      simp only [map_smul, smul_apply, smul_eq_mul, sq, mul_assoc]
    _ = _ := by rw [eq]

def pair (B : Bil E) (u v : X → E) : ℝ :=
  ∫ x, B (u x) (v x) ∂vol

lemma pair_integrable (hu : Continuous u) (hv : Continuous v) :
    Integrable (fun x ↦ B (u x) (v x)) vol :=
  integrable_vol ((B.continuous.comp hu).clm_apply hv)

lemma pair_symm (hB : IsEnergy B) (u v : X → E) : pair B u v = pair B v u :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ hB.1 _ _)

lemma pair_nonneg (hB : IsEnergy B) (u : X → E) : 0 ≤ pair B u u :=
  integral_nonneg fun _ ↦ hB.nonneg _

lemma pair_add (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    pair B u (v + w) = pair B u v + pair B u w := by
  simp only [pair, Pi.add_apply, map_add]
  exact integral_add (pair_integrable hu hv) (pair_integrable hu hw)

lemma pair_smul (u v : X → E) (r : ℝ) : pair B u (r • v) = r * pair B u v := by
  simp only [pair, Pi.smul_apply, map_smul, smul_eq_mul, integral_const_mul]

lemma pair_sum {ι : Type} (hu : Continuous u) {g : ι → X → E} (hg : ∀ i, Continuous (g i))
    (S : Finset ι) :
    pair B u (fun x ↦ ∑ i ∈ S, g i x) = ∑ i ∈ S, pair B u (g i) := by
  simp only [pair, map_sum]
  exact integral_finsetSum _ fun i _ ↦ pair_integrable hu (hg i)

lemma pair_truncate [CompleteSpace E] (hB : IsEnergy B)
    (hu : Continuous u) (hv : Continuous v) (N : ℕ) :
    pair B u (truncate N v) = pair B (truncate N u) v := by
  have one {p : X → E} (hp : Continuous p) {φ : X → ℝ} (hc : Continuous φ) (z : E) :
      pair B p (fun x ↦ φ x • z) = B z (∫ x, φ x • p x ∂vol) := by
    refine Eq.trans ?_ ((B z).integral_comp_comm (integrable_vol (hc.smul hp)))
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change B (p x) (φ x • z) = B z (φ x • p x)
    rw [map_smul, map_smul, hB.1]
  rw [pair_symm hB _ v]
  unfold truncate
  rw [pair_sum hu (fun n ↦ (contDiff_modePart n v).continuous),
      pair_sum hv (fun n ↦ (contDiff_modePart n u).continuous)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have cr := Complex.continuous_re.comp (continuous_mode n)
  have ci := Complex.continuous_im.comp (continuous_mode n)
  have expand {p q : X → E} (hp : Continuous p) :
      pair B p (modePart n q) = _ :=
    (pair_add hp (cr.smul continuous_const) (ci.smul continuous_const)).trans
      (congrArg₂ (· + ·) (one hp cr _) (one hp ci _))
  rw [expand hu, expand hv]
  exact congrArg₂ (· + ·) (hB.1 _ _) (hB.1 _ _)

lemma cpd (h : ContDiff ℝ 1 u) (i : Fin 3) : Continuous (pd i u) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma prod_rule {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : X → E →L[ℝ] G}
    (hf : ContDiff ℝ 1 F) (hu : ContDiff ℝ 1 u) (i : Fin 3) (x : X) :
    pd i (fun y ↦ F y (u y)) x = F x (pd i u x) + pd i F x (u x) := by
  rw [pd, fderiv_clm_apply (hf.differentiable one_ne_zero x) (hu.differentiable one_ne_zero x)]
  rfl

lemma pair_parts (pu : IsPeriodic u) (hu : ContDiff ℝ 1 u)
    (pv : IsPeriodic v) (hv : ContDiff ℝ 1 v) (i : Fin 3) :
    pair B u (pd i v) + pair B (pd i u) v = 0 := by
  have pf : IsPeriodic (fun x ↦ (B ∘ u) x (v x)) := by
    intro x n; simp only [Function.comp_apply, pu x n, pv x n]
  have hf := B.contDiff.comp hu
  rw [pair, pair, ← integral_add (pair_integrable hu.continuous (cpd hv i))
    (pair_integrable (cpd hu i) hv.continuous)]
  refine Eq.trans ?_ (integral_fderiv pf (hf.clm_apply hv) (Pi.single i 1))
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  symm
  refine (prod_rule hf hv i x).trans (congrArg₂ (· + ·) rfl ?_)
  rw [pd, fderiv_comp x B.differentiableAt (hu.differentiable one_ne_zero x), B.fderiv]
  rfl

/-! ## Transport cancellation -/

variable {A : X → E →L[ℝ] E}

lemma transport_cancel (hB : IsEnergy B)
    (pu : IsPeriodic u) (hu : ContDiff ℝ 1 u)
    (pa : IsPeriodic A) (ha : ContDiff ℝ 1 A)
    (sym : ∀ x, IsSym B (A x)) (i : Fin 3) :
    2 * pair B u (fun x ↦ A x (pd i u x)) =
      -pair B u (fun x ↦ pd i A x (u x)) := by
  let v := fun x ↦ A x (u x)
  have pv : IsPeriodic v := by intro x n; simp only [v, pa x n, pu x n]
  have p := pair_parts (B := B) pu hu pv (ha.clm_apply hu) i
  have decomp : pd i v = (fun x ↦ A x (pd i u x)) + (fun x ↦ pd i A x (u x)) :=
    funext (prod_rule ha hu i)
  have swap : pair B (pd i u) v = pair B u (fun x ↦ A x (pd i u x)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hB.1 ..).trans (sym x _ _))
  rw [swap, decomp, pair_add hu.continuous (ha.continuous.clm_apply (cpd hu i))
    ((cpd ha i).clm_apply hu.continuous)] at p
  linarith only [p]

-- Avoid re-synthesizing the operator norm instances at each use.

def size (B : Bil E) : ℝ := ‖B‖

lemma size_nonneg (B : Bil E) : 0 ≤ size B := norm_nonneg B

lemma size_bound (B : Bil E) (x y : E) :
    ‖B x y‖ ≤ size B * ‖x‖ * ‖y‖ := B.le_opNorm₂ _ _

variable {c K : ℝ}

/-- Lower-order term, measured on the cube only (for uniqueness). -/
lemma lower_term (co : ∀ z, ‖z‖ ^ 2 ≤ c * B z z)
    (hu : Continuous u) (hK : 0 ≤ K)
    (bd : ∀ x ∈ cube, ‖v x‖ ≤ K * ‖u x‖) :
    |pair B u v| ≤ (size B * K * c) * pair B u u := by
  have hsize := size_nonneg B
  have ae : ∀ᵐ x ∂vol, x ∈ cube :=
    ae_restrict_mem isCompact_cube.measurableSet
  rw [pair, pair, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((pair_integrable hu hu).const_mul _)
  filter_upwards [ae] with x hx
  calc
    _ ≤ size B * ‖u x‖ * ‖v x‖ := size_bound B _ _
    _ ≤ size B * ‖u x‖ * (K * ‖u x‖) := mul_le_mul_of_nonneg_left (bd _ hx) (by positivity)
    _ = size B * K * ‖u x‖ ^ 2 := by ring
    _ ≤ _ := by
      rw [mul_assoc _ c]
      exact mul_le_mul_of_nonneg_left (co _) (by positivity)

lemma transport_bound (hB : IsEnergy B) (co : ∀ z, ‖z‖ ^ 2 ≤ c * B z z)
    (pu : IsPeriodic u) (hu : ContDiff ℝ 1 u)
    (pa : IsPeriodic A) (ha : ContDiff ℝ 1 A)
    (sym : ∀ x, IsSym B (A x))
    {i : Fin 3} (hK : 0 ≤ K) (bd : ∀ x ∈ cube, ‖pd i A x‖ ≤ K) :
    |pair B u (fun x ↦ A x (pd i u x))| ≤ (size B * K * c) * pair B u u := by
  calc
    _ ≤ |2 * pair B u (fun x ↦ A x (pd i u x))| := by
      rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      rw [transport_cancel hB pu hu pa ha sym, abs_neg]
      exact lower_term co hu.continuous hK fun x hx ↦ (pd i A x).le_of_opNorm_le (bd _ hx) _

/-! ## Comparison to order zero -/

lemma pair_control (co : ∀ z, ‖z‖ ^ 2 ≤ c * B z z)
    (pu : IsPeriodic u) (hu : Continuous u) {r : ℝ} (hr : 0 ≤ r)
    (h : c * pair B u u ≤ r ^ 2) : HBall 0 u r := by
  refine HBall.of_integral_norm_sq_le pu hu hr (le_trans ?_ h)
  rw [pair, ← integral_const_mul]
  exact integral_mono (integrable_vol (hu.norm.pow 2)) ((pair_integrable hu hu).const_mul _)
    (fun _ ↦ co _)

lemma pair_bound [FiniteDimensional ℝ E] (B : Bil E) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ {r : ℝ} {u v : X → E}, HBall 0 u r → HBall 0 v r →
      |pair B u v| ≤ d * r ^ 2 := by
  have hsize := size_nonneg B
  obtain ⟨c, -, hc⟩ := HBall.exists_bound_integral_norm_sq (E := E)
  refine ⟨size B * (c ^ 2 + c ^ 2), by positivity, fun {r u v} hu hv ↦ ?_⟩
  have iu : Integrable (fun x ↦ ‖u x‖ ^ 2) vol := integrable_vol (hu.continuous.norm.pow 2)
  have iv : Integrable (fun x ↦ ‖v x‖ ^ 2) vol := integrable_vol (hv.continuous.norm.pow 2)
  calc
    _ ≤ ∫ x, size B * (‖u x‖ ^ 2 + ‖v x‖ ^ 2) ∂vol := by
      rw [pair, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((iu.add iv).const_mul _)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      refine (size_bound B _ _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hsize
      change ‖u x‖ * ‖v x‖ ≤ ‖u x‖ ^ 2 + ‖v x‖ ^ 2
      linarith only [sq_nonneg (‖u x‖ - ‖v x‖), sq_nonneg ‖u x‖, sq_nonneg ‖v x‖]
    _ ≤ size B * ((c * r) ^ 2 + (c * r) ^ 2) := by
      rw [integral_const_mul, integral_add iu iv]
      exact mul_le_mul_of_nonneg_left (add_le_add (hc hu) (hc hv)) hsize
    _ = _ := by ring

/-! ## Trigonometric polynomials -/

variable {N : ℕ}

def Poly (N : ℕ) (u : X → E) : Prop := truncate N u = u

namespace Poly

lemma smooth (h : Poly N u) : ContDiff ℝ ∞ u := h ▸ contDiff_truncate N u

lemma cd (h : Poly N u) : ContDiff ℝ 1 u := h.smooth.of_le (by simp)

lemma cont (h : Poly N u) : Continuous u := h.cd.continuous

lemma per (h : Poly N u) : IsPeriodic u := h ▸ isPeriodic_truncate N u

lemma proj [CompleteSpace E] (N : ℕ) (hu : Continuous u) : Poly N (truncate N u) := by
  rw [Poly, truncate_truncate hu, min_self]

lemma partial_deriv [CompleteSpace E] (h : Poly N u) (i : Fin 3) : Poly N (pd i u) := by
  have e : truncate N (pd i u) = pd i (truncate N u) :=
    funext (truncate_fderiv h.per h.cd N i)
  rwa [show truncate N u = u from h] at e

lemma add (hu : Poly N u) (hv : Poly N v) : Poly N (u + v) :=
  (funext (truncate_add hu.cont hv.cont N)).trans
    (congrArg₂ (· + ·) hu hv)

lemma smul (hu : Poly N u) (r : ℝ) : Poly N (r • u) :=
  (funext (truncate_smul u r N)).trans (congrArg (r • ·) hu)

end Poly

/-! ## Integer order energy -/

/-- Defined by recursion so each step uses only one ordinary product rule. -/
def energy (B : Bil E) : ℕ → (X → E) → (X → E) → ℝ
  | 0, u, v => pair B u v
  | m + 1, u, v => energy B m u v + ∑ i : Fin 3, energy B m (pd i u) (pd i v)

lemma energy_symm (hB : IsEnergy B) (m : ℕ) (u v : X → E) :
    energy B m u v = energy B m v u := by
  induction m generalizing u v with
  | zero => rw [energy, energy, pair_symm hB]
  | succ m ih =>
    rw [energy, energy]
    exact congrArg₂ (· + ·) (ih u v) (Finset.sum_congr rfl fun _ _ ↦ ih ..)

lemma energy_nonneg (hB : IsEnergy B) (m : ℕ) (u : X → E) :
    0 ≤ energy B m u u := by
  induction m generalizing u with
  | zero => rw [energy]; exact pair_nonneg hB _
  | succ m ih => rw [energy]; exact add_nonneg (ih _) (Finset.sum_nonneg fun _ _ ↦ ih _)

variable [CompleteSpace E]

lemma energy_add (hu : Poly N u) (hv : Poly N v) (hw : Poly N w) (m : ℕ) :
    energy B m u (v + w) = energy B m u v + energy B m u w := by
  induction m generalizing u v w with
  | zero => rw [energy, energy, energy]; exact pair_add hu.cont hv.cont hw.cont
  | succ m ih =>
    rw [energy, energy, energy]
    rw [add_add_add_comm (energy B m u v), ih hu hv hw, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) rfl ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ih (hu.partial_deriv i) (hv.partial_deriv i) (hw.partial_deriv i)]
    refine congrArg (energy B m (pd i u)) ?_
    funext x
    rw [pd, fderiv_add (hv.cd.differentiable one_ne_zero x) (hw.cd.differentiable one_ne_zero x)]
    rfl

lemma energy_smul (hu : Poly N u) (hv : Poly N v) (r : ℝ) (m : ℕ) :
    energy B m u (r • v) = r * energy B m u v := by
  induction m generalizing u v with
  | zero => rw [energy, energy]; exact pair_smul ..
  | succ m ih =>
    rw [energy, energy, mul_add, ih hu hv, Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ih (hu.partial_deriv i) (hv.partial_deriv i)]
    refine congrArg (energy B m (pd i u)) ?_
    funext x
    rw [pd, fderiv_const_smul (hv.cd.differentiable one_ne_zero x)]
    rfl

lemma energy_step (hB : IsEnergy B) (hu : Poly N u) (hv : Poly N v) (r : ℝ) (m : ℕ) :
    energy B m (u + r • v) (u + r • v) =
      energy B m u u + 2 * r * energy B m u v + r ^ 2 * energy B m v v := by
  have hs := hv.smul r
  have hp := hu.add hs
  rw [energy_add hp hu hs, energy_smul hp hv,
    energy_symm hB _ _ u, energy_symm hB _ _ v,
    energy_add hu hu hs, energy_add hv hu hs,
    energy_smul hu hv, energy_smul hv hv, energy_symm hB _ v u]
  ring

/-! ## Testing a rough field against the energy -/

def test (B : Bil E) (N m : ℕ) (u v : X → E) : ℝ :=
  energy B m u (truncate N v)

variable {m : ℕ}

lemma test_add (hu : Poly N u) (hv : Continuous v) (hw : Continuous w) :
    test B N m u (v + w) = test B N m u v + test B N m u w := by
  have e : truncate N (v + w) = truncate N v + truncate N w := funext (truncate_add hv hw N)
  rw [test, e, energy_add hu (Poly.proj N hv) (Poly.proj N hw)]
  rfl

lemma test_sum {ι : Type} {g : ι → X → E} (hu : Poly N u) (hg : ∀ i, Continuous (g i))
    (S : Finset ι) :
    test B N m u (fun x ↦ ∑ i ∈ S, g i x) = ∑ i ∈ S, test B N m u (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := test_add (B := B) (m := m) hu continuous_zero continuous_zero
    change test B N m u 0 = 0
    simpa using h.symm
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi, ← ih]
    exact test_add hu (hg i) (continuous_finsetSum S fun j _ ↦ hg j)

lemma test_zero_order (hB : IsEnergy B) (hu : Poly N u) (hv : Continuous v) :
    test B N 0 u v = pair B u v := by
  rw [test, energy, pair_truncate hB hu.cont hv, show truncate N u = u from hu]

lemma test_succ (pv : IsPeriodic v) (hv : ContDiff ℝ 1 v) :
    test B N (m + 1) u v = test B N m u v + ∑ i, test B N m (pd i u) (pd i v) := by
  unfold test
  rw [energy]
  refine congrArg₂ (· + ·) rfl ?_
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg _ (funext (truncate_fderiv pv hv N i)).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Galerkin

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Singular-value parameters and balance reduction

For invertible complex matrices. Log singular values. No ordering or
uniqueness needed: we minimize directly on the parameter space.

Also the key trace inequality and reduction lemma `Balanced.reduces`.
The trace of each imbalance compressed to a common invariant subspace
is nonnegative. Balance makes the sum of these traces zero. Equality
for each term forces the subspace to be invariant under each adjoint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit

open Matrix

variable {m n : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

abbrev Mat (n : Type) := Matrix n n ℂ

abbrev Uni (n : Type) [Fintype n] [DecidableEq n] := unitaryGroup n ℂ

abbrev SVD (n : Type) [Fintype n] [DecidableEq n] :=
  Uni n × Uni n × (n → ℝ)

lemma ulinv (U : Uni n) : U.valᴴ * U.val = 1 := U.prop.1
lemma urinv (U : Uni n) : U.val * U.valᴴ = 1 := U.prop.2

lemma uleft (U : Uni n) {k : Type} (X : Matrix n k ℂ) :
    U.valᴴ * (U.val * X) = X := by rw [← Matrix.mul_assoc, ulinv, Matrix.one_mul]

lemma uright (U : Uni n) {k : Type} (X : Matrix n k ℂ) :
    U.val * (U.valᴴ * X) = X := by rw [← Matrix.mul_assoc, urinv, Matrix.one_mul]

def D (f : n → ℝ) : Mat n := diagonal fun i => f i

omit [Fintype n] in
lemma D_adj (f : n → ℝ) : (D f)ᴴ = D f := by
  ext i j
  by_cases h : i = j
  · subst i; simp [D]
  · simp [D, h, Ne.symm h]

lemma D_mul (f g : n → ℝ) : D f * D g = D (fun i => f i * g i) := by
  simp only [D, diagonal_mul_diagonal, Complex.ofReal_mul]

def ex (f : n → ℝ) := D (fun i => Real.exp (f i))

omit [Fintype n] in
lemma ex_zero : ex (0 : n → ℝ) = 1 := by simp [ex, D]

omit [Fintype n] in
lemma ex_adj (f : n → ℝ) : (ex f)ᴴ = ex f := D_adj _

lemma ex_mul (f g : n → ℝ) : ex f * ex g = ex (f + g) := by
  simp only [ex, D_mul, Pi.add_apply, Real.exp_add]

namespace SVD

def l (s : SVD n) : Uni n := s.1
def r (s : SVD n) : Uni n := s.2.1
def y (s : SVD n) : n → ℝ := s.2.2

def mat (s : SVD n) : GL n ℂ :=
  Unitary.toUnits s.l *
    (⟨ex s.y, ex (-s.y), by rw [ex_mul, add_neg_cancel, ex_zero],
      by rw [ex_mul, neg_add_cancel, ex_zero]⟩ : GL n ℂ) *
    (Unitary.toUnits s.r)⁻¹

lemma svd (s : SVD n) :
    s.mat.val = s.l.val * ex s.y * s.r.valᴴ := rfl

lemma isvd (s : SVD n) :
    s.mat⁻¹.val = s.r.val * ex (-s.y) * s.l.valᴴ := by rw [Matrix.mul_assoc]; rfl

lemma continuous_mat : Continuous (mat (n := n)) := by
  rw [Units.continuous_iff]
  unfold Function.comp
  simp only [svd, isvd, l, r, y, ex, D]
  constructor <;> fun_prop

/-- Negating log singular values realizes adjoint inverse. -/
def flip (s : SVD n) : SVD n := (s.l, s.r, -s.y)

lemma flip_mat (s : SVD n) : s.flip.mat = star s.mat⁻¹ := by
  apply Units.ext
  rw [Units.coe_star, star_eq_conjTranspose, isvd, conjTranspose_mul, conjTranspose_mul,
    ex_adj, conjTranspose_conjTranspose, ← Matrix.mul_assoc, svd]
  rfl

end SVD

open scoped ComplexOrder in
lemma factor {X : Matrix m n ℂ} (hX : Function.Injective X.mulVec) :
    ∃ (R : Uni n) (f : n → ℝ) (L : Matrix m n ℂ),
        Lᴴ * L = 1 ∧ X = L * ex f * R.valᴴ ∧ L = X * R.val * ex (-f) := by
  have hp : PosDef (Xᴴ * X) := by
    simpa only [Matrix.mul_one] using PosDef.one.conjTranspose_mul_mul_same hX
  let h := hp.isHermitian
  let R := h.eigenvectorUnitary
  let f i := Real.log (h.eigenvalues i) / 2
  have gram : R.valᴴ * (Xᴴ * X) * R.val = ex (f + f) := by
    have he := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at he
    refine he.trans (congrArg diagonal (funext fun i => ?_))
    simp only [Pi.add_apply, f, add_halves, Real.exp_log (hp.eigenvalues_pos i)]
    rfl
  refine ⟨R, f, _, ?_, ?_, rfl⟩
  · rw [conjTranspose_mul, ex_adj, conjTranspose_mul]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (ex _) _ _, Matrix.mul_assoc (ex _) _ _, Matrix.mul_assoc (ex _) _ _,
        Matrix.mul_assoc R.valᴴ, gram, ex_mul, ex_mul]
    convert ex_zero using 2
    abel
  · rw [Matrix.mul_assoc _ _ (ex f), ex_mul, neg_add_cancel, ex_zero, Matrix.mul_one,
      Matrix.mul_assoc, urinv, Matrix.mul_one]

lemma exists_svd (x : GL n ℂ) : ∃ s : SVD n, s.mat = x := by
  obtain ⟨R, f, L, hL, hx, _⟩ := factor (Matrix.mulVec_injective_of_isUnit x.isUnit)
  exact ⟨(⟨L, mem_unitaryGroup_iff'.mpr hL⟩, R, f), Units.ext hx.symm⟩

/-! ## Trace bookkeeping -/

def tr : Mat n →ₗ[ℝ] ℝ := Complex.reLm.comp (traceLinearMap n ℝ ℂ)

section
omit [DecidableEq n] [DecidableEq m]

lemma tr_comm (A : Matrix n m ℂ) (B : Matrix m n ℂ) :
    tr (A * B) = tr (B * A) :=
  congrArg Complex.re (Matrix.trace_mul_comm A B)

lemma tr_adj (A : Mat n) : tr Aᴴ = tr A := by
  change Complex.re (trace Aᴴ) = Complex.re (trace A)
  rw [trace_conjTranspose]
  rfl

end

lemma tr_turn (U : Uni n) (A : Mat n) :
    tr (U.valᴴ * A * U.val) = tr A := by
  rw [tr_comm, uright]

lemma tr_D (f : n → ℝ) : tr (D f) = ∑ i, f i := by
  change Complex.re (trace _) = _
  simp [D, trace_diagonal]

omit [Fintype n] in
lemma D_one : D (fun _ : n => 1) = 1 := by simp [D]

/-- Cost of a matrix sandwiched between two diagonal weights. -/
lemma tr_weight (A : Matrix m n ℂ) (f : m → ℝ) (g : n → ℝ) :
    tr (Aᴴ * (D f * A * D g)) = ∑ i, ∑ j, f i * g j * ‖A i j‖ ^ 2 := by
  change Complex.re (trace _) = _
  simp only [trace, diag_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, conjTranspose_apply,
    ← Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_re (f i * _ * _)]
  congr 1
  rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.ofReal_mul, Complex.star_def]
  ring

lemma mass_col (A : Matrix m n ℂ) (h : Aᴴ * A = 1) (g : n → ℝ) :
    ∑ i, ∑ j, g j * ‖A i j‖ ^ 2 = ∑ j, g j := by
  have e := tr_weight A (fun _ => 1) g
  rw [D_one, Matrix.one_mul, ← Matrix.mul_assoc, h, Matrix.one_mul, tr_D] at e
  simpa only [one_mul] using e.symm

lemma mass_row (A : Matrix m n ℂ) (h : A * Aᴴ = 1) (f : m → ℝ) :
    ∑ i, ∑ j, f i * ‖A i j‖ ^ 2 = ∑ i, f i := by
  have e := tr_weight A f (fun _ => 1)
  rw [D_one, Matrix.mul_one, tr_comm, Matrix.mul_assoc, h, Matrix.mul_one, tr_D] at e
  simpa only [mul_one] using e.symm

section
open scoped Matrix.Norms.Frobenius

omit [DecidableEq n] [DecidableEq m]

lemma tr_sq (A : Matrix m n ℂ) : tr (Aᴴ * A) = ‖A‖ ^ 2 := by
  classical
  have e := tr_weight A (fun _ => 1) (fun _ => 1)
  simp only [D_one, Matrix.one_mul, Matrix.mul_one, one_mul] at e
  simp only [e, frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (by positivity)]

end

open scoped Matrix.Norms.Frobenius in
lemma compact_uni : CompactSpace (Uni n) := by
  apply isCompact_iff_compactSpace.mp
  have e : (Uni n : Set (Mat n)) = {A | Aᴴ * A = 1} :=
    Set.ext fun _ => mem_unitaryGroup_iff'
  rw [e]
  refine (isCompact_closedBall 0 ‖(1 : Mat n)‖).of_isClosed_subset
    (isClosed_eq ((by fun_prop : Continuous fun A : Mat n => Aᴴ).mul continuous_id)
      continuous_const) ?_
  intro A h
  change Aᴴ * A = 1 at h
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← tr_sq, ← tr_sq, h, conjTranspose_one, mul_one]

/-! ## Balance and reduction

A balanced matrix tuple reduces every invariant subspace.
We prove the key trace inequality here, including its equality case.
-/

def pad (u : Uni n) (f : n → ℝ) := u.val * D f * u.valᴴ

lemma pad_sub (u : Uni n) (f g : n → ℝ) :
    pad u f - pad u g = pad u (fun i => f i - g i) := by
  have : D f - D g = D (fun i => f i - g i) := by
    ext i j
    by_cases h : i = j <;> simp [D, h]
  rw [pad, pad, ← Matrix.sub_mul, ← Matrix.mul_sub, this, pad]

lemma pad_adj (u : Uni n) (f : n → ℝ) : (pad u f)ᴴ = pad u f := by
  rw [pad, conjTranspose_mul, conjTranspose_mul, D_adj, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Imbalance: log singular-value diagonal, in left minus right frame. -/
def SVD.B (s : SVD n) := pad s.l s.y - pad s.r s.y

variable {ι : Type} [Fintype ι]

def Balanced (A : ι → Mat n) : Prop :=
  ∃ s : ι → SVD n, (∀ i, (s i).mat.val = A i) ∧ ∑ i, (s i).B = 0

private lemma pad_trace_aux (V : Matrix n m ℂ) (hv : Vᴴ * V = 1)
    (f : n → ℝ) (g : m → ℝ) :
    ∑ i, ∑ j, (f i - g j) * ‖V i j‖ ^ 2 = tr (Vᴴ * (D f * V)) - ∑ j, g j := by
  have h := tr_weight V f (fun _ => 1)
  simp only [D_one, Matrix.mul_one, mul_one] at h
  simp only [sub_mul, Finset.sum_sub_distrib, h, mass_col V hv]

private lemma pad_trace (F : Matrix n m ℂ) (hF : Fᴴ * F = 1)
    (u : Uni n) (v : Uni m) (f : n → ℝ) (g : m → ℝ) :
    ∑ i, ∑ j, (f i - g j) * ‖(u.valᴴ * F * v.val) i j‖ ^ 2 =
      tr (Fᴴ * (pad u f * F)) - ∑ j, g j := by
  have iso : (u.valᴴ * F * v.val)ᴴ * (u.valᴴ * F * v.val) = 1 := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, uright]
    rw [← Matrix.mul_assoc Fᴴ, hF, Matrix.one_mul, ulinv]
  rw [pad_trace_aux _ iso, ← tr_turn v (Fᴴ * _)]
  simp only [pad, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

-- An intertwiner is best read in left and right orthonormal coordinates.
private lemma square (l r : Uni n) (l' r' : Uni m)
    (A : Mat n) (B : Mat m) (F : Matrix n m ℂ) :
    (l.val * A * r.valᴴ) * F = F * (l'.val * B * r'.valᴴ) ↔
    A * (r.valᴴ * F * r'.val) = (l.valᴴ * F * l'.val) * B := by
  constructor
  · intro h
    have := congrArg (fun X => l.valᴴ * X * r'.val) h
    simpa only [Matrix.mul_assoc, uleft, ulinv, Matrix.mul_one] using this
  · intro h
    have := congrArg (fun X => l.val * X * r'.valᴴ) h
    simpa only [Matrix.mul_assoc, uright, urinv, Matrix.mul_one] using this

private lemma strict_gate {x y : ℝ} {u v : ℂ} (hxy : y < x) (hv : v ≠ 0)
    (h : Real.exp x * v = u * Real.exp y) :
    (x - y) * ‖v‖ ^ 2 < (x - y) * ‖u‖ ^ 2 := by
  have hlt : ‖v‖ < ‖u‖ := by
    apply lt_of_mul_lt_mul_right _ (Real.exp_pos y).le
    have hnorm := congrArg norm h
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hnorm
    rw [← hnorm, mul_comm _ ‖v‖]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hxy) (norm_pos_iff.mpr hv)
  gcongr

private lemma gate {x y : ℝ} {u v : ℂ} (h : Real.exp x * v = u * Real.exp y) :
    (x - y) * ‖v‖ ^ 2 ≤ (x - y) * ‖u‖ ^ 2 ∧
    ((x - y) * ‖v‖ ^ 2 = (x - y) * ‖u‖ ^ 2 → Real.exp x * u = v * Real.exp y) := by
  have nz (a) : (Real.exp a : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero _
  by_cases hv : v = 0
  · subst v
    rw [mul_zero, eq_comm, mul_eq_zero] at h
    simp [h.resolve_right (nz _)]
  have hu : u ≠ 0 := left_ne_zero_of_mul (h ▸ mul_ne_zero (nz x) hv)
  rcases lt_trichotomy y x with hxy | eq | hyx
  · have t := strict_gate hxy hv h
    exact ⟨t.le, fun e => (t.ne e).elim⟩
  · subst y
    refine ⟨by simp, fun _ => ?_⟩
    rw [mul_comm _ u, ← h, mul_comm]
  · have t := strict_gate (u := v) hyx hu (by rw [mul_comm _ u, ← h, mul_comm])
    rw [← neg_sub x y, neg_mul, neg_mul, neg_lt_neg_iff] at t
    exact ⟨t.le, fun e => (t.ne e).elim⟩

private lemma spend {f g : ι → ℝ} {P : ι → Prop}
    (h : ∀ i, f i ≤ g i ∧ (f i = g i → P i)) :
    ∑ i, f i ≤ ∑ i, g i ∧ (∑ i, f i = ∑ i, g i → ∀ i, P i) := by
  refine ⟨Finset.sum_le_sum (fun i _ => (h i).1), fun e i => (h i).2 ?_⟩
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => (h j).1)).mp e i (Finset.mem_univ _)

/-- On the range of an intertwining isometry, the real trace of the
compression of the imbalance is nonnegative, and zero forces
intertwining of adjoints. Expand in singular frames: on each
coordinate pair the contribution (rewritten via `pad_trace`) has
just this property by `gate`. -/
private lemma nonneg_adj (s : SVD n) (t : SVD m) {F : Matrix n m ℂ}
    (hF : Fᴴ * F = 1) (h : s.mat.val * F = F * t.mat.val) :
    0 ≤ tr (Fᴴ * (s.B * F)) ∧
    (tr (Fᴴ * (s.B * F)) = 0 → s.mat.valᴴ * F = F * t.mat.valᴴ) := by
  rw [s.svd, t.svd, square] at h
  have hij i j := congrFun (congrFun h i) j
  simp only [ex, D, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
  have all := spend (fun i => spend (fun j => gate (hij i j)))
  rw [pad_trace F hF, pad_trace F hF, sub_le_sub_iff_right] at all
  rw [SVD.B, Matrix.sub_mul, Matrix.mul_sub, map_sub, sub_nonneg, sub_eq_zero]
  refine ⟨all.1, fun e => ?_⟩
  simp only [SVD.svd, conjTranspose_mul, ex_adj, conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc _ (ex _), ← Matrix.mul_assoc _ (ex _), square]
  ext i j
  simp only [ex, D, Matrix.diagonal_mul, Matrix.mul_diagonal]
  exact all.2 (by rw [e]) i j

lemma Balanced.adjoint {A : ι → Mat n} (hb : Balanced A) (F : Matrix n m ℂ)
    (hF : Fᴴ * F = 1) (B : ι → Mat m) (h : ∀ i, A i * F = F * B i) (i : ι) :
    (A i)ᴴ * F = F * (B i)ᴴ := by
  obtain ⟨s, hs, zero⟩ := hb
  rw [← hs]
  simp only [← hs] at h
  have each (j) : 0 ≤ tr (Fᴴ * ((s j).B * F)) ∧
      (tr (Fᴴ * ((s j).B * F)) = 0 → (s j).mat.valᴴ * F = F * (B j)ᴴ) := by
    have left : (Fᴴ * (s j).mat⁻¹.val * F) * B j = 1 := by
      rw [Matrix.mul_assoc, ← h, Matrix.mul_assoc, ← Matrix.mul_assoc _ (s j).mat.val,
        Units.inv_mul, Matrix.one_mul, hF]
    have unit : IsUnit (B j) :=
      ⟨⟨_, _, mul_eq_one_comm.mp left, left⟩, rfl⟩
    obtain ⟨t, e⟩ := exists_svd unit.unit
    have e' : t.mat.val = B j := by rw [e]; rfl
    rw [← e']
    exact nonneg_adj _ _ hF (by rw [e', h])
  have sum : ∑ j, tr (Fᴴ * ((s j).B * F)) = 0 := by
    rw [← map_sum, ← Matrix.mul_sum, ← Matrix.sum_mul, zero]
    simp
  exact (each i).2 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => (each j).1).mp sum i
    (Finset.mem_univ _))

/-! ### Invariant subspaces via orthonormal frames -/

variable {W : Submodule ℂ (n → ℂ)}

private lemma frame (W : Submodule ℂ (n → ℂ)) :
    ∃ F : Matrix n (Fin (Module.finrank ℂ W)) ℂ, Fᴴ * F = 1 ∧
      ∀ x, x ∈ W ↔ ∃ y, F *ᵥ y = x := by
  let e := (Module.finBasis ℂ W).equivFun.symm
  let f := W.subtype.comp e.toLinearMap
  let X := LinearMap.toMatrix' f
  have act y : X *ᵥ y = f y :=
    DFunLike.congr_fun (toLin'_toMatrix' f) _
  have hi : Function.Injective X.mulVec := by
    intro x y h
    rw [act, act] at h
    exact e.injective (Subtype.ext h)
  obtain ⟨R, g, F, hF, hx, hx'⟩ := factor hi
  refine ⟨F, hF, fun x => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ := e.surjective ⟨x,h⟩
    have hv : X *ᵥ y = x := (act y).trans (congrArg Subtype.val hy)
    rw [hx, Matrix.mul_assoc, ← mulVec_mulVec] at hv
    exact ⟨_, hv⟩
  · rintro ⟨y,rfl⟩
    rw [hx', Matrix.mul_assoc, ← mulVec_mulVec, act]
    exact (e _).property

def Keeps (A : Mat n) (W : Submodule ℂ (n → ℂ)) :=
  ∀ x ∈ W, A *ᵥ x ∈ W

section
variable (F : Matrix n m ℂ) (hF : Fᴴ * F = 1)
    (hw : ∀ x, x ∈ W ↔ ∃ y, F *ᵥ y = x)
include hF hw

omit [DecidableEq n]

private lemma fixes (x) (h : x ∈ W) : (F * Fᴴ) *ᵥ x = x := by
  obtain ⟨y,rfl⟩ := (hw _).mp h
  rw [mulVec_mulVec, Matrix.mul_assoc, hF, Matrix.mul_one]

private lemma invariant (A) :
    Keeps A W ↔ A * F = F * (Fᴴ * A * F) := by
  constructor
  · intro h
    apply toLin'.injective
    apply LinearMap.ext
    intro x
    change _ *ᵥ _ = _ *ᵥ _
    rw [Matrix.mul_assoc Fᴴ, ← Matrix.mul_assoc F,
      ← mulVec_mulVec _ (F * Fᴴ), fixes F hF hw]
    rw [← mulVec_mulVec]
    exact h _ ((hw _).mpr ⟨_, rfl⟩)
  · intro e x h
    obtain ⟨y,rfl⟩ := (hw _).mp h
    rw [mulVec_mulVec, e, ← mulVec_mulVec]
    exact (hw _).mpr ⟨_, rfl⟩

end

lemma Balanced.reduces {A : ι → Mat n} (hb : Balanced A) (h : ∀ i, Keeps (A i) W) (i) :
    Keeps (A i)ᴴ W := by
  obtain ⟨F, hF, hw⟩ := frame W
  simp only [invariant F hF hw] at h ⊢
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using
    hb.adjoint F hF _ h i

lemma projector (W : Submodule ℂ (n → ℂ)) :
    ∃ P : Mat n, (∀ x, P *ᵥ x ∈ W) ∧ (∀ x ∈ W, P *ᵥ x = x) ∧
    ∀ A, Keeps A W → Keeps Aᴴ W → Commute A P := by
  obtain ⟨F, hF, hw⟩ := frame W
  refine ⟨F * Fᴴ, fun x => ?_, fixes F hF hw, fun A => ?_⟩
  · rw [hw, ← mulVec_mulVec]
    exact ⟨_, rfl⟩
  · simp only [invariant F hF hw]
    intro h k
    have k' := congrArg Matrix.conjTranspose k
    simp only [conjTranspose_mul, conjTranspose_conjTranspose] at k'
    change A * (F * Fᴴ) = (F * Fᴴ) * A
    conv_lhs => rw [← Matrix.mul_assoc, h]
    conv_rhs => rw [Matrix.mul_assoc F Fᴴ A, k']
    simp only [Matrix.mul_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit

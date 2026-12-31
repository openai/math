module

public import OAI.Analysis.AsymptoticField.Ultrametric
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Operator.Mul
import OAI.Analysis.AsymptoticField.MatrixNorm

/-!
# Analytic discs: definitions, interpolation, algebra

In the scale calculus we price all-order estimates by one test:
on each line, values vary analytically on a disc and obey one bound.
The univariate notion underlying this is `IsTate` — uniform approximation
by polynomials on the closed unit disc over a nonarchimedean field.

Key to sharp estimates is sampling on `UnitNodes`, distinct in the
residue field. We prove that bounds there extend to the whole disc,
by interpolating the approximating polynomials.

Also in this file:
* degree accounting with `PolyFn`;
* basic algebra of Tate functions;
* predicates for the open-disc version (`BDisc`) and line test (`DiscMap`).

See `DiscBasic` for estimates, `DiscMap` for line derivatives and
`DiscCol` for the link with symbolic bounds in Colombeau spaces.
-/

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace AnalyticDisc

section

variable {K E F : Type*} [NormedField K] [SeminormedAddCommGroup E] [NormedSpace K E]
variable [SeminormedAddCommGroup F] [NormedSpace K F]

/-- Vector-valued polynomial of degree less than n. -/
def PolyFn (n : ℕ) (f : K → E) : Prop :=
  ∃ c : ℕ → E, f = fun x => ∑ i ∈ Finset.range n, x ^ i • c i

/-- Uniform polynomial approximation to a given accuracy on the closed unit disc. -/
def TateApprox (n : ℕ) (ε : ℝ) (f : K → E) : Prop :=
  ∃ p, PolyFn n p ∧ ∀ x, ‖x‖ ≤ 1 → ‖f x - p x‖ ≤ ε

/-- Uniform limit of polynomials on the closed unit disc. No conditions outside it. -/
def IsTate (f : K → E) : Prop :=
  ∀ ε > 0, ∃ n, TateApprox n ε f

variable {ι : Type*}

/-- Nodes distinct even modulo the maximal ideal. -/
structure UnitNodes (u : ι → K) : Prop where
  norm_le (i) : ‖u i‖ ≤ 1
  apart {i j} : i ≠ j → ‖u i - u j‖ = 1

variable {m n : ℕ} {f g : K → E} {ε δ : ℝ}

/-! ## Polynomial degree -/

namespace PolyFn

theorem of_fin (c : Fin n → E) : PolyFn n (fun x : K => ∑ i, x ^ i.val • c i) := by
  refine ⟨fun i => if h : i < n then c ⟨i, h⟩ else 0, ?_⟩
  funext x
  rw [← Fin.sum_univ_eq_sum_range]
  simp

theorem eq_zero (h : PolyFn 0 f) : f = fun _ => 0 := by
  obtain ⟨_, rfl⟩ := h
  simp

theorem succ (h : PolyFn (n + 1) f) :
    ∃ a g, PolyFn n g ∧ f = fun x => x • g x + a := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨c 0, _, ⟨fun i => c (i + 1), rfl⟩, ?_⟩
  simp [Finset.sum_range_succ', pow_succ', mul_smul, Finset.smul_sum]

theorem mono (h : PolyFn n f) (hn : n ≤ m) : PolyFn m f := by
  induction m, hn using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun i => if i < m then c i else 0, ?_⟩
    rw [hc]
    funext x
    dsimp only
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl _), smul_zero, add_zero]
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_range.mp hi)]

theorem zero : PolyFn n (fun _ : K => (0 : E)) := ⟨0, by simp⟩

theorem const (c : E) : PolyFn 1 (fun _ : K => c) := ⟨fun _ => c, by simp⟩

theorem id : PolyFn 2 (fun x : K => x) :=
  ⟨fun i => if i = 1 then 1 else 0, by simp⟩

theorem add (hf : PolyFn n f) (hg : PolyFn n g) : PolyFn n (fun x => f x + g x) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a + b, by simp [Finset.sum_add_distrib]⟩

theorem map (hf : PolyFn n f) (L : E →ₗ[K] F) : PolyFn n (fun x => L (f x)) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨L ∘ a, by simp⟩

theorem neg (hf : PolyFn n f) : PolyFn n (fun x => -f x) := hf.map (-LinearMap.id)

theorem sub (hf : PolyFn n f) (hg : PolyFn n g) : PolyFn n (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {s : Finset ι} {f : ι → K → E} (hf : ∀ i ∈ s, PolyFn n (f i)) :
    PolyFn n (fun x => ∑ i ∈ s, f i x) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction f _ (fun _ _ => add) zero hf

theorem smul_x (hf : PolyFn n f) : PolyFn (n + 1) (fun x => x • f x) := by
  obtain ⟨a, rfl⟩ := hf
  refine ⟨fun i => Nat.casesOn i 0 a, ?_⟩
  funext x
  simp [Finset.sum_range_succ', Finset.smul_sum, pow_succ', mul_smul]

theorem smul_pow (hf : PolyFn n f) (m : ℕ) : PolyFn (n + m) (fun x => x ^ m • f x) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    simpa only [add_assoc, pow_succ', mul_smul] using ih.smul_x

theorem smul {a : K → K} (ha : PolyFn n a) (hf : PolyFn m f) :
    PolyFn (m + (n - 1)) (fun x => a x • f x) := by
  obtain ⟨c, rfl⟩ := ha
  simp only [Finset.sum_smul, smul_eq_mul, mul_smul]
  refine sum fun i hi => ((hf.map (c i • LinearMap.id)).smul_pow i).mono ?_
  exact Nat.add_le_add_left (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)) _

theorem comp_affine (hf : PolyFn n f) {a : K → K} (ha : PolyFn 2 a) :
    PolyFn n (fun x => f (a x)) := by
  obtain ⟨c, rfl⟩ := hf
  dsimp
  have h (v : E) (i : ℕ) : PolyFn (i + 1) (fun x => a x ^ i • v) := by
    induction i with
    | zero => simpa using (const (K := K) v)
    | succ i ih => simpa only [pow_succ', mul_smul] using ha.smul ih
  exact sum fun i hi => (h _ _).mono (Finset.mem_range.mp hi)

theorem rescale (hf : PolyFn n f) (r : K) : PolyFn n (fun x => f (r * x)) :=
  hf.comp_affine ((const r).smul id)

end PolyFn

open IsUltrametricDist

/-! ## Interpolation -/

namespace Tate

/-- Interpolation polynomial at node i. -/
def cardinal (u : Fin n → K) (i : Fin n) (x : K) : K :=
  ∑ j : Fin n, x ^ j.val * (Matrix.vandermonde u)⁻¹ j i

theorem poly_cardinal (u : Fin n → K) (i : Fin n) : PolyFn n (cardinal u i) :=
  PolyFn.of_fin _

theorem poly_interp (u : Fin n → K) (v : Fin n → E) :
    PolyFn n (fun x => ∑ i, cardinal u i x • v i) :=
  .sum fun i _ => (poly_cardinal u i).map (LinearMap.toSpanSingleton K E (v i))

open Matrix

variable {u : Fin n → K}

private theorem unit_det (hu : Function.Injective u) : IsUnit (vandermonde u).det :=
  isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hu)

private theorem moment (hu : Function.Injective u) (k j : Fin n) :
    ∑ i, (vandermonde u)⁻¹ k i * u i ^ j.val = if k = j then 1 else 0 := by
  change ((vandermonde u)⁻¹ * vandermonde u) k j = _
  rw [nonsing_inv_mul _ (unit_det hu), one_apply]

theorem cardinal_at (hu : Function.Injective u) (i j : Fin n) :
    cardinal u i (u j) = if j = i then 1 else 0 := by
  change ((vandermonde u) * (vandermonde u)⁻¹) j i = _
  rw [mul_nonsing_inv _ (unit_det hu)]
  exact one_apply

theorem cardinal_moment (hu : Function.Injective u) (x : K) (k : Fin n) :
    ∑ i, cardinal u i x * u i ^ k.val = x ^ k.val := by
  simp only [cardinal, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, moment hu]

end Tate

theorem PolyFn.interpolate {u : Fin n → K} (hf : PolyFn n f)
    (hu : Function.Injective u) (x : K) :
    ∑ i, Tate.cardinal u i x • f (u i) = f x := by
  obtain ⟨c, rfl⟩ := hf
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have e := Tate.cardinal_moment hu x ⟨j, Finset.mem_range.mp hj⟩
  rw [← Finset.sum_smul, e]

namespace UnitNodes

theorem comp {u : ι → K} (hu : UnitNodes u) {α : Type*} {v : α → ι}
    (hv : Function.Injective v) : UnitNodes (u ∘ v) :=
  ⟨fun _ => hu.norm_le _, fun h => hu.apart (hv.ne h)⟩

theorem injective {u : ι → K} (hu : UnitNodes u) : Function.Injective u := by
  intro i j hij
  by_contra h
  simpa [hij] using hu.apart h

variable {u : Fin n → K}

open Matrix Finset

variable {X : Type*} [AddCommGroup X] [Module K X]

theorem extract_fin (hu : UnitNodes u) (c : Fin n → X) (k : Fin n) :
    ∑ i, (vandermonde u)⁻¹ k i • (∑ j, u i ^ j.val • c j) = c k := by
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  simp [← sum_smul, Tate.moment hu.injective]

/-- Read a scaled coefficient from values on a scaled grid.
Together with `norm_vandermonde_inv_le`, useful for bounds even
when coefficients don't live in a normed space. -/
theorem extract (hu : UnitNodes u) (a : K) (c : ℕ → X) (k : Fin n) :
    ∑ i, (vandermonde u)⁻¹ k i • (∑ j ∈ range n, (u i * a) ^ j • c j) =
      a ^ k.val • c k := by
  simp only [← Fin.sum_univ_eq_sum_range, mul_pow, mul_smul]
  exact hu.extract_fin _ _

theorem norm_vandermonde_det (hu : UnitNodes u) : ‖(vandermonde u).det‖ = 1 := by
  rw [det_vandermonde, norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [norm_prod]
  exact Finset.prod_eq_one fun j hj => hu.apart (Finset.mem_Ioi.mp hj).ne'

variable [IsUltrametricDist K]

open scoped Matrix.Norms.Elementwise in
theorem norm_vandermonde_inv_le (hu : UnitNodes u) (i j) :
    ‖(Matrix.vandermonde u)⁻¹ i j‖ ≤ 1 := by
  have h : ‖vandermonde u‖ ≤ 1 := by
    refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
    rw [vandermonde_apply, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hu.norm_le _)
  refine (norm_entry_le_entrywise_sup_norm _).trans ?_
  simpa using norm_inv_matrix_unit hu.norm_vandermonde_det.ge h

theorem norm_cardinal_le (hu : UnitNodes u) (i) {x} (hx : ‖x‖ ≤ 1) :
    ‖Tate.cardinal u i x‖ ≤ 1 := by
  refine norm_sum_le_of_forall_le_of_nonneg (by norm_num) fun j _ => ?_
  refine um_mul_left ?_ (hu.norm_vandermonde_inv_le ..)
  exact (norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) hx)

end UnitNodes

/-! ## Approximation and extrapolation -/

namespace TateApprox

theorem of_poly (hp : PolyFn n f) (h : 0 ≤ ε) : TateApprox n ε f :=
  ⟨f, hp, fun _ _ => by simpa⟩

theorem mono (hf : TateApprox n ε f) (hn : n ≤ m) (he : ε ≤ δ) : TateApprox m δ f := by
  obtain ⟨p, hp, h⟩ := hf
  exact ⟨p, hp.mono hn, fun x hx => (h x hx).trans he⟩

theorem nonneg (hf : TateApprox n ε f) : 0 ≤ ε := by
  obtain ⟨_, _, h⟩ := hf
  exact (norm_nonneg _).trans (h 0 (by simp))

variable [IsUltrametricDist K] [IsUltrametricDist E]

/-- Interpolation at well-separated samples is best approximation. -/
theorem interpolate {u : Fin n → K} (hf : TateApprox n ε f)
    (hu : UnitNodes u) {x : K} (hx : ‖x‖ ≤ 1) :
    ‖f x - ∑ i, Tate.cardinal u i x • f (u i)‖ ≤ ε := by
  have hε := hf.nonneg
  obtain ⟨p, hp, h⟩ := hf
  refine um_trans (h _ hx) ?_
  rw [← hp.interpolate hu.injective, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg hε (fun i _ => ?_)
  rw [← smul_sub]
  exact um_smul_left (hu.norm_cardinal_le i hx) (um_symm (h _ (hu.norm_le i)))

theorem norm_le {u : Fin n → K} (hf : TateApprox n ε f)
    (hu : UnitNodes u) (h : ∀ i, ‖f (u i)‖ ≤ ε)
    {x : K} (hx : ‖x‖ ≤ 1) : ‖f x‖ ≤ ε := by
  refine um_pass (hf.interpolate hu hx) ?_
  exact norm_sum_le_of_forall_le_of_nonneg hf.nonneg fun i _ =>
    um_smul_left (hu.norm_cardinal_le i hx) (h i)

end TateApprox

theorem PolyFn.isTate (hf : PolyFn n f) : IsTate f :=
  fun _ h => ⟨_, TateApprox.of_poly hf h.le⟩

/-- Norm control on an infinite array with distinct residues extends at no cost. -/
theorem IsTate.norm_le [IsUltrametricDist K] [IsUltrametricDist E]
    {u : ℕ → K} (hf : IsTate f) (hu : UnitNodes u) (h : ∀ i, ‖f (u i)‖ ≤ ε)
    {x : K} (hx : ‖x‖ ≤ 1) : ‖f x‖ ≤ ε := by
  refine le_of_forall_gt_imp_ge_of_dense fun δ hd => ?_
  obtain ⟨n, hn⟩ := hf δ (((norm_nonneg _).trans (h 0)).trans_lt hd)
  exact hn.norm_le (hu.comp Fin.val_injective) (fun i => (h _).trans hd.le) hx

/-- Infinitely many residue classes. -/
class InfResidue (K : Type*) [NormedField K] : Prop where
  nodes : ∃ u : ℕ → K, UnitNodes u

variable (K) in
theorem InfResidue.fin [InfResidue K] (n : ℕ) : ∃ u : Fin n → K, UnitNodes u := by
  obtain ⟨_, hu⟩ := nodes (K := K)
  exact ⟨_, hu.comp Fin.val_injective⟩

theorem InfResidue.boundary [InfResidue K] [IsUltrametricDist K] {y : K} (hy : ‖y‖ ≤ 1) :
    ∃ u : ℕ → K, UnitNodes u ∧ ∀ i, ‖u i - y‖ = 1 := by
  obtain ⟨v, hv⟩ := nodes (K := K)
  refine ⟨fun i => v (i + 1) - v 0 + y,
    ⟨fun _ => um_add (um_sub (hv.norm_le _) (hv.norm_le _)) hy, ?_⟩, fun i => ?_⟩
  · intro i j hij
    simpa using hv.apart (show i + 1 ≠ j + 1 by simpa)
  · simpa using hv.apart (Nat.succ_ne_zero i)

end

/-! ## Algebra -/

section
variable {K E F G : Type*} [NontriviallyNormedField K]
variable [SeminormedAddCommGroup E] [NormedSpace K E]
variable [SeminormedAddCommGroup F] [NormedSpace K F]
variable [SeminormedAddCommGroup G] [NormedSpace K G]
variable {f g : K → E} {x : K}

theorem IsTate.of_approx
    (h : ∀ ε > 0, ∃ g : K → E, IsTate g ∧ ∀ x, ‖x‖ ≤ 1 → ‖f x - g x‖ ≤ ε) :
    IsTate f := by
  intro ε he
  obtain ⟨g, hg, fg⟩ := h _ (half_pos he)
  obtain ⟨n, p, hp, gp⟩ := hg _ (half_pos he)
  refine ⟨n, p, hp, fun x hx => ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g x) _).trans
    ((add_le_add (fg x hx) (gp x hx)).trans_eq (add_halves _))

namespace IsTate

theorem congr (hf : IsTate f) (h : ∀ x, ‖x‖ ≤ 1 → f x = g x) :
    IsTate g :=
  of_approx fun _ he => ⟨_, hf, fun x hx => by rw [h x hx, sub_self, norm_zero]; exact he.le⟩

theorem comp_left (hf : IsTate f) (L : E →L[K] F) : IsTate (fun x => L (f x)) := by
  intro ε he
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuous_iff_le.mp L.uniformContinuous ε he
  simp only [dist_eq_norm] at hu
  obtain ⟨n, p, hp, h⟩ := hf δ hd
  exact ⟨_, _, hp.map L.toLinearMap, fun x hx => hu (h x hx)⟩

theorem const (a : E) : IsTate (fun _ : K => a) := (PolyFn.const _).isTate
theorem id : IsTate (fun x : K => x) := PolyFn.id.isTate

theorem neg (hf : IsTate f) : IsTate (fun x => -f x) :=
  hf.comp_left (-ContinuousLinearMap.id K E)

theorem add (hf : IsTate f) (hg : IsTate g) : IsTate (fun x => f x + g x) := by
  intro ε he
  obtain ⟨m, hm⟩ := hf _ (half_pos he)
  obtain ⟨n, hn⟩ := hg _ (half_pos he)
  obtain ⟨p, hp, h⟩ := hm.mono (le_max_left m n) le_rfl
  obtain ⟨q, hq, h'⟩ := hn.mono (le_max_right m n) le_rfl
  refine ⟨_, _, hp.add hq, fun x hx => ?_⟩
  rw [add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add (h x hx) (h' x hx)).trans_eq (add_halves _))

theorem sub (hf : IsTate f) (hg : IsTate g) : IsTate (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem bound_on_unit (hf : IsTate f) :
    ∃ B, 0 < B ∧ ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ B := by
  obtain ⟨n, p, ⟨c, rfl⟩, h⟩ := hf 1 zero_lt_one
  refine ⟨1 + ∑ i ∈ Finset.range n, ‖c i‖,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _), fun x hx => ?_⟩
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (h x hx) ?_)
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun _ _ =>
    um_smul_left ((norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) hx)) le_rfl)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K → E}
    (hf : ∀ i ∈ s, IsTate (f i)) : IsTate (fun x => ∑ i ∈ s, f i x) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction f _ (fun _ _ => add) (const 0) hf

private theorem smul_pow (hf : IsTate f) (i : ℕ) : IsTate (fun x => x ^ i • f x) := by
  intro ε he
  obtain ⟨n, p, hp, h⟩ := hf ε he
  refine ⟨_, _, hp.smul_pow i, fun x hx => ?_⟩
  rw [← smul_sub]
  exact um_smul_left ((norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) hx)) (h x hx)

theorem prodMk {g : K → F} (hf : IsTate f) (hg : IsTate g) : IsTate (fun z => (f z, g z)) := by
  simpa using (hf.comp_left (.inl K E F)).add (hg.comp_left (.inr K E F))

theorem pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, SeminormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
    {f : K → ∀ i, X i} (hf : ∀ i, IsTate (fun z => f z i)) : IsTate f := by
  classical
  exact (IsTate.sum (s := Finset.univ)
    (fun i _ => (hf i).comp_left (ContinuousLinearMap.single K X i))).congr
    fun _ _ => Finset.univ_sum_single _

theorem bilin {f : K → E} {g : K → F}
    (hf : IsTate f) (hg : IsTate g)
    (B : E →L[K] F →L[K] G) : IsTate (fun x => B (f x) (g x)) := by
  -- Approximate f by a polynomial while keeping g fixed.
  obtain ⟨C, hC, bC⟩ := (hg.comp_left B.flip).bound_on_unit
  refine .of_approx fun ε hε => ?_
  obtain ⟨n, p, hp, e⟩ := hf _ (div_pos hε hC)
  refine ⟨fun x => B (p x) (g x), ?_, fun x hx => ?_⟩
  · obtain ⟨c, rfl⟩ := hp
    simpa using (IsTate.sum (s := Finset.range n) fun i _ =>
      (hg.comp_left (B (c i))).smul_pow i)
  · change ‖B.flip (g x) (f x) - B.flip (g x) (p x)‖ ≤ _
    rw [← map_sub]
    exact ((B.flip (g x)).le_of_opNorm_le (bC x hx) _).trans ((le_div_iff₀' hC).mp (e x hx))

theorem smul {a : K → K} (ha : IsTate a) (hf : IsTate f) :
    IsTate (fun x => a x • f x) :=
  ha.bilin hf (.lsmul K K)

theorem mul {a b : K → K} (ha : IsTate a) (hb : IsTate b) :
    IsTate (fun x => a x * b x) := ha.smul hb

theorem pow {a : K → K} (ha : IsTate a) (n : ℕ) :
    IsTate (fun x => a x ^ n) := by
  induction n with
  | zero => simpa using (const (K := K) (1 : K))
  | succ n ih => simpa only [pow_succ] using ih.mul ha

theorem compose (hf : IsTate f) {a : K → K} (ha : IsTate a)
    (h : ∀ x, ‖x‖ ≤ 1 → ‖a x‖ ≤ 1) : IsTate (fun x => f (a x)) := by
  refine of_approx fun ε he => ?_
  obtain ⟨m, p, ⟨c, rfl⟩, ep⟩ := hf ε he
  exact ⟨_, sum (s := Finset.range m) fun i _ => (ha.pow i).smul (const (c i)),
    fun x hx => ep _ (h x hx)⟩

theorem translate [IsUltrametricDist K] (hf : IsTate f) (hx : ‖x‖ ≤ 1) :
    IsTate (fun y => f (x + y)) :=
  hf.compose ((const x).add id)
    fun _ hy => um_add hx hy

end IsTate

end

/-! ## Open disc predicates -/

open Filter IsUltrametricDist
open scoped Topology

/-- Norm takes all positive values. -/
class NormSurj (K : Type*) [Norm K] : Prop where
  exists_eq {r : ℝ} : 0 < r → ∃ x : K, ‖x‖ = r

variable {K X E : Type*} [NormedField K]
variable [SeminormedAddCommGroup X] [NormedSpace K X]
variable [SeminormedAddCommGroup E] [NormedSpace K E]

/-- Bounded analytic disc (unit open ball as domain). -/
structure BDisc (f : K → E) (A : ℝ) : Prop where
  tate {r : K} : ‖r‖ < 1 → IsTate (fun x => f (r * x))
  norm_le {x : K} : ‖x‖ < 1 → ‖f x‖ ≤ A

variable (K) in
/-- Analytic disc bound on lines from `U` in directions in `P`. -/
def DiscMap (U P : Set X) (f : X → E) (A : ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∀ ⦃v⦄, v ∈ P → BDisc (fun t : K => f (x + t • v)) A

variable (K) in
/-- `P` tests a neighborhood; the tested discs stay inside the region. -/
structure DiscRegion (U P : Set X) : Prop where
  nhds : P ∈ 𝓝 (0 : X)
  add_smul ⦃x v : X⦄ : x ∈ U → v ∈ P → ∀ ⦃t : K⦄, ‖t‖ < 1 → x + t • v ∈ U

variable {A B : ℝ} {U P : Set X}

theorem BDisc.norm_zero_le {f : K → E} (hf : BDisc f A) : ‖f 0‖ ≤ A :=
  hf.norm_le (by simp)

theorem BDisc.nonneg {f : K → E} (hf : BDisc f A) : 0 ≤ A :=
  (norm_nonneg _).trans hf.norm_zero_le

theorem BDisc.weaken {f : K → E} (hf : BDisc f A) (h : A ≤ B) : BDisc f B :=
  ⟨hf.tate, fun hx => (hf.norm_le hx).trans h⟩

theorem DiscRegion.zero_mem (h : DiscRegion K U P) : 0 ∈ P :=
  mem_of_mem_nhds h.nhds

theorem DiscMap.norm_le {f : X → E} (hf : DiscMap K U P f A)
    (h : DiscRegion K U P) {x} (hx : x ∈ U) : ‖f x‖ ≤ A := by
  simpa using (hf hx h.zero_mem).norm_zero_le

theorem DiscMap.weaken {f : X → E} (hf : DiscMap K U P f A) (h : A ≤ B) :
    DiscMap K U P f B :=
  fun _ hx _ hv => (hf hx hv).weaken h

end AnalyticDisc

end

end OAI.Analysis.AsymptoticField

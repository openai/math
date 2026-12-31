module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Matrix operations and least squares on discs

* Basic linear algebra, including the matrix inverse under determinant control.
* Stability of the least squares solution as measurements vary analytically,
  without needing explicit estimates on the Gram determinant.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public noncomputable section

namespace AnalyticDisc

open scoped FastCol FastNormed FastMatrix Matrix Matrix.Norms.Elementwise

namespace Disc

variable [Scale]

lemma cross {u v : 𝓡 → AsymptoticVector3} (hu : Disc u) (hv : Disc v) :
    Disc (fun z => u z ⨯₃ v z) :=
  hu.bilin hv crossBiLinear

variable {K : Type*} [NormedField K] [NormedAlgebra 𝓡 K]

lemma finset_prod {ι : Type*} (s : Finset ι) {f : ι → 𝓡 → K}
    (h : ∀ i ∈ s, Disc (f i)) : Disc (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

lemma dot {u v : 𝓡 → n → K} (hu : Disc u) (hv : Disc v) :
    Disc (fun z => u z ⬝ᵥ v z) := by
  unfold dotProduct
  exact sum (f := fun i z => u z i * v z i) _ fun i _ => (hu.apply i).mul (hv.apply i)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E] {A : 𝓡 → Matrix m n E}

lemma of_entry (h : ∀ i j, Disc (fun z => A z i j)) : Disc A :=
  pi fun i => pi fun j => h i j

lemma matRow (h : Disc A) (i) : Disc (fun z => A z i) :=
  apply (f := fun z i => A z i) h i

lemma entry (h : Disc A) (i j) : Disc (fun z => A z i j) := (h.matRow i).apply j

lemma transpose (h : Disc A) : Disc (fun z => (A z)ᵀ) :=
  of_entry fun j i => h.entry i j

end

variable {A : 𝓡 → Matrix m n K}

lemma matMul {B : 𝓡 → Matrix n k K} (h : Disc A) (g : Disc B) :
    Disc (fun z => A z * B z) :=
  of_entry fun i j => (h.matRow i).dot (g.transpose.matRow j)

lemma mulVec {v : 𝓡 → n → K} (h : Disc A) (g : Disc v) :
    Disc (fun z => A z *ᵥ v z) :=
  pi fun i => (h.matRow i).dot g

variable [DecidableEq n] {M : 𝓡 → Matrix n n K}

lemma det (h : Disc M) : Disc (fun z => (M z).det) := by
  simp only [Matrix.det_apply']
  apply sum
  intro σ _
  apply mul (const _)
  exact finset_prod (f := fun i z => M z (σ i) i) _ fun i _ => h.entry _ _

lemma adjugate (h : Disc M) : Disc (fun z => (M z).adjugate) := by
  refine of_entry fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine det (of_entry fun r s => ?_)
  by_cases e : r = j
  · simp only [e, Matrix.updateRow_self]
    exact const _
  · simp only [Matrix.updateRow_ne e]
    exact h.entry r s

lemma matInv_of_norm_le [IsUltrametricDist K] [CompleteSpace K] (h : Disc M)
    (hb : ∀ z, ‖z‖ < 1 → ‖(M z).det‖ ≤ ‖(M 0).det‖) :
    Disc (fun z => (M z)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  refine of_entry fun i j => ?_
  exact (h.det.inv_of_norm_le hb).mul (h.adjugate.entry i j)

end Disc

namespace BDisc

variable {K E : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup E] [NormedSpace K E]
variable {A : ℝ} {ι : Type*} [Fintype ι]

variable {κ : Type*} [Fintype κ] {m : K → Matrix ι κ E}

lemma entry (hm : BDisc m A) (i : ι) (j : κ) : BDisc (fun z => m z i j) A :=
  ((show BDisc (fun z i j => m z i j) A from hm).apply i).apply j

lemma of_entry (ha : 0 ≤ A) (h : ∀ i j, BDisc (fun z => m z i j) A) :
    BDisc m A :=
  show BDisc (fun z i j => m z i j) A from pi ha fun i => pi ha (h i)

end BDisc

/-!
## Least squares in `𝓡`

We use measurements `ι → 𝓡` with the sup norm. Least squares has the
usual estimates but even cleaner: squares add with no cancellation,
projecting doesn't increase the sup norm, and finite sums don't cost
anything in bounds.

The unknowns can lie in an abstract finite-dimensional normed space
(such as a submodule); we always write the normal equations in
variational form. `update` below solves a slightly more general equation
with a *different* measurement map S on the RHS.

For analytic bounds with varying measurement map S (see `bdisc_solve`),
only the relative variation from the center R matters; no dimension or
determinant losses. Indeed one can iterate on the normal equations,
always using R on the LHS: at approximate solution x, add z solving

    RᵀR z = Sᵀ(f − S x).

The error y then updates to u satisfying

    RᵀR u = (RᵀR − SᵀS) y,

which we test against u to exhibit contraction in the R-norm.
-/

namespace LeastSquares

open Set

variable [Scale] {ι : Type} [Fintype ι]
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Coercivity with constant one. -/
@[expose] def Coercive (R : X →ₗ[𝓡] (ι → 𝓡)) : Prop :=
  ∀ x, ‖x‖ ≤ ‖R x‖

variable {R S : X →ₗ[𝓡] (ι → 𝓡)}

section
variable {J : Type} [Fintype J] (b : Module.Basis J 𝓡 X)

private def gram (R : X →ₗ[𝓡] (ι → 𝓡)) : Matrix J J 𝓡 :=
  Matrix.of fun i j => R (b i) ⬝ᵥ R (b j)

private lemma gram_eq {v : J → 𝓡} {f : ι → 𝓡}
    (h : gram b R *ᵥ v = fun i => S (b i) ⬝ᵥ f) (x : X) :
    R x ⬝ᵥ R (b.equivFun.symm v) = S x ⬝ᵥ f := by
  have hb (i) : R (b i) ⬝ᵥ R (b.equivFun.symm v) = S (b i) ⬝ᵥ f := by
    rw [b.equivFun_symm_apply, map_sum, dotProduct_sum, ← congrFun h i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, dotProduct_smul, smul_eq_mul, mul_comm]
    rfl
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul, sum_dotProduct, smul_dotProduct, hb]

variable [DecidableEq J]

private lemma det_ne (hr : Coercive R) : (gram b R).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have he' : gram b R *ᵥ v = fun i => R (b i) ⬝ᵥ 0 := by
    simp only [he, dotProduct_zero]
    rfl
  have := congrArg norm (gram_eq b he' (b.equivFun.symm v))
  rw [norm_dot_self, dotProduct_zero, norm_zero, mul_self_eq_zero] at this
  have := norm_le_zero_iff.mp ((hr _).trans_eq this)
  exact hv (b.equivFun.symm.injective (this.trans (map_zero _).symm))

private def update (R S : X →ₗ[𝓡] (ι → 𝓡)) (f : ι → 𝓡) : X :=
  b.equivFun.symm ((gram b R)⁻¹ *ᵥ (fun i => S (b i) ⬝ᵥ f))

private lemma update_eq (hr : Coercive R) (S : X →ₗ[𝓡] (ι → 𝓡)) (f : ι → 𝓡) (x : X) :
    R x ⬝ᵥ R (update b R S f) = S x ⬝ᵥ f := by
  refine gram_eq b ?_ x
  exact mulVec_inv _ (isUnit_iff_ne_zero.mpr (det_ne b hr)) _
end

variable [FiniteDimensional 𝓡 X]

/-- Solve `R x = f` in the least squares sense. -/
def solve (R : X →ₗ[𝓡] (ι → 𝓡)) (f : ι → 𝓡) : X :=
  update (Module.finBasis 𝓡 X) R R f

lemma normal (hr : Coercive R) (f : ι → 𝓡) (x : X) :
    R x ⬝ᵥ R (solve R f) = R x ⬝ᵥ f :=
  update_eq _ hr _ _ _

lemma image_error (hr : Coercive R) (f : ι → 𝓡) (x : X) :
    ‖R (solve R f - x)‖ ≤ ‖f - R x‖ := by
  let y := solve R f - x
  have aux (y : X) : R y ⬝ᵥ R (solve R f - x) = R y ⬝ᵥ (f - R x) := by
    rw [map_sub, dotProduct_sub, dotProduct_sub, normal hr]
  have := aux y
  change _ ⬝ᵥ R y = _ at this
  change ‖R y‖ ≤ _
  trop [norm_dot_self (R y), congrArg norm this, norm_dotProduct_ultra (R y) (f - R x)]

lemma error (hr : Coercive R) (f : ι → 𝓡) (x : X) :
    ‖solve R f - x‖ ≤ ‖f - R x‖ :=
  (hr _).trans (image_error hr f x)

lemma solve_le (hr : Coercive R) (f : ι → 𝓡) : ‖solve R f‖ ≤ ‖f‖ := by
  simpa only [map_zero, sub_zero] using error hr f 0

/-! ### Iteration on normal equations -/

variable {δ : ℝ}

omit [FiniteDimensional 𝓡 X] in
lemma image_eq (hd : δ < 1) (h : ∀ x, ‖R x - S x‖ ≤ δ * ‖R x‖)
    (x : X) : ‖R x‖ = ‖S x‖ := by
  trop [hd, h x]

omit [FiniteDimensional 𝓡 X] in
lemma transfer (hr : Coercive R) (hd : δ < 1)
    (h : ∀ x, ‖R x - S x‖ ≤ δ * ‖R x‖) :
    Coercive S :=
  fun x => (hr _).trans_eq (image_eq hd h x)

private def step (R S : X →ₗ[𝓡] (ι → 𝓡)) (f : ι → 𝓡) (x : X) :=
  x + update (Module.finBasis 𝓡 X) R S (f - S x)

private lemma contract (hr : Coercive R) (hn : 0 ≤ δ) (hd : δ < 1)
    (h : ∀ x, ‖R x - S x‖ ≤ δ * ‖R x‖)
    (f : ι → 𝓡) (x : X) :
    ‖R (solve S f - step R S f x)‖ ≤ δ * ‖R (solve S f - x)‖ := by
  let y := solve S f - x
  let z := update (Module.finBasis 𝓡 X) R S (f - S x)
  let u := y - z
  have he (w : X) : R w ⬝ᵥ R z = S w ⬝ᵥ S y := by
    unfold z y
    rw [update_eq _ hr, map_sub, dotProduct_sub, dotProduct_sub, normal (transfer hr hd h)]
  have hb (w : X) : ‖R w ⬝ᵥ R u‖ ≤ ‖R w‖ * δ * ‖R y‖ := by
    have : R w ⬝ᵥ R u = (R w - S w) ⬝ᵥ R y + S w ⬝ᵥ (R y - S y) := by
      unfold u
      rw [map_sub, dotProduct_sub, he, sub_dotProduct, dotProduct_sub, sub_add_sub_cancel]
    rw [this]
    trop [hn, h w, h y, image_eq hd h w, norm_dotProduct_ultra (R w - S w) (R y),
      norm_dotProduct_ultra (S w) (R y - S y)]
  unfold step
  rw [← sub_sub]
  change ‖R u‖ ≤ δ * ‖R y‖
  trop [hb u, norm_dot_self (R u), hn]

section
variable [IsUltrametricDist X]

variable {F : 𝓡 → X →ₗ[𝓡] (ι → 𝓡)} {f : 𝓡 → ι → 𝓡} {B : ℝ}

/-- With a common reference system, stability implies analyticity.
Here we don't even need a uniform contraction factor. -/
lemma disc_solve (hr : Coercive R)
    (h : ∀ z, ‖z‖ < 1 → ∃ δ ∈ Ico (0 : ℝ) 1, ∀ x, ‖R x - F z x‖ ≤ δ * ‖R x‖)
    (hF : Disc fun z => (F z).toContinuousLinearMap) (hf : Disc f) :
    Disc (fun z => solve (F z) (f z)) := by
  let p (n : ℕ) (z) := (step R (F z) (f z))^[n] 0
  have next (n : ℕ) z : p (n + 1) z = step R (F z) (f z) (p n z) :=
    Function.iterate_succ_apply' _ _ _
  refine Disc.of_tendsto (f := p) (l := Filter.atTop) ?_ ?_
  · let b := Module.finBasis 𝓡 X
    intro n
    induction n with
    | zero => exact .const _
    | succ n ih =>
      rw [show p (n + 1) = _ from funext (next n)]
      refine ih.add ?_
      have rhs : Disc (fun z i => F z (b i) ⬝ᵥ (f z - F z (p n z))) :=
        .pi fun i => (hF.clm_apply (.const _)).dot (hf.sub (hF.clm_apply ih))
      exact ((Disc.const (gram b R)⁻¹).mulVec rhs).map
        b.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap
  · intro z hz
    obtain ⟨δ, ⟨hn, hd⟩, k⟩ := h z hz
    have s : Summable fun n => R (solve (F z) (f z) - p n z) :=
      summable_of_ratio_norm_eventually_le hd (.of_forall fun n => by
        rw [next]
        exact contract hr hn hd k _ _)
    exact squeeze_norm_sub (by simpa using s.tendsto_atTop_zero.norm) fun n => hr _

/-- Least squares preserves analytic bounds on shrinking the disc.
The required shrink factor accounts only for the measurement-map bound,
not the observed-data bound. -/
lemma bdisc_solve {A : ℝ} {s : 𝓡}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hs : ‖s‖ * A ≤ 1)
    (h0 : Coercive (F 0))
    (hF : ∀ x, ‖x‖ ≤ 1 → ∀ i, BDisc (fun t => F t x i) A)
    (hf : ∀ i, BDisc (fun t => f t i) B) :
    BDisc (fun t => solve (F (s * t)) (f (s * t))) B := by
  have a := zero_le_one.trans hA
  let G z := (F z).toContinuousLinearMap
  have g : BDisc G A := by
    rw [← div_one A]
    exact .clm_of_ball one_pos fun x hx => .pi a (hF x hx)
  have d := BDisc.pi hB hf
  have m := (Disc.const s).mul .id
  have small z (hz : ‖z‖ < 1) : ‖s * z‖ < 1 := by trop [hs, hA, hz]
  have stable z (hz : ‖z‖ < 1) (x : X) : ‖F 0 x - F (s * z) x‖ ≤ ‖z‖ * ‖F 0 x‖ := by
    refine ((G 0 - G (s * z)).le_opNorm x).trans ?_
    trop [g.norm_sub_le (by simp : ‖(0 : 𝓡)‖ < 1) (small z hz), hs, h0 x]
  refine (disc_solve h0 (fun z hz => ⟨_, ⟨norm_nonneg _, hz⟩, stable z hz⟩)
    (g.disc.compose_open m small) (d.disc.compose_open m small)).bdisc fun z hz => ?_
  exact (solve_le (transfer h0 hz (stable z hz)) _).trans (d.norm_le (small z hz))

end

variable {D Y : Type} {D₀ Y₀ : ℕ → Type} [Model D D₀] [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

/-- Near-internality in parameters; take `L` to be the inclusion when
the space of unknowns is a submodule. -/
lemma ni_solve {U : Set D} {F : D → X →ₗ[𝓡] (ι → 𝓡)} {f : D → ι → 𝓡}
    (hc : ∀ d ∈ U, Coercive (F d))
    (hF : ∀ x i, NearlyInternalOn (fun d => F d x i) U)
    (hf : ∀ i, NearlyInternalOn (fun d => f d i) U)
    (L : X →ₗ[𝓡] Y) :
    NearlyInternalOn (fun d => L (solve (F d) (f d))) U := by
  let b := Module.finBasis 𝓡 X
  have g : NearlyInternalOn (fun d => gram b (F d)) U :=
    NearlyInternalOn.of_entry fun _ _ => NearlyInternalOn.sum
      fun _ _ => NearlyInternalOn.mul (hF ..) (hF ..)
  have rhs : NearlyInternalOn (fun d j => F d (b j) ⬝ᵥ f d) U :=
    NearlyInternalOn.pi fun _ => NearlyInternalOn.sum fun _ _ => NearlyInternalOn.mul (hF ..) (hf _)
  exact ((g.matInv (fun d hd => det_ne b (hc d hd))).mulVec rhs).linear
    (L.comp b.equivFun.symm.toLinearMap)

end LeastSquares
end AnalyticDisc

end

end OAI.Analysis.AsymptoticField

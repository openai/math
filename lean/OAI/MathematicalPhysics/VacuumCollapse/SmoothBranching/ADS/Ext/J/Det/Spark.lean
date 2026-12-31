module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Spark lemma

A determinant alternative for the noncancellation step when sampling
on a level cube (ADS jfabric, "Sampling on a level cube").

`simultaneous`: Say there are finitely many colors. In each color
we are summing a finite list of bilinear-phase functions

`∑ᵢ bᵢ(x) aᵢ(y) exp(i Bᵢ(x,y))`

where x and y vary in a small ball in a real vector space. All the
`aᵢ` are everywhere nonzero, while we just require the `bᵢ` not to vanish
all at once; no other restrictions (in particular they need not be
continuous). The bilinear forms must be distinct within each color.
Then at some x,y every color's sum is nonzero.

* Choose many y's (columns). For each color we want any n-column minor
  to have nonzero determinant (n = list length). This will ensure that,
  no matter the nonzero vector of b's, there are < n vanishing columns.
  Then we use pigeonhole.
* To achieve this, view each determinant as an exponential sum in x.
  Choose the y's so that different permutations give distinct frequencies:
  a generic condition by distinctness of the B's. Then each determinant
  is nonzero at generic x, as exponential-polynomial terms with distinct
  frequencies are linearly independent and analytic.
* We use Baire residual filters (`residual`) to handle generic choices;
  only finite intersections are needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Spark

set_option autoImplicit false

noncomputable section

open Filter Topology Set

section char

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma analytic_avoid {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : X → Y} (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ)
    (hne : f ≠ g) :
    ∀ᶠ x in residual X, f x ≠ g x := by
  apply residual_of_dense_open
  · exact isOpen_ne_fun (continuousOn_univ.mp hf.continuousOn)
      (continuousOn_univ.mp hg.continuousOn)
  · intro x
    apply mem_closure_iff_frequently.mpr
    intro h
    exact hne (hf.eq_of_eventuallyEq hg (h.mono fun _ he => not_not.mp he))

def wave (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

def char (B : X →ₗ[ℝ] ℝ) : Multiplicative X →* ℂ where
  toFun x := wave (B x.toAdd)
  map_one' := by simp [wave]
  map_mul' := by simp [wave, add_mul, Complex.exp_add]

lemma char_injective : Function.Injective (char (X := X)) := by
  intro B C he
  ext x
  by_contra h
  let y := (Real.pi / (B x - C x)) • x
  have d : B y - C y = Real.pi := by
    simp only [y, map_smul, smul_eq_mul, ← mul_sub]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  have hy : Complex.exp ((B y) * Complex.I) = Complex.exp ((C y) * Complex.I) :=
    DFunLike.congr_fun he (Multiplicative.ofAdd y)
  have impossible := Complex.exp_pi_mul_I
  rw [← d, Complex.ofReal_sub, sub_mul, Complex.exp_sub, hy,
    div_self (Complex.exp_ne_zero _)] at impossible
  norm_num at impossible

variable [FiniteDimensional ℝ X]

lemma wave_analytic (B : X →ₗ[ℝ] ℝ) (x) :
    AnalyticAt ℝ (fun x => wave (B x)) x :=
  analyticAt_cexp.restrictScalars.comp <|
    ((Complex.ofRealCLM.analyticAt _).comp <|
      (LinearMap.toContinuousLinearMap B).analyticAt x).fun_mul analyticAt_const

lemma wave_sum {I : Type} [Fintype I] (a : I → ℂ) (ha : ∃ i, a i ≠ 0)
    (B : I → X →ₗ[ℝ] ℝ) (hB : Function.Injective B) :
    ∀ᶠ x in residual X, ∑ i, a i * wave (B i x) ≠ 0 := by
  let f : I → X → ℂ := fun i x => a i * wave (B i x)
  have hf : AnalyticOnNhd ℝ (∑ i, f i) univ := fun x _ =>
    Finset.analyticAt_sum _ fun i _ => analyticAt_const.fun_mul (wave_analytic (B i) x)
  change ∀ᶠ x in residual X, ∑ i, f i x ≠ 0
  simp_rw [← Finset.sum_apply]
  apply analytic_avoid hf analyticOnNhd_const
  intro h
  have li : LinearIndependent ℂ (fun i => (char (B i) : Multiplicative X → ℂ)) :=
    (linearIndependent_monoidHom ..).comp (char ∘ B) (char_injective.comp hB)
  obtain ⟨i, hi⟩ := ha
  refine hi (Fintype.linearIndependent_iff.mp li a ?_ i)
  funext x
  have hx := congrFun h x.toAdd
  rw [Finset.sum_apply] at hx ⊢
  exact hx

end char

open Equiv

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

section one
variable {I : Type} [Fintype I]
variable (B : I → X →ₗ[ℝ] X →ₗ[ℝ] ℝ)

/-- Frequencies of terms of a subdeterminant.
B is indexed by row. y determines each column. -/
def freq (y : I → X) (σ : Perm I) : X →ₗ[ℝ] ℝ :=
  ∑ i, (B (σ i)).flip (y i)

variable {M : Type}

lemma freq_spike [DecidableEq M] (c : I ↪ M) (σ : Perm I) (i : I) (x y : X) :
    freq B ((Pi.single (c i) y) ∘ c) σ x = B (σ i) x y := by
  simp only [freq, LinearMap.sum_apply, LinearMap.flip_apply, Function.comp_apply]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro k _ h; rw [Pi.single_eq_of_ne (c.injective.ne h), map_zero]
  · simp

variable [FiniteDimensional ℝ X] [Fintype M]

lemma freq_analytic (c : I ↪ M) (σ : Perm I) (x) :
    AnalyticOnNhd ℝ (fun y => freq B (y ∘ c) σ x) univ := by
  let L : (M → X) →ₗ[ℝ] ℝ := ∑ i, (B (σ i) x).comp (LinearMap.proj (c i))
  have h : (fun y => freq B (y ∘ c) σ x) = L := by
    funext y
    simp only [freq, L, LinearMap.sum_apply]; rfl
  rw [h]
  exact fun y _ => (LinearMap.toContinuousLinearMap L).analyticAt y

lemma freq_avoid (hB : Function.Injective B) (c : I ↪ M) :
    ∀ᶠ y in residual _, Function.Injective (freq B (y ∘ c)) := by
  classical
  refine eventually_all.mpr fun σ => eventually_all.mpr fun τ => ?_
  by_cases h : σ = τ
  · exact Eventually.of_forall fun _ _ => h
  obtain ⟨i, hi⟩ := not_forall.mp (mt Equiv.ext h)
  obtain ⟨x, z, hx⟩ : ∃ x z, B (σ i) x z ≠ B (τ i) x z := by
    by_contra! h'
    exact hB.ne hi (by ext; apply h')
  have av : ∀ᶠ y in residual _, freq B (y ∘ c) σ x ≠ freq B (y ∘ c) τ x := by
    apply analytic_avoid (freq_analytic B c σ x) (freq_analytic B c τ x)
    intro he
    apply hx
    rw [← freq_spike B c, ← freq_spike B c τ]
    exact congrFun he _
  exact av.mono fun _ hy he => (hy (DFunLike.congr_fun he x)).elim

lemma escape (a : I → X → ℂ) (y : I → X) (ha : ∀ i k, a i (y k) ≠ 0)
    (hf : Function.Injective (freq B y)) :
    ∀ᶠ x in residual _, ∀ b : I → ℂ, b ≠ 0 →
      ∃ k, ∑ i, b i * (a i (y k) * wave (B i x (y k))) ≠ 0 := by
  classical
  let d (σ : Perm I) : ℂ := (Perm.sign σ : ℤ) * ∏ k, a (σ k) (y k)
  have hd : d 1 ≠ 0 := by
    simp only [d, map_one, Units.val_one, Int.cast_one, one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => ha _ k
  filter_upwards [wave_sum d ⟨1, hd⟩ _ hf] with x hx b hb
  let A : Matrix I I ℂ := Matrix.of fun i k => a i (y k) * wave (B i x (y k))
  have inv : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_apply']
    convert hx using 1
    apply Finset.sum_congr rfl
    intro σ _
    simp [A, d, freq, wave, LinearMap.sum_apply, Finset.sum_mul,
      Complex.exp_sum, Finset.prod_mul_distrib, mul_assoc]
  rw [← Matrix.vecMul_injective_of_isUnit inv |>.ne_iff] at hb
  rw [Matrix.zero_vecMul] at hb
  exact Function.ne_iff.mp hb

end one

lemma pick {Y : Type} [TopologicalSpace Y] [BaireSpace Y] {z : Y} {p q : Y → Prop}
    (hp : ∀ᶠ y in residual Y, p y) (hq : ∀ᶠ y in 𝓝 z, q y) :
    ∃ y, p y ∧ q y :=
  let hp' : ∃ᶠ y in 𝓝 z, p y :=
    mem_closure_iff_frequently.mp (dense_of_mem_residual hp z)
  (hp'.and_eventually hq).exists

lemma simultaneous_column {J M : Type} [Fintype J] [Fintype M]
    (I : J → Type) [∀ j, Fintype (I j)]
    (many : ∑ j, Fintype.card (I j) < Fintype.card M)
    {P : M → J → Prop} (good : ∀ j (c : I j ↪ M), ∃ i, P (c i) j) :
    ∃ m, ∀ j, P m j := by
  classical
  by_contra! h
  choose f bad using h
  rw [← Fintype.card_congr (sigmaFiberEquiv f), Fintype.card_sigma] at many
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt many
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le hj.le
  obtain ⟨i, hi⟩ := good j (c.trans (Function.Embedding.subtype _))
  apply bad (c i).1
  rw [(c i).2]
  exact hi

/-- Simultaneous escape from modulated bilinear cancellations. -/
public theorem simultaneous [FiniteDimensional ℝ X] {J : Type} [Finite J]
    (I : J → Type) [∀ j, Fintype (I j)]
    (B : ∀ j, I j → X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (hB : ∀ j, Function.Injective (B j))
    (a b : ∀ j, I j → X → ℂ) {U : Set X} (hU : U ∈ 𝓝 0)
    (ha : ∀ j i y, y ∈ U → a j i y ≠ 0)
    (hb : ∀ j x, x ∈ U → ∃ i, b j i x ≠ 0) :
    ∃ x ∈ U, ∃ y ∈ U, ∀ j, ∑ i, b j i x *
      (a j i y * Complex.exp ((B j i x y : ℂ) * Complex.I)) ≠ 0 := by
  classical
  cases nonempty_fintype J
  have := FiniteDimensional.complete ℝ X
  let M := Fin ((∑ j, Fintype.card (I j)) + 1)
  have aq : ∀ᶠ y : M → X in 𝓝 0, ∀ m, y m ∈ U :=
    eventually_all.mpr fun m => (tendsto_pi_nhds.mp tendsto_id m).eventually hU
  have ap : ∀ᶠ y in residual _, ∀ j (c : I j ↪ M),
      Function.Injective (freq (B j) (y ∘ c)) :=
    eventually_all.mpr fun j => eventually_all.mpr fun c =>
      freq_avoid (B j) (hB j) c
  obtain ⟨y, hy, hUy⟩ := pick ap aq
  let P (x : X) (m : M) (j : J) :=
    ∑ i, b j i x * (a j i (y m) * wave (B j i x (y m))) ≠ 0
  have cp : ∀ᶠ x in residual _, ∀ j (c : I j ↪ M), x ∈ U → ∃ k, P x (c k) j := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun c => ?_
    filter_upwards [escape (B j) (a j) (y ∘ c)
      (fun i k => ha j i _ (hUy _)) (hy j c)] with x h hx
    exact h (fun i => b j i x) (Function.ne_iff.mpr (hb j x hx))
  obtain ⟨x, hx, hUx⟩ := pick cp (show ∀ᶠ x in 𝓝 0, x ∈ U from hU)
  obtain ⟨m, hm⟩ := simultaneous_column I (P := P x) (by simp [M])
    (fun j c => hx j c hUx)
  exact ⟨x, hUx, y m, hUy m, hm⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Spark

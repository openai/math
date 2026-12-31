module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Refined
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Refining the primary layout

This file proves `Refined`, for imposing genericity amidst *exact*
algebraic and analytic equations of the reflecting construction.
It includes the translation argument and slope tuning in the proof
of “Rates on the radial family” (ADS); compare also
“Nondegeneracy with the slope constraint”.

The initial perturbation of both centers and radii, achieving joint
algebraic independence, is a way to simplify the reasoning about
the various exclusions. For this we arrange to use an odd number
of membranes and an algebraic rank condition, “pivots”, so that the
mass vector can absorb general geometric perturbations. Then for
genericity we only need the common translation and width choices.
(`Refined` allows the output to fail `Shape`: the actual shape,
blue-shift etc. checks will be performed with the *perturbed* design,
using that force balance is exact and that we may demand arbitrarily
small perturbations.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Refine

set_option autoImplicit false

noncomputable section

open Filter Set Topology
open scoped Real

variable {n : ℕ}

/-! ## Genericity toolkit

We use the Baire filter for the various exclusions. -/

section Residual

lemma nearby {X : Type} [TopologicalSpace X] [BaireSpace X] {x : X} {P Q : X → Prop}
    (hp : ∀ᶠ y in 𝓝 x, P y) (hq : ∀ᶠ y in residual X, Q y) : ∃ y, P y ∧ Q y := by
  have h := mem_closure_iff_frequently.mp (dense_of_mem_residual hq x)
  obtain ⟨y, h1, h2⟩ := (h.and_eventually hp).exists
  exact ⟨y, h2, h1⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma generically_ne {f g : E → ℝ}
    (hf : ∀ x, AnalyticAt ℝ f x) (hg : ∀ x, AnalyticAt ℝ g x)
    (hne : f ≠ g) : ∀ᶠ x in residual E, f x ≠ g x := by
  apply residual_of_dense_open
  · exact isOpen_ne_fun (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt)
      (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt)
  · intro x
    rw [mem_closure_iff_frequently]
    change ∃ᶠ y in 𝓝 x, f y ≠ g y
    simp only [Filter.Frequently, ne_eq, not_not]
    exact fun eq => hne (AnalyticOnNhd.eq_of_eventuallyEq (fun y _ => hf y)
      (fun y _ => hg y) eq)

lemma countablePoly {σ A : Type} [Countable σ] [CommRing A] [Countable A] :
    Countable (MvPolynomial σ A) :=
  (AddMonoidAlgebra.coeffEquiv : MvPolynomial σ A ≃ ((σ →₀ ℕ) →₀ A)).injective.countable

open MvPolynomial
variable (A : Type) [CommRing A] [Countable A] [Algebra A ℝ] {ι : Type} [Countable ι]

lemma generically_ai {f : E → ι → ℝ}
    (hf : ∀ i x, AnalyticAt ℝ (fun y => f y i) x)
    (free : ∀ p : MvPolynomial ι A, (∀ y, aeval (f y) p = 0) → p = 0) :
    ∀ᶠ y in residual E, AlgebraicIndependent A (f y) := by
  have := countablePoly (σ := ι) (A := A)
  simp only [algebraicIndependent_iff, eventually_countable_forall]
  intro p
  by_cases h : p = 0
  · exact Eventually.of_forall (fun y _ => h)
  apply Eventually.mono (generically_ne (f := fun y => aeval (f y) p) _
    (g := fun _ => 0) (fun _ => analyticAt_const) (fun eq => h (free p (congrFun eq))))
    (fun y ne eq => (ne eq).elim)
  clear h
  intro x
  induction p using induction_on with
  | C a => simp only [aeval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hf i x)

lemma generically_ai_of_pos [FaithfulSMul A ℝ] {f : E → ι → ℝ}
    (hf : ∀ i x, AnalyticAt ℝ (fun y => f y i) x)
    (free : ∀ z, (∀ i, 0 < z i) → ∃ y, f y = z) :
    ∀ᶠ y in residual E, AlgebraicIndependent A (f y) := by
  apply generically_ai A hf
  intro p hp
  apply map_injective (algebraMap A ℝ) (FaithfulSMul.algebraMap_injective A ℝ)
  apply funext_set (fun _ => Ioi 0) (fun _ => Ioi_infinite 0)
  intro z hz
  obtain ⟨y, rfl⟩ := free z (fun i => hz i (mem_univ _))
  rw [map_zero, map_zero, eval_map]
  exact hp y

end Residual

/-! ## Freedom under the force constraints -/

section Force

open Matrix

variable {A : Matrix (Fin n) (Fin n) ℝ}

lemma odd_kernel (h : Odd n) (hs : Aᵀ = -A) : ∃ y ≠ 0, A *ᵥ y = 0 := by
  rw [exists_mulVec_eq_zero_iff]
  have e := det_transpose A
  rw [hs, det_neg, Fintype.card_fin, h.neg_one_pow] at e
  linarith only [e]

lemma single_entry (i j : Fin n) (v : Fin n → ℝ) :
    single i j (1 : ℝ) *ᵥ v = Pi.single i (v j) := by
  rw [single_mulVec, one_mul]
  rfl

lemma ortho (hs : Aᵀ = -A) (x y : Fin n → ℝ) :
    x ⬝ᵥ A *ᵥ y = -(y ⬝ᵥ A *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, neg_mulVec,
    neg_dotProduct, dotProduct_comm _ y]

/-- The two pivots suffice: after adding a pinning entry on the diagonal
at just one pivot, we get an invertible matrix. The odd size matters! -/
lemma pin {m : Fin n → ℝ} {i j : Fin n} (ho : Odd n) (hs : Aᵀ = -A)
    (h : A *ᵥ m = 0) (hm : m i ≠ 0)
    (hp : ∀ x : Fin n → ℝ, x i = 0 → x j = 0 → A *ᵥ x = 0 → x = 0) :
    (A + single i i (1 : ℝ)).det ≠ 0 := by
  intro heq
  obtain ⟨x, hx, ex⟩ := exists_mulVec_eq_zero_iff.mpr heq
  rw [add_mulVec, single_entry] at ex
  have xi : x i = 0 := by
    have ey := congrArg (m ⬝ᵥ ·) ex
    rw [dotProduct_add, ortho hs, h, dotProduct_zero, neg_zero,
      zero_add, dotProduct_single, dotProduct_zero] at ey
    exact (mul_eq_zero.mp ey).resolve_left hm
  rw [xi, Pi.single_zero, add_zero] at ex
  have xj : x j ≠ 0 := fun e => hx (hp _ xi e ex)
  -- Skew modification at the two pivots.
  have ss : (A + (single i j 1 - single j i 1))ᵀ = - (A + (single i j 1 - single j i 1)) := by
    rw [transpose_add, hs, transpose_sub, transpose_single, transpose_single,
      neg_add, neg_sub]
  obtain ⟨y, hy, ey⟩ := odd_kernel ho ss
  rw [add_mulVec, sub_mulVec, single_entry, single_entry] at ey
  have swap (z : Fin n → ℝ) (hz : A *ᵥ z = 0) : z i * y j = z j * y i := by
    have e := congrArg (z ⬝ᵥ ·) ey
    rw [dotProduct_add, ortho hs, hz, dotProduct_zero, neg_zero, zero_add,
      dotProduct_sub, dotProduct_single, dotProduct_single, dotProduct_zero] at e
    exact sub_eq_zero.mp e
  have e := (swap x ex).symm
  rw [xi, zero_mul] at e
  have yi := (mul_eq_zero.mp e).resolve_left xj
  have f := swap m h
  rw [yi, mul_zero] at f
  have yj := (mul_eq_zero.mp f).resolve_left hm
  rw [yi, yj, Pi.single_zero, Pi.single_zero, sub_self, add_zero] at ey
  exact hy (hp _ yi yj ey)

lemma kernel_persists {m : Fin n → ℝ} {i : Fin n}
    (h : A *ᵥ m = 0) (hm : m i ≠ 0)
    (hd : (A + single i i (1 : ℝ)).det ≠ 0)
    {P : (Fin n → ℝ) → Prop} (hp : ∀ᶠ x in 𝓝 m, P x) :
    ∀ᶠ C in 𝓝 A, Cᵀ = -C → ∃ x, C *ᵥ x = 0 ∧ P x := by
  let B := fun C => C + single i i (1 : ℝ)
  let e : Fin n → ℝ := Pi.single i (m i)
  let x := fun C => (B C)⁻¹ *ᵥ e
  have xA : x A = m := by
    have eA : B A *ᵥ m = e := by
      unfold B
      rw [add_mulVec, h, single_entry, zero_add]
    unfold x
    rw [← eA, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]
  have hc : Continuous B := continuous_id.add continuous_const
  have xt : Tendsto x (𝓝 A) (𝓝 m) := by
    rw [← xA]
    have hi : ContinuousAt Inv.inv (B A) := by
      apply continuousAt_matrix_inv
      simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hd)
    exact ((continuous_id.matrix_mulVec (continuous_const (y := e))).continuousAt.comp
      (hi.comp hc.continuousAt)).tendsto
  have px := xt.eventually (hp.and ((continuous_apply i).continuousAt.eventually_ne hm))
  filter_upwards [px, hc.matrix_det.continuousAt.eventually_ne hd] with C px hdet hs
  refine ⟨x C, ?_, px.1⟩
  have hBx : B C *ᵥ x C = Pi.single i (m i) := by
    unfold x
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  unfold B at hBx
  rw [add_mulVec, single_entry] at hBx
  have hr := congrArg (x C ⬝ᵥ ·) hBx
  have hh : x C ⬝ᵥ C *ᵥ x C = 0 := by linarith only [ortho hs (x C) (x C)]
  rw [dotProduct_add, hh, zero_add, dotProduct_single, dotProduct_single] at hr
  rw [mul_left_cancel₀ px.2 hr] at hBx
  exact add_eq_right.mp hBx

abbrev Sites (n : ℕ) := Fin n ⊕ Fin n → ℝ

def sites (p : Pattern n) : Sites n := Sum.elim p.T p.R

def mat (v : Sites n) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => Pair.f (v (.inl i) - v (.inl j)) (v (.inr i) + v (.inr j))

lemma skew (v : Sites n) : (mat v)ᵀ = -mat v := by
  have odd (x y : ℝ) : Pair.f (-x) y = -Pair.f x y := by
    unfold Pair.f
    rw [neg_sq, neg_mul, neg_div]
  ext i j
  change Pair.f (v (.inl j) - v (.inl i)) (v (.inr j) + v (.inr i)) =
    -Pair.f (v (.inl i) - v (.inl j)) (v (.inr i) + v (.inr j))
  rw [← odd, neg_sub, add_comm]

lemma matCont (p : Pattern n) (hr : ∀ i, 0 < p.R i) : ContinuousAt mat (sites p) := by
  unfold mat
  apply (continuous_id.matrixOf).continuousAt.comp
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  have hi : 0 < sites p (.inr i) := hr _
  have hj : 0 < sites p (.inr j) := hr _
  fun_prop (disch := positivity)

lemma matKernel (p : Pattern n) (x : Fin n → ℝ) :
    mat (sites p) *ᵥ x = 0 ↔ ∀ l, ∑ j, x j * p.pull l j = 0 := by
  change (fun l => ∑ j, p.pull l j * x j) = 0 ↔ _
  rw [funext_iff]
  simp only [Pi.zero_apply, mul_comm (p.pull _ _)]

end Force

def Close (p q : Pattern n) (ε : ℝ) : Prop :=
  ∀ k, |q.T k - p.T k| < ε ∧ |q.R k - p.R k| < ε ∧ |q.m k - p.m k| < ε

lemma close_coords {ι : Type} [Finite ι] (x : ι → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ i, |y i - x i| < ε := by
  refine eventually_all.mpr fun i => ?_
  exact (continuous_apply i).continuousAt (x := x) (Metric.ball_mem_nhds (x i) he)

lemma ana_coord {ι : Type} [Fintype ι] (i : ι) (x : ι → ℝ) :
    AnalyticAt ℝ (fun y => y i) x :=
  (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _

lemma chooseSites (p : Pattern n) (ho : Odd n)
    (hr : ∀ i, 0 < p.R i) (hm : ∀ i, 0 < p.m i) (hf : p.Force)
    (i j : Fin n) (hp : p.Pivots i j) {ε : ℝ} (he : 0 < ε) :
    ∃ q : Pattern n, q.Force ∧ Close p q ε ∧ AlgebraicIndependent ℤ (sites q) := by
  have hs := (matKernel p p.m).mpr hf
  have hi := (hm i).ne'
  have hd := pin (j := j) ho (skew _) hs hi (fun x xi xj hx =>
    funext (hp x xi xj ((matKernel _ _).mp hx)))
  have hevent := (matCont p hr).tendsto.eventually
    (kernel_persists hs hi hd (close_coords p.m he))
  obtain ⟨v, ⟨hnear, hv⟩, hai⟩ := nearby ((close_coords (sites p) he).and hevent)
    (generically_ai_of_pos ℤ (f := id) ana_coord (fun z _ => ⟨z, rfl⟩))
  obtain ⟨x, hx, hxc⟩ := hv (skew _)
  let q : Pattern n := ⟨fun i => v (.inl i), fun i => v (.inr i), x⟩
  have hq : sites q = v := funext (by rintro (_ | _) <;> rfl)
  rw [← hq] at hx hai
  exact ⟨q, (matKernel q x).mp hx,
    fun i => ⟨hnear (.inl i), hnear (.inr i), hxc i⟩, hai⟩

/-! ## Translations

We still have the free parameter of common translation, which is
enough to distinguish several analytic functions of interest.
First, the wind speeds depend on the translation solely via the chosen
level of the optical Hamiltonian. This level already has nonzero
derivative, by our target radial acceleration.
-/

section Wind

lemma pairShiftDer (t r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun s => Pair.F (-(t + s)) r) (Pair.f (-t) r) 0 := by
  have hn := (((hasDerivAt_id' (0 : ℝ)).const_add t).neg).pow 2
  have hd := hn.add_const (r ^ 2)
  have h : (-(t + 0)) ^ 2 + r ^ 2 ≠ 0 := by positivity
  have H := ((hd.log h).neg.div_const 2).add (hn.div hd h)
  apply H.congr_deriv
  unfold Pair.f
  simp only [Pi.pow_apply, Pi.neg_apply, add_zero] at h ⊢
  field_simp
  ring

lemma pairShiftAna (t r : ℝ) (hr : 0 < r) (s : ℝ) :
    AnalyticAt ℝ (fun u => Pair.F (-(t + u)) r) s := by
  have hn : AnalyticAt ℝ (fun u => (-(t + u)) ^ 2) s :=
    ((analyticAt_const.add analyticAt_id).neg).pow _
  have hd := hn.add (analyticAt_const (v := r ^ 2))
  have h : 0 < (-(t + s)) ^ 2 + r ^ 2 := by positivity
  exact ((hd.log h).neg.div_const).add (hn.div hd h.ne')

lemma wind_shift (p : Pattern n) (i : Fin n) :
    (fun s => (p.shift s).wind i) =
      fun s => p.wind i - ((p.shift s).level - p.level) / (2 * p.R i) := by
  funext s
  have e (L K D S r : ℝ) :
      D - (L - S + r * D) / (2 * r) =
        D - (K - S + r * D) / (2 * r) - (L - K) / (2 * r) := by ring
  simp only [Pattern.wind, Pattern.lock, Pattern.dilation, Pattern.shift,
    add_sub_add_right_eq_sub]
  exact e ..

lemma wind_generic (p : Pattern n) (hp : p.Shape) :
    ∀ᶠ s in residual ℝ, (∀ i, (p.shift s).wind i ≠ 0) ∧ Function.Injective (p.shift s).wind := by
  have dl : HasDerivAt (fun s => (p.shift s).level) p.equator 0 :=
    HasDerivAt.fun_sum (fun i _ => (pairShiftDer _ _ (hp.R_pos i)).const_mul (p.m i))
  have al (x) : AnalyticAt ℝ (fun s => (p.shift s).level) x :=
    Finset.analyticAt_fun_sum _ (fun i _ =>
      analyticAt_const.mul (pairShiftAna _ _ (hp.R_pos i) _))
  have dw (i) : HasDerivAt (fun s => (p.shift s).wind i)
      (-(p.equator / (2 * p.R i))) 0 := by
    rw [wind_shift]
    exact ((dl.sub_const _).div_const _).const_sub _
  have aw (i x) : AnalyticAt ℝ (fun s => (p.shift s).wind i) x := by
    rw [wind_shift]
    exact analyticAt_const.sub (((al x).sub analyticAt_const).div_const)
  have h0 : p.equator ≠ 0 := (lt_trans (by norm_num) hp.equator).ne'
  refine Eventually.and (eventually_all.mpr fun i =>
    generically_ne (aw i) (fun _ => analyticAt_const) ?_) ?_
  · intro e
    have d := dw i
    rw [e] at d
    exact neg_ne_zero.mpr (div_ne_zero h0 (mul_ne_zero two_ne_zero (hp.R_pos i).ne'))
      (d.unique (hasDerivAt_const _ _))
  · have inj (i j : Fin n) : ∀ᶠ s in residual ℝ,
        (p.shift s).wind i = (p.shift s).wind j → i = j := by
      by_cases h : i = j
      · exact Eventually.of_forall (fun _ _ => h)
      have ne : (fun s => (p.shift s).wind i) ≠ (fun s => (p.shift s).wind j) := by
        intro e
        have d := dw i
        rw [e] at d
        have m := neg_inj.mp (d.unique (dw j))
        rw [div_eq_mul_inv, div_eq_mul_inv] at m
        have r := inv_inj.mp (mul_left_cancel₀ h0 m)
        exact h (hp.R_inj (mul_left_cancel₀ two_ne_zero r))
      exact (generically_ne (aw i) (aw j) ne).mono (fun s ns e => (ns e).elim)
    exact eventually_all.mpr fun i => eventually_all.mpr (inj i)

end Wind

/-! Next, pairwise separation. Here we use that the squeezing is
nontrivial: a variance depends nontrivially on common translation. -/

section Separation

def variance (g r t : ℝ) :=
  ((2 * t) ^ 2 * r ^ 2 * g + (r ^ 2 - t ^ 2) ^ 2 / g) / (t ^ 2 + r ^ 2) ^ 2

variable {g r : ℝ}

lemma variance_pos (hg : 0 < g) (hr : 0 < r) (t) : 0 < variance g r t := by
  unfold variance
  by_cases h : t = 0
  · rw [h, zero_pow (by decide : 2 ≠ 0), sub_zero]
    positivity
  positivity

lemma variance_ana (hr : 0 < r) (T s : ℝ) (g : ℝ) :
    AnalyticAt ℝ (fun u => variance g r (T + u)) s := by
  have a : AnalyticAt ℝ (fun u => T + u) s := analyticAt_const.add analyticAt_id
  unfold variance
  exact ((((analyticAt_const.mul a).pow 2).mul analyticAt_const).mul analyticAt_const |>.add
    (((analyticAt_const.sub (a.pow 2)).pow 2).div_const)).div
    (((a.pow 2).add analyticAt_const).pow 2)
    (show ((T + s) ^ 2 + r ^ 2) ^ 2 ≠ 0 from by positivity)

lemma variance_varies (hg : 0 < g) (hs : g ≠ 1) (hr : 0 < r) :
    variance g r 0 ≠ variance g r r := by
  have e : variance g r 0 = 1 / g := by
    unfold variance
    simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, zero_add]
    field_simp
    ring
  have f : variance g r r = g := by
    unfold variance
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
    field_simp
    ring
  rw [e, f]
  intro eq
  have sq : (1 : ℝ) ^ 2 = g ^ 2 := by
    rw [one_pow, pow_two]
    exact (div_eq_iff hg.ne').mp eq
  exact hs ((sq_eq_sq₀ hg.le zero_le_one).mp sq.symm)

def Separated (p : Plan n) : Prop :=
  ∀ i j, i ≠ j → p.V i (p.tau i j) * p.C j ≠ p.V j (p.tau i j) / p.g

lemma tau_shift (p : Plan n) (i j : Fin n) (h : p.T i ≠ p.T j) (s) :
    (p.shift s).tau i j = p.tau i j + s := by
  have h' := sub_ne_zero.mpr h
  simp only [Pattern.tau, Plan.shift, Pattern.shift, add_sub_add_right_eq_sub]
  field_simp
  ring

lemma V_shift (p : Plan n) (i : Fin n) (s t) : (p.shift s).V i (t + s) = p.V i t := by
  simp only [Plan.V, Plan.shift, Pattern.shift, add_sub_add_right_eq_sub]

lemma separation (p : Plan n) (hp : p.Shape) (hg : 0 < p.g) (hs : p.g ≠ 1) :
    ∀ᶠ s in residual ℝ, Separated (p.shift s) := by
  refine eventually_countable_forall.mpr fun i =>
    eventually_countable_forall.mpr fun j =>
      eventually_countable_forall.mpr fun hij => ?_
  have hr := hp.R_pos j
  let a := p.V i (p.tau i j)
  let b := p.V j (p.tau i j) / p.g
  have ha : 0 < a := by
    have := hp.R_pos i
    unfold a Plan.V
    positivity
  have h : ∀ᶠ s in residual ℝ, a * variance p.g (p.R j) (p.T j + s) ≠ b := by
    refine generically_ne (fun s => analyticAt_const.mul (variance_ana hr _ s _))
      (fun _ => analyticAt_const) ?_
    intro eq
    have all (t) : a * variance p.g (p.R j) t = b := by
      simpa only [add_sub_cancel] using congrFun eq (t - p.T j)
    exact variance_varies hg hs hr (mul_left_cancel₀ ha.ne' ((all _).trans (all _).symm))
  refine h.mono fun s hne => ?_
  rw [tau_shift _ _ _ (hp.T_inj.ne hij), V_shift, V_shift]
  exact hne

end Separation

/-! Finally the slope equation is a single linear constraint on the
vector of inverse widths. Its normal vector depends nontrivially
(projectively) on translation. Away from a discrete set it is not
parallel to its translation-derivative. -/

section Slope

lemma wronsk {f g : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x)
    (hg : ∀ x, AnalyticAt ℝ g x) (z) (fz : ∀ x, f x = 0 ↔ x = z) (gz : g z ≠ 0) :
    ∀ᶠ s in residual ℝ, deriv f s * g s ≠ f s * deriv g s := by
  refine generically_ne (fun x => (hf x).deriv.mul (hg x))
    (fun x => (hf x).mul (hg x).deriv) ?_
  intro eq
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp ((hg z).continuousAt.eventually_ne gz)
  have hd (x : ℝ) (hx : x ∈ Metric.ball z r) : HasDerivAt (f / g) 0 x := by
    have df := (hf x).differentiableAt.hasDerivAt
    have dg := (hg x).differentiableAt.hasDerivAt
    apply (df.div dg (h hx)).congr_deriv
    rw [congrFun eq x, sub_self, zero_div]
  have H : ∀ᶠ x in 𝓝[≠] z, x ∈ Metric.ball z r ∧ x ≠ z :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr))
      self_mem_nhdsWithin
  obtain ⟨x, hx, hne⟩ := H.exists
  have eqn : f x / g x = f z / g z :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
      (f := f / g) (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd y hy).deriv) hx (Metric.mem_ball_self hr)
  rw [(fz z).mpr rfl, zero_div] at eqn
  exact div_ne_zero (mt (fz x).mp hne) (h hx) eqn

def normal (p : Plan n) (i : Fin n) := p.kick i / √(p.C i)
def coef (p : Plan n) (i : Fin n) (s : ℝ) := normal (p.shift s) i

lemma coef_ana (p : Plan n) (hg : 0 < p.g) (i : Fin n) (hr : 0 < p.R i) (s : ℝ) :
    AnalyticAt ℝ (coef p i) s := by
  have a : AnalyticAt ℝ (fun u => p.T i + u) s := analyticAt_const.add analyticAt_id
  have hk : AnalyticAt ℝ (fun u => (p.shift u).kick i) s :=
    ((analyticAt_const (v := 2 * p.m i)).mul (a.neg.pow 3)).div
      (((a.pow 2).add (analyticAt_const (v := p.R i ^ 2))).pow 2)
      (show ((p.T i + s) ^ 2 + p.R i ^ 2) ^ 2 ≠ 0 from by positivity)
  have hv : AnalyticAt ℝ (fun u => (p.shift u).C i) s := variance_ana hr _ s _
  have vp (u : ℝ) : 0 < (p.shift u).C i := variance_pos hg hr _
  have sq : AnalyticAt ℝ (fun u => √((p.shift u).C i)) s := by
    simpa only [Function.comp_def, Real.exp_half, Real.exp_log (vp _)] using
      ((hv.log (vp s)).div_const (c := 2)).rexp
  exact hk.div sq (Real.sqrt_pos.mpr (vp s)).ne'

lemma normal_zero (p : Plan n) (hg : 0 < p.g) (i : Fin n) (hr : 0 < p.R i)
    (hm : 0 < p.m i) : normal p i = 0 ↔ p.T i = 0 := by
  have hc : 0 < p.C i := variance_pos hg hr _
  unfold normal Pattern.kick
  rw [div_eq_zero_iff, or_iff_left (Real.sqrt_pos.mpr hc).ne',
    div_eq_zero_iff, or_iff_left (by positivity),
    mul_eq_zero, or_iff_right (by positivity),
    pow_eq_zero_iff (by decide : 3 ≠ 0), neg_eq_zero]

/-- A rank-two minor for value and derivative of the slope constraint. -/
def RankTwo (p : Plan n) : Prop :=
  ∃ d : Fin n → ℝ, (∀ i, HasDerivAt (coef p i) (d i) 0) ∧
    ∃ i j, d i * normal p j ≠ normal p i * d j

lemma rank_two (p : Plan n) (hp : p.Shape) (hg : 0 < p.g) (i j : Fin n) (hne : i ≠ j) :
    ∀ᶠ s in residual ℝ, RankTwo (p.shift s) := by
  have a (k) := coef_ana p hg k (hp.R_pos k)
  have z (k x) : coef p k x = 0 ↔ x = -p.T k :=
    (normal_zero (p.shift x) hg k (hp.R_pos k) (hp.m_pos k)).trans
      (show p.T k + x = 0 ↔ _ by rw [add_comm]; exact eq_neg_iff_add_eq_zero.symm)
  have hz : coef p j (-p.T i) ≠ 0 :=
    fun e => hne (hp.T_inj (neg_inj.mp ((z _ _).mp e)))
  refine (wronsk (a i) (a j) _ (z i) hz).mono fun s hs =>
    ⟨fun k => deriv (coef p k) s, fun k => ?_, i, j, hs⟩
  have e : coef (p.shift s) k = fun u => coef p k (s + u) := by
    funext u
    simp only [coef, Plan.shift, Pattern.shift, add_assoc]
  rw [e]
  have d : HasDerivAt (coef p k) (deriv (coef p k) s) (s + 0) := by
    rw [add_zero]
    exact (a k s).differentiableAt.hasDerivAt
  exact (d.comp 0 ((hasDerivAt_id' 0).const_add s)).congr_deriv (mul_one _)

end Slope

/-! ## Width choice

We now have to solve the slope equation by choosing widths. We use raw
parameters suggesting inverse widths and minority frequencies, and
project onto the constraint hyperplane by changing one of these — the
inverse width for the single chamber at positive time, say chamber a. -/

section Width

abbrev Row (n : ℕ) := Fin n → ℝ

def project (v : Row n) (a : Fin n) (x : Row n) :=
  x - Pi.single a ((v ⬝ᵥ x) / v a)

lemma proj_plane {v : Row n} {a : Fin n} (h : v a ≠ 0) (x) :
    v ⬝ᵥ project v a x = 0 := by
  rw [project, dotProduct_sub, dotProduct_single, mul_div_cancel₀ _ h, sub_self]

lemma proj_eq {v x : Row n} (h : v ⬝ᵥ x = 0) (a) : project v a x = x := by
  rw [project, h, zero_div, Pi.single_zero, sub_zero]

lemma proj_other (v : Row n) {a i : Fin n} (x) (hi : i ≠ a) :
    project v a x i = x i := by
  rw [project, Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero]

def adjust (p : Plan n) (a : Fin n) (x : Sites n) : Plan n :=
  { p with
    ip := project (normal p) a (fun i => x (.inl i))
    fm := fun i => x (.inr i) }

lemma adj_other (p : Plan n) {a i : Fin n} (hi : i ≠ a) (x) :
    (adjust p a x).ip i = x (.inl i) :=
  proj_other _ _ hi

lemma ana_adj (p : Plan n) (a i : Fin n) (x) :
    AnalyticAt ℝ (fun y => (adjust p a y).ip i) x := by
  by_cases hi : i = a
  · subst i
    simp only [adjust, project, Pi.sub_apply, Pi.single_eq_same, dotProduct]
    exact (ana_coord _ x).sub ((Finset.analyticAt_fun_sum _
      (fun j _ => analyticAt_const.mul (ana_coord _ x))).div_const)
  · simp only [adj_other _ hi]
    exact ana_coord _ x

abbrev Deleted (i : Fin n) := {j : Fin n // j ≠ i}

/-- Hits arbitrary coordinate values away from *any* one chamber.
For echo tests this freedom to choose the forgotten coordinate is useful. -/
lemma adj_free (p : Plan n) (a i : Fin n) (h : normal p i ≠ 0)
    (u : Deleted i → ℝ) (z : Fin n → ℝ) :
    ∃ x, (∀ j : Deleted i, (adjust p a x).ip j.1 = u j) ∧ (adjust p a x).fm = z := by
  let v (j) := if hj : j ≠ i then u ⟨j, hj⟩ else 0
  refine ⟨Sum.elim (project (normal p) i v) z, fun j => ?_, rfl⟩
  change project _ a (project _ i v) j.1 = u j
  rw [proj_eq (proj_plane h v), proj_other _ _ j.2]
  exact dite_eq_left j.2

lemma width_generic [AlgebraBase] (p : Plan n) (a : Fin n)
    (hn : ∀ i, normal p i ≠ 0) :
    ∀ᶠ x in residual (Sites n), (adjust p a x).Widths := by
  let A := AlgebraBase.base p.g p.toPattern
  have : Countable A := AlgebraBase.countable ..
  refine eventually_all.mpr fun i => ?_
  change ∀ᶠ x in _, AlgebraicIndependent A (fun j : Deleted i => (adjust p a x).ip j.1)
  refine generically_ai_of_pos A (fun j => ana_adj p a j.1) ?_
  intro u _
  obtain ⟨x, hx, _⟩ := adj_free p a i (hn i) u 0
  exact ⟨x, funext hx⟩

lemma join_ai {ι κ : Type} [Countable ι] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Countable κ] {r : ι → ℝ}
    (hr : AlgebraicIndependent ℤ r)
    {f : E → κ → ℝ}
    (hf : ∀ i x, AnalyticAt ℝ (fun y => f y i) x)
    (free : ∀ z, (∀ i, 0 < z i) → ∃ y, f y = z) :
    ∀ᶠ y in residual E, AlgebraicIndependent ℤ (Sum.elim r (f y)) := by
  have := countablePoly (σ := ι) (A := ℤ)
  have h := hr.aevalEquiv.symm.injective.countable
  refine (generically_ai_of_pos (Algebra.adjoin ℤ (range r)) hf free).mono fun y hy => ?_
  have g := (hr.sumElim hy).comp (Equiv.sumComm ι κ) (Equiv.sumComm ι κ).injective
  have e : Sum.elim r (f y) = Sum.elim (f y) r ∘ Equiv.sumComm ι κ :=
    funext (by rintro (_ | _) <;> rfl)
  exact e.symm ▸ g

lemma frequency_generic (p : Plan n) (a : Fin n) (hp : p.Shape)
    (hn : ∀ i, normal p i ≠ 0) (hai : AlgebraicIndependent ℤ (sites p.toPattern)) :
    ∀ᶠ x in residual (Sites n), ∀ i, AlgebraicIndependent ℤ ((adjust p a x).freqs i) := by
  refine eventually_all.mpr fun i => ?_
  let f x := Sum.elim (fun j : Deleted i => (adjust p a x).ip j.1 ^ 2 / p.R j.1)
    (adjust p a x).fm
  refine join_ai hai (f := f) ?_ ?_
  · rintro (j | j) x
    · exact ((ana_adj p a j.1 x).pow 2).div_const (c := p.R j.1)
    · exact ana_coord (.inr j) x
  · intro z hz
    obtain ⟨x, hu, hf⟩ := adj_free p a i (hn i)
      (fun j => √(z (.inl j) * p.R j.1)) (fun j => z (.inr j))
    refine ⟨x, ?_⟩
    funext j
    rcases j with j | j
    · change (adjust p a x).ip j.1 ^ 2 / p.R j.1 = _
      have hr := hp.R_pos j.1
      rw [hu j, Real.sq_sqrt (mul_pos (hz _) hr).le, mul_div_cancel_right₀ _ hr.ne']
    · exact congrFun hf j

lemma slope_eq (p : Plan n) : p.slope = normal p ⬝ᵥ p.ip := by
  unfold Plan.slope Plan.width normal dotProduct
  exact Finset.sum_congr rfl (fun i _ => by rw [div_div_eq_mul_div, div_mul_eq_mul_div])

lemma slope_adjust (p : Plan n) {a : Fin n} (hn : normal p a ≠ 0) (x) :
    (adjust p a x).slope = 0 := by
  rw [slope_eq]
  exact proj_plane hn _

def Simple (p : Plan n) := ∃ b : ℝ, b ≠ 0 ∧ HasDerivAt (fun s => (p.shift s).slope) b 0

lemma slope_simple (p : Plan n) (a : Fin n) (hr : RankTwo p) :
    ∀ᶠ x in residual (Sites n), Simple (adjust p a x) := by
  obtain ⟨d, hd, i, j, he⟩ := hr
  have nz : ∀ᶠ x in residual (Sites n), d ⬝ᵥ (adjust p a x).ip ≠ 0 := by
    refine generically_ne (fun x => ?_) (fun _ => analyticAt_const) ?_
    · exact Finset.analyticAt_fun_sum _ (fun k _ => analyticAt_const.mul (ana_adj p a k x))
    · intro eq
      let v : Row n := Pi.single i (normal p j) - Pi.single j (normal p i)
      have ev : normal p ⬝ᵥ v = 0 := by
        rw [dotProduct_sub, dotProduct_single, dotProduct_single, mul_comm, sub_self]
      have h := congrFun eq (Sum.elim v 0)
      change d ⬝ᵥ project (normal p) a v = 0 at h
      rw [proj_eq ev, dotProduct_sub, dotProduct_single, dotProduct_single, mul_comm (d j)] at h
      exact he (sub_eq_zero.mp h)
  refine nz.mono fun x hx => ⟨_, hx, ?_⟩
  simp only [slope_eq]
  exact HasDerivAt.fun_sum (fun i _ => (hd i).mul_const ((adjust p a x).ip i))

lemma widths_distinct (p : Plan n) (a : Fin n) (hc : ∀ i, 0 < √(p.C i)) :
    ∀ᶠ x in residual (Sites n), ∀ i j, i ≠ a → j ≠ a → i ≠ j →
      (adjust p a x).width i ≠ (adjust p a x).width j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun hi => eventually_all.mpr fun hj =>
      eventually_all.mpr fun h => ?_
  have r : ∀ᶠ x in residual (Sites n),
      x (.inl i) / √(p.C i) ≠ x (.inl j) / √(p.C j) := by
    refine generically_ne (fun x => (ana_coord _ x).div_const)
      (fun x => (ana_coord _ x).div_const) ?_
    intro e
    have q := congrFun e (Sum.elim (Pi.single i 1) 0)
    simp only [Sum.elim_inl, Pi.single_eq_same, Pi.single_eq_of_ne h.symm, zero_div] at q
    exact div_ne_zero one_ne_zero (hc i).ne' q
  refine r.mono fun x hx eq => hx ?_
  unfold Plan.width at eq
  rw [adj_other p hi, adj_other p hj] at eq
  rw [← inv_div, ← inv_div (√(p.C j))]
  exact congrArg Inv.inv eq

/-- The total kick (equal width case) is positive. Since the chamber
at positive time has negative kick, we can get exact cancellation
with that chamber strictly narrower than all the others. -/
lemma total_kick (p : Pattern n) (hp : p.Shape) : 0 < ∑ i, p.kick i := by
  have e : p.pole + p.equator = ∑ i, p.kick i := by
    rw [Pattern.pole, Pattern.equator, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Pattern.kick Pair.f
    have := hp.R_pos i
    rw [neg_sq]
    field_simp
    ring
  rw [← e]
  have he : 0 < p.equator := lt_trans (by norm_num) hp.equator
  exact add_pos (he.trans hp.pole) he

lemma negative_kick (p : Pattern n) (hp : p.Shape) {a : Fin n} (ha : 0 < p.T a) :
    p.kick a < 0 := by
  have := hp.m_pos a
  unfold Pattern.kick
  rw [(by decide : Odd 3).neg_pow, mul_neg, neg_div, neg_lt_zero]
  positivity

def Positive (p : Plan n) (a : Fin n) :=
  (∀ i, 0 < p.ip i) ∧ (∀ i, 0 < p.fm i) ∧
    (∀ i, i ≠ a → p.width a < p.width i)

lemma positive_adjust (p : Plan n) (hp : p.Shape) (hc : ∀ i, 0 < √(p.C i))
    {a : Fin n} (ha : 0 < p.T a) :
    ∃ x, ∀ᶠ y in 𝓝 x, Positive (adjust p a y) a := by
  let v i := √(p.C i)
  let x : Sites n := Sum.elim v (fun _ => 1)
  have gt : v a < (adjust p a x).ip a := by
    change v a < project (normal p) a v a
    have e : normal p ⬝ᵥ v = ∑ i, p.kick i :=
      Finset.sum_congr rfl (fun i _ => div_mul_cancel₀ _ (hc i).ne')
    have neg : normal p a < 0 :=
      div_neg_of_neg_of_pos (negative_kick _ hp ha) (hc a)
    rw [project, Pi.sub_apply, Pi.single_eq_same, e]
    exact lt_add_of_pos_right _ (neg_pos.mpr (div_neg_of_pos_of_neg (total_kick _ hp) neg))
  have pos (i) : 0 < (adjust p a x).ip i := by
    by_cases h : i = a
    · rw [h]
      exact (hc a).trans gt
    rw [adj_other p h]
    exact hc i
  have wc (i) : ContinuousAt (fun y => (adjust p a y).width i) x :=
    (continuousAt_const (y := v i)).div (ana_adj p a i x).continuousAt (pos i).ne'
  refine ⟨x, Eventually.and (eventually_all.mpr fun i =>
    (ana_adj p a i x).continuousAt.eventually (lt_mem_nhds (pos i))) (Eventually.and
      (eventually_all.mpr fun i =>
        (ana_coord (.inr i) x).continuousAt.eventually
          (lt_mem_nhds (show 0 < x (.inr i) from zero_lt_one)))
      (eventually_all.mpr fun i => eventually_all.mpr fun h => ?_))⟩
  refine (wc a).eventually_lt (wc i) ?_
  change v a / _ < v i / _
  rw [adj_other p h, show x (.inl i) = v i from rfl, div_self (hc i).ne']
  exact (div_lt_one (pos a)).mpr gt

lemma tune [AlgebraBase] (p : Plan n) (hg : 0 < p.g)
    (hw : (∀ i, p.wind i ≠ 0) ∧ Function.Injective p.wind)
    (hs : Separated p) (hr : RankTwo p)
    (hai : AlgebraicIndependent ℤ (sites p.toPattern)) :
    ∃ q : Plan n, q.toPattern = p.toPattern ∧ q.g = p.g ∧
      (q.Shape → q.Good ∧ q.Widths) := by
  by_cases hp : p.Shape
  swap
  · exact ⟨p, rfl, rfl, fun h => (hp h).elim⟩
  have hn (i) : normal p i ≠ 0 :=
    mt (normal_zero p hg i (hp.R_pos i) (hp.m_pos i)).mp (hp.T_ne i)
  have hc (i) : 0 < √(p.C i) := Real.sqrt_pos.mpr (variance_pos hg (hp.R_pos i) _)
  obtain ⟨a, ha, un⟩ := hp.single
  obtain ⟨_, h⟩ := positive_adjust p hp hc ha
  obtain ⟨x, ⟨ip, fm, narrow⟩, hwid, hfreq, simpRoot, distinct⟩ := nearby h
    ((width_generic p a hn).and ((frequency_generic p a hp hn hai).and
      ((slope_simple p a hr).and (widths_distinct p a hc))))
  refine ⟨adjust p a x, rfl, rfl, fun _ => ⟨{
    toShape := hp
    g_pos := hg
    ip_pos := ip
    fm_pos := fm
    wind_ne := hw.1
    wind_inj := hw.2
    separate := hs
    width_pos := fun i => div_pos (hc i) (ip i)
    width_inj := ?_
    width_min := ?_
    cancel := slope_adjust p (hn a) x
    simple := simpRoot
    generic := hfreq }, hwid⟩⟩
  · intro i j e
    by_contra ne
    by_cases hi : i = a
    · subst i
      exact (narrow j (Ne.symm ne)).ne e
    by_cases hj : j = a
    · subst j
      exact (narrow i hi).ne e.symm
    exact distinct i j hi hj ne e
  · intro i j hi ne
    have := un i hi
    subst i
    exact narrow j ne.symm

end Width

/-! ## Conclusion -/

lemma generic_shift (p : Pattern n)
    (hai : AlgebraicIndependent ℤ (sites p)) :
    ∀ᶠ s in residual ℝ, AlgebraicIndependent ℤ (sites (p.shift s)) := by
  refine generically_ai ℤ ?_ ?_
  · rintro (i | i) s
    · exact (analyticAt_const (v := p.T i)).add analyticAt_id
    · exact analyticAt_const (v := p.R i)
  · have he : sites (p.shift 0) = sites p := by
      simp only [sites, Pattern.shift, add_zero]
    intro r h
    exact algebraicIndependent_iff.mp hai r (he ▸ h 0)

lemma shift_force (p : Pattern n) (s : ℝ) (hf : p.Force) : (p.shift s).Force := by
  simpa only [Pattern.Force, Pattern.pull, Pattern.shift, add_sub_add_right_eq_sub] using hf

lemma shift_close (p r : Pattern n) {ε : ℝ} (h : Close p r ε) :
    ∀ᶠ s in 𝓝 0, Close p (r.shift s) ε := by
  refine eventually_all.mpr fun k => ?_
  let f s := |r.T k + s - p.T k|
  have hc : ContinuousAt f 0 :=
    ((continuousAt_const.add continuousAt_id).sub continuousAt_const).abs
  have e : f 0 < ε := by simpa only [f, add_zero] using (h k).1
  exact (hc.eventually (gt_mem_nhds e)).mono (fun s hs => ⟨hs, (h k).2⟩)

lemma co_countable {P : ℝ → Prop} (h : Set.Countable {s | ¬ P s}) :
    ∀ᶠ s in residual ℝ, P s := by
  have := h.to_subtype
  have H : ∀ᶠ s in residual ℝ, ∀ x : {s | ¬ P s}, s ≠ x.val := by
    refine eventually_countable_forall.mpr fun x =>
      generically_ne (f := id) (fun _ => analyticAt_id) (fun _ => analyticAt_const) ?_
    intro e
    exact zero_ne_one ((congrFun e 0).trans (congrFun e 1).symm)
  exact H.mono (fun s hs => Classical.byContradiction fun h => hs ⟨s, h⟩ rfl)

lemma Close.le {p q : Pattern n} {ε : ℝ} (h : Close p q ε) (k) :
    |q.T k - p.T k| ≤ ε ∧ |q.R k - p.R k| ≤ ε ∧ |q.m k - p.m k| ≤ ε :=
  ⟨(h k).1.le, (h k).2.1.le, (h k).2.2.le⟩

public theorem hasRefined [AlgebraBase] : Refined where
  refine g hg hs _ p ho hr hm hf i j hne hp ε he Q hQ := by
    obtain ⟨r, force, close, hai⟩ := chooseSites p ho hr hm hf i j hp he
    let p₀ : Plan _ := ⟨r, g, 0, 0⟩
    by_cases h : r.Shape
    swap
    · exact ⟨p₀, rfl, force, close.le, fun h' => (h h').elim⟩
    obtain ⟨s, near, ai, w, sep, rank, yes⟩ := nearby (shift_close p r close)
      ((generic_shift r hai).and ((wind_generic r h).and
        ((separation p₀ h hg hs).and ((rank_two p₀ h hg i j hne).and
          (co_countable (hQ r h.R_pos h.m_pos))))))
    obtain ⟨q, eq, gq, ans⟩ := tune (p₀.shift s) hg w sep rank ai
    change q.toPattern = r.shift s at eq
    have near' : Close p q.toPattern ε := eq.symm ▸ near
    exact ⟨q, gq, eq.symm ▸ shift_force r s force, near'.le,
      fun hq => ⟨(ans hq).1, (ans hq).2, eq.symm ▸ yes⟩⟩

public theorem hasRefiner [AlgebraBase] [Refined] : Refiner where
  refine g hg hs _ p ho hr hm hf i j hne hp ε he := by
    have co : Set.Countable { _s : ℝ | ¬ True } := by simp
    obtain ⟨q, hq, fq, cq, aq⟩ := Refined.refine g hg hs p ho hr hm hf i j hne hp ε he
      (fun _ => True) (fun _ _ _ => co)
    exact ⟨q, hq, fq, cq, fun h => ⟨(aq h).1, (aq h).2.1⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.WGeo.Refine.hasRefined SmoothBranching.ADS.WGeo.Refine.hasRefiner

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Refine

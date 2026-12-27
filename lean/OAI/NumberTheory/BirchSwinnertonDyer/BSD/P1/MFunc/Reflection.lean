module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Log
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Reflection functional equation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc

open Filter Set Topology
open scoped ComplexConjugate

theorem analytic_conjugate {F : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ F (conj z)) :
    AnalyticAt ℂ (conj ∘ F ∘ conj) z :=
  have hz : {w | AnalyticAt ℂ F (conj w)} ∈ 𝓝 z :=
    (Complex.continuous_conj.tendsto z).eventually h.eventually_analyticAt
  DifferentiableOn.analyticAt (fun _ hw =>
    (differentiableAt_conj_conj_iff.mpr
      (AnalyticAt.differentiableAt hw)).differentiableWithinAt) hz

theorem conjugate_nf (f : MFunc) (z : ℂ) :
    MeromorphicNFAt (conj ∘ f ∘ conj) z ∧
    meromorphicOrderAt (conj ∘ f ∘ conj) z = meromorphicOrderAt f (conj z) := by
  rcases f.nf (conj z) with h | ⟨n, g, hg, hg0, h⟩
  · exact (f.finite _ (meromorphicOrderAt_eq_top_iff.mpr
      (h.filter_mono nhdsWithin_le_nhds))).elim
  have he : (conj ∘ f ∘ conj) =ᶠ[𝓝 z]
      ((fun s => s - z)^n • (conj ∘ g ∘ conj)) := by
    filter_upwards [(Complex.continuous_conj.tendsto z).eventually h] with s hs
    simp [hs]
  have h0 : (conj ∘ g ∘ conj) z ≠ 0 := by simpa using hg0
  have hnf : MeromorphicNFAt (conj ∘ f ∘ conj) z :=
    .inr ⟨n, _, analytic_conjugate hg, h0, he⟩
  refine ⟨hnf, Eq.trans (b := (n : WithTop ℤ)) ?_ (Eq.symm ?_)⟩
  · exact (meromorphicOrderAt_eq_int_iff hnf.meromorphicAt).mpr
      ⟨_, analytic_conjugate hg, h0, he.filter_mono nhdsWithin_le_nhds⟩
  · exact (meromorphicOrderAt_eq_int_iff (f.meromorphic _)).mpr
      ⟨g, hg, hg0, h.filter_mono nhdsWithin_le_nhds⟩

/-- Complex-conjugate function. -/
def conjugate (f : MFunc) : MFunc where
  toFun := conj ∘ f ∘ conj
  nf z := (conjugate_nf f z).1
  finite z := by rw [(conjugate_nf f z).2]; exact f.finite _

@[simp] theorem conjugate_apply (f : MFunc) (z : ℂ) : f.conjugate z = conj (f (conj z)) := rfl

@[simp] theorem ord_conjugate (f : MFunc) (z : ℂ) :
    f.conjugate.ord z = f.ord (conj z) := by
  apply WithTop.coe_injective
  rw [← order_eq, ← order_eq]
  exact (conjugate_nf f z).2

theorem flip_order (f : ℂ → ℂ) (z : ℂ) :
    meromorphicOrderAt (f ∘ (1 - ·)) z = meromorphicOrderAt f (1 - z) :=
  meromorphicOrderAt_comp_of_deriv_ne_zero
    (analyticAt_const.sub analyticAt_id) (by simp)

/-- Compose with `z ↦ 1-z`, conjugate both argument and result. -/
def reflected (f : MFunc) : MFunc where
  toFun := f.conjugate ∘ (1 - ·)
  nf z := (f.conjugate.nf (1 - z)).comp_analyticAt
    (analyticAt_const.sub analyticAt_id)
  finite z := by rw [flip_order]; exact f.conjugate.finite _

@[simp] theorem reflected_apply (f : MFunc) (z : ℂ) :
    f.reflected z = conj (f (1 - conj z)) := by
  simp [reflected]

@[simp] theorem ord_reflected (f : MFunc) (z : ℂ) :
    f.reflected.ord z = f.ord (1 - conj z) := by
  apply WithTop.coe_injective
  rw [← order_eq]
  change meromorphicOrderAt (f.conjugate ∘ _) _ = _
  rw [flip_order, order_eq, ord_conjugate]
  simp

@[simp] theorem reflected_mul (f g : MFunc) :
    (f * g).reflected = f.reflected * g.reflected := by
  apply ext_germ 0
  have h : Tendsto (fun z : ℂ => 1 - conj z) (𝓝[≠] 0) (𝓝[≠] (1 - conj (0 : ℂ))) :=
    (continuous_const.sub Complex.continuous_conj).continuousWithinAt.tendsto_nhdsWithin
      (fun z hz => by simpa using hz)
  filter_upwards [h.eventually (mul_germ f g _),
    mul_germ f.reflected g.reflected 0] with z h₁ h₂
  rw [h₂]; simp [h₁]

/-- The meromorphic function obeys reflection up to a factor of norm one. -/
def FE (f : MFunc) : Prop :=
  ∃ u : ℂˣ, ‖(u : ℂ)‖ = 1 ∧ f.reflected = const u * f

namespace FE
variable {f g : MFunc}

theorem of_equation (ε : ℂ) (he : ‖ε‖ = 1)
    (hf : ∀ z : ℂ, conj (f (1 - conj z)) = ε * f z) : f.FE := by
  refine ⟨Units.mk0 ε (norm_ne_zero_iff.mp (by rw [he]; simp)), he, ?_⟩
  ext; rw [const_mul_apply, reflected_apply]; exact hf _

theorem one : (1 : MFunc).FE :=
  of_equation 1 (by simp) (by simp)

theorem mul (hf : f.FE) (hg : g.FE) : (f * g).FE := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨u*v, by simp [hu, hv], ?_⟩
  rw [reflected_mul, eu, ev, const_mul, mul_mul_mul_comm]

theorem inv (hf : f.FE) : f⁻¹.FE := by
  obtain ⟨u, hu, eu⟩ := hf
  refine ⟨u⁻¹, by simp [hu], ?_⟩
  have e : f⁻¹.reflected = f.reflected⁻¹ := by ext; simp
  rw [e, eu, const_inv, mul_inv]

theorem zpow (hf : f.FE) (n : ℤ) : (f ^ n).FE := by
  have aux (k : ℕ) : (f ^ k).FE := by
    induction k with
    | zero => simpa using one
    | succ k ih => rw [pow_succ]; exact ih.mul hf
  cases n <;> simp [aux, inv]

theorem prod {ι : Type*} (s : Finset ι) (f : ι → MFunc)
    (h : ∀ i ∈ s, (f i).FE) : (∏ i ∈ s, f i).FE := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi]
    exact h.1.mul (ih h.2)

theorem ord_reflect (hf : f.FE) (z : ℂ) : f.ord (1 - conj z) = f.ord z := by
  obtain ⟨u, _, h⟩ := hf
  rw [← ord_reflected, h]; simp

theorem log_reflect (hf : f.FE) {z : ℂ} (hz : f.ord z = 0) :
    logDeriv f (1 - conj z) = -conj (logDeriv f z) := by
  have hd : f.conjugate.ord (1-z) = 0 := by simp [hf.ord_reflect, hz]
  have h₁ : logDeriv f.reflected z =
      -logDeriv f.conjugate (1-z) := by
    change logDeriv (f.conjugate ∘ _) _ = _
    rw [logDeriv_comp (analyticAt hd).differentiableAt
      (differentiableAt_const _ |>.sub differentiableAt_id)]
    simp
  have h₂ : logDeriv f.conjugate (1-z) = conj (logDeriv f (1 - conj z)) := by
    change logDeriv (conj ∘ f ∘ conj) _ = _
    rw [logDeriv_apply, logDeriv_apply, deriv_conj_conj]
    simp
  obtain ⟨u, _, h⟩ := hf
  rw [h, log_mul (ord_const _ _) hz, log_const, zero_add, h₂] at h₁
  rw [h₁]; simp

end FE
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc

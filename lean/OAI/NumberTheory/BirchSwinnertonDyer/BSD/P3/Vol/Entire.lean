module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Series
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Continuity and entireness

Moment weight bounds imply entire weight bounds if the endpoints
are polynomially bounded in the parameters. We also give flexible
factorial estimates without such a bound.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open Polynomial

namespace BSD.P3.Vol

open Filter Topology

section Topology

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  [Linear ℝ C] [CostLinear ℝ C]
  {A B : C}

lemma tendsto_moment {I : Type*} {F : I → Series A B} {l : Filter I} {f : Series A B}
    (h : Tendsto F l (𝓝 f)) (p : ℝ[X]) :
    Tendsto (fun i => moment (F i) p) l (𝓝 (moment f p)) := by
  simp only [moment_eq_sum]
  exact tendsto_finsetSum _ fun n _ => (Formal.tendsto_iff.mp h n).const_smul _

lemma tendsto_moment_iff {I : Type*} {F : I → Series A B} {l : Filter I} {f : Series A B} :
    Tendsto F l (𝓝 f) ↔ ∀ p : ℝ[X], Tendsto (fun i => moment (F i) p) l (𝓝 (moment f p)) := by
  refine ⟨tendsto_moment, fun h => Formal.tendsto_iff.mpr fun n => ?_⟩
  simpa only [moment_to_coeff] using (h (X^n)).const_smul (((-1:ℝ)^n * n.factorial)⁻¹)

lemma hasSum_moment_iff {I : Type*} {F : I → Series A B} {f : Series A B} :
    HasSum F f ↔ ∀ p : ℝ[X], HasSum (fun i => moment (F i) p) (moment f p) := by
  rw [HasSum, tendsto_moment_iff]
  simp only [map_sum, LinearMap.sum_apply]
  rfl

lemma summable_moment_iff {I : Type*} {F : I → Series A B} :
    Summable F ↔ ∀ p : ℝ[X], Summable (fun i => moment (F i) p) := by
  refine ⟨fun h p => (hasSum_moment_iff.mp h.hasSum p).summable,
    fun h => Formal.summable_iff.mpr fun n => ?_⟩
  simpa only [moment_to_coeff] using (h (X^n)).const_smul (((-1:ℝ)^n * n.factorial)⁻¹)

lemma moment_tsum {I : Type*} {F : I → Series A B} (h : Summable F) (p : ℝ[X]) :
    moment (∑' i, F i) p = ∑' i, moment (F i) p :=
  (hasSum_moment_iff.mp h.hasSum p).tsum_eq.symm

end Topology

universe i₀
variable {I : Type i₀} {C : I → Type*} [∀ i, Category (C i)]
  [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)] [∀ i, Linear ℝ (C i)]
  {A B : ∀ i, C i}
  {u v w a b : I → ℝ} {F G : ∀ i, Series (A i) (B i)}
variable [∀ i, CostLinear ℝ (C i)]

namespace PMWeight

/-- Stability under limits with uniform estimates. -/
lemma limit {J : I → Type*} {l : ∀ i, Filter (J i)} [∀ i, (l i).NeBot]
    {G : ∀ i, J i → Series (A i) (B i)}
    (hg : PMWeight (fun j : Sigma J => u j.1) (fun j => a j.1) (fun j => b j.1)
      (fun j => w j.1) (fun j => G j.1 j.2))
    (hf : ∀ i, Tendsto (G i) (l i) (𝓝 (F i))) :
    PMWeight u a b w F := by
  rw [iff]
  exact ScaledWeight.limit (G := fun t j => moment (G t.i j) t.p)
    (hg.tests.reindex (fun z : Σ t : PMTest a b, J t.i =>
      ⟨⟨z.1.i, z.2⟩, z.1.p, z.1.ok⟩))
    (fun t => tendsto_moment (hf _) _)

/-- A coefficient estimate at arbitrary varying target weights
satisfying the factorial bound. -/
lemma coeff (hf : PMWeight u a b w F) {n : I → ℕ}
    (hn : Moderate u (fun i => n i))
    (hv : ∀ i x, x ∈ Set.Icc (a i) (b i) → |x| ^ n i / (n i).factorial ≤ Real.exp (v i)) :
    Weight u (fun i => v i + w i) (fun i => F i (n i)) := by
  let p : I → ℝ[X] := fun i => ((-1:ℝ)^(n i) * (n i).factorial)⁻¹ • X^(n i)
  refine (hf.test_bound (p := p) ?_ ?_).congr (fun i => ?_)
  · intro i x hx
    dsimp only [p]
    rw [eval_smul, eval_X_pow, smul_eq_mul, abs_mul, abs_inv]
    simpa [abs_mul, abs_pow, div_eq_inv_mul] using hv i x hx
  · refine hn.of_le' (fun i => ?_)
    simp only [Nat.abs_cast, Nat.cast_le, p]
    exact (natDegree_smul_le ..).trans (by simp)
  · simpa only [p, map_smul] using moment_to_coeff (F i) (n i)

lemma coeff_decay (hf : PMWeight u a b w F) {n : I → ℕ}
    (hn : Moderate u (fun i => n i)) (c : I → ℝ) :
    Weight u
      (fun i => Real.exp (c i) * max |a i| |b i| - c i * n i + w i)
      (fun i => F i (n i)) := by
  refine hf.coeff hn (fun i x hx => ?_)
  rw [Real.exp_sub, le_div_iff₀ (by positivity), mul_comm (c i), Real.exp_nat_mul,
    div_mul_eq_mul_div, ← mul_pow, mul_comm |x|]
  refine (Real.pow_div_factorial_le_exp _ (by positivity) _).trans ?_
  gcongr
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans hx.1),
    hx.2.trans ((le_abs_self _).trans (le_max_right ..))⟩

lemma entire (hf : PMWeight u a b w F) (ha : Poly u a) (hb : Poly u b) :
    EWeight u w F := by
  intro c
  refine (((hf.reindex (fun t : I × ℕ => t.1)).mono
    (v := fun t : I × ℕ => |u t.1| + ell t.2) (by growth_bound)).coeff_decay
      (n := fun t => t.2) (by growth_bound) (fun _ => c)).of_le_add
      (p := fun t : I × ℕ => Real.exp c * max |a t.1| |b t.1|) (by growth_bound) ?_
  intro t
  exact le_of_eq (by ring)

lemma isEntire (hf : PMWeight u a b w F) (i : I) :
    IsEntire (F i) := by
  intro c
  refine (((hf.reindex (fun _ : ℕ => i)).mono (v := fun n : ℕ => ell n)
    (Poly.const ..)).coeff_decay (n := fun n => n) (by growth_bound) (fun _ => c)).of_le_add
      (Poly.const _ (Real.exp c * max |a i| |b i| + w i)) ?_
  intro n
  exact le_of_eq (by ring)

end PMWeight
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer

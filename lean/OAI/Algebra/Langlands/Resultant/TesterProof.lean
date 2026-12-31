module

public import OAI.Algebra.Langlands.Resultant.Tester
import OAI.Algebra.Langlands.Resultant.Clear
import OAI.Algebra.Langlands.Resultant.Equation.Invariance
import OAI.Algebra.Langlands.Resultant.Roots
import OAI.Algebra.Langlands.Resultant.Equation.Weight

/-!
# Perfected homogeneous resultant test
-/

@[expose] public section
noncomputable section

namespace OAI.Algebra.Langlands.Resultant

open Filter MvPolynomial

variable {k ι σ A : Type} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
variable {p : ℕ}

section
variable [Fact p.Prime] [CharP k p] [PerfectRing k p]
variable [Finite ι] [Finite σ]
variable {f : (A →ₐ[k] k) → Rows ι σ k}

private lemma clears (hf : Regular p f) :
    ∀ᶠ n : ℕ in atTop, ∃ a : σ → (Deg ι (p^n) → A), ∀ i (φ : A →ₐ[k] k) x,
      run (φ ∘ a i) x = f φ x i ^ (p^n) := by
  suffices ∀ᶠ n : ℕ in atTop, ∀ i, ∃ a : Deg ι (p^n) → A, ∀ (φ : A →ₐ[k] k) x,
      run (φ ∘ a) x = f φ x i ^ (p^n) from this.mono (fun _ => Classical.axiomOfChoice)
  rw [eventually_all]
  intro i
  apply clear p (fun φ x => f φ x i)
  · intros; rw [hf.hom]; rfl
  · intro B _ _ _ φ x
    obtain ⟨y,h⟩ := hf.test φ x
    exact ⟨y i,fun ψ => congrFun (h ψ) i⟩

/-- More variables than homogeneous equations, perfected case. -/
theorem Regular.fewer (hf : Regular p f) (φ : A →ₐ[k] k)
    (h : Nat.card σ < Nat.card ι) :
    ∃ x, x ≠ 0 ∧ f φ x = 0 := by
  obtain ⟨n,a,ha⟩ := (clears hf).exists
  have hq : 0 < p^n := pow_pos (Fact.out (p := p.Prime)).pos n
  obtain ⟨x,hx,e⟩ := fewer_equations h (fun i => form (φ ∘ a i)) (fun i => run_zero _ hq)
  exact ⟨x,hx,funext fun i => (pow_eq_zero_iff hq.ne').mp (by rw [← ha]; exact e i)⟩

end

variable [Fintype ι] [LinearOrder ι]

private def tester {q} [PerfectRing k q] (hq : 0 < q) (r : Equation ι q k) : Tester k ι where
  reads f z := ∃ a : Idx ι q → k, (∀ i x, run (row a i) x = f x i ^ q) ∧
    z^(q*r.d) = eval a r.poly
  detects := by
    rintro f z ⟨a,h,e⟩
    rw [← pow_eq_zero_iff (mul_pos hq r.pos).ne', e, r.root]
    simp [Bad, Root, h, pow_eq_zero_iff hq.ne', funext_iff]
  scales := by
    rintro f g z w t ⟨a,h,e⟩ ⟨b,h',e'⟩ hn he
    have : PerfectRing k r.d := by rw [r.degree hq]; infer_instance
    apply (powMulEquiv k (q*r.d)).injective
    change w^(q*r.d) = _ ^ (q*r.d)
    rw [e', mul_pow, e, pow_mul, ← Finset.prod_pow]
    apply r.transforms _ _ _ fun i => pow_ne_zero _ (hn i)
    intro x i hi
    rw [h',h,he,mul_pow]
    intro j hj
    exact (pow_eq_zero_iff hq.ne').mp ((h _ _).symm.trans (hi j hj))

variable (p k ι) [Fact p.Prime] [CharP k p] [PerfectRing k p]

theorem tester_success : ∃ s, Success p k ι s := by
  have hq (n : ℕ) := pow_pos (Fact.out (p := p.Prime)).pos n
  let r (n) := (exists_equation ι (hq n) k).some
  refine ⟨(fun n => tester (hq n) (r n)), ?_⟩
  intro A _ _ _ f hf
  filter_upwards [clears hf] with n hn
  obtain ⟨a,ha⟩ := hn
  let b : Idx ι (p^n) → A := fun i => a i.1 i.2
  have : PerfectRing A (r n).d := by rw [(r n).degree (hq n)]; infer_instance
  obtain ⟨z,e⟩ := (powMulEquiv A (p^n*(r n).d)).surjective (aeval b (r n).poly)
  change z ^ _ = _ at e
  refine ⟨z, fun φ => ⟨φ ∘ b, (fun i => ha i φ), ?_⟩⟩
  rw [← map_pow,e,← AlgHom.comp_apply,comp_aeval,aeval_eq_eval]
  rfl

end OAI.Algebra.Langlands.Resultant

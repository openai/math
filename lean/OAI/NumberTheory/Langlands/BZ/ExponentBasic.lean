module

public import OAI.NumberTheory.Langlands.BZ.LengthTheory
public import OAI.NumberTheory.Langlands.BZ.ParabolicBasic
import OAI.NumberTheory.Langlands.SmRep.Schur

/-!
# Finite length and algebraicity of Jacquet exponents
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Polynomial

lemma map_aeval_of_intertwine {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (T : Module.End ℂ V) (S : Module.End ℂ W)
    (hf : ∀ v, f (T v) = S (f v)) (p : ℂ[X]) (v : V) :
    f (aeval T p v) = aeval S p (f v) := by
  induction p using Polynomial.induction_on generalizing v with
  | C a =>
    simp only [aeval_C, Module.algebraMap_end_apply, map_smul]
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval S), aeval_X, aeval_X,
      Module.End.mul_apply, Module.End.mul_apply, ih, hf]

section Algebraic

variable {G : Type} [Group G] [TopologicalSpace G] {π τ : SmRep G}

lemma map_aeval_rho (f : π.Hom τ) (g : G) (c : ℂ) (p : ℂ[X]) (v : π) :
    f (aeval (c • π.ρ g) p v) = aeval (c • τ.ρ g) p (f v) :=
  map_aeval_of_intertwine f.toLinearMap _ _
    (fun v => show f (c • π.ρ g v) = c • τ.ρ g (f v) from by rw [map_smul, f.comm]) p v

lemma exists_aeval_hasFactors (g : G) (c : ℂ) (R : ℂ → Prop)
    {m : Multiset (SmRep.Irr G)} (h : π.HasFactors m)
    (hm : ∀ x ∈ m, ∃ z : ℂ, (∀ v, x.out.ρ g v = z • v) ∧ R (c * z)) :
    ∃ p : ℂ[X], p.Monic ∧ aeval (c • π.ρ g) p = 0 ∧ ∀ z, p.IsRoot z → R z := by
  induction h with
  | zero hz =>
    exact ⟨1, monic_one, Subsingleton.elim _ _, fun _ he => by simp at he⟩
  | @one π x hi =>
    obtain ⟨z, hz, hr⟩ := hm x (by simp)
    obtain ⟨e⟩ := hi
    refine ⟨X - C (c*z), monic_X_sub_C _, ?_, ?_⟩
    · ext v
      rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply,
        LinearMap.zero_apply, sub_eq_zero, LinearMap.smul_apply]
      apply e.injective
      rw [map_smul, map_smul, e.comm, hz, smul_smul]
    · intro z' hz'
      have : z' = c*z := by simpa [IsRoot, sub_eq_zero] using hz'
      rwa [this]
  | @ses π σ τ i f m n h _ _ h₁ h₂ =>
    obtain ⟨p, hp, he, hr⟩ := h₁ (fun _ hx => hm _ (Multiset.mem_add.mpr (.inl hx)))
    obtain ⟨q, hq, he', hr'⟩ := h₂ (fun _ hx => hm _ (Multiset.mem_add.mpr (.inr hx)))
    refine ⟨p*q, hp.mul hq, ?_, ?_⟩
    · ext v
      rw [map_mul, Module.End.mul_apply]
      obtain ⟨w, hw⟩ := (h.exact (aeval (c • σ.ρ g) q v)).mp
        (by rw [map_aeval_rho, he']; rfl)
      rw [← hw, ← map_aeval_rho, he, LinearMap.zero_apply, map_zero]
      rfl
    · intro z hz
      rw [IsRoot, eval_mul, mul_eq_zero] at hz
      exact hz.elim (hr z) (hr' z)

lemma exists_aeval_central [IsTopologicalGroup G] [TopologicalSpace.SeparableSpace G]
    (g : G) (hg : ∀ k, g*k = k*g) (c : ℂ) (h : π.FiniteLength) :
    ∃ p : ℂ[X], p.Monic ∧ aeval (c • π.ρ g) p = 0 := by
  obtain ⟨_, hm⟩ := h
  obtain ⟨p, hp, he, _⟩ := exists_aeval_hasFactors g c (fun _ => True) hm fun x _ => by
    obtain ⟨z, hz⟩ := x.irred.scalarEnd.central g hg
    exact ⟨z, hz, trivial⟩
  exact ⟨p, hp, he⟩

end Algebraic

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n a b : ℕ}

lemma jacquetProj_aeval (h : a + b = n) (π : SmRep (MGL n K)) (m : MGL a K × MGL b K)
    (p : ℂ[X]) (v : π) :
    jacquetProj a b h π
      (aeval ((deltaHalf m : ℂ)⁻¹ • π.ρ (MGL.block₂ a b h m)) p v) =
    aeval ((jacquet a b h π).ρ m) p (jacquetProj a b h π v) := by
  apply map_aeval_of_intertwine
  intro w
  rw [LinearMap.smul_apply, map_smul, jacquetProj_block, inv_smul_smul₀ (deltaHalf m).ne_zero]

lemma jacquetProj_aeval_raw (h : a + b = n) (π : SmRep (MGL n K)) (m : MGL a K × MGL b K)
    (p : ℂ[X]) (v : π) :
    jacquetProj a b h π (aeval (π.ρ (MGL.block₂ a b h m)) p v) =
    aeval ((deltaHalf m : ℂ) • (jacquet a b h π).ρ m) p (jacquetProj a b h π v) :=
  map_aeval_of_intertwine (jacquetProj a b h π) _ _ (jacquetProj_block a b h π m) p v

variable [LengthTheory K] {π : SmRep (MGL n K)}

omit [LocalFld K] [IsUltrametricDist K] [LengthTheory K] in
lemma comm_prefix_scalar (u : Kˣ) (m : MGL a K × MGL b K) :
    (MGL.scalar (Fin a) u, 1) * m = m * (MGL.scalar (Fin a) u, 1) :=
  Prod.ext (Matrix.GeneralLinearGroup.scalar_commute u _) ((one_mul _).trans (mul_one _).symm)

lemma exists_aeval_jacquet (a b : ℕ) (h : a + b = n) (hπ : π.FiniteLength) (u : Kˣ) :
    ∃ p : ℂ[X], p.Monic ∧ aeval ((jacquet a b h π).ρ (MGL.scalar (Fin a) u, 1)) p = 0 := by
  simpa only [one_smul] using exists_aeval_central _ (comm_prefix_scalar u) 1
    (finiteLength_jacquet a b h hπ)

lemma exists_aeval_jacquet_raw (a b : ℕ) (h : a + b = n) (hπ : π.FiniteLength) (u : Kˣ) :
    ∃ p : ℂ[X], p.Monic ∧ ∀ v,
      jacquetProj a b h π
        (aeval (π.ρ (MGL.block₂ a b h (MGL.scalar (Fin a) u, 1))) p v) = 0 := by
  let m : MGL a K × MGL b K := (MGL.scalar (Fin a) u, 1)
  obtain ⟨p, hp, he⟩ := exists_aeval_central m (comm_prefix_scalar u) (deltaHalf m : ℂ)
    (finiteLength_jacquet a b h hπ)
  refine ⟨p, hp, fun v => ?_⟩
  rw [jacquetProj_aeval_raw, he]
  rfl

end OAI.NumberTheory.Langlands.BZ

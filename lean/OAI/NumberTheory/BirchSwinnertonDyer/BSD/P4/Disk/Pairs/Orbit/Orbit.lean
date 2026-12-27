module

public import Mathlib.Algebra.Polynomial.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Phi
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Frobenius orbits of finite rank

A Witt vector in a finite-rank Frobenius-stable span over a subfield has all
coefficients algebraic over that subfield.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open WittVector

namespace BSD.P4.Disk.Pairs

namespace Orbit

variable {K L : Type} [Field K] [Field L] [Algebra K L]

open Polynomial in
private lemma li_pow (z : L) (ht : Transcendental K z) :
    LinearIndependent K (fun i : ℕ => z ^ i) := by
  have h := (basisMonomials K).linearIndependent.map' (aeval z).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))
  simpa [Function.comp_def] using h

variable {p : ℕ} [Fact p.Prime] [CharP L p]

private lemma relation (z : L) (ht : Transcendental K z) (s : Finset ℕ)
    (T : ℕ → W p L) (c : ℕ → W p K) (k : ℕ)
    (hT : ∀ i, (T i).coeff 0 = z ^ p ^ (i+k))
    (rel : ∑ i ∈ s, wm (algebraMap K L) (c i) * T i = 0)
    (n : ℕ) : ∀ m ≤ n, ∀ i ∈ s, (c i).coeff m = 0 := by
  induction n generalizing T c k with
  | zero =>
    rintro m hm
    obtain rfl : m = 0 := by omega
    have e : Function.Injective (fun i => p ^ (i+k)) :=
      (pow_right_strictMono₀ (Fact.out (p := p.Prime)).one_lt).injective.comp
        (add_left_injective k)
    apply linearIndependent_iff'.mp ((li_pow z ht).comp _ e)
    have red := congrArg constantCoeff rel
    rw [map_sum, map_zero] at red
    simpa only [map_mul,constantCoeff_apply,wm_coeff,hT,Algebra.smul_def,Function.comp_apply] using red
  | succ n ih =>
    -- remove the first zero and shift T by Frobenius
    intro m hm
    by_cases hm' : m ≤ n
    · exact ih T c k hT rel m hm'
    obtain rfl : m = n+1 := by omega
    have hc (i) (hi : i ∈ s) : verschiebung (drop (c i)) = c i := by
      rw [← eq_drop, ih T c k hT rel 0 (by omega) i hi, teichmuller_zero, sub_zero]
    refine ih (fun i => phi (T i)) (fun i => drop (c i)) (k+1) ?_ ?_ n le_rfl
    · intro i
      rw [phi_coeff,hT, ← pow_mul, ← pow_succ]
      rfl
    · apply verschiebung_injective
      rw [map_sum,map_zero, ← rel]
      refine Finset.sum_congr rfl fun i hi => ?_
      unfold phi wm
      rw [verschiebung_mul_frobenius, ← map_verschiebung, hc i hi]

lemma in_span [Algebra (W p K) (W p L)]
    (he : algebraMap (W p K) (W p L) = wm (algebraMap K L))
    (closed : ∀ z : L, IsAlgebraic K z → z ∈ Set.range (algebraMap K L))
    (S : Set (W p L)) (hs : S.Finite) (h1 : 1 ∈ S)
    (d : W p K) (hd : d ≠ 0)
    (stable : ∀ s ∈ S, d • phi s ∈ Submodule.span (W p K) S) :
    ∀ s ∈ S, s ∈ Set.range (wm (algebraMap K L)) := by
  have : CharP K p := (algebraMap K L).charP (algebraMap K L).injective _
  let M := Submodule.span (W p K) S
  have comm (a : W p K) (s : W p L) : phi (a • s) = phi a • phi s := by
    rw [Algebra.smul_def, Algebra.smul_def, he, map_mul, wm_phi]
  have step (s) (h : s ∈ M) : d • phi s ∈ M := by
    induction h using Submodule.span_induction with
    | mem x hx => exact stable x hx
    | zero => rw [map_zero, smul_zero]; exact M.zero_mem
    | add x y _ _ hx hy => rw [map_add, smul_add]; exact M.add_mem hx hy
    | smul a x _ hx => rw [comm, smul_comm]; exact M.smul_mem _ hx
  have inj : Function.Injective (phi (p := p) (R := K)) := by
    unfold phi
    rw [WittVector.frobenius_eq_map_frobenius]
    exact map_injective _ (frobenius_inj K p)
  let P (x : W p L) := ∃ a : W p K, a ≠ 0 ∧ a • x ∈ M
  have forwards (x) : P x → P (phi x) := by
    rintro ⟨a,ha,hx⟩
    exact ⟨d * phi a, mul_ne_zero hd ((map_ne_zero_iff _ inj).mpr ha),
      by rw [mul_smul, ← comm]; exact step _ hx⟩
  have base (x) (hx : P x) : x.coeff 0 ∈ Set.range (algebraMap K L) := by
    apply closed
    by_contra ht
    let T (n : ℕ) := phi^[n] x
    have pp (n) : P (T n) := by
      unfold T
      induction n with
      | zero => exact hx
      | succ n ih => rw [Function.iterate_succ_apply']; exact forwards _ ih
    choose a ha haT using pp
    have li : LinearIndependent (W p K) (fun n => a n • T n) := by
      rw [linearIndependent_iff']
      intro s c h i hi
      have e : c i * a i = 0 := by
        have hr : ∑ i ∈ s, wm (algebraMap K L) (c i * a i) * T i = 0 := by
          simpa only [← mul_smul, Algebra.smul_def, he, map_mul, mul_assoc] using h
        exact WittVector.ext fun n =>
          (relation _ ht s T _ 0 (fun i => iterate_frobenius_coeff x i 0) hr n n le_rfl i hi).trans
            (zero_coeff ..).symm
      exact (mul_eq_zero.mp e).resolve_right (ha i)
    have := hs.to_subtype
    exact @not_finite ℕ _ (li.finite_of_le_span_finite _ S (by rintro _ ⟨n,rfl⟩; exact haT n))
  have tail (x) (hx : P x) : P (drop x) := by
    obtain ⟨b,hb⟩ := base x hx
    have t := M.smul_mem (teichmuller p b) (show (1 : W p L) ∈ M from Submodule.subset_span h1)
    rw [Algebra.smul_def,mul_one,he,show wm _ _ = _ from map_teichmuller ..,hb] at t
    have v : P (verschiebung (drop x)) := by
      obtain ⟨a,ha,z⟩ := hx
      exact ⟨a,ha,by rw [← eq_drop, smul_sub]; exact M.sub_mem z (M.smul_mem _ t)⟩
    obtain ⟨c,hc,e⟩ := forwards _ v
    exact ⟨c*p,mul_ne_zero hc (p_nonzero p K),by
      rw [mul_smul, Algebra.smul_def (p : W p K), map_natCast, mul_comm (p : W p L),
        ← frobenius_verschiebung]; exact e⟩
  have all (x) (hx : P x) (n) : x.coeff n ∈ Set.range (algebraMap K L) := by
    induction n generalizing x with
    | zero => exact base _ hx
    | succ _ ih => exact ih _ (tail _ hx)
  exact fun s hs => (mem_wm ..).mpr (all s
    ⟨1,one_ne_zero,by rw [one_smul]; exact Submodule.subset_span hs⟩)

variable {ι : Type} [Fintype ι]

lemma matrix
    (closed : ∀ z : L, IsAlgebraic K z → z ∈ Set.range (algebraMap K L))
    (A T B : Matrix ι ι (W p L)) (d : W p L) (hd : d ≠ 0)
    (eqn : d • T.map phi = A * T * B)
    (a : A.Descends (wm (algebraMap K L))) (b : B.Descends (wm (algebraMap K L)))
    (h : d ∈ Set.range (wm (algebraMap K L))) :
    T.Descends (wm (algebraMap K L)) := by
  obtain ⟨A,rfl⟩ := a
  obtain ⟨B,rfl⟩ := b
  obtain ⟨d,rfl⟩ := h
  let := (wm (p := p) (algebraMap K L)).toAlgebra
  let S := insert 1 (Set.range fun z : ι × ι => T z.1 z.2)
  have hs : S.Finite := (Set.finite_range _).insert _
  have t (i j) : T i j ∈ S := Or.inr ⟨(i,j),rfl⟩
  let M := Submodule.span (W p K) S
  have one : 1 ∈ S := Or.inl rfl
  suffices stable : ∀ s ∈ S, d • phi s ∈ M from
    Matrix.Descends.of_entry fun i j =>
      in_span rfl closed S hs one d (ne_zero_of_map hd) stable _ (t i j)
  rintro _ (rfl|⟨⟨i,j⟩,rfl⟩)
  · rw [map_one]
    exact M.smul_mem d (Submodule.subset_span one)
  · change (wm (algebraMap K L) d • T.map phi) i j ∈ M
    rw [eqn, Matrix.mul_apply]
    refine M.sum_mem fun k _ => ?_
    rw [mul_comm]
    apply M.smul_mem (B k j)
    rw [Matrix.mul_apply]
    exact M.sum_mem fun l _ => M.smul_mem (A i l) (Submodule.subset_span (t l k))

/-- Every coefficient of a Witt matrix satisfying a Frobenius system over `K`
is algebraic over `K`. -/
lemma algebraic
    (A T B : Matrix ι ι (W p L)) (d : W p L) (hd : d ≠ 0)
    (eqn : d • T.map phi = A * T * B)
    (a : A.Descends (wm (algebraMap K L))) (b : B.Descends (wm (algebraMap K L)))
    (h : d ∈ Set.range (wm (algebraMap K L))) (i j : ι) (n : ℕ) :
    IsIntegral K ((T i j).coeff n) := by
  let F := algebraicClosure K L
  have closed (z) (hz : IsAlgebraic F z) : z ∈ Set.range (algebraMap F L) := by
    rw [← mem_algebraicClosure_iff, algebraicClosure.algebraicClosure_eq_bot] at hz
    exact hz
  have sub (x : W p L) (hx : x ∈ Set.range (wm (algebraMap K L))) :
      x ∈ Set.range (wm (algebraMap F L)) := by
    rw [IsScalarTower.algebraMap_eq K (↥F) L, ← wm_comp] at hx
    obtain ⟨z,rfl⟩ := hx
    exact ⟨_,rfl⟩
  have e := matrix closed A T B d hd eqn
    (.of_entry fun i j => sub _ (a.entry i j)) (.of_entry fun i j => sub _ (b.entry i j)) (sub _ h)
  obtain ⟨x,hx⟩ := (mem_wm ..).mp (e.entry i j) n
  rw [← hx]
  exact mem_algebraicClosure_iff'.mp x.property

end Orbit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs

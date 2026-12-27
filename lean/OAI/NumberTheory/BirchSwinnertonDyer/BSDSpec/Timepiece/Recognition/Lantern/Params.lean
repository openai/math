module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Power
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Algebra.Field.ZMod
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.PBW


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSDSpec.Timepiece.Recognition

open HahnSeries
open scoped LaurentSeries

variable {R S : Type*} [CommRing R] [CommRing S]
  {i j : ℤ} {x y : LaurentSeries R}

namespace Lantern

open Module
universe u v

def rhs (q : ℕ) (b : R⸨X⸩) (c : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.Icc 1 n, c i * (b ^ i).coeff (q * n : ℤ)

/-- The positive coefficient equations for u. -/
structure Good (q : ℕ) (b u : R⸨X⸩) : Prop where
  parameter : Exact 1 u
  eqn (n : ℕ) : 0 < n → u.coeff n ^ q = rhs q b (fun i => u.coeff i) n

theorem Good.map {q : ℕ} {b u : R⸨X⸩} (hu : Good q b u)
    (f : R →+* S) : Good q (send f b) (send f u) := by
  refine ⟨hu.parameter.send f, fun n hn => ?_⟩
  simp [send_coeff, ← map_pow, hu.eqn n hn, rhs]

theorem coeff_rhs {q : ℕ} {f : R⸨X⸩ →+* R⸨X⸩} (hq : 0 < q)
    (hf : Substitution q f) {u : R⸨X⸩} (hu : Lv 1 u) (n : ℕ) :
    (f u).coeff (q * n : ℤ) = rhs q (f (T R)) (fun i => u.coeff i) n := by
  have h := hf.shift ((hu.down zero_le_one).initial_gap (n+1)) (q * n : ℤ) (by gcongr; omega)
  rw [map_sub, coeff_sub, sub_eq_zero] at h
  rw [h, initial, map_sum, coeff_sum]
  have rng : Finset.range (n+1) = insert 0 (Finset.Icc 1 n) := by ext; simp; omega
  rw [rng, Finset.sum_insert (by simp)]
  simp [hu 0 zero_lt_one, hf.single_nat, rhs]

theorem Good.solve (p : Nat.Primes) (m : ℕ) [CharP R p]
    {f : R⸨X⸩ →+* R⸨X⸩} (hf : Substitution ((p : ℕ) ^ m) f)
    {u : R⸨X⸩} (hu : Good ((p : ℕ) ^ m) (f (T R)) u) (thin : Thin ((p : ℕ)^m) (f u)) :
    f u = u ^ ((p : ℕ) ^ m) := by
  let q := (p : ℕ)^m
  have hq : (0 : ℤ) < q := by exact_mod_cast pow_pos p.2.pos m
  refine HahnSeries.ext (funext fun i => ?_)
  by_cases d : (q : ℤ) ∣ i
  · obtain ⟨k,rfl⟩ := d
    rw [frob_coeff_mul p m u]
    rcases lt_or_ge k 1 with hk | hk
    · rw [hf.shift hu.parameter.lv _ (mul_lt_mul_of_pos_left hk hq), hu.parameter.lv k hk,
        zero_pow (pow_pos p.2.pos m).ne']
    · lift k to ℕ using (by omega)
      rw [hu.eqn k (by omega)]
      exact coeff_rhs (pow_pos p.2.pos m) hf hu.parameter.lv k
  · rw [thin i d, frob_coeff, _root_.ite_eq_right d]

/-- Universal parameter equations (one row q_i,b_i per index). -/
theorem params {A : Type u} {ι : Type v} [CommRing A] [Nontrivial A]
    (q : ι → ℕ) (b : ι → A⸨X⸩) (hq : ∀ i, 1 < q i) (hb : ∀ i, Exact (q i) (b i)) :
    ∃ (S : Type (max u v)) (_ : CommRing S) (_ : Algebra A S)
      (_ : FaithfullyFlat A S),
      ∀ i, ∃ u, Good (q i) (send (algebraMap A S) (b i)) u := by
  -- Variable (i,n) represents the coefficient of X^(n+1).
  let w : ι × ℕ → ℕ := fun (i,n) => if n = 0 then q i - 1 else q i
  let r : ι × ℕ → MvPolynomial (ι × ℕ) A := fun (i,n) =>
    if n = 0 then MvPolynomial.C ((b i).coeff (q i)) else
    ∑ j ∈ Finset.Icc 1 (n+1), MvPolynomial.X (i,j-1) *
      MvPolynomial.C ((b i ^ j).coeff (q i * ((n+1 : ℕ) : ℤ)))
  have bound : ∀ s, (r s).totalDegree < w s := by
    rintro ⟨i,n⟩
    simp only [r,w]
    split
    · simpa using Nat.sub_pos_of_lt (hq i)
    · exact (MvPolynomial.totalDegree_finsetSum_le fun _ _ =>
        (MvPolynomial.totalDegree_mul ..).trans (by simp)).trans_lt (hq i)
  obtain ⟨S,_,_,ff,f,eq⟩ := monics w r bound
  refine ⟨S,_,_,ff,fun i => ?_⟩
  obtain ⟨u,hu⟩ := exists_series
    (fun j => if j < 1 then 0 else f (MvPolynomial.X (i,j.toNat - 1))) 1 (fun _ h => _root_.ite_eq_left h)
  have c (j : ℕ) (hj : 0 < j) : u.coeff j = f (MvPolynomial.X (i,j-1)) := by
    rw [hu, _root_.ite_eq_right (by omega), Int.toNat_natCast]
  have lead : u.coeff 1 ^ (q i - 1) = algebraMap A S ((b i).coeff (q i)) := by
    simpa [w, r, hu, ← MvPolynomial.algebraMap_eq] using eq (i,0)
  refine ⟨u, ⟨⟨fun j hj => by rw [hu, _root_.ite_eq_left hj], ?_⟩, ?_⟩⟩
  · rw [← isUnit_pow_iff (Nat.sub_pos_of_lt (hq i)).ne', lead]
    exact (hb i).2.map _
  · rintro (_|n) hn
    · omega
    by_cases z : n = 0
    · subst n
      simp [rhs, ← lead, ← pow_succ', Nat.sub_add_cancel (hq i).le]
    rw [c _ hn, Nat.add_sub_cancel]
    have h := eq (i,n)
    simp only [w, r, _root_.ite_eq_right z, map_sum] at h
    rw [h, rhs]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_mul, c j (Finset.mem_Icc.mp hj).1, ← map_pow, send_coeff,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

open scoped TensorProduct

/-- Solve the coefficient equations and also include any chosen characteristic p field. -/
theorem params_extend (p : Nat.Primes) (k : Type) [Field k] [CharP k p]
    {A : Type u} {ι : Type v} [CommRing A] [Nontrivial A] [CharP A p]
    (q : ι → ℕ) (b : ι → A⸨X⸩) (hq : ∀ i, 1 < q i) (hb : ∀ i, Exact (q i) (b i)) :
    ∃ (S : Type (max u v)) (_ : CommRing S) (_ : Algebra A S)
      (_ : FaithfullyFlat A S) (_ : k →+* S),
      ∀ i, ∃ u, Good (q i) (send (algebraMap A S) (b i)) u := by
  obtain ⟨S,_,_,_,h⟩ := params q b hq hb
  have : CharP S p := charP_of_injective_ringHom (FaithfulSMul.algebraMap_injective A S) _
  let := (ZMod.castHom (dvd_refl (p : ℕ)) S).toAlgebra
  let := (ZMod.castHom (dvd_refl (p : ℕ)) k).toAlgebra
  refine ⟨S ⊗[ZMod p] k, _, _, FaithfullyFlat.trans A S _,
    Algebra.TensorProduct.includeRight.toRingHom, fun i => ?_⟩
  obtain ⟨u,hu⟩ := h i
  rw [IsScalarTower.algebraMap_eq A S, send_comp]
  exact ⟨_,hu.map _⟩

theorem ff_eq [Algebra R S] [FaithfullyFlat R S] (s : S)
    (h : s ⊗ₜ[R] (1:S) = 1 ⊗ₜ[R] s) : ∃ r, algebraMap R S r = s := by
  let N := (Algebra.linearMap R S).range
  change s ∈ N
  have hone : (1:S) ∈ N := ⟨1,map_one (algebraMap R S)⟩
  have hz : N.mkQ 1 = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hone
  have := congrArg (N.mkQ.lTensor S) h.symm
  rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hz, TensorProduct.tmul_zero,
    FaithfullyFlat.one_tmul_eq_zero_iff] at this
  exact (Submodule.Quotient.mk_eq_zero N).mp this

end Lantern

end BSDSpec.Timepiece.Recognition

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.AdicCompletion.RingHom

/-! # Lifting out of the Witt vectors of a perfect ring

`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.WittLift.existsUnique` gives the universal property for maps
into adically complete rings. At level n+1 we use ghost component n.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.WittLift

open WittVector Function

variable {R S k : Type*} [CommRing R] [CommRing S] [CommRing k]
variable {p : ℕ} [Fact p.Prime]

local notation "W" => WittVector p


/-- Ghost component filtration estimate. -/
lemma ghost_mem (I : Ideal R) (hp : (p : R) ∈ I) (x : W R) (hx : ∀ i, x.coeff i ∈ I) (n : ℕ) :
    ghostComponent n x ∈ I ^ (n+1) := by
  rw [ghostComponent_apply, wittPolynomial, MvPolynomial.aeval_sum]
  apply Ideal.sum_mem
  intro i hi
  simp only [Finset.mem_range] at hi
  have h : (p : R)^i * (x.coeff i)^(p^(n-i)) ∈ I^(n+1) := by
    apply Ideal.pow_le_pow_right (show n+1 ≤ i+p^(n-i) from ?_)
    · rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hp _) (Ideal.pow_mem_pow (hx i) _)
    · have := (n-i).lt_two_pow_self.trans_le
        (Nat.pow_le_pow_left (Nat.Prime.two_le (Fact.out : p.Prime)) _)
      omega
  simpa [MvPolynomial.aeval_monomial] using h

lemma frob_natural (f : R →+* S) (x : W R) :
    map f (WittVector.frobenius x) = WittVector.frobenius (map f x) := by
  ext n
  simp only [map_coeff, coeff_frobenius]
  rw [MvPolynomial.map_aeval, RingHom.ext_int (f.comp _) (algebraMap ℤ S)]
  rfl

variable [CharP k p] [PerfectRing k p]

lemma exists_ghost (q : R →+* S) (hp : (p : S) = 0) (hq : Surjective q) (n : ℕ) :
    ∃ g : W S →+* R ⧸ RingHom.ker q ^ (n+1), ∀ x : W R,
      g (map q x) = Ideal.Quotient.mk _ (ghostComponent n x) := by
  let f : W R →+* R ⧸ RingHom.ker q ^ (n+1) :=
    (Ideal.Quotient.mk _).comp (ghostComponent n)
  have h : RingHom.ker (map (p := p) q) ≤ RingHom.ker f := by
    intro x hx
    change Ideal.Quotient.mk _ (ghostComponent n x) = 0
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (ghost_mem _ ?_ _ ?_ _)
    · simpa
    · intro i
      change q (x.coeff i) = 0
      rw [← map_coeff, RingHom.mem_ker.mp hx]
      simp
  exact ⟨RingHom.liftOfSurjective _ (map_surjective q hq) ⟨f, h⟩,
    fun x => RingHom.liftOfSurjective_comp_apply ..⟩

lemma existence (q : R →+* S) (hq : Surjective q) [IsAdicComplete (RingHom.ker q) R]
    (f : k →+* S) : ∃ g : W k →+* R, q.comp g = f.comp constantCoeff := by
  let I := RingHom.ker q
  have hp : (p : S) = 0 := by rw [← map_natCast f, CharP.cast_eq_zero, map_zero]
  choose ghost hghost using exists_ghost q hp hq
  let e := WittVector.frobeniusEquiv p k
  let f' (n : ℕ) : W k →+* R ⧸ I ^ (n+1) :=
    ((ghost n).comp (map f)).comp (e.symm ^ n : W k ≃+* W k)
  have compat {n} : (Ideal.Quotient.factorPow I (Nat.le_succ (n+1))).comp (f' (n+1)) = f' n := by
    apply RingHom.ext
    intro x
    obtain ⟨y, hy⟩ := map_surjective q hq (map f ((e.symm ^ (n+1)) x))
    have hy' : map q (WittVector.frobenius y) = map f ((e.symm ^ n) x) := by
      rw [frob_natural, hy, ← frob_natural, pow_succ']
      exact congrArg (map f) (e.apply_symm_apply _)
    change Ideal.Quotient.factorPow I (Nat.le_succ (n+1)) (ghost (n+1) (map f ((e.symm ^ (n+1)) x))) =
      ghost n (map f ((e.symm ^ n) x))
    rw [← hy, ← hy', hghost, hghost, ghostComponent_frobenius]
    rfl
  have hm : StrictMono (fun n : ℕ => n+1) := fun _ _ h => Nat.succ_lt_succ h
  refine ⟨IsAdicComplete.StrictMono.liftRingHom I hm f' compat, ?_⟩
  apply RingHom.ext
  intro x
  obtain ⟨y, hy⟩ := map_surjective q hq (map f x)
  have h := IsAdicComplete.StrictMono.mk_liftRingHom I hm f' compat (n := 0) x
  change _ = ghost 0 (map f x) at h
  rw [← hy, hghost, Ideal.Quotient.eq] at h
  have hy0 : ghostComponent 0 y = y.coeff 0 := by simp [ghostComponent_apply]
  rw [hy0, show I ^ (0+1) = RingHom.ker q by simp [I], RingHom.mem_ker, map_sub, sub_eq_zero] at h
  rw [RingHom.comp_apply, h, ← map_coeff, hy]
  rfl


lemma pow_gain (q : R →+* S) (p : ℕ) (hp : (p : S) = 0) {x y : R} (hq : q x = q y)
    {n : ℕ} (h : x - y ∈ RingHom.ker q ^ n) :
    x ^ p - y ^ p ∈ RingHom.ker q ^ (n+1) := by
  rw [← geom_sum₂_mul, pow_succ']
  refine Ideal.mul_mem_mul ?_ h
  simp only [RingHom.mem_ker, map_sum, map_mul, map_pow, hq, geom_sum₂_self, hp, zero_mul]

lemma exists_pow (x : W k) : ∃ y z : W k, x = y ^ p + p * z := by
  obtain ⟨a, ha⟩ := (_root_.frobeniusEquiv k p).surjective (constantCoeff x)
  obtain ⟨y, rfl⟩ := WittVector.constantCoeff_surjective p a
  have h : x - y ^ p ∈ RingHom.ker constantCoeff := by
    rw [RingHom.mem_ker, map_sub, map_pow, sub_eq_zero]
    exact ha.symm
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at h
  obtain ⟨z, hz⟩ := h
  exact ⟨y, z, by rw [← hz]; abel⟩


lemma unique (q : R →+* S) (hp : (p : S) = 0) [IsHausdorff (RingHom.ker q) R]
    (g g' : W k →+* R) (h : q.comp g = q.comp g') :
    g = g' := by
  apply RingHom.ext
  intro x
  rw [← sub_eq_zero]
  apply IsHausdorff.haus' (I := RingHom.ker q)
  intro n
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y, z, rfl⟩ := exists_pow x
    simp only [map_add, map_pow, map_mul, map_natCast]
    rw [add_sub_add_comm, ← mul_sub]
    refine Ideal.add_mem _ (pow_gain q p hp (DFunLike.congr_fun h y) (ih y)) ?_
    rw [pow_succ']
    refine Ideal.mul_mem_mul ?_ (ih z)
    simpa

/-- **Universal property of the Witt vectors.**
For a perfect ring k, ring maps k→S lift uniquely to maps W(k)→R along
an adically complete surjection R→S. -/
theorem existsUnique (q : R →+* S) (hq : Surjective q) [IsAdicComplete (RingHom.ker q) R]
    (f : k →+* S) :
    ∃! g : W k →+* R, q.comp g = f.comp constantCoeff := by
  obtain ⟨g, hg⟩ := existence (p := p) q hq f
  refine ⟨g, hg, fun _ hg' => unique q ?_ _ _ (hg'.trans hg.symm)⟩
  rw [← map_natCast f, CharP.cast_eq_zero, map_zero]


/-- Uniqueness on elements admitting a tower of roots. -/
lemma unique_roots (q : R →+* S) (p : ℕ) (hp : (p : S) = 0)
    [IsHausdorff (RingHom.ker q) R] (x y : ℕ → R)
    (hx : ∀ n, x (n+1) ^ p = x n) (hy : ∀ n, y (n+1) ^ p = y n)
    (h : ∀ n, q (x n) = q (y n)) : x = y := by
  funext i
  rw [← sub_eq_zero]
  apply IsHausdorff.haus' (I := RingHom.ker q)
  intro n
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [← hx i, ← hy i]
    exact pow_gain q p hp (h _) (ih _)

lemma unique_perfect (q : R →+* S) (hp : (p : S) = 0)
    [IsHausdorff (RingHom.ker q) R] (x y : k → R)
    (hx : ∀ a, x (a ^ p) = x a ^ p) (hy : ∀ a, y (a ^ p) = y a ^ p)
    (h : ∀ a, q (x a) = q (y a)) (a : k) : x a = y a := by
  rw [← sub_eq_zero]
  apply IsHausdorff.haus' (I := RingHom.ker q)
  intro n
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    obtain ⟨b, hb⟩ := (_root_.frobeniusEquiv k p).surjective a
    change b ^ p = _ at hb
    rw [← hb, hx, hy]
    exact pow_gain q p hp (h _) (ih _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.WittLift

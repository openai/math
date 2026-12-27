module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Approx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.HeckeAPI

/-!
# Comparing local and rational Hecke representatives

Especially when the prime is one modulo the level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

variable {q r : Nat.Primes} {N : ℕ}

/-- Profinite unit occurring in the rational/local comparison.
Away from q this is q. -/
def primeUnit (q : Nat.Primes) : Uhat := fun r =>
  if h : r = q then 1 else IsUnit.unit (by
    exact (PadicInt.isUnit_iff (z := ((q : ℕ) : ℤ_[r]))).mpr (by
      rw [PadicInt.norm_def, PadicInt.coe_natCast]
      exact norm_prime_other h))

@[simp] lemma primeUnit_self : primeUnit q q = 1 := by simp [primeUnit]

@[simp] lemma primeUnit_ne (h : r ≠ q) :
    (primeUnit q r : ℤ_[r]) = (q : ℕ) := by simp [primeUnit, h]

lemma Rhat.reduce_congr [NeZero N] {x y : Rhat}
    (h : ∀ r : Nat.Primes, (r : ℕ) ∣ N → x r = y r) :
    Rhat.reduce N x = Rhat.reduce N y := by
  refine factor_ext fun r => ?_
  rw [factor_reduce, factor_reduce]
  by_cases hr : (r : ℕ) ∣ N
  · rw [h r hr]
  · have : Subsingleton (ZMod ((r : ℕ)^N.factorization r)) := by
      rw [Nat.factorization_eq_zero_of_not_dvd hr, pow_zero]
      infer_instance
    exact Subsingleton.elim _ _

lemma primeUnit_reduce [NeZero N] (h : ¬ (q : ℕ) ∣ N) :
    (Uhat.reduce N (primeUnit q) : ZMod N) = (q : ℕ) := by
  rw [Uhat.coe_reduce, ← map_natCast (Rhat.reduce N)]
  exact Rhat.reduce_congr fun r hr => by
    simp [primeUnit_ne (show r ≠ q by rintro rfl; contradiction)]

lemma prime_not_dvd_of_modEq (h : (q : ℕ) ≡ 1 [MOD N]) :
    ¬ (q : ℕ) ∣ N :=
  q.property.coprime_iff_not_dvd.mp (by simp [Nat.Coprime, h.gcd_eq])

lemma primeUnit_reduce_one [NeZero N] (h : (q : ℕ) ≡ 1 [MOD N]) :
    Uhat.reduce N (primeUnit q) = 1 := by
  apply Units.ext
  rw [primeUnit_reduce (prime_not_dvd_of_modEq h)]
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

/-- Rational analogue of `diagL`. -/
@[expose] def GQ.diagL (q : Nat.Primes) : GQ :=
  GQ.diag (q : ℕ) 1 (by have := q.property.pos; positivity)

@[simp] lemma GQ.mat_diagL (q : Nat.Primes) :
    (GQ.diagL q).mat = !![((q : ℕ) : ℚ),0;0,1] := rfl

@[simp] lemma GQ.det_diagL (q : Nat.Primes) : (GQ.diagL q).det = (q : ℕ) := by
  simp [diagL]

lemma rat_diagL (q : Nat.Primes) :
    ratG (GQ.diagL q) = diagL q * includeG (Khat.diag (primeUnit q) 1) := by
  ext r i j
  by_cases h : r = q
  · subst r
    fin_cases i <;> fin_cases j <;> simp [diagL]
  · fin_cases i <;> fin_cases j <;> simp [diagL,h]

lemma diagL_compare [NeZero N] (h : (q : ℕ) ≡ 1 [MOD N]) :
    (diagL q)⁻¹ * ratG (GQ.diagL q) ∈ (Level.principal N).sub := by
  rw [rat_diagL, inv_mul_cancel_left, Level.include_mem_principal]
  simp [primeUnit_reduce_one h]

/-- Rational analogue of `diagR`. -/
@[expose] def GQ.diagR (q : Nat.Primes) : GQ :=
  GQ.diag 1 (q : ℕ) (by have := q.property.pos; positivity)

@[simp] lemma GQ.mat_diagR (q : Nat.Primes) :
    (GQ.diagR q).mat = !![1,0;0,((q : ℕ) : ℚ)] := rfl

@[simp] lemma GQ.det_diagR (q : Nat.Primes) : (GQ.diagR q).det = (q : ℕ) := by
  simp [diagR]

lemma rat_diagR (q : Nat.Primes) :
    ratG (GQ.diagR q) = diagR q * includeG (Khat.diag 1 (primeUnit q)) := by
  ext r i j
  by_cases h : r = q
  · subst r
    fin_cases i <;> fin_cases j <;> simp [diagR]
  · fin_cases i <;> fin_cases j <;> simp [diagR,h]

lemma diagR_compare [NeZero N] (h : (q : ℕ) ≡ 1 [MOD N]) :
    (diagR q)⁻¹ * ratG (GQ.diagR q) ∈ (Level.principal N).sub := by
  rw [rat_diagR, inv_mul_cancel_left, Level.include_mem_principal]
  simp [primeUnit_reduce_one h]

lemma rat_upper_int (z : ℤ) :
    ratG (GQ.upper z) = includeG (Khat.upper z) :=
  G.ext fun _ => by simp

lemma rat_lower_int (z : ℤ) :
    ratG (GQ.lower z) = includeG (Khat.lower z) :=
  G.ext fun _ => by simp

lemma exists_int_upper (L : Level) (x : Rhat) :
    ∃ z : ℤ, (includeG (Khat.upper x))⁻¹ * ratG (GQ.upper z) ∈ L.sub := by
  obtain ⟨N,hN,h⟩ := L.exists_principal_le
  have : NeZero N := ⟨hN⟩
  refine ⟨(Rhat.reduce N x).val, Level.sub_mono h ?_⟩
  rw [rat_upper_int, ← map_inv, ← map_mul, Level.include_mem_principal]
  simp only [map_mul, map_inv, Khat.reduce_upper, map_natCast, Int.cast_natCast,
    ZMod.natCast_zmod_val, inv_mul_cancel]

lemma hereK_upper (x : ℤ_[q]) :
    hereK q (GL2.upper x) = includeG (Khat.upper (Pi.single q x)) :=
  G.ext fun r => by
    by_cases h : r = q
    · subst r; simp
    · simp [h]

lemma hereK_lower (x : ℤ_[q]) :
    hereK q (GL2.lower x) = includeG (Khat.lower (Pi.single q x)) :=
  G.ext fun r => by
    by_cases h : r = q
    · subst r; simp
    · simp [h]

lemma neighbor_some_compare [NeZero N] (h : (q : ℕ) ≡ 1 [MOD N]) (i : ZMod q) :
    ∃ z : ℤ, (neighbor q (some i))⁻¹ * ratG (GQ.upper z * GQ.diagL q) ∈
      (Level.principal N).sub := by
  obtain ⟨K,hK⟩ := (Level.principal N).shrink_sub (diagL q)
  have hu : ∃ z : ℤ, (unip q i)⁻¹ * ratG (GQ.upper z) ∈ K.sub := by
    rw [unip, hereK_upper]
    exact exists_int_upper ..
  obtain ⟨z,hz⟩ := hu
  exact ⟨z, by simpa [neighbor_some, mul_assoc] using
    (Level.principal N).sub.mul_mem (hK _ hz) (diagL_compare h)⟩

lemma neighbor_compare [NeZero N] (h : (q : ℕ) ≡ 1 [MOD N])
    (i : Option (ZMod q)) :
    ∃ r : GQ, r 1 0 = 0 ∧ r.det = q.val ∧
      (neighbor q i)⁻¹ * ratG r ∈ (Level.principal N).sub := by
  cases i with
  | none => exact ⟨GQ.diagR q, by simp, by simp, by rw [neighbor_none]; exact diagR_compare h⟩
  | some i =>
    obtain ⟨z,hz⟩ := neighbor_some_compare h i
    exact ⟨_, by simp [GQ.mul_apply], by simp, hz⟩

lemma neighbor_translate_perm {K : Level} (hK : K q = ⊤) {g : G}
    (hg : g q ∈ (includeK q).range) :
    ∃ e : Equiv.Perm (Option (ZMod q)), ∀ i,
      (neighbor q (e i) * g)⁻¹ * (g * neighbor q i) ∈ K.sub := by
  obtain ⟨e,he⟩ := neighborLocal_perm hg
  refine ⟨e, fun i r => ?_⟩
  by_cases h : r = q
  · subst r
    simpa [hK, mul_assoc] using mul_mem (inv_mem hg) (he i)
  · simp [h]

lemma neighbor_compare_k [NeZero N] (h : (q : ℕ) ≡ 1 [MOD N])
    (k : Khat) (i : Option (ZMod q)) :
    ∃ r : GQ, r 1 0 = 0 ∧ r.det = q.val ∧
      (ratG r * includeG k)⁻¹ * (includeG k * neighbor q i) ∈ (Level.principal N).sub := by
  obtain ⟨e,he⟩ := neighbor_translate_perm
    (Level.principal_at (prime_not_dvd_of_modEq h))
    (g := includeG k) ⟨_,rfl⟩
  obtain ⟨r,hr,hd,hr'⟩ := neighbor_compare h (e i)
  refine ⟨r,hr,hd, coset_trans ?_ (he i)⟩
  refine (coset_right_iff ?_).mpr (coset_symm hr')
  apply (Level.principal N).top_le_normalizer
  rw [Level.sub_top]; exact ⟨_,rfl⟩

open OnePoint

lemma exists_rat_cusp (g : G) (a : OnePoint ℚ) :
    ∃ s : GQ, ∃ k : Khat,
      ratG s * includeG k = g ∧ s • (∞ : OnePoint ℚ) = a := by
  obtain ⟨s,k,rfl⟩ := g.exists_rat_integral
  obtain ⟨γ,hγ⟩ := GQ.exists_int (s⁻¹ • a)
  refine ⟨s * GQ.int γ, (Khat.int γ)⁻¹ * k, ?_, ?_⟩
  · simp [rat_int, mul_assoc]
  · rw [mul_smul, hγ, smul_inv_smul]

/-- For a split prime and each Hecke representative we can translate
back using a rational stabilizing a given cusp. -/
lemma neighbor_compare_cusp [NeZero N] (h : (q : ℕ) ≡ 1 [MOD N])
    (g : G) (a : OnePoint ℚ) (i : Option (ZMod q)) :
    ∃ r : GQ, r • a = a ∧ r.det = q.val ∧
      (ratG r * g)⁻¹ * (g * neighbor q i) ∈ (Level.principal N).sub := by
  obtain ⟨s,k,rfl,rfl⟩ := exists_rat_cusp g a
  obtain ⟨r,hr,hd,hr'⟩ := neighbor_compare_k h k i
  refine ⟨s*r*s⁻¹, ?_, ?_, ?_⟩
  · rw [mul_smul, inv_smul_smul, mul_smul, (r.smul_infty_eq).mpr hr]
  · rw [map_mul, map_mul, mul_comm _ r.det, mul_assoc,
      ← map_mul, mul_inv_cancel, map_one, mul_one, hd]
  · simpa [mul_assoc] using hr'

/-! ## Non-Eisenstein vanishing criterion -/

variable {p : Nat.Primes} {t : Packet p}

/-- A split prime detecting non-Eisenstein, and good for a given vector. -/
lemma Localized.split_freq {V : Type*} [AddCommGroup V] [DistribMulAction G V]
    {x : V} (hx : Localized t x) (N : ℕ) (hN : N ≠ 0) :
    ∃ᶠ q : Nat.Primes in Filter.cofinite, (q : ℕ) ≡ 1 [MOD N] ∧
      IsUnit ((((q : ℕ)+1 : ℕ) : ℤ_[p]) - (t q : ℤ_[p])) ∧
      ∃ n : ℕ, (t.diff q ^ n) x = 0 := by
  refine ((t.nonEis N hN).and_eventually hx).mono fun q ⟨⟨h,hd⟩,hx⟩ =>
    ⟨h, ?_, hx⟩
  rw [← mod_nonzero_iff_unit, map_sub, map_natCast, map_intCast, Nat.cast_add, Nat.cast_one]
  exact sub_ne_zero.mpr hd.symm

variable {V A : Type*} [AddCommGroup V] [DistribMulAction G V]
  [AddCommGroup A] [Module ℤ_[p] A]

lemma zero_of_eis_map (f : V →+ A) {P : V → Prop}
    (hd : IsUnit ((((q : ℕ)+1 : ℕ) : ℤ_[p]) - (t q : ℤ_[p])))
    (hP : ∀ x, P x → P (t.diff q x))
    (h : ∀ x, P x → f (hecke q x) = ((q : ℕ)+1) • f x)
    {x} (hx : P x) (hk : ∃ n : ℕ, (t.diff q ^ n) x = 0) :
    f x = 0 := by
  obtain ⟨n,hn⟩ := hk
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using hn
    rw [this, map_zero]
  | succ n ih =>
    rw [pow_succ, end_mul_apply] at hn
    have hh := ih (hP _ hx) hn
    rw [Packet.diff_apply, map_sub, h _ hx, map_zsmul] at hh
    apply hd.smul_eq_zero.mp
    rwa [sub_smul, Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]

lemma Localized.zero_of_eis [Module ℤ_[p] V] {x : V} (hx : Localized t x)
    {N : ℕ} (hN : N ≠ 0)
    (h : ∀ᶠ q : Nat.Primes in Filter.cofinite, (q : ℕ) ≡ 1 [MOD N] →
      hecke q x = ((q : ℕ)+1) • x) :
    x = 0 := by
  obtain ⟨q,⟨he,hd,hk⟩,hq⟩ := ((hx.split_freq N hN).and_eventually h).exists
  refine zero_of_eis_map (AddMonoidHom.id V)
    (P := fun y => hecke q y = ((q : ℕ)+1) • y) hd ?_ (fun _ => id) (hq he) hk
  intro y hy
  rw [Packet.diff_apply, map_sub, map_zsmul, hy, map_nsmul, hy, smul_sub, smul_comm (t q)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

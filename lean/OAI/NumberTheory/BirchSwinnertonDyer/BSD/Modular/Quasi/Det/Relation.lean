module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Fourier
public import Mathlib.NumberTheory.Padics.PadicNumbers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Det.Shell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Det.Amplify
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex

/-!
The determinant criterion. Archimedean estimates and transfer of
approximation on f to a polynomial relation.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Filter Topology
open scoped Real Manifold
open Function.Periodic (qParam)

open PowerSeries (coeff)
namespace Det

/-! ## Archimedean bounds -/

section
open Real

private def lineOK (g : ℍ → ℂ) (t k : ℕ) :=
  ∀ τ : ℍ, τ.im = (t^132 : ℝ)⁻¹ → ‖g τ‖ ≤ (t:ℝ)^k

private theorem lineOK.mono {g : ℍ → ℂ} {t k l : ℕ}
    (h : lineOK g t k) (ht : 1 ≤ t) (e : k ≤ l) : lineOK g t l :=
  fun _ hy => (h _ hy).trans (pow_le_pow_right₀ (by exact_mod_cast ht) e)

private theorem lineOK.quad {g : ℍ → ℂ} {t k : ℕ}
    (hA : lineOK A t k) (hX : lineOK X t k) (hY : lineOK Y t k) (h : lineOK g t k)
    (i : Quad) : lineOK (m4 A X Y g i) t (k * degree i) := by
  intro τ hy
  simp only [m4,m3,Pi.mul_apply,Pi.pow_apply,norm_mul,norm_pow,degree,pow_mul,pow_add]
  gcongr
  · exact hA _ hy
  · exact hX _ hy
  · exact hY _ hy
  · exact h _ hy

variable {S U : Finset Nat.Primes} {a : ℕ → ℤ}

private theorem uniform (h : Eigen S U a) :
    ∃ k, ∀ᶠ t in atTop, ∀ i, lineOK (m4 A X Y (f a) i) t (k * degree i) := by
  obtain ⟨b,hb⟩ := expA.vertical 132
  obtain ⟨x,hx⟩ := expX.vertical 132
  obtain ⟨y,hy⟩ := expY.vertical 132
  obtain ⟨z,hz⟩ := h.expF.vertical 132
  refine ⟨b+x+y+z,?_⟩
  filter_upwards [hb,hx,hy,hz,eventually_ge_atTop 1] with t hb hx hy hz ht
  exact lineOK.quad (.mono hb ht (by omega)) (.mono hx ht (by omega))
    (.mono hy ht (by omega)) (.mono hz ht (by omega))

private theorem arch (h : Eigen S U a) :
    ∃ L : ℕ, ∀ᶠ t in atTop, ∀ i, degree i ≤ 7*t^8 → ∀ n < t^132,
      |coeff n (Z4 a i)| ≤ 2^(L*t^9) := by
  obtain ⟨k,hk⟩ := uniform h
  refine ⟨1+7*k,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp (2*π)))]
    with t hk ht he i hi n hn
  suffices b : ‖coeff n (C4 a i)‖ ≤ 2^((1+7*k)*t^9) by
    rw [C4_coeff,Complex.norm_intCast] at b
    exact_mod_cast b
  have t2 : (t:ℝ) ≤ 2^t := by exact_mod_cast (Nat.lt_two_pow_self (n:=t)).le
  calc
    _ ≤ exp (2*π*(n*(t^132:ℝ)⁻¹)) * (t:ℝ)^(k*(7*t^8)) :=
      (h.exp4 i).bound (by positivity) ((hk i).mono ht (by gcongr)) _
    _ ≤ 2^(t^9) * (2^(t:ℕ):ℝ)^(k*(7*t^8)) := by
      gcongr
      apply le_trans _ ((he.trans t2).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_self_pow (by decide) _)))
      apply exp_le_exp.mpr
      apply mul_le_of_le_one_right (by positivity)
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast hn.le
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

end

private theorem det_arch {t L : ℕ} (ht : 1 ≤ t)
    {ι : Type} [Fintype ι] [DecidableEq ι] (hi : Fintype.card ι = t^28)
    (B : Matrix ι ι ℤ) (h : ∀ i j, |B i j| ≤ 2^(L*t^9)) :
    |B.det| < 2^(((29+L)*t^9) * Fintype.card ι) := by
  let n := Fintype.card ι
  have hn : 0 < n := by unfold n; rw [hi]; positivity
  rw [Matrix.det_apply']
  calc
    _ ≤ (n.factorial : ℤ) * (2^(L*t^9))^n := by
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      nth_rw 1 [show n.factorial = (Finset.univ : Finset (Equiv.Perm ι)).card by simp [n,Fintype.card_perm]]
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro u _
      rw [abs_mul,Finset.abs_prod]
      simp
      simpa [n] using Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i (_ : i ∈ Finset.univ) => h (u i) i)
    _ ≤ ((2^(28*t^9))^n:ℤ) * (2^(L*t^9))^n := by
      have hn' : n ≤ 2^(28*t^9) := by
        unfold n; rw [hi,mul_comm,pow_mul]
        apply Nat.pow_le_pow_left
        exact (Nat.le_self_pow (by decide : 9 ≠ 0) _).trans Nat.lt_two_pow_self.le
      gcongr
      exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hn' n)
    _ < _ := by
      rw [← mul_pow, ← pow_add, ← add_mul, ← pow_mul]
      gcongr <;> omega

/-! ## Relation -/

variable {p : Nat.Primes} {S U : Finset Nat.Primes} {a : ℕ → ℤ}
variable {σ : ℚ_[p] →+* ℂ} {N D : ℕ}

private theorem monomial (h : Approx σ N D D (ZF a)) (i : Quad) :
    Approx σ N D ((12+D)*degree i) (Z4 a i) := by
  have ha : Approx σ N D (12+D) ZA :=
    (Approx.exactSeries expA V.mem_A).mono (by omega)
  have hx : Approx σ N D (12+D) ZX :=
    (Approx.exactSeries expX V.mem_X).mono (by omega)
  have hy : Approx σ N D (12+D) ZY :=
    (Approx.exactSeries expY V.mem_Y).mono (by omega)
  rw [degree,mul_add,mul_add,mul_add]
  exact (((ha.pow _).mul (hx.pow _)).mul (hy.pow _)).mul ((h.mono (by omega)).pow _)

private theorem size (R K D L : ℕ) :
    ∀ᶠ t in atTop, 2 * (R * (K*(7*t^8)+D*(2*(L*t^9))+1)^3) ≤ t^28 := by
  let P := 7*K + D*(2*L)+1
  filter_upwards [eventually_ge_atTop (2*(R*P^3)), eventually_ge_atTop 1] with t ht h
  have e : K*(7*t^8)+D*(2*(L*t^9))+1 ≤ P*t^9 := by
    calc
      _ ≤ K*(7*t^9)+D*(2*(L*t^9))+t^9 := by
        gcongr
        · decide
        exact one_le_pow₀ h
      _ = _ := by unfold P; ring
  calc
    _ ≤ 2 * (R * (P*t^9)^3) := by gcongr
    _ = (2*(R*P^3))*t^27 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ ht).trans_eq (pow_succ' _ _).symm

private theorem result [NeZero N] (ha : Eigen S U a)
    (h : Approx σ N D D (ZF a)) : ¬ LinearIndependent ℂ (C4 a) := by
  apply amplify
  obtain ⟨L,arch⟩ := arch ha
  filter_upwards [arch, size (Dim.rate N) (12+D) D (29+L), eventually_ge_atTop 1] with t A B ht
  apply by_minor
  intro ι _ _ hi r s hr hs
  have dv := divisible (r:=(29+L)*t^9) (k:=(12+D)*(7*t^8)) (fun i => Z4 a (r i))
    (fun i => (monomial h _).mono (Nat.mul_le_mul_left _ (hr i))) (B.trans_eq hi.symm) s
  apply Int.eq_zero_of_abs_lt_dvd dv
  refine (det_arch ht hi _ (fun i j => A (r i) (hr i) (s j) (hs j))).trans_le ?_
  gcongr
  exact_mod_cast p.property.two_le

/-- From short-filtration p-adic approximations of integral f to
a genuine polynomial relation on A, X, Y, f. -/
public theorem relation (ha : Eigen S U a) (hN : 0 < N)
    (h : ∀ r : ℕ, ∃ b : ℕ → ℚ_[p],
      (∀ n, ‖b n - a n‖ ≤ ‖(p.val:ℚ_[p])‖^(r+1)) ∧
      ∀ σ : ℚ_[p] →+* ℂ, ∃ f ∈ V N (D * (r+1)), QSeries 1 f (fun n => σ (b n))) :
    ¬ LinearIndependent ℂ (C4 a) := by
  let := Common.padicComplex p
  let := NeZero.mk hN.ne'
  let τ := algebraMap ℚ_[p] ℂ
  apply result (N:=N) (D:=D) (σ:=τ) ha
  intro r
  obtain ⟨b,e,w⟩ := h r
  obtain ⟨g,hg,q⟩ := w τ
  rw [show D+D*r=D*(r+1) by ring]
  refine ⟨PowerSeries.mk b,⟨g,hg,?_,V.control hg⟩,fun n => ?_⟩
  · simp only [PowerSeries.coeff_map,PowerSeries.coeff_mk]
    exact q
  · rw [map_sub,coeff_change,ZF,PowerSeries.coeff_mk,PowerSeries.coeff_mk,norm_sub_rev]
    exact e n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Det

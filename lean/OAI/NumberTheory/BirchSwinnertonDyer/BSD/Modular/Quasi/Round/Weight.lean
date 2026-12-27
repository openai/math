module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Round.Test
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
The finite orbit's weight must be two.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Filter Topology
open scoped Real Manifold
open Function.Periodic (qParam)

namespace Round

variable {S U : Finset Nat.Primes} {a : ℕ → ℤ} (h : Eigen S U a)
variable {k : ℚ} {N : ℕ} (s : Cycle k (f a) N)

private theorem large (V : Finset Nat.Primes) :
    ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime], (⟨q,Fact.out⟩ : Nat.Primes) ∉ V := by
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [(V.finite_toSet.image Subtype.val).eventually_cofinite_notMem] with q h i m
  exact h ⟨_,m,rfl⟩

include h s in
theorem tests (I : Finset ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime], ∃ w : Twist q, ∀ t : Test q N,
      ∀ n ∈ I, ¬ q ∣ n →
        Echo w ((n:ZMod q)*(t.B:ZMod q)) (factor q k)
          (qcoef N (turn k (f a) t.alpha) n) (qcoef N (f a) n) := by
  obtain ⟨m,g⟩ := twists (Set.Finite.image
    (fun p : (ℍ → ℂ) × ℕ => qcoef N p.1 p.2) (s.fin.prod I.finite_toSet))
  filter_upwards [eventually_gt_atTop m, large S, large U] with q l ds du inst
  obtain ⟨w,p⟩ := g q l
  exact ⟨w,fun t n hn nq => Test.echo h t s ⟨ds,du⟩ w nq
    (fun x hx => p _ ⟨(x,n),⟨hx,hn⟩,rfl⟩)⟩


private theorem witness {N ℓ : ℕ} [hp : Fact ℓ.Prime] (hN : 0 < N) (hl : 4*N^2 < ℓ) :
    ∃ᶠ q : ℕ in atTop, q.Prime ∧ q ≡ 1 [MOD N^2] ∧ ¬ IsSquare (ℓ : ZMod q) := by
  have c := (hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by positivity) hl)).symm
  have := hp.out.pos
  have l2 : ℓ ≠ 2 := by nlinarith
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F:=ZMod ℓ)
    (by rwa [ZMod.ringChar_zmod_n])
  have zu : z.val.Coprime ℓ := by
    rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val,isUnit_iff_ne_zero]
    exact fun e => hz (e.symm ▸ IsSquare.zero)
  obtain ⟨b,b1,bl⟩ := Nat.chineseRemainder c 1 z.val
  have cb : b.Coprime (4*N^2 * ℓ) :=
    Nat.Coprime.mul_right (b1.gcd_eq.trans (Nat.gcd_one_left _)) (bl.gcd_eq.trans zu)
  refine (Nat.frequently_atTop_prime_and_modEq (by positivity) cb).mono ?_
  rintro q ⟨hq,e⟩
  have := Fact.mk hq
  have e1 := (e.of_dvd (dvd_mul_right ..)).trans b1
  have e4 : q ≡ 1 [MOD 4] := e1.of_dvd (dvd_mul_right ..)
  have t := (ZMod.natCast_eq_natCast_iff ..).mpr ((e.of_dvd (dvd_mul_left ..)).trans bl)
  refine ⟨hq,e1.of_dvd (dvd_mul_left ..),?_⟩
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one e4 l2,t,ZMod.natCast_zmod_val]
  exact hz


private theorem force {q : ℕ} [hp : Fact q.Prime] {t : Twist q} {u b y}
    (ns : ¬ IsSquare u) (e : Echo t b (factor q k) 1 1)
    (e' : Echo t (u*b) (factor q k) y y) (hy : y ≠ 0) :
    k = 2 := by
  let r := 2-k
  have real : factor q k = (((q:ℝ)^(r:ℝ):ℝ):ℂ) := by
    rw [Complex.ofReal_cpow (by positivity),Complex.ofReal_natCast,Complex.ofReal_ratCast]
    rfl
  have d : factor q k ^ r.den = ((q:ℚ)^r.num:ℚ) := by
    have j : (r:ℂ)*r.den = r.num := by
      have := congrArg (Rat.cast (K:=ℂ)) r.mul_den_eq_num
      push_cast at this
      exact this
    rw [factor, ← Complex.cpow_mul_nat,j, Complex.cpow_intCast,
      Rat.cast_zpow,Rat.cast_natCast]
  have one := e.pair ns e' hy (by rw [real]; simp) r.den_ne_zero _ d
  have strict : StrictMono ((q:ℝ)^· : ℝ → ℝ) :=
    fun _ _ l => Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hp.out.one_lt) l
  rw [real,Complex.ofReal_eq_one, ← Real.rpow_zero (q:ℝ)] at one
  exact (sub_eq_zero.mp (by exact_mod_cast (strict.injective one) : r = 0)).symm


include h s in
private theorem special {q} [Fact (Nat.Prime q)] (e : q ≡ 1 [MOD N^2]) :
    ∃ t : Test q N, turn k (f a) t.alpha = f a := by
  obtain ⟨B,eq⟩ : (N:ℤ)^2 ∣ q - (1:ℤ) := by
    simpa using Nat.modEq_iff_dvd.mp e.symm
  let t : Test q N := ⟨B,N,1,by linear_combination eq,
    by exact_mod_cast s.pos,dvd_rfl⟩
  refine ⟨t,?_⟩
  have m : t.alpha = ModularGroup.T ^ t.b * lower N := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
    simp [Test.alpha, Test.b, t, lower]
    linear_combination eq
  rw [m,left_T k h.expF.period,s.lower_eq dvd_rfl]


include h s in
theorem weight : k = 2 := by
  have tend : Tendsto (Subtype.val : Nat.Primes → ℕ) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  obtain ⟨⟨ℓ,p⟩,ne,l⟩ := (h.frequent.and_eventually
    (tend.eventually (eventually_gt_atTop (4*N^2)))).exists
  change 4*N^2 < ℓ at l
  have := Fact.mk p
  obtain ⟨q,⟨pq,cong,ns⟩,big,ex⟩ := ((witness s.pos l).and_eventually
    ((eventually_gt_atTop (ℓ*N)).and (tests h s {1*N,ℓ*N}))).exists
  have := Fact.mk pq
  obtain ⟨t,period⟩ := special h s cong
  obtain ⟨w,v⟩ := ex
  have := s.pos
  have := p.pos
  have e := v t (1*N) (by simp) (Nat.not_dvd_of_pos_of_lt
    (by positivity) (lt_of_le_of_lt (by gcongr; omega) big))
  have e' := v t (ℓ*N) (by simp) (Nat.not_dvd_of_pos_of_lt (by positivity) big)
  rw [period,Cycle.eigen_coeff h s,h.one,Int.cast_one,one_mul] at e
  rw [period,Cycle.eigen_coeff h s,Nat.cast_mul,mul_assoc] at e'
  exact force ns e e' (by exact_mod_cast ne)

theorem factor_two (q) : factor q 2 = 1 := by simp [factor]


private theorem translate {a b c d : ℤ} (det : a*d-b*c=1) (hc : 0 < c)
    (dvd : (N:ℤ) ∣ c) (m : ℕ) :
    ∃ q > m, q.Prime ∧ ∃ u : ℤ, a+u*c = q ∧ (N:ℤ) ∣ b+u*d := by
  let r := a + (-a*b)*c
  have cp : IsCoprime r c :=
    ⟨d,-b+a*b*d,by unfold r; linear_combination det⟩
  have cp' : IsCoprime r (↑(c.toNat^2):ℤ) := by
    rw [Nat.cast_pow,Int.toNat_of_nonneg hc.le]
    exact cp.pow_right
  obtain ⟨q,l,p,t⟩ := Nat.forall_exists_prime_gt_and_zmodEq m (pow_ne_zero _ (by omega)) cp'
  rw [Nat.cast_pow,Int.toNat_of_nonneg hc.le] at t
  obtain ⟨v,e⟩ := Int.modEq_iff_dvd.mp t.symm
  refine ⟨q,l,p,-a*b+c*v,?_,dvd.trans ⟨-b*b+v*d,?_⟩⟩
  · unfold r at e; linear_combination -e
  · linear_combination -b*det


include h in
theorem compare (s : Cycle 2 (f a) N) {γ : SL(2,ℤ)} (hc : 0 < γ 1 0)
    (dvd : (N:ℤ) ∣ γ 1 0) {n : ℕ} (hn : 0 < n) :
    qcoef N (turn 2 (f a) γ) n = qcoef N (f a) n := by
  obtain ⟨m,p⟩ := eventually_atTop.mp
    ((eventually_gt_atTop n).and (tests h s {n}))
  have d := γ.det_coe
  rw [Matrix.det_fin_two] at d
  obtain ⟨q,l,hq,u,e,B,j⟩ := translate d hc dvd m
  obtain ⟨lq,ex⟩ := p q l.le
  have := Fact.mk hq
  let t : Test q N := ⟨B,γ 1 0,γ 1 1,by rw [← e, ← j]; linear_combination d,hc,dvd⟩
  have eq : t.alpha = ModularGroup.T^u * γ := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul,ModularGroup.coe_T_zpow]
    ext i j'
    fin_cases i <;> fin_cases j' <;>
      simp [Test.alpha,t,Test.b,Matrix.mul_apply,Fin.sum_univ_two,e,j]
  obtain ⟨w,x⟩ := ex
  have y := x t n (by simp) (Nat.not_dvd_of_pos_of_lt hn lq)
  rw [factor_two,eq,left_T _ h.expF.period] at y
  exact y.unit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Round

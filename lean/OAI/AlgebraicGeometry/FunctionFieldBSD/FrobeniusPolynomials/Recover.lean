module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Recovery from resultant bounds

A monic polynomial over ℚ_p is determined among monic polynomials
of the same degree, even by a one-sided bound on the valuations of
its resultants against integer polynomials (and even omitting tests
where the bound would be infinite).

Cancel common factors, then approximate one remaining factor by
integer polynomials (up to scalar).
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open Filter Topology Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "K" => ℚ_[p]
local notation "L" => PadicAlgCl p
local notation "σ" => algebraMap K L

noncomputable section

/-- Test polynomial, mapped from integer coefficients. -/
@[expose] public def test (R : Type*) [Ring R] (f : ℤ[X]) : R[X] :=
  f.map (Int.castRingHom R)

public lemma map_res {R S : Type*} [CommRing R] [CommRing S]
    (i : R →+* S) (hi : Function.Injective i) (a b : R[X]) :
    i (a.resultant b) = (a.map i).resultant (b.map i) := by
  rw [resultant_map_map,natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi]

public lemma map_test {R S : Type*} [Ring R] [Ring S]
    (i : R →+* S) (f : ℤ[X]) :
    (test R f).map i = test S f := by
  rw [test,Polynomial.map_map,Subsingleton.elim (i.comp _) (Int.castRingHom S)]
  rfl


private lemma approx₀ (a : K) :
    ∃ c : ℤ, c ≠ 0 ∧ ∃ f : ℕ → ℤ, Tendsto (fun n => (f n : L)) atTop (𝓝 (σ (c*a))) := by
  have t : Tendsto (fun n : ℕ => ‖(p : K)^n * a‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).mul_const a).norm
  obtain ⟨m,hm⟩ := (t.eventually_le_const zero_lt_one).exists
  let b : ℤ_[p] := ⟨_,hm⟩
  obtain ⟨g,hg,tg⟩ := mem_closure_iff_seq_limit.mp (PadicInt.denseRange_intCast b)
  choose f hf using hg
  have h : Continuous (algebraMap ℤ_[p] K) := Isometry.continuous (fun _ _ => rfl)
  have u := ((continuous_algebraMap K L).comp h).continuousAt.tendsto.comp tg
  refine ⟨p^m,pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero),f,?_⟩
  simpa only [Function.comp_def,← hf,map_intCast,Int.cast_pow,Int.cast_natCast] using! u

private lemma approx (a : K[X]) :
    ∃ c : ℤ, c ≠ 0 ∧ ∃ f : ℕ → ℤ[X], ∀ x : L,
      Tendsto (fun n => (test L (f n)).eval x) atTop (𝓝 (c * (a.map σ).eval x)) := by
  induction a using Polynomial.induction_on' with
  | monomial i a =>
    obtain ⟨c,hc,f,hf⟩ := approx₀ a
    refine ⟨c,hc,fun n => monomial i (f n),fun x => ?_⟩
    simpa [test,eval_monomial,mul_assoc] using hf.mul_const (x^i)
  | add a b ha hb =>
    obtain ⟨c,hc,f,hf⟩ := ha
    obtain ⟨d,hd,g,hg⟩ := hb
    refine ⟨c*d,mul_ne_zero hc hd,fun n => C d * f n + C c * g n,fun x => ?_⟩
    have t := ((hf x).const_mul (d:L)).add ((hg x).const_mul (c:L))
    rw [mul_left_comm (d:L), ← mul_assoc, ← mul_assoc (c:L), ← mul_add] at t
    simpa [test] using t

private lemma res (a f : K[X]) (ha : a.Monic) :
    σ (a.resultant f) = ((a.aroots L).map (f.map σ).eval).prod := by
  rw [map_res _ (σ).injective,resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
    (ha.map _).leadingCoeff,one_pow,one_mul]

private lemma continuity (g : ℕ → ℤ[X]) (f : K[X])
    (h : ∀ x : L, Tendsto (fun n => (test L (g n)).eval x) atTop (𝓝 ((f.map σ).eval x)))
    (a : K[X]) (ha : a.Monic) :
    Tendsto (fun n => ‖a.resultant (test K (g n))‖) atTop (𝓝 ‖a.resultant f‖) := by
  simp_rw [← norm_algebraMap' L (x := resultant ..), res a _ ha, map_test]
  apply Tendsto.norm
  induction a.aroots L using Multiset.induction with
  | empty => simp
  | @cons x s ih => simpa using (h x).mul ih

private lemma perturb (f : ℤ[X]) (e : K[X]) (he : e.Monic) :
    ∃ g : ℕ → ℤ[X],
      (∀ x : L, Tendsto (fun n => (test L (g n)).eval x) atTop
        (𝓝 (((test K f).map σ).eval x))) ∧
      ∀ᶠ n in atTop, e.resultant (test K (g n)) ≠ 0 := by
  let g (n : ℕ) := f + C ((p:ℤ) ^ n)
  have t (x : L) : Tendsto (fun n => (test L (g n)).eval x) atTop
      (𝓝 ((test L f).eval x)) := by
    have u : ‖(p : L)‖ < 1 := by
      simpa using ((norm_algebraMap' L (p : K)).trans_lt Padic.norm_p_lt_one)
    simpa [g,test] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one u).const_add ((test L f).eval x)
  refine ⟨g,by rw [map_test]; exact t,?_⟩
  simp_rw [← map_ne_zero_iff σ (σ).injective (x := resultant ..),res e _ he,map_test]
  induction e.aroots L using Multiset.induction with
  | empty => simp
  | @cons x s ih =>
    simp_rw [Multiset.map_cons,Multiset.prod_cons,mul_ne_zero_iff]
    refine Eventually.and ?_ ih
    by_cases h : (test L f).eval x = 0
    · refine Eventually.of_forall fun n => ?_
      have hp : (p : L) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      unfold test at h
      simp [g,test,h,hp]
    exact (t x).eventually_ne h

private lemma extend {a b e : K[X]} (ha : a.Monic) (hb : b.Monic) (he : e.Monic)
    (h : ∀ f : ℤ[X], e.resultant (test K f) ≠ 0 →
      ‖a.resultant (test K f)‖ ≤ ‖b.resultant (test K f)‖)
    (f : ℤ[X]) :
    ‖a.resultant (test K f)‖ ≤ ‖b.resultant (test K f)‖ := by
  obtain ⟨g,t,ne⟩ := perturb f e he
  exact le_of_tendsto_of_tendsto (continuity _ _ t _ ha) (continuity _ _ t _ hb)
    (ne.mono fun n => h (g n))

private lemma common {a b : K[X]} (ha : a.Monic) (hb : b.Monic) (pos : b.natDegree ≠ 0)
    (h : ∀ f : ℤ[X], ‖a.resultant (test K f)‖ ≤ ‖b.resultant (test K f)‖) :
    ∃ d : K[X], d.Monic ∧ 0 < d.natDegree ∧ d ∣ a ∧ d ∣ b := by
  obtain ⟨c,hc,g,t⟩ := approx b
  have t' (x : L) : Tendsto (fun n => (test L (g n)).eval x) atTop
      (𝓝 (((C (c:K) * b).map σ).eval x)) := by simpa using t x
  have w := le_of_tendsto_of_tendsto' (continuity _ _ t' _ ha) (continuity _ _ t' _ hb) (fun _ => h _)
  have ne : (c : K) ≠ 0 := by exact_mod_cast hc
  rw [natDegree_C_mul ne,resultant_C_mul_right,resultant_C_mul_right,
    resultant_self_eq_zero _ pos,mul_zero,norm_zero,norm_le_zero_iff,
    mul_eq_zero_iff_left (pow_ne_zero _ ne)] at w
  rw [← (σ).injective.eq_iff,res a b ha,map_zero,Multiset.prod_eq_zero_iff,Multiset.mem_map] at w
  obtain ⟨x,hx,hy⟩ := w
  have ax : aeval x a = 0 := by rw [← eval_map_algebraMap]; exact isRoot_of_mem_roots hx
  have bx : aeval x b = 0 := by rw [← eval_map_algebraMap]; exact hy
  have int : IsIntegral K x := ⟨a,ha,ax⟩
  exact ⟨_, minpoly.monic int,minpoly.natDegree_pos int,minpoly.dvd _ _ ax,minpoly.dvd _ _ bx⟩

public theorem recovery {a b : K[X]} (ha : a.Monic) (hb : b.Monic)
    (he : a.natDegree = b.natDegree)
    (h : ∀ f : ℤ[X], b.resultant (test K f) ≠ 0 →
      ‖a.resultant (test K f)‖ ≤ ‖b.resultant (test K f)‖) :
    a = b := by
  replace h := extend ha hb hb h
  induction n : b.natDegree using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases pos : b.natDegree = 0
    · exact (ha.natDegree_eq_zero.mp (he.trans pos)).trans (hb.natDegree_eq_zero.mp pos).symm
    obtain ⟨d,hd,m,⟨u,rfl⟩,⟨v,rfl⟩⟩ := common ha hb pos h
    have mono {u} (hu : (d*u).Monic) : u.Monic := by
      simpa [hd.leadingCoeff] using! hu.leadingCoeff
    have hu := mono ha
    have hv := mono hb
    rw [hd.natDegree_mul hu,hd.natDegree_mul hv] at he
    refine congrArg (d * ·) (ih v.natDegree ?_ hu hv (by omega) (extend hu hv hd ?_) rfl)
    · rw [← n,hd.natDegree_mul hv]
      omega
    · intro f ne
      specialize h f
      rw [hd.natDegree_mul hu,hd.natDegree_mul hv,resultant_mul_left _ _ _ _ le_rfl,
          resultant_mul_left _ _ _ _ le_rfl,norm_mul,norm_mul] at h
      exact le_of_mul_le_mul_left h (norm_pos_iff.mpr ne)

private lemma extend_field {A F E : Type*} [CommRing A] [Field F] [Field E]
    [Algebra A F] [IsFractionRing A F] (u : A →+* E) (hu : Function.Injective u) :
    ∃ v : F →+* E, v.comp (algebraMap A F) = u :=
  ⟨IsFractionRing.lift hu, RingHom.ext (IsFractionRing.lift_algebraMap hu)⟩

/-- Compare a polynomial over a Frobenius ring to one over ℚ. -/
public lemma frobenius_recovery {R S : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [Field S] [CharZero S]
    (i : ℤ_[p] →+* R) (hi : Function.Injective i)
    (s : R →+* R) (hs : Function.Injective s)
    (fix : ∀ x, s x = x → ∃ y, i y = x)
    {a : R[X]} (ha : a.Monic) (sta : a.map s = a)
    {b : ℚ[X]} (hb : b.Monic)
    (deg : a.natDegree = b.natDegree)
    (cond : ∀ f : ℤ[X], b.resultant (test ℚ f) ≠ 0 →
      ∃ n : ℕ, b.resultant (test ℚ f) = n ∧ ↑n ∣ a.resultant (test R f))
    (j : R →+* S) (hj : Function.Injective j) :
    a.map j = b.map (algebraMap ℚ S) := by
  obtain ⟨ι,E⟩ : ∃ ι : K →+* S, ι.comp (algebraMap ℤ_[p] K) = j.comp i :=
    extend_field _ (hj.comp hi)
  obtain ⟨a₀,ha₀⟩ : a ∈ lifts i := by
    rw [lifts_iff_coeff_lifts]
    exact fun n => fix _ (by rw [← coeff_map,sta])
  change a₀.map i = a at ha₀
  let a' := a₀.map (algebraMap ℤ_[p] K)
  have ea : a'.map ι = a.map j := by
    rw [← ha₀,Polynomial.map_map]
    rw [E,Polynomial.map_map]

  rw [← ea,show algebraMap ℚ S = ι.comp (algebraMap ℚ K) from Subsingleton.elim _ _,
    ← Polynomial.map_map]
  have ma : a'.Monic := by rw [← monic_map_iff (f := ι),ea]; exact ha.map _
  have d : a'.natDegree = (b.map (algebraMap ℚ K)).natDegree := by
    rw [natDegree_map (f := algebraMap ℚ K),← natDegree_map (f := ι),ea,natDegree_map_eq_of_injective hj,deg]
  refine congrArg _ (recovery ma (hb.map _) d (fun f => ?_))
  rw [← map_test (algebraMap ℚ K), ← map_res _ (algebraMap ℚ K).injective,map_test,
    map_ne_zero_iff _ (algebraMap ℚ K).injective]
  intro ne
  obtain ⟨n,e,y,ey⟩ := cond f ne
  obtain ⟨z,rfl⟩ := fix y (by
    rw [e] at ne
    apply mul_left_cancel₀ (show (n:R) ≠ 0 by exact_mod_cast ne)
    rw [← ey,← map_natCast s, ← map_mul,← ey,map_res _ hs,sta,map_test])
  have v : a'.resultant (test K f) = n * algebraMap ℤ_[p] K z := by
    apply ι.injective
    rw [map_res _ ι.injective,ea,map_test,← map_test j,← map_res _ hj,ey,map_mul,map_natCast,map_mul,map_natCast]
    exact congrArg _ (DFunLike.congr_fun E z).symm
  rw [v,e,map_natCast,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) z.2

end
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

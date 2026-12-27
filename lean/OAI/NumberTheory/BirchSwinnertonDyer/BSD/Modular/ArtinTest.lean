module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild.Reaction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Artin
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Wild-level response for Artin forms

For an odd degree-two Artin rep with quadratic determinant.
When q=2 we assume the determinant is trivial on Frobenius at
primes ≡1 mod 3 (apart from finitely many exceptions).

Handles the case of a possible trivial constituent by twisting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Modular.Converse

open Wild Auto UpperHalfPlane
open scoped ModularForm

theorem Pair.trace {N : ℕ} [NeZero N] {a b} {f}
    (hp : Pair N a b) (hf : QSeries 1 f a)
    (q : Nat.Primes) (hd : q.val ∣ N)
    (hz : ∀ n, b (q*n) = 0) :
    testSum q 1 (N/q) f = 0 := by
  obtain ⟨f',g,s,hs,hf',hg,hw⟩ := hp
  obtain rfl := hf.ext hf'
  have he : slice 1 (0 : ZMod q) g = 0 := by
    apply (hg.slice one_ne_zero (0 : ZMod q)).ext
    convert QSeries.zero using 1
    funext n
    simp only [Pi.zero_apply]
    split
    · next h =>
      obtain ⟨m,rfl⟩ := (CharP.cast_eq_zero_iff _ q.val n).mp h
      exact hz _
    · rfl

  have hq : (q.val:ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  have u : ∑ i : ZMod q, g ∣[(1:ℤ)] GQ.upper (i.val / (q.val:ℚ)) = 0 := by
    simpa [slice,hq,GQ.slash_upper,-ZMod.natCast_val] using he
  have v : ∑ i : ZMod q, g ∣[(1:ℤ)] GQ.upper (-(i.val / (q.val:ℚ))) = 0 := by
    rw [← u]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun i => ?_)
    change _ = g ∣[(1:ℤ)] GQ.upper ((-i).val / (q.val:ℚ))
    obtain ⟨k,e⟩ : (q.val:ℤ) ∣ -(i.val:ℤ) - (-i).val :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp)
    have t := congrArg (Int.cast : ℤ → ℚ) e
    push_cast at t
    have eq : -(i.val / (q.val:ℚ)) = k + (-i).val / (q.val:ℚ) := by
      field_simp [q.prop.ne_zero]; linear_combination t
    have per : g ∣[(1:ℤ)] GQ.upper k = g := by
      rw [GQ.slash_upper]
      simpa using funext ((hg.period one_ne_zero).int_mul k)
    rw [eq,GQ.upper_add,SlashAction.slash_mul,per]

  apply smul_right_injective _ hs
  beta_reduce
  rw [smul_zero, ← map_smul, ← hw]
  apply_fun GQ.slashLinear 1 (W N) at v
  rw [map_sum,map_zero] at v
  rw [← v,testSum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [GQ.slashLinear_apply,GQ.slashLinear_apply,lo_int, ← SlashAction.slash_mul]
  have d := congrArg (Nat.cast : ℕ → ℚ) (Nat.mul_div_cancel' hd)
  push_cast at d
  have t : (i.val:ℚ)*(N/q:ℕ) = i.val / (q.val:ℚ) * N := by
    field_simp [q.prop.ne_zero]; linear_combination (i.val:ℚ) * d
  rw [t,W_lower,SlashAction.slash_mul]

end BSD.Modular.Converse

namespace BSD.Modular.Wild

open Auto UpperHalfPlane CongruenceSubgroup
open scoped ModularForm MatrixGroups



private lemma lower_pow {q d : ℕ} (h : q ∣ d)
    {γ : SL(2,ℤ)} (hγ : γ ∈ Gamma0 (q*d)) (hγ' : γ ∈ Gamma1 d) :
    γ^q ∈ Gamma1 (q*d) := by
  rw [Gamma1_mem]
  apply (Gamma1_to_Gamma0_mem ((⟨γ,hγ⟩ : Gamma0 _) ^ q)).mp
  change Gamma0Map _ (_ ^ q) = 1
  rw [map_pow]
  obtain ⟨x,hx⟩ : (d:ℤ) ∣ γ 1 1 - 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [((Gamma1_mem ..).mp hγ').2.1])
  let y := (d : ZMod (q*d)) * x
  have z : (q : ZMod (q*d)) * y = 0 := by
    rw [show y = (d : ZMod (q*d)) * x by rfl, ← mul_assoc, ← Nat.cast_mul]; simp
  have yy : y * y = 0 := by
    obtain ⟨w,e⟩ := h
    have t := congrArg (Nat.cast : ℕ → ZMod (q*d)) e
    rw [Nat.cast_mul] at t
    calc
      _ = ((q * (w : ZMod (q*d))) * x) * y := by rw [← t]
      _ = 0 := by linear_combination ((w : ZMod (q*d)) * x) * z
  have t (i : ℕ) : (1+y)^i = 1 + i*y := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,ih,Nat.cast_succ]
      linear_combination (i : ZMod (q*d)) * yy
  change (γ 1 1 : ZMod (q*d)) ^ q = _
  rw [show γ 1 1 = 1+d*x by linarith]
  push_cast
  rw [t,z,add_zero]


private lemma odd_descent (q : Nat.Primes) (h : Odd q.val) (N : ℕ) [NeZero N] {f}
    (hs : ∀ γ ∈ Gamma0 N, ∃ c : ℂ, c^2=1 ∧ f ∣[(1:ℤ)] γ = c • f)
    (hf : Invariant (Gamma1 N) 1 f) :
    ∃ M : ℕ, M ≠ 0 ∧ M.factorization q ≤ 1 ∧
      Invariant (Gamma0 N ⊓ Gamma1 M) 1 f := by
  suffices ∀ D, D ∣ N → Invariant (Gamma0 N ⊓ Gamma1 D) 1 f →
      ∃ M : ℕ, M ≠ 0 ∧ M.factorization q ≤ 1 ∧
        Invariant (Gamma0 N ⊓ Gamma1 M) 1 f from
    this N dvd_rfl (hf.mono inf_le_right)
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hd hu
    have n : D ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne N) hd
    by_cases b : D.factorization q ≤ 1
    · exact ⟨D,n,b,hu⟩
    have h2 : q.val^2 ∣ D := dvd_trans
      (pow_dvd_pow _ (show 2 ≤ D.factorization q by omega))
      (Nat.ordProj_dvd ..)
    obtain ⟨d,hqd,rfl⟩ : ∃ d, q.val ∣ d ∧ D = q.val * d := by
      obtain ⟨k,rfl⟩ := h2
      exact ⟨_,dvd_mul_right _ k,by rw [sq,mul_assoc]⟩
    have lt : d < q.val*d := by
      simpa using Nat.mul_lt_mul_of_pos_right q.prop.one_lt
        (Nat.pos_of_ne_zero (right_ne_zero_of_mul n))

    apply ih d lt ((dvd_mul_left ..).trans hd)
    rintro γ ⟨hg,hg'⟩
    obtain ⟨c,hc,e⟩ := hs γ hg
    have t (i : ℕ) : f ∣[(1:ℤ)] (γ^i) = (c^i) • f := by
      induction i with
      | zero => simp [SlashAction.slash_one]
      | succ i j =>
        rw [pow_succ,SlashAction.slash_mul,j,ModularForm.SL_smul_slash,e,smul_smul,pow_succ]
    have cp : c^q.val = c := by
      rcases sq_eq_one_iff.mp hc with rfl|rfl
      · simp
      · exact h.neg_one_pow
    rw [e, ← cp, ← t, hu _ ⟨(Gamma0 N).pow_mem hg _,
      lower_pow hqd (gamma0_mono hd hg) hg'⟩]


open Common ArtinRep Filter
open scoped ComplexConjugate

structure Testable (A : ArtinRep ℚ) (q : Nat.Primes) : Prop where
  dim : A.dim = 2
  odd : A.character qbarConj = 0
  det (g) : LinearMap.det (A.ρ g) ^ 2 = 1
  two : q.val = 2 → ∀ᶠ p : Nat.Primes in cofinite, (p.val : ZMod 3) = 1 →
    LinearMap.det (A.ρ (Frob p)) = 1
  high : 2 < A.N.factorization q → A.fixedDim (ratPlace q) = 0

variable {A : ArtinRep ℚ} {q : Nat.Primes}
variable (ht : Testable A q)
include ht

private lemma invariance (hi : A.invDim = 0) :
    ∃ M : ℕ, M ≠ 0 ∧ M.factorization q ≤ 1 ∧
      Invariant (Gamma0 A.N ⊓ Gamma1 M) 1 A.f := by
  let u p := LinearMap.det (A.ρ (Frob p))
  have hd : ∀ᶠ p : Nat.Primes in cofinite,
      Converse.Good A.N A.a (fun n => conj (A.a n)) (u p) p.val ∧ u p ^ 2 = 1 := by
    filter_upwards [almost_not_dvd A.N_pos] with p hp
    refine ⟨?_,ht.det _⟩
    unfold u
    rw [← A.δ_unram p ht.dim hp]
    exact A.good ht.dim ht.odd hp (by rw [A.δ_unram p ht.dim hp]; exact ht.det _)
  have pair := A.pair ht.dim ht.odd hi
  have hf := A.qseries ht.dim

  by_cases h : q.val = 2
  · refine ⟨3,by decide,?_,?_⟩
    · rw [h,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
      decide
    intro γ hγ
    obtain ⟨hN,h3⟩ := Subgroup.mem_inf .. |>.mp hγ
    rw [Gamma1_mem] at h3
    have hg : γ ∈ Gamma0 (A.N.lcm 3) := by
      obtain ⟨-,-,hc⟩ := h3
      rw [Gamma0_mem] at hN ⊢
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd] at hN hc ⊢
      exact Nat.lcm_dvd hN hc
    have : NeZero (A.N.lcm 3) := ⟨by simp [A.N_ne]⟩
    obtain ⟨p,⟨eq,s⟩,t⟩ :=
      ((Converse.signs pair hf u hd (Nat.dvd_lcm_left ..) hg).and_eventually (ht.two h)).exists
    have e : (p.val:ZMod 3) = γ 0 0 := by
      simpa using congrArg (ZMod.castHom (Nat.dvd_lcm_right A.N 3) (ZMod 3)) eq
    rw [s,show u p = 1 from t (e.trans h3.1),one_smul]
  · apply odd_descent q (q.prop.odd_of_ne_two h) A.N _ (Converse.invariance pair hf u hd)
    intro γ hg
    obtain ⟨p,-,e⟩ := (Converse.signs pair hf u hd dvd_rfl hg).exists
    exact ⟨u p,ht.det _,e⟩


private lemma modify (hi : A.invDim = 0) (D : ℕ) [NeZero D] (hD : D.factorization q ≤ 1)
    (v : ZMod D → ℂ) :
    Sound q (A.N.factorization q) 1 (fun n => v n * A.a n) := by
  obtain ⟨M,n,h,i⟩ := invariance ht hi
  have : NeZero M := ⟨n⟩
  have pair := A.pair ht.dim ht.odd hi
  have hf := A.qseries ht.dim
  have pr : Prepared q A.N M 1 A.f := by
    refine ⟨h,⟨A.controlled ht.dim,i⟩,pair.lower hf,fun high => ?_⟩
    apply pair.trace hf
    · by_contra d
      rw [Nat.factorization_eq_zero_of_not_dvd d] at high
      omega
    · intro n
      rw [A.a_vanish q (ht.high high), map_zero]
  exact pr.modify hf hD v


omit ht in
private lemma exists_quadratic (p : Nat.Primes) (hp : p.val ≠ 2) :
    ∃ χ : DirichletCharacter ℂ p, χ ≠ 1 ∧ ∀ x, IsUnit x → χ x ^ 2 = 1 := by
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  refine ⟨χ, ?_, ?_⟩
  · intro e
    obtain ⟨x,hx⟩ := quadraticChar_exists_neg_one'
      (show ringChar (ZMod p) ≠ 2 by rwa [ZMod.ringChar_zmod_n])
    have h : χ x = 1 := by rw [e,MulChar.one_apply x.isUnit]
    change ((quadraticChar (ZMod p) x : ℤ) : ℂ) = _ at h
    rw [hx] at h; norm_num at h
  · intro x hx
    change ((quadraticChar (ZMod p) x : ℤ) : ℂ)^2 = _
    exact_mod_cast quadraticChar_sq_one hx.ne_zero

def dep (D : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ := if n.Coprime D then a n else 0

lemma Testable.sound :
    ∃ p : Nat.Primes, ∀ D : ℕ, D ≠ 0 → p.val ∣ D → D.factorization q ≤ 1 →
      Sound q (A.N.factorization q) 1 (dep D A.a) := by
  obtain ⟨l,hl,pl⟩ := Nat.exists_infinite_primes (A.N + q.val + 3)
  obtain ⟨p,rfl⟩ : ∃ p : Nat.Primes, p.val = l := ⟨⟨l,pl⟩,rfl⟩
  have ne : q ≠ p := by rintro rfl; omega
  have pn : ¬ p.val ∣ A.N := Nat.not_dvd_of_pos_of_lt A.N_pos (by omega)
  obtain ⟨χ,nχ,hχ⟩ := exists_quadratic p (by omega)

  have e : (A.tw p χ).N.factorization q = A.N.factorization q := by
    apply Nat.cast_injective (R:=ℝ)
    rw [factorization_N,factorization_N,conductor_tw_ne _ _ _ ne]
  have d (g) : LinearMap.det ((A.tw p χ).ρ g) = LinearMap.det (A.ρ g) := by
    change LinearMap.det ((gal p χ) g • A.ρ g) = _
    rw [LinearMap.det_smul,show Module.finrank ℂ A = _ from ht.dim,gal_apply,
      hχ _ (Units.isUnit _),one_mul]
  have test : Testable (A.tw p χ) q := {
    dim := ht.dim
    odd := by rw [character_tw,ht.odd,mul_zero]
    det := fun _ => by rw [d,ht.det]
    two := by simp_rw [d]; exact ht.two
    high := by
      rw [e]
      unfold fixedDim
      rw [A.invariants_tw _ _ _ (fun _ => gal_inertia _ _ ne)]
      exact ht.high }
  have hi := invDim_zero _ _ (A.fixedDim_tw p χ pn nχ)
  refine ⟨p, fun D dn dp dq => ?_⟩
  classical
  have : NeZero D := ⟨dn⟩
  let v (x : ZMod D) := if IsUnit x then χ (ZMod.castHom dp (ZMod p) x) else 0
  rw [← e]
  convert modify test hi D dq v using 1
  funext n
  rw [dep,A.a_tw p χ pn nχ]
  simp only [v,ZMod.isUnit_iff_coprime,map_natCast]
  split
  · next h =>
    rw [← mul_assoc,← sq,hχ _ ((ZMod.isUnit_iff_coprime ..).mpr
      (h.of_dvd_right dp)),one_mul]
  · rw [zero_mul]

end BSD.Modular.Wild

end OAI.NumberTheory.BirchSwinnertonDyer

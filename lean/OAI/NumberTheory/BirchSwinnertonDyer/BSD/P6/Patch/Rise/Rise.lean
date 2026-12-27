module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lifting SL(2) from mod p to p-adic image
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Rise

open Filter Function Matrix
open scoped Topology

local notation "M" => Matrix (Fin 2) (Fin 2)
variable {p : ℕ} [Fact p.Prime]

def red : M ℤ_[p] →+* M (ZMod p) := PadicInt.toZMod.mapMatrix

private lemma div {x : M ℤ_[p]} (h : red x = 0) : ∃ y, x = p • y := by
  have this (i j) : (p : ℤ_[p]) ∣ x i j := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact congrArg (fun a => a i j) h
  choose y e using this
  exact ⟨of y, ext fun i j => (e i j).trans (nsmul_eq_mul ..).symm⟩

@[simp] private lemma van (x : M ℤ_[p]) : red (p • x) = 0 := by
  rw [map_nsmul]
  ext
  simp [nsmul_eq_mul]

/-- The indicated residue occurs at step n. -/
def born (S : Submonoid (M ℤ_[p])) (n : ℕ) (a : M (ZMod p)) : Prop :=
  ∃ x, red x = a ∧ 1 + p^n • x ∈ S

private lemma pow (large : 5 ≤ p) (x : M ℤ_[p]) (h : red x ^ 2 = 0) (n : ℕ) :
    ∃ y, red y = red x ∧ (1 + p^n • x)^p = 1 + p^(n+1) • y := by
  let z := p^n • x
  have hs : red (x*z) = 0 := by
    rw [mul_smul_comm, map_nsmul, map_mul, ← pow_two, h, smul_zero]
  obtain ⟨u, eu⟩ := div hs
  have hl : z ^ p = p^(n+1) • (u * z^(p-2)) := by
    calc
      _ = z*z * z^(p-2) := by rw [← pow_two, ← pow_add, show 2+(p-2)=p by omega]
      _ = _ := by rw [smul_mul_assoc, eu, ← mul_smul, ← pow_succ, smul_mul_assoc]
  rw [add_comm 1, (Commute.one_right z).add_pow_prime_eq Fact.out, hl]
  simp only [one_pow, mul_one]
  rw [← nsmul_eq_mul, show p • z = p^(n+1) • x by rw [pow_succ', mul_smul],
      smul_mul_assoc, add_comm _ (1 : M ℤ_[p]), add_assoc, ← smul_add]
  refine ⟨_, ?_, rfl⟩
  have hz : red (z^(p-2)) = 0 := by
    rw [show p-2=1+1+(p-4) by omega, pow_add, pow_add, pow_one,
        map_mul, smul_mul_assoc, map_nsmul, hs]
    simp
  rw [map_add,map_mul,hz,mul_zero,zero_add,Finset.mul_sum,map_sum, Finset.sum_eq_single 1]
  · simp [Nat.div_self (show 0<p by omega)]
  · intro k hk hk'
    rw [Finset.mem_Ioo] at hk
    rw [show k-1=1+(k-2) by omega, pow_add,pow_one,mul_assoc z, ← mul_assoc,map_mul,hs,zero_mul]
  · intro h; simp at h; omega

variable (S : Submonoid (M ℤ_[p]))
    (large : 5 ≤ p)
    (lift : ∀ a : M (ZMod p), a.det = 1 → ∃ x ∈ S, red x = a)
    (only : ∀ x ∈ S, x.det = 1)

private lemma born.add {n : ℕ} {a b : M (ZMod p)} :
    born S (n+1) a → born S (n+1) b → born S (n+1) (a+b) := by
  rintro ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
  refine ⟨x+y+p^(n+1) • (x*y), by rw [map_add,pow_succ', mul_smul, van, map_add, add_zero], ?_⟩
  convert S.mul_mem hx hy using 1
  simp only [mul_add,add_mul,mul_one,one_mul,smul_mul_assoc,mul_smul_comm,smul_add,add_assoc]

include large lift

private lemma born_nil (a : M (ZMod p)) (ha : a^2 = 0) (hd : (1+a).det = 1) (n : ℕ) :
    born S n a := by
  induction n with
  | zero =>
    obtain ⟨x,m,e⟩ := lift _ hd
    exact ⟨x-1,by simp [e],by simpa⟩
  | succ n ih =>
    obtain ⟨x,rfl,hx⟩ := ih
    obtain ⟨y,e,f⟩ := pow large x ha n
    exact ⟨_,e,f ▸ S.pow_mem hx p⟩

private lemma born_trace (a : M (ZMod p)) (ha : a.trace = 0) (n : ℕ) :
    born S (n+1) a := by
  let b := a 0 0
  have e : a 1 1 = -b := by
    rw [trace_fin_two] at ha
    exact eq_neg_of_add_eq_zero_right ha
  have decomp : a = !![b,b;-b,-b] + !![0,a 0 1-b;0,0] + !![0,0;a 1 0+b,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e,b]
  rw [decomp]
  refine born.add _ (born.add _ ?_ ?_) ?_
  all_goals
    apply born_nil S large lift
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [sq,mul_apply,Fin.sum_univ_two]
    · simp [det_fin_two] <;> ring

omit large lift in
private lemma trace_nil {x : M ℤ_[p]} {n : ℕ} (h : (1+p^(n+1) • x).det = 1) :
    (red x).trace = 0 := by
  have t : x.trace + p^(n+1) • x.det = 0 := by
    have ne : (p : ℤ_[p]) ^ (n+1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    apply mul_left_cancel₀ ne
    simp only [det_fin_two,trace_fin_two,Matrix.add_apply,one_apply,Matrix.smul_apply] at *
    norm_num [nsmul_eq_mul] at h
    simp only [nsmul_eq_mul,Nat.cast_pow]
    linear_combination h
  have := congrArg PadicInt.toZMod t
  rw [trace_fin_two,pow_succ',mul_smul,map_add,map_add,map_nsmul] at this
  rw [trace_fin_two]
  simpa [nsmul_eq_mul] using! this

include only

private lemma approach (x : M ℤ_[p]) (hx : x.det = 1) (n : ℕ) :
    ∃ y ∈ S, ∃ z, x-y = p^(n+1) • z := by
  induction n with
  | zero =>
    obtain ⟨y,m,e⟩ := lift (red x) (by rw [red, ← RingHom.map_det,hx,map_one])
    exact ⟨_,m,by simpa using div (x := x-y) (by rw [map_sub,e,sub_self])⟩
  | succ n ih =>
    obtain ⟨y,m,z,e⟩ := ih
    let u := y.adjugate*z
    have hy := only y m
    have ex : x = y*(1+p^(n+1) • u) := by
      rw [mul_add,mul_smul_comm, ← mul_assoc,mul_adjugate,hy,one_smul,one_mul,mul_one, ← e]
      abel
    rw [ex,det_mul,hy,one_mul] at hx
    obtain ⟨v,hv,mv⟩ := born_trace S large lift _ (trace_nil hx) n
    obtain ⟨w,hw⟩ := div (x := u-v) (by rw [map_sub,hv,sub_self])
    refine ⟨_,mul_mem m mv,y*w, ?_⟩
    rw [ex, ← mul_sub, add_sub_add_left_eq_sub, ← smul_sub, hw, ← mul_smul, ← pow_succ,mul_smul_comm]

theorem all (closed : IsClosed (S : Set (M ℤ_[p]))) (x : M ℤ_[p]) (hx : x.det = 1) : x ∈ S := by
  choose y m e using approach S large lift only x hx
  refine closed.mem_of_tendsto (f := y) (b := atTop) ?_ (Eventually.of_forall m)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have small := (PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).mpr dvd_rfl
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) small).comp (tendsto_add_atTop_nat 1))
  obtain ⟨z,hz⟩ := e n
  rw [norm_sub_rev, ← Matrix.sub_apply,hz,Matrix.smul_apply,nsmul_eq_mul,
    Nat.cast_pow,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Rise

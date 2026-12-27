module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathAlgebra
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Eulerian projection on truncated loop algebras -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.TruncPath
namespace Adams

open Polynomial
open scoped BigOperators
variable {Z : Type} [TopologicalSpace Z] {a : Z} {d n : ℕ}
local notation "R" => P ℚ d a a

/-- Lie part = the Adams weight-one eigenspace. -/
def lie : Submodule ℚ R :=
  LinearMap.ker (square - (2:ℚ) • LinearMap.id)

lemma mem_lie (p : R) : p ∈ lie ↔ square p = (2:ℚ) • p :=
  sub_eq_zero

abbrev nodes (d : ℕ) := Finset.range (d+2)
abbrev powTwo (i : ℕ) := (2:ℚ)^i
abbrev weight (d i : ℕ) := (Lagrange.basis (nodes d) powTwo i).coeff 1

/-- For a loop g, extract the slope of g^x by interpolating its values
at x = 1, 2, 4, … . This gives an operator in the linear square map.
-/
def euler : R →ₗ[ℚ] R :=
  ∑ i ∈ nodes d, weight d i • (square : Module.End ℚ R)^i


lemma interp {p : ℚ[X]} (hp : p.natDegree ≤ d+1) :
    ∑ i ∈ nodes d, weight d i * p.eval (powTwo i) = p.coeff 1 := by
  have inj : Set.InjOn powTwo (nodes d : Set ℕ) :=
    (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective.injOn
  have lt : p.degree < (nodes d).card := by
    apply degree_le_natDegree.trans_lt
    norm_cast
    simpa only [nodes,Finset.card_range] using Nat.lt_succ_of_le hp
  conv_rhs => rw [Lagrange.eq_interpolate inj lt]
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul]
  exact mul_comm ..

lemma interp_lin (d : ℕ) : ∑ i ∈ nodes d, weight d i * powTwo i = 1 := by
  simpa using interp (p := X) (d := d) (by simp)

lemma interp_scale {p : ℚ[X]} (hp : p.natDegree ≤ d+1) (m : ℚ) :
    ∑ i ∈ nodes d, weight d i * p.eval (m * powTwo i) = m * p.coeff 1 := by
  have c (p : ℚ[X]) : p.coeff 1 = (derivative p).eval 0 := by
    simp [← coeff_zero_eq_eval_zero, coeff_derivative]
  have h : (p.comp (C m * X)).natDegree ≤ d+1 := by
    rw [natDegree_comp]
    exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le m X).trans (le_of_eq natDegree_X))).trans
      (by simpa using hp)
  have e := interp h
  rw [c, derivative_comp, eval_mul, eval_comp] at e
  rw [c]
  simpa only [eval_comp, eval_mul, eval_C, eval_X, mul_zero, derivative_C_mul_X] using e

abbrev bin (j : ℕ) : ℚ[X] :=
  C (j.factorial : ℚ)⁻¹ * descPochhammer ℚ j

lemma bin_eval (j m : ℕ) : (bin j).eval (m:ℚ) = m.choose j := by
  rw [bin, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div, div_eq_inv_mul]

lemma bin_deg (j : ℕ) : (bin j).natDegree ≤ j :=
  (natDegree_C_mul_le ..).trans (descPochhammer_natDegree ℚ j).le

variable (g : Arc a a)
local notation "G" => cls ℚ d g

lemma bin_power (m : ℕ) :
    G^m = ∑ j ∈ Finset.range (d+1), (bin j).eval (m:ℚ) • (G-1)^j := by
  simp_rw [bin_eval, Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
  have h := (Commute.one_right (G-1)).add_pow m
  rw [sub_add_cancel] at h
  simp only [one_pow,mul_one] at h
  rw [h]
  rcases le_total m d with hm|hm
  · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun j _ hj => ?_
    rw [Finset.mem_range,not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, mul_zero]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun j _ hj => ?_).symm
  rw [Finset.mem_range,not_lt] at hj
  have h := length_anti hj (pow_length (x := G-1) (cls_sub_one g) j)
  rw [length_end, Submodule.mem_bot] at h
  rw [h, zero_mul]

local notation "ψ" => (square : Module.End ℚ R)

lemma square_iter (m i : ℕ) : (ψ^i) (G^m) = G^(m*2^i) := by
  have cl (n : ℕ) : ∃ h, cls ℚ d h = G^n := by
    induction n with
    | zero => rw [pow_zero]; exact ⟨_,cls_refl⟩
    | succ n ih =>
      obtain ⟨h,e⟩ := ih
      exact ⟨h.trans g, by rw [pow_succ,← e,mul_def,comp_cls]⟩
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨h,e⟩ := cl (m*2^i)
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ (2:ℕ), ← mul_assoc,
      pow_mul G (_*_), ← e, square_cls, pow_two, mul_def, comp_cls]

def logSlope : R :=
  ∑ j ∈ Finset.range (d+1), (bin j).coeff 1 • (G-1)^j

theorem euler_logSlope (m : ℕ) :
    euler (G^m) = (m : ℚ) • logSlope g := by
  rw [euler, LinearMap.sum_apply]
  simp_rw [LinearMap.smul_apply, square_iter, bin_power, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Finset.smul_sum]
  rw [Finset.sum_comm, logSlope, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp_rw [← mul_smul]
  rw [← Finset.sum_smul, interp_scale
    ((bin_deg j).trans (Finset.mem_range.mp hj).le)]


theorem euler_square (p : R) : euler (square p) = (2:ℚ) • euler p := by
  induction p with
  | cls g =>
    have e := euler_logSlope (d := d) g 1
    rw [pow_one,Nat.cast_one,one_smul] at e
    rw [e,square_cls, ← comp_cls, ← mul_def, ← pow_two, euler_logSlope, Nat.cast_ofNat]
  | zero => simp
  | add => simp_all [smul_add]
  | smul c _ h => rw [map_smul,map_smul,map_smul,h,smul_comm c]

theorem euler_lie (p : R) : euler p ∈ lie := by
  rw [mem_lie, ← euler_square, euler, LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul]
  rw [← Module.End.mul_apply ψ,← Module.End.mul_apply,← pow_succ',← pow_succ]

/-- Identity on Lie, and on any quotient with square acting by two. -/
theorem euler_sub (p : R) (S : Submodule ℚ R)
    (sq : ∀ x ∈ S, square x ∈ S)
    (hp : square p - (2:ℚ) • p ∈ S) : euler p - p ∈ S := by
  have e i : (ψ^i) p - powTwo i • p ∈ S := by
    induction i with
    | zero => simp [powTwo]
    | succ i ih =>
      have h := S.add_mem (sq _ ih) (S.smul_mem (powTwo i) hp)
      rw [map_sub,map_smul,smul_sub,← mul_smul,sub_add_sub_cancel] at h
      rwa [pow_succ', Module.End.mul_apply,powTwo,pow_succ]
  have h := S.sum_mem (t := nodes d) fun i _ => S.smul_mem (weight d i) (e i)
  simp_rw [smul_sub, ← mul_smul] at h
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, interp_lin,one_smul] at h
  simpa only [euler,LinearMap.sum_apply,LinearMap.smul_apply] using h

variable {p : P ℚ d a a}

theorem euler_eq (hp : p ∈ lie) : euler p = p := by
  rw [← sub_eq_zero, ← Submodule.mem_bot ℚ]
  exact euler_sub _ _ (by simp) hp

theorem euler_mem (S : Submodule ℚ R)
    (sq : ∀ x ∈ S, square x ∈ S) (hp : p ∈ S) : euler p ∈ S := by
  have h := euler_sub p S sq (S.sub_mem (sq p hp) (S.smul_mem _ hp))
  exact sub_add_cancel (euler p) p ▸ S.add_mem h hp

theorem euler_length (hp : p ∈ length n) : euler p ∈ length n :=
  euler_mem _ (fun _ => square_length) hp

theorem euler_short (hp : p ∈ length 1) : euler p - p ∈ length 2 :=
  euler_sub _ _ (fun _ => square_length) (by simpa using square_pow hp 1)

/-- Power words disappear upon Eulerian projection of their leading part. -/
theorem euler_pow (hp : p ∈ length 1) (hn : 2 ≤ n) :
    euler (p^n) ∈ length (n+1) := by
  have h := euler_length (square_pow hp n)
  rw [map_sub, map_smul, euler_square, ← sub_smul] at h
  have lt := pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) (show 1<n from hn)
  rw [pow_one] at lt
  exact ((length _).smul_mem_iff (sub_ne_zero.mpr lt.ne)).mp h


theorem lie_one (hp : p ∈ lie) : p ∈ length 1 := by
  have e (q : R) : aug (square q) = aug q := by induction q <;> simp_all
  have h := e p
  rw [(mem_lie _).mp hp,map_smul,two_smul,add_eq_right] at h
  exact (mem_length_one p).mpr h

theorem comm {Y : Type} [TopologicalSpace Y] {b : Y} (f : R →ₗ[ℚ] P ℚ d b b)
    (mul : ∀ p q, f (p*q) = f p * f q)
    (loop : ∀ g, ∃ h, cls ℚ d h = f (cls ℚ d g)) (p) :
    f (euler p) = euler (f p) := by
  have sq (q) : f (square q) = square (f q) := by
    induction q with
    | cls g =>
      obtain ⟨h,e⟩ := loop g
      rw [square_cls, ← comp_cls,← mul_def,mul,← e,mul_def,comp_cls,square_cls]
    | zero => simp
    | add _ _ i j => rw [map_add,map_add,map_add,map_add,i,j]
    | smul _ _ i => rw [map_smul,map_smul,map_smul,map_smul,i]
  rw [euler,euler,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,Module.End.pow_apply,Module.End.pow_apply,
    (Function.Semiconj.iterate_right sq i p)]

end Adams
end BSD.Common.TruncPath

namespace BSD.Plate
open Common TruncPath TruncPath.Adams Cord
open scoped Common.Analytic

namespace QP

variable {k V : Type} [Field k]
variable (X : QP k) [X.AffCurve] (b : V → k →+* Qbar) (d : ℕ) (x : X.Seat)
local notation "P" => X.path b d x x

lemma path_lie : (P).Stable (fun _ => Adams.lie) :=
  ((X.path_square b d x).sub ((hom_id _).smul _)).ker

lemma path_euler : (P).Hom (P) (fun _ => euler) := by
  let g (i : ℕ) (v) := (square : Module.End ℚ (P v))^i
  have h (i) : (P).Hom (P) (g i) := by
    induction i with
    | zero =>
      simp only [g,pow_zero]
      exact hom_id _
    | succ i ih =>
      simp only [g,pow_succ]
      exact ih.comp (X.path_square ..)
  suffices ∀ s : Finset ℕ, (P).Hom (P) (fun v => ∑ i ∈ s, Adams.weight d i • g i v) from this _
  intro s
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact hom_zero ..
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((h i).smul (Adams.weight d i)).add ih

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer

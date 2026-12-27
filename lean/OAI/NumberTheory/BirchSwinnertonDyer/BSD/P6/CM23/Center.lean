module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Turn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Eight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.FiveTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Gauss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Symbol.Sum

/-!
We compute the conductors by twisting. For A = E(1) and T = E(4658), the modular-symbol
calculation gives $\sqrt{4658}\,L(T,1) = 512\,L(A,1)$ in `level_value_t`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

open Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

namespace Center
open CAL.L TwistMoment
open scoped Real ComplexConjugate

private abbrev A := E 1

private lemma level {d : ℕ} [NeZero d] {n : ℕ+} (hd : d = 2*n)
    (ho : Odd n.val) (hs : Squarefree n.val) :
    (E d).conductor = 64 * n.val^2 ∧ (E 2).Twist (E d) (nchi n) := by
  have hc : n.val.Coprime (E 2).conductor := by
    rw [conductor_two, show 64 = 2^6 by rfl]
    exact (Nat.coprime_two_right.mpr ho).pow_right _
  obtain ⟨hl,_,tw⟩ := level_twist hd ho hs hc
  exact ⟨by rw [hl,conductor_two], tw⟩

open Modular.Auto
open scoped MatrixGroups

-- Adaptation of P8.Quintic.Cusp.edge.
private lemma edge (a b c d t : ℤ) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : a*d-b*c = 1) (h : (c:ZMod 32) = t*d) :
    (A.bob (a/c:ℚ)).re - (A.bob (b/d:ℚ)).re = k (fun x => (A.bob x).re) t := by
  let g : SL(2, ℤ) :=
    ⟨!![a-t*b, b; c-t*d, d], by
      rw [Matrix.det_fin_two_of]
      linear_combination he⟩
  have hg : g ∈ CongruenceSubgroup.Gamma0 A.conductor := by
    rw [A, conductor_one, CongruenceSubgroup.Gamma0_mem]
    change ((c-t*d : ℤ) : ZMod 32) = 0
    simp [h]
  have p : GQ.int g • (GL2.cuspOf 1 (t:ℚ)) = (a/c:ℚ) := by
    rw [GQ.smul_cuspOf _ (.inl one_ne_zero)]
    simp [g, GL2.cuspOf, mul_comm, hc]
  have q : GQ.int g • ((0:ℚ) : OnePoint ℚ) = (b/d:ℚ) := by
    simp [GQ.smul_zero, g, GL2.cuspOf, hd]
  rw [← p, ← q, A.bob_gamma hg, A.bob_gamma hg (0:ℚ), Complex.add_re,Complex.add_re,
    add_sub_add_right_eq_sub]
  by_cases ht : t = 0 <;> simp [k,GL2.cuspOf,ht,EC.bob_infty]

private lemma symbols : Symbol (fun x => (A.bob x).re) where
  even x := by rw [A.bob_reflect,Complex.conj_re]
  int b := by simpa using congrArg Complex.re (A.bob_period b 0)
  edge := edge _ _ _ _ _
  shift x := by
    have h := A.bob_hecke 2 (by decide) (2*x)
    rw [show Nat.divisorsAntidiagonal 2 = {(1,2),(2,1)} by decide,
      show A.conductor = 32 from conductor_one, show A.an 2 = 0 from an_one_vanish _ (by decide)] at h
    norm_num [show ¬(2:ℕ).Coprime 32 by decide, Finset.sum_range_succ] at h
    apply_fun Complex.re at h
    rw [show (2*x+1)/2 = x+1/2 by ring] at h
    simp at h
    linarith
  third := by
    have h := A.bob_hecke 3 (by decide) 0
    rw [show Nat.divisorsAntidiagonal 3 = {(1,3),(3,1)} by decide,
      show A.conductor = 32 from conductor_one, show A.an 3 = 0 from an_one_vanish _ (by decide)] at h
    norm_num [show (3:ℕ).Coprime 32 by decide, Finset.sum_range_succ] at h
    rw [show (2/3:ℚ) = -(1/3) + ((1:ℤ):ℚ) by norm_num, A.bob_period, A.bob_reflect] at h
    apply_fun Complex.re at h
    simp at h
    linarith

private lemma central (X : EC ℚ) : X.entireL 1 = X.bob (0:ℚ) := by
  rw [X.entireL_eq_of (X.differentiable_dye 0),X.dye_one]
  intro s hs
  exact (X.hasSum_dye 0 hs).unique (by simpa using X.hasSum_an hs)

private lemma central_real (X : EC ℚ) : ((X.entireL 1).re : ℂ) = X.entireL 1 := by
  rw [central]
  apply Complex.conj_eq_iff_re.mp
  simpa using (X.bob_reflect 0).symm

open Complex

private def z := exp (π/4 * I)
private lemma z_re : z.re = √2/2 := by simp [z, Complex.exp_re, Real.cos_pi_div_four]

private lemma to_two (m : ℕ) :
    exp (2*π*I*m/8) * A.an m = z * (E 2).an m := by
  rw [an_eight]
  by_cases h : m%4 = 1
  swap
  · rw [show A.an m = 0 from an_one_vanish _ h]; simp
  rw [_root_.ite_eq_right (by omega : m%2 ≠ 0)]
  have e : exp (2*π*I*m/8) = exp (2*π*I*(m%8:ℕ)/8) := by
    nth_rw 1 [←Nat.mod_add_div m 8]
    rw [show (2*π*I*↑(m%8 + 8*(m/8):ℕ)/8 : ℂ) =
      2*π*I*(m%8:ℕ)/8 + (m/8:ℕ)*(2*π*I) by push_cast; ring,
      exp_add, exp_nat_mul_two_pi_mul_I,mul_one]
  rw [e,A,z]
  rcases (by omega : m%8 = 1 ∨ m%8 = 5) with g|g
  · rw [g,_root_.ite_eq_left (by simp), Nat.cast_one,mul_one,
      show (2*π*I/8 : ℂ) = π/4*I by ring, one_mul]
  · rw [g,_root_.ite_eq_right (by decide),Nat.cast_ofNat,
      show (2*π*I*5/8 : ℂ) = π/4*I + π*I by ring, exp_add_pi_mul_I]
    simp

private lemma gsum (n : ℕ+) (ho : Odd n.val) (hs : Squarefree n.val) (hg : shade n = 1)
    (m : ℕ) :
    ∑ x ∈ Finset.range n, (jacobiSym x n : ℂ) * exp (2*π*I*(m*x:ℂ)/n) =
      nchi n m * √(n : ℝ) := by
  have ex : exp ((ht n:ℂ) / 2) = √(n : ℝ) := by
    have : Real.exp (ht n / 2) = √(n : ℝ) := by
      rw [←exp_ht n]
      exact (Real.sqrt_sq (Real.exp_pos (ht n / 2)).le).symm.trans
        (by rw [←Real.exp_nat_mul]; ring_nf)
    rw [←this]; simp
  have neg : exp (-(ht n:ℂ) / 2) * n = √(n : ℝ) := by
    rw [←cexp_ht n,←ex,←exp_add]
    ring_nf
  have h := gauss ho hs m
  rw [tf, div_eq_iff (show (n:ℂ) ≠ 0 by simp), phase, _root_.ite_eq_left hg,
    one_mul,mul_assoc,neg,zchi_apply] at h
  rw [←h,←EC.sum_zmod_range]
  refine Finset.sum_congr rfl fun x _ => congrArg₂ (· * ·) ?_ ?_
  · rw [←nchi_cast n, Int.cast_natCast,ZMod.natCast_zmod_val,zchi_apply]
  · simpa using (eCast n (m*x.val)).symm

private lemma relation (n : ℕ+) (ho : Odd n.val) (hs : Squarefree n.val) (hg : shade n = 1)
    (X : EC ℚ) (tw : (E 2).Twist X (nchi n)) :
    ∑ x ∈ Finset.range n, (jacobiSym x n : ℝ) * (A.bob (1/8+x/n:ℚ)).re =
      √(n : ℝ) * (√2/2) * (X.entireL 1).re := by
  let f := fun s => ∑ x ∈ Finset.range n, (jacobiSym x n : ℂ) * A.dye (1/8+x/n) s
  let C : ℂ := √(n : ℝ) * z
  have e (s : ℂ) (hs' : 3/2 < s.re) : f s = C * X.entireL s := by
    rw [X.entireL_eq_L hs']
    refine HasSum.unique (hasSum_sum fun x _ => (A.hasSum_dye _ hs').mul_left _) ?_
    convert! (X.hasSum_an hs').mul_left C using 1
    funext m
    simp only [tw.an, Int.cast_mul]
    calc
      _ = (∑ x ∈ Finset.range n, (jacobiSym x n : ℂ) * exp (2*π*I*(m*x:ℂ)/n)) *
          (exp (2*π*I*m/8) * A.an m / (m:ℂ)^s) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [show (2*π*I*m*((1/8+x/n:ℚ):ℂ)) = 2*π*I*(m*x:ℂ)/n + 2*π*I*m/8 by push_cast; ring, exp_add]
        ring
      _ = _ := by
        rw [gsum n ho hs hg,to_two]
        unfold C
        ring
  have diff : Differentiable ℂ f :=
    .fun_sum fun x _ => differentiable_const _ |>.mul (A.differentiable_dye _)
  have all := (diff.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    ((X.entireL_differentiable.const_mul C).differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) (by
      filter_upwards [continuous_re.continuousAt.eventually
        (lt_mem_nhds (by norm_num : 3/2 < (2:ℂ).re))] with s hs using e s hs)
  have h : f 1 = C * (X.entireL 1).re := by rw [central_real]; exact all (Set.mem_univ 1)
  simpa [f, EC.dye_one, mul_re,C,z_re] using congrArg Complex.re h

end Center

open Center

lemma level_e : (E 34).conductor = 64 * 17^2 :=
  (level (d := 34) (n := 17) (by decide) (by decide)
    (show Squarefree (17:ℕ) from (by decide : Nat.Prime 17).squarefree)).1

lemma level_value_t :
    (E 4658).conductor = 64 * 2329^2 ∧
    (√(4658:ℝ) : ℂ) * (E 4658).entireL 1 = 512 * (E 1).entireL 1 := by
  let n : ℕ+ := 2329
  have ho : Odd n.val := by decide
  have hs : Squarefree n.val := by
    rw [show n.val = 17*137 by decide]
    exact (Nat.squarefree_mul (by decide)).mpr
      ⟨(by decide : Nat.Prime 17).squarefree, (by decide : Nat.Prime 137).squarefree⟩
  obtain ⟨hl,tw⟩ := level (d := 4658) (n := n) (by decide) ho hs
  refine ⟨hl, ?_⟩
  have e := relation n ho hs (by decide) _ tw
  rw [show n.val = 2329 by decide, Nat.cast_ofNat,Nat.cast_ofNat,symbols.sum, ←central] at e
  have r : √(4658:ℝ) * ((E 4658).entireL 1).re = 512 * (A.entireL 1).re := by
    rw [show (4658:ℝ) = 2329*2 by norm_num, Real.sqrt_mul (by norm_num)]
    linear_combination -2*e
  simpa only [Complex.ofReal_mul,central_real,Complex.ofReal_ofNat] using congrArg Complex.ofReal r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

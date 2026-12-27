module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Fourier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.ZeroTest.Disk
import Mathlib.LinearAlgebra.Lagrange

/-!
Three Lagrange interpolations. For large n, test polynomial P of
individual degree < n. On each affine line in space, or twist of
an affine line in (c,d), this test has degree < 30n.
A bound at 1,...,30n on such a line implies a bound up to factor
exp(n³) everywhere up to distance exp(n) in parameter.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Filter Topology
open scoped Real Manifold
open Function.Periodic (qParam)

open PowerSeries (coeff)
namespace ZeroTest

open Real

section
open Polynomial

/-- Function on ℂ given by a polynomial. -/
def Low (g : ℂ → ℂ) (d : ℕ) : Prop :=
  ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧ ∀ z, P.eval z = g z

namespace Low

variable {g h : ℂ → ℂ} {d e : ℕ}

theorem mono (h : Low g d) (l : d ≤ e) : Low g e :=
  h.imp fun _ t => ⟨t.1.trans l,t.2⟩

theorem const (c : ℂ) : Low (fun _ => c) d :=
  ⟨C c,by simp,fun _ => eval_C⟩

theorem var : Low (fun z => z) 1 :=
  ⟨Polynomial.X,by simp,fun _ => eval_X⟩

theorem add (a : Low g d) (b : Low h d) : Low (fun z => g z + h z) d := by
  obtain ⟨P,hP,s⟩ := a
  obtain ⟨Q,hQ,t⟩ := b
  exact ⟨P+Q,(natDegree_add_le ..).trans (max_le hP hQ),by simp [s,t]⟩

theorem mul (a : Low g d) (b : Low h e) : Low (fun z => g z * h z) (d+e) := by
  obtain ⟨P,hP,s⟩ := a
  obtain ⟨Q,hQ,t⟩ := b
  exact ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add hP hQ),by simp [s,t]⟩

theorem mul_const (a : Low g d) (c : ℂ) : Low (fun z => g z * c) d :=
  a.mul (const (d:=0) c)

theorem const_mul (a : Low g d) (c : ℂ) : Low (fun z => c * g z) d :=
  zero_add d ▸ (const (d:=0) c).mul a

theorem pow (a : Low g d) (k : ℕ) : Low (fun z => g z ^ k) (d*k) := by
  induction k with
  | zero => simp; exact const _
  | succ k ih => simp only [pow_succ,Nat.mul_succ]; exact ih.mul a

theorem sum {ι : Type*} {s : Finset ι} {g : ι → ℂ → ℂ}
    (a : ∀ i, Low (g i) d) : Low (fun z => ∑ i ∈ s, g i z) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact const _
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (a i).add ih

end Low

open Lagrange
open Finset (Icc)

variable {n : ℕ} {z : ℂ}

private theorem divisor (hn : 1 ≤ (n:ℝ)) (hd : 30*n ≤ exp n) (hz : ‖z‖ ≤ exp n)
    {i j : ℕ} (hj : j ≤ 30*n) (h : j ≠ i) :
    ‖(basisDivisor (i:ℂ) j).eval z‖ ≤ exp (2*n) := by
  rw [basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,norm_mul,norm_inv]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) _)
  · refine (norm_sub_le ..).trans ?_
    rw [Complex.norm_natCast,two_mul,exp_add]
    have : (j:ℝ) ≤ 30*n := by exact_mod_cast hj
    nlinarith [Real.add_one_le_exp n]
  · apply inv_le_one_of_one_le₀
    rw [show (i:ℂ)-j = (((i:ℤ)-j : ℤ):ℂ) by push_cast; rfl, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (show (i:ℤ)-j ≠ 0 by omega)

private theorem basisBound (hn : 1 ≤ (n:ℝ)) (hd : 30*n ≤ exp n) (hz : ‖z‖ ≤ exp n) (i : ℕ) :
    ‖(Lagrange.basis (Icc 1 (30*n)) (fun i => (i:ℂ)) i).eval z‖ ≤ exp (60*n^2) := by
  rw [Lagrange.basis, eval_prod, norm_prod]
  refine (Finset.prod_le_prod₀ (g:=fun _ => exp (2*n)) (fun _ _ => norm_nonneg _) ?_).trans ?_
  swap
  · rw [Finset.prod_const, ← exp_nat_mul, exp_le_exp]
    rw [show 60*(n:ℝ)^2 = 30*n*(2*n) by ring]
    gcongr
    exact_mod_cast ((Finset.card_erase_le ..).trans (by simp))
  · intro j hj
    obtain ⟨ne,t⟩ := Finset.mem_erase.mp hj
    exact divisor hn hd hz (Finset.mem_Icc.mp t).2 ne

theorem extrapolate (hn : 100 ≤ (n:ℝ)) {g : ℂ → ℂ} (hg : Low g (26*n))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i : ℕ, 1 ≤ i → i ≤ 30*n → ‖g i‖ ≤ M)
    (hz : ‖z‖ ≤ exp n) :
    ‖g z‖ ≤ M * exp ((n:ℝ)^3) := by
  have hd : 30*n ≤ exp n := by
    have t := pow_div_factorial_le_exp (n:ℝ) (by positivity) 2
    norm_num [Nat.factorial] at t
    nlinarith
  obtain ⟨P,hP,e⟩ := hg
  have hi : Set.InjOn (fun i : ℕ => (i:ℂ)) (Icc 1 (30*n)) := Nat.cast_injective.injOn
  have deg : P.degree < (Icc 1 (30*n)).card := by
    apply degree_le_natDegree.trans_lt
    have : 1 ≤ n := by exact_mod_cast (show 1 ≤ (n:ℝ) by linarith)
    exact_mod_cast (by rw [Nat.card_Icc]; omega : P.natDegree < _)
  rw [← e,eq_interpolate hi deg,interpolate_apply, eval_finsetSum]
  refine (norm_sum_le_of_le _ (n:=fun _ => M * exp (60*n^2)) ?_).trans ?_
  · intro i h
    rw [eval_mul,eval_C,e,norm_mul]
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp h
    exact mul_le_mul (hb i h₁ h₂) (basisBound (by linarith) hd hz i) (norm_nonneg _) hM
  · rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm]
    simp
    gcongr
    apply (mul_le_mul_of_nonneg_right hd (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    nlinarith [sq_nonneg (n:ℝ)]

end

variable {n : ℕ} (b : Box n → ℂ)

def test (p : Space) : ℂ := ∑ i, b i * m3 p.1 p.2.1 p.2.2 (unbox i)

theorem test_cont : Continuous (test b) := by
  unfold test m3
  fun_prop

theorem test_exp :
    Expansion (∑ i, b i • C3 (unbox i)) (fun τ => test b (point τ)) := by
  have t := Expansion.sum (s:=Finset.univ) (fun i _ => (exp3 (unbox i)).smul (b i))
  convert t using 1
  funext τ
  simp [test,point,m3]

private theorem test_low {p : ℂ → Space} (a : Low (fun z => (p z).1) 2)
    (x : Low (fun z => (p z).2.1) 12) (y : Low (fun z => (p z).2.2) 12) :
    Low (fun z => test b (p z)) (26*n) := by
  unfold test m3
  apply Low.sum
  intro i
  refine Low.const_mul (Low.mono (((a.pow _).mul (x.pow _)).mul (y.pow _)) ?_) _
  simp only [unbox]
  omega

theorem line (p v : Space) : Low (fun z => test b (p + z • v)) (26*n) := by
  apply test_low
  all_goals exact (Low.add (.const _) (Low.var.mul_const _)).mono (by decide)

theorem arc (τ : ℍ) {c d : ℂ → ℂ} (hc : Low c 1) (hd : Low d 1) :
    Low (fun z => test b (twist τ (c z) (d z))) (26*n) := by
  have hj := (hc.mul_const (τ:ℂ)).add hd
  apply test_low
  · exact ((hj.pow 2).mul_const _).add ((hc.const_mul _).mul hj)
  all_goals exact (hj.pow 12).const_mul _

private theorem entire {p : Space} (h : test b =ᶠ[𝓝 p] 0) : test b = 0 := by
  have ana : AnalyticOnNhd ℂ (test b) Set.univ := by
    intro x _
    unfold test m3
    apply ContDiffAt.analyticAt
    fun_prop
  exact ana.eq_of_eventuallyEq analyticOnNhd_const h

private def code (i : Box n) : ℕ := i.1 + n * (i.2.1 + n * i.2.2)

private theorem code_inj : Function.Injective (code (n:=n)) := by
  have step {i j : Fin n} {a b : ℕ} (h : i.val + n*a = j.val + n*b) :
      i = j ∧ a = b := by
    have e := congrArg (· % n) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)] at e
    rw [e] at h
    exact ⟨Fin.ext e,mul_left_cancel₀ (by omega : n ≠ 0) (add_left_cancel h)⟩
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ h
  simp only [code] at h
  obtain ⟨rfl,hj⟩ := step h
  obtain ⟨rfl,hk⟩ := step hj
  rw [Fin.ext hk]

open Polynomial in
theorem detect {p : Space} (h : test b =ᶠ[𝓝 p] 0) (i) : b i = 0 := by
  have eq : (∑ j, monomial (code j) (b j)) = 0 := by
    apply Polynomial.funext
    intro z
    simp only [eval_finsetSum,eval_monomial,eval_zero]
    have t := congrFun (entire b h) (z,z^n,(z^n)^n)
    simpa only [test,m3,unbox,code,pow_add,pow_mul,mul_assoc,Pi.zero_apply] using t
  have t := congrArg (fun P => P.coeff (code i)) eq
  simpa [finsetSum_coeff, coeff_monomial, code_inj.eq_iff] using t

open Metric

private theorem scale (p : Space) {r : ℝ} (hr : 0 < r) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, 30*n * (exp (-n) * ((n:ℝ)^D + ‖p‖)) ≤ r := by
  have t := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (D+1)).add
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).mul_const ‖p‖)
  have u := (t.const_mul 30).comp tendsto_natCast_atTop_atTop
  rw [zero_mul, add_zero,mul_zero] at u
  filter_upwards [u.eventually (eventually_le_nhds hr)] with n hn
  simp only [Function.comp_apply,pow_succ] at hn
  linear_combination hn

private theorem line_bound (hn : 100 ≤ (n:ℝ)) {p z : Space} {r M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ closedBall p r, ‖test b x‖ ≤ M)
    (hs : 30*n * (exp (-n) * (‖z‖ + ‖p‖)) ≤ r) :
    ‖test b z‖ ≤ M * exp ((n:ℝ)^3) := by
  let v := (exp (-n) : ℂ) • (z-p)
  have e : p + (exp n : ℂ) • v = z := by
    rw [show v = _ from rfl, smul_smul, ← Complex.ofReal_mul,
      ← exp_add, add_neg_cancel, exp_zero, Complex.ofReal_one, one_smul, add_sub_cancel]
  rw [← e]
  refine extrapolate hn (line b p v) hM ?_ (by rw [Complex.norm_of_nonneg (exp_pos _).le])
  intro i _ hi
  refine hb _ ?_
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul]
  unfold v
  rw [norm_smul,Complex.norm_natCast,Complex.norm_of_nonneg (exp_pos _).le]
  refine le_trans ?_ hs
  gcongr
  · exact_mod_cast hi
  · exact norm_sub_le ..

private theorem grid_bound (hn : 100 ≤ (n:ℝ)) {B R : ℝ} (hB : 0 ≤ B)
    (τ : ℍ)
    (hb : ∀ i ≤ 30*n, ∀ j ≤ 30*n, ‖test b (twist τ i (1+i*j))‖ ≤ B)
    (hR : R+1 ≤ exp n) {c d : ℂ} (hc : ‖c‖ ≤ R) (hd : ‖d‖ ≤ R) :
    ‖test b (twist τ c d)‖ ≤ B * exp ((n:ℝ)^3) * exp ((n:ℝ)^3) := by
  refine extrapolate hn (arc b τ .var (.const d)) (by positivity) ?_ (hc.trans (by linarith))
  intro i hi hi'
  have ne : (i:ℂ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
  have hz : ‖(d-1)/(i:ℂ)‖ ≤ exp n := by
    rw [norm_div,Complex.norm_natCast]
    refine le_trans (div_le_self (norm_nonneg _) (by exact_mod_cast hi)) ?_
    refine (norm_sub_le ..).trans (le_trans ?_ hR)
    simpa using hd
  have t := extrapolate hn
    (arc b τ (.const i) (.add (.const 1) (Low.var.const_mul i))) hB
    (fun j _ hj => hb _ hi' _ hj) hz
  rwa [mul_div_cancel₀ _ ne,add_sub_cancel] at t

/-- The zero estimate. -/
public theorem estimate :
    ∀ᶠ n in atTop, ∀ b : Box n → ℂ,
      (∀ k < n^8, coeff k (∑ i, b i • C3 (unbox i)) = 0) → ∀ i, b i = 0 := by
  obtain ⟨R,hR,p,r,hr,S⟩ := disk
  obtain ⟨D,v⟩ := vertical
  filter_upwards [grid hR, v, scale p hr D, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max R 100))] with n G V H h b low
  obtain ⟨h,h100⟩ := max_le_iff.mp h
  have hn : 0 < n := by exact_mod_cast (show 0 < (n:ℝ) by linarith)
  obtain ⟨z,hz,m⟩ := (isCompact_closedBall p r).exists_isMaxOn
    ⟨p,mem_closedBall_self hr.le⟩ (test_cont b).norm.continuousOn
  let M := ‖test b z‖
  have M0 : 0 ≤ M := norm_nonneg _
  have bm (x) (hx : x ∈ closedBall p r) : ‖test b x‖ ≤ M := m hx
  have L (τ : ℍ) (ht : τ.im = (n^5 : ℝ)⁻¹) :
      ‖test b (point τ)‖ ≤ M * exp ((n:ℝ)^3) := by
    refine line_bound b h100 M0 bm (le_trans ?_ H)
    gcongr
    exact V τ ht
  let B := M * exp ((n:ℝ)^3) * exp (-2*π*n^3)
  have sm := tiny (test_exp b) hn low (by positivity) L
  obtain ⟨τ,c,d,ht,hi,hc,hd,e⟩ := S z hz
  have t : M ≤ B * exp ((n:ℝ)^3) * exp ((n:ℝ)^3) := by
    rw [show M = ‖test b z‖ by rfl, ← e]
    refine grid_bound b h100 (by unfold B; positivity) τ ?_ (by linarith [add_one_le_exp n]) hc hd
    intro i hi' j hj'
    obtain ⟨w,hw,ew⟩ := G τ ht hi _ hi' _ hj'
    rw [← ew]
    exact sm w hw
  have Mz : M = 0 := by
    by_contra hm
    unfold B at t
    simp only [mul_assoc, ← exp_add] at t
    apply not_lt_of_ge t
    apply mul_lt_of_lt_one_right (lt_of_le_of_ne M0 (Ne.symm hm))
    apply exp_lt_one_iff.mpr
    nlinarith [two_le_pi,show 0 < (n:ℝ)^3 by positivity]
  apply detect b (p:=p)
  filter_upwards [closedBall_mem_nhds p hr] with x hx
  exact norm_le_zero_iff.mp ((bm x hx).trans_eq Mz)

public theorem independent : LinearIndependent ℂ C3 := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨d,hd⟩ := Finite.exists_le (fun i : s => i.val.1 + i.val.2.1 + i.val.2.2)
  obtain ⟨n,e,h⟩ := (estimate.and (eventually_gt_atTop d)).exists
  have l : LinearIndependent ℂ (C3 ∘ unbox (n:=n)) := by
    rw [Fintype.linearIndependent_iff]
    intro b hz
    simp only [Function.comp_apply] at hz
    exact e b (by rw [hz]; simp)
  let j (i : s) : Box n :=
    have t := hd i
    (⟨i.val.1,by omega⟩,⟨i.val.2.1,by omega⟩,⟨i.val.2.2,by omega⟩)
  exact l.comp j (fun _ _ t => Subtype.ext (congrArg unbox t))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.ZeroTest

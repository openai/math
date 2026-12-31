module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Disk

import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Disk

/-!
# Cauchy kernel off diagonal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open AlgebraicGeometry.Langlands

open Filter Topology

/-!
## Divided differences for the Cauchy kernel
-/

section

open Study Polynomial

namespace Panel

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p}
variable {E : Subfield (Cp p)} {Ω : Type*} {A : Arena (Cp p) Ω}
variable {x y : Pt P}

def gs (x y : K) (n : ℕ) := ∑ i ∈ Finset.range n, x ^ i * y ^ (n-1-i)

lemma norm_gs {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) : ‖gs x y n‖ ≤ 1 := by
  apply Ultra.sum zero_le_one
  intro i _
  apply Ultra.left
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy

lemma gs_mem {x y : K} (hx : x ∈ E) (hy : y ∈ E) (n : ℕ) : gs x y n ∈ E :=
  sum_mem (fun _ _ => E.mul_mem (E.pow_mem hx _) (E.pow_mem hy _))

lemma reg_gs {f g} (hf : A.Reg f) (hg : A.Reg g) (n : ℕ) :
    A.Reg (fun s => gs (f s) (g s) n) :=
  A.sum (fun _ _ => A.mul (A.pow hf _) (A.pow hg _))

def diffU (x y : Pt P) : K :=
  ∑ i ∈ Finset.range (P.F.natDegree + 1), (P.F.coeff i).eval x.z * gs y.u x.u i

def diffZ (x y : Pt P) : K :=
  ∑ i ∈ Finset.range (P.F.natDegree + 1),
    (∑ j ∈ Finset.range ((P.F.coeff i).natDegree+1), (P.F.coeff i).coeff j * gs y.z x.z j) *
      y.u ^ i

lemma norm_diffU (x y : Pt P) : ‖diffU x y‖ ≤ 1 :=
  Ultra.sum zero_le_one (fun i _ => Ultra.left ((P.bound i).eval x.norm_z)
    (norm_gs y.norm_u x.norm_u i))

lemma norm_diffZ (x y : Pt P) : ‖diffZ x y‖ ≤ 1 :=
  Ultra.sum zero_le_one (fun i _ => Ultra.left
    (Ultra.sum zero_le_one (fun j _ => Ultra.left (P.bound i j) (norm_gs y.norm_z x.norm_z j)))
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) y.norm_u))

lemma diffU_mem (hE : BaseField P E) (hx : Over E x) (hy : Over E y) : diffU x y ∈ E :=
  sum_mem (fun i _ => E.mul_mem (eval_mem (hE.eqn i) hx.1) (gs_mem hy.2 hx.2 i))

lemma diffZ_mem (hE : BaseField P E) (hx : Over E x) (hy : Over E y) : diffZ x y ∈ E :=
  sum_mem (fun i _ => E.mul_mem
    (sum_mem (fun j _ => E.mul_mem (hE.eqn i j) (gs_mem hy.1 hx.1 j))) (E.pow_mem hy.2 i))

lemma Reg.diffU {x y : Ω → Pt P} (hx : Reg A x) (hy : Reg A y) :
    A.Reg (fun s => diffU (x s) (y s)) :=
  A.sum (fun i _ => A.mul (A.poly_eval hx.1 _) (reg_gs hy.2 hx.2 i))

lemma Reg.diffZ {x y : Ω → Pt P} (hx : Reg A x) (hy : Reg A y) :
    A.Reg (fun s => diffZ (x s) (y s)) :=
  A.sum (fun i _ => A.mul
    (A.sum (fun j _ => A.mul (A.const _) (reg_gs hy.1 hx.1 j))) (A.pow hy.2 i))

lemma diffU_diag (x : Pt P) : diffU x x = (derivative (baseEval P.F x.z)).eval x.u := by
  rw [derivative_eval, sum_over_range' (baseEval P.F x.z) _ _ (Nat.lt_succ_of_le natDegree_map_le)]
  · simp only [baseEval, coeff_map, coe_evalRingHom, mul_assoc, diffU, gs, geom_sum₂_self]
  · simp

lemma le_diffU (x : Pt P) : 9/10 ≤ ‖diffU x x‖ := by rw [diffU_diag]; exact x.deriv

lemma diff_id (x y : Pt P) : diffU x y * (y.u-x.u) = -(diffZ x y * (y.z-x.z)) := by
  rw [eq_neg_iff_add_eq_zero]
  convert (show (baseEval P.F y.z).eval y.u - (baseEval P.F x.z).eval x.u = 0 from
    sub_eq_zero.mpr (y.eqn.trans x.eqn.symm)) using 1
  rw [eval_eq_sum_range' (show (baseEval P.F y.z).natDegree < P.F.natDegree+1
      from Nat.lt_succ_of_le natDegree_map_le),
    eval_eq_sum_range' (show (baseEval P.F x.z).natDegree < P.F.natDegree+1
      from Nat.lt_succ_of_le natDegree_map_le),
    diffU, diffZ, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv :
      (∑ j ∈ Finset.range ((P.F.coeff i).natDegree+1), (P.F.coeff i).coeff j * gs y.z x.z j)
        * (y.z-x.z) = (P.F.coeff i).eval y.z - (P.F.coeff i).eval x.z := by
    simp only [eval_eq_sum_range]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc, gs, geom_sum₂_mul, mul_sub]
  rw [mul_right_comm _ (y.u ^ i), hv, mul_assoc, gs, geom_sum₂_mul]
  simp only [baseEval, coeff_map, coe_evalRingHom]
  ring

def numerator (x y : Pt P) : K := diffU x y / diffU x x

lemma numerator_self (x : Pt P) : numerator x x = 1 :=
  div_self (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 9/10).trans_le (le_diffU x)))

lemma norm_numerator (x y : Pt P) : ‖numerator x y‖ ≤ 2 := by
  rw [numerator,norm_div]
  exact (div_le_div₀ (by norm_num) (norm_diffU x y) (by norm_num) (le_diffU x)).trans (by norm_num)

lemma numerator_mem (hE : BaseField P E) (hx : Over E x) (hy : Over E y) :
    numerator x y ∈ E :=
  E.div_mem (diffU_mem hE hx hy) (diffU_mem hE hx hx)

lemma Reg.numerator {x y : Ω → Pt P} (hx : Reg A x) (hy : Reg A y) :
    A.Reg (fun s => numerator (x s) (y s)) :=
  A.div (hx.diffU hy) (hx.diffU hx) (by norm_num) (fun _ => le_diffU _)

open Classical in
/-- Cauchy kernel off diagonal. -/
def cauchy (x y : Pt P) : K :=
  if y.z = x.z then -diffZ x y / diffU x x / (y.u-x.u) else numerator x y / (y.z-x.z)

lemma cauchy_z (h : x ≠ y) : cauchy x y * (y.z-x.z) = numerator x y := by
  suffices hy : y.z = x.z → diffU x y = 0 by
    unfold cauchy
    split
    · rename_i he
      simp [he,numerator,hy he]
    · rename_i he
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr he)
  intro he
  have hu : y.u ≠ x.u := fun h' => h (Pt.ext he h').symm
  exact (mul_eq_zero.mp (show diffU x y * (y.u-x.u) = 0 by rw [diff_id, he]; simp)).resolve_right
    (sub_ne_zero.mpr hu)

lemma cauchy_u (h : x ≠ y) : cauchy x y * (y.u-x.u) = -diffZ x y / diffU x x := by
  by_cases he : y.z = x.z
  · rw [cauchy,ite_eq_left he]
    have hu : y.u ≠ x.u := fun h' => h (Pt.ext he h').symm
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hu)
  · apply mul_right_cancel₀ (sub_ne_zero.mpr he)
    rw [mul_right_comm, cauchy_z h, numerator, div_mul_eq_mul_div,
      diff_id, div_mul_eq_mul_div, neg_mul]

lemma cauchy_mem (hE : BaseField P E) (hx : Over E x) (hy : Over E y) :
    cauchy x y ∈ E := by
  unfold cauchy
  split
  · exact E.div_mem (E.div_mem (E.neg_mem (diffZ_mem hE hx hy)) (diffU_mem hE hx hx))
      (E.sub_mem hy.2 hx.2)
  · exact E.div_mem (numerator_mem hE hx hy) (E.sub_mem hy.1 hx.1)

lemma norm_cauchy {r : ℝ} (hr : 0 < r) (hd : r ≤ dist x y) :
    ‖cauchy x y‖ ≤ 2/r := by
  have ne := dist_pos.mp (hr.trans_le hd)
  rw [le_div_iff₀ hr]
  rw [dist_comm, dist_def, dist_eq_norm, dist_eq_norm] at hd
  rcases le_max_iff.mp hd with h|h
  · refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
    rw [← norm_mul,cauchy_z ne]
    exact norm_numerator x y
  · have hu : r ≤ ‖y.u-x.u‖ := by linarith
    refine (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans ?_
    rw [← norm_mul,cauchy_u ne,norm_div,norm_neg]
    exact (div_le_div₀ (by norm_num) (norm_diffZ x y) (by norm_num) (le_diffU x)).trans (by norm_num)

end Panel

/-- Division criterion for two denominators without common zero. -/
def Arena.Divides {K Ω : Type*} [NontriviallyNormedField K] (A : Arena K Ω) : Prop :=
  ∀ ⦃f g h : Ω → K⦄, A.Reg f → A.Reg g → A.Reg (h*f) → A.Reg (h*g) →
    ∀ ⦃r : ℝ⦄, 0 < r → (∀ s, r ≤ max ‖f s‖ ‖g s‖) → A.Reg h

namespace Panel

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {Ω : Type*} {A : Arena (Cp p) Ω} {P : Panel p}

lemma Reg.cauchy (hA : A.Divides) {x y : Ω → Pt P} (hx : Reg A x) (hy : Reg A y)
    {r : ℝ} (hr : 0 < r) (hd : ∀ s, r ≤ dist (x s) (y s)) :
    A.Reg (fun s => cauchy (x s) (y s)) := by
  have ne s := dist_pos.mp (hr.trans_le (hd s))
  refine hA (A.sub hy.1 hx.1) (A.sub hy.2 hx.2) ?_ ?_ hr ?_
  · convert hx.numerator hy using 1
    exact funext (fun s => cauchy_z (ne s))
  · convert A.div (A.sub (A.const 0) (hx.diffZ hy)) (hx.diffU hx)
      (by norm_num) (fun _ => le_diffU _) using 1
    exact funext (fun s => by rw [zero_sub]; exact cauchy_u (ne s))
  · intro s
    refine (hd s).trans ?_
    rw [dist_comm,dist_def,dist_eq_norm,dist_eq_norm]
    exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))

end Panel

end

/-!
## Nullstellensatz zero-test for division
-/

section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] {ι Ω : Type*} {A : Arena K Ω}

lemma Arena.reg_tate [Finite ι] (x : Ω → ι → K) (hx : ∀ s i, ‖x s i‖ ≤ 1)
    (hr : ∀ i, A.Reg (fun s => x s i)) (F : TateAlg ι K) :
    A.Reg (fun s => TateAlg.eval K (x s) (fun i => .of_norm_le_one (hx s i)) F) := by
  refine A.approx (fun ε hε => ?_)
  obtain ⟨P,hP⟩ := TateAlg.denseRange_ofPoly.exists_dist_lt F hε
  rw [dist_eq_norm] at hP
  let e (s : Ω) := TateAlg.eval K (x s) (fun i => .of_norm_le_one (hx s i))
  refine ⟨fun s => e s (TateAlg.ofPoly P), ?_, fun s => ?_⟩
  · clear hP
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [TateAlg.ofPoly_C, AlgHom.commutes]
      exact A.const _
    | add _ _ h₁ h₂ =>
      simp only [map_add]
      exact A.add h₁ h₂
    | mul_X _ i h =>
      simp only [map_mul,TateAlg.ofPoly_X,e,TateAlg.eval_X]
      exact A.mul h (hr i)
  · change dist (e s F) (e s _) ≤ ε
    rw [dist_eq_norm, ← map_sub]
    exact (TateAlg.norm_eval_le _ _ _ (hx s) _).trans hP.le

variable [IsAlgClosed K]

lemma Arena.div_zero [Finite ι] (e : Ω → TateAlg ι K →ₐ[K] K)
    (hr : ∀ F, A.Reg (fun s => e s F)) {h : Ω → K} (hn : ¬ A.Reg h) :
    ∃ (x : ι → K) (hx : ∀ i, ‖x i‖ ≤ 1), ∀ F,
      A.Reg (fun s => h s * e s F) → TateAlg.eval K x (fun i => .of_norm_le_one (hx i)) F = 0 := by
  let I : Ideal (TateAlg ι K) :=
    { carrier := {F | A.Reg (fun s => h s * e s F)}
      zero_mem' := by simp; exact A.const 0
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq,map_add,mul_add]
        exact A.add ha hb
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_ofPred_eq,smul_eq_mul,map_mul]
        simp_rw [mul_left_comm (h _) (e _ c)]
        exact A.mul (hr c) ha }
  exact tate_exists_zero I (fun he => hn (by
    have : 1 ∈ I := by rw [he]; trivial
    simpa [I] using this))

lemma disk_divides : (diskArena K).Divides := by
  intro f g h hf hg hf' hg' r hr hd
  by_contra hn
  obtain ⟨x,hx,hx'⟩ := Arena.div_zero diskEval
    (fun F => disk_reg_iff.mpr ⟨F,fun _ => rfl⟩) hn
  let t : DiskPt K := ⟨x (),hx ()⟩
  have kill (f) (hf : (diskArena K).Reg f) (hh : (diskArena K).Reg (h*f)) : f t = 0 := by
    rw [← diskSeries_spec hf]
    exact hx' (diskSeries f) (by simp only [diskSeries_spec hf]; exact hh)
  have := hd t
  simp [kill f hf hf', kill g hg hg'] at this
  exact hr.not_ge this

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

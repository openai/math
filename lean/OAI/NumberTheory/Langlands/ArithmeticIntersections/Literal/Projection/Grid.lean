module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Projection.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Projection.Density

/-!
# Interpolation operator on a finite grid
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open Polynomial
namespace Projection

variable {p : ℕ} [Fact p.Prime]
variable {S : Study (Tilt p (Cp p))} {A : S.Star} {L : Sheet A}
variable (π : Projection L)

private lemma cut_poly {Q : (Cp p)[X]} {B : ℝ} (h : PolyBound Q B) {n : ℕ} (hn : 0 < n) :
    ∃ R : (Cp p)[X], R.natDegree < n ∧
      ∀ t, ‖t‖ ≤ π.s → dist (Q.eval t) (R.eval t) ≤ B * π.s ^ n := by
  let R := ∑ i ∈ Finset.range n, monomial i (Q.coeff i)
  have eq i : R.coeff i = if i < n then Q.coeff i else 0 := by simp [R,coeff_monomial]
  have hd : R.natDegree ≤ n-1 := natDegree_le_iff_coeff_eq_zero.mpr
    (fun i hi => by rw [eq,ite_eq_right (by omega)])
  refine ⟨R, by omega, fun t ht => ?_⟩
  rw [dist_eq_norm, ← eval_sub, eval_eq_sum_range]
  have hz := mul_nonneg h.nonneg (pow_nonneg π.s_pos.le n)
  refine Ultra.sum hz (fun i _ => ?_)
  rw [coeff_sub,eq]
  split
  · simpa using hz
  · rename_i hi
    rw [sub_zero]
    refine Ultra.mul (h i) ?_
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ht i).trans
      (pow_le_pow_of_le_one π.s_pos.le π.s_lt.le (not_lt.mp hi))

lemma truncation {f} (hf : L.Reg f) {M : ℝ} (hm : 0 < M) (h : ∀ x, ‖f x‖ ≤ M)
    {n : ℕ} (hn : 0 < n) :
    ∃ Q : π.Index → (Cp p)[X], (∀ b, (Q b).natDegree < n) ∧
      ∀ x ∈ π.region, dist (f x) (π.synth Q x) ≤ π.cost * M * π.s ^ n := by
  have hp := mul_pos (mul_pos (zero_lt_one.trans_le π.one_le_cost) hm) (pow_pos π.s_pos n)
  obtain ⟨P,hP⟩ := π.approx_synth hf (lt_min hm hp)
  have hP' x : ‖π.synth P x‖ ≤ M :=
    Ultra.via ((dist_comm ..).trans_le (le_min_iff.mp (hP x)).1) (h x)
  choose Q hd hQ using fun b => cut_poly π (π.synth_bound hm.le hP' b) hn
  refine ⟨Q,hd,fun x hx => Ultra.trans (le_min_iff.mp (hP x)).2 ?_⟩
  rw [dist_eq_norm, synth, synth, ← Finset.sum_sub_distrib]
  refine Ultra.sum hp.le (fun b _ => ?_)
  rw [← mul_sub]
  exact Ultra.left (π.term_bound _ _) ((dist_eq_norm ..).symm.trans_le (hQ b _ hx))

structure Grid (ι : Type*) where
  val : ι → Cp p
  inj : Function.Injective val
  norm (i) : ‖val i‖ = π.s
  fiber (i) : π.Fiber (val i)

namespace Grid

variable {π} {ι : Type*} (G : π.Grid ι)

def x (i) := (G.fiber i).sample

lemma mem (i k) : G.x i k ∈ π.region ∩ π.collar :=
  (G.fiber i).sample_mem (G.norm i)

structure Over (E : Subfield (Cp p)) : Prop where
  ready : π.Ready E
  val (i) : G.val i ∈ E
  fiber (i) : (G.fiber i).Over E

lemma Over.x {G : π.Grid ι} {E} (h : G.Over E) (i k) : L.Coord E (G.x i k) :=
  (h.fiber i).sample _

variable [Fintype ι] [DecidableEq ι]

def edge (i k) (y : SheetDom A) :=
  ∑ b, π.term b y * ((cardPoly G.val i).eval (π.t y) * (G.fiber i).weight b k)

def op (f : SheetDom A → Cp p) (y) :=
  ∑ i, ∑ k, G.edge i k y * f (G.x i k)

lemma op_mem (f) : G.op f ∈ π.core.space (π.overhead + Fintype.card ι) := by
  apply π.mem_of_form
  refine Form.sum (fun i _ => .sum (fun k _ => ?_))
  refine ⟨fun b => C ((G.fiber i).weight b k * f (G.x i k)) * cardPoly G.val i,
    fun b => (natDegree_C_mul_le ..).trans (cardPoly_degree G.inj i), ?_⟩
  ext y
  rw [edge, Finset.sum_mul, synth]
  apply Finset.sum_congr rfl
  intro b _
  rw [eval_mul,eval_C]
  ring

lemma op_zero (hz : Fintype.card ι = 0) (f) : G.op f = 0 := by
  have := Fintype.card_eq_zero_iff.mp hz
  ext
  simp [op]

lemma reconstruct {Q : π.Index → (Cp p)[X]} (h : ∀ b, (Q b).natDegree < Fintype.card ι) (y) :
    G.op (π.synth Q) y = π.synth Q y := by
  have eq i : ∑ k, G.edge i k y * π.synth Q (G.x i k) =
      ∑ b, π.term b y * ((cardPoly G.val i).eval (π.t y) * (Q b).eval (G.val i)) := by
    simp only [edge,x,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,Fiber.recover]
  simp only [op,eq]
  rw [Finset.sum_comm,synth]
  exact Finset.sum_congr rfl (fun b _ => by rw [← Finset.mul_sum,cardPoly_reconstruct G.inj (h b)])

lemma fixed {m} (hm : m * π.speed < Fintype.card ι) {f} (hf : f ∈ π.core.space m) (y) :
    G.op f y = f y := by
  obtain ⟨Q,hQ,rfl⟩ := (π.mem_iff.mp hf).form
  exact G.reconstruct (fun b => (hQ b).trans_lt hm) y

lemma Over.edge {G : π.Grid ι} {E} (h : G.Over E) (i k) : L.Over E (G.edge i k) :=
  fun _ hy => sum_mem (fun b _ => E.mul_mem (π.term_over b E hy)
    (E.mul_mem (eval_mem (cardPoly_mem h.val i) (h.ready.over hy)) ((h.fiber i).weight _ _)))

lemma Over.op {G : π.Grid ι} {E} (h : G.Over E) {f} (hf : L.Over E f) : L.Over E (G.op f) :=
  fun _ hy => sum_mem (fun i _ => sum_mem (fun k _ => E.mul_mem (h.edge i k hy) (hf (h.x i k))))

structure Bound (H : ℝ) : Prop where
  one_le : 1 ≤ H
  card (i t) : ‖t‖ ≤ π.s → ‖(cardPoly G.val i).eval t‖ ≤ H

namespace Bound

variable {G} {H : ℝ}

lemma total (h : G.Bound H) : 1 ≤ H * π.cost :=
  one_le_mul_of_one_le_of_one_le h.one_le π.one_le_cost

lemma edge (h : G.Bound H) (i k) {y} (hy : y ∈ π.region) :
    ‖G.edge i k y‖ ≤ H * π.cost :=
  Ultra.sum (zero_le_one.trans h.total) (fun b _ =>
    Ultra.left (π.term_bound b y) (Ultra.mul (h.card i _ hy) ((G.fiber i).weight_bound b k)))

lemma error (h : G.Bound H) (hn : 0 < Fintype.card ι) {f} (hf : L.Reg f)
    {M : ℝ} (hm : 0 < M) (hb : ∀ x, ‖f x‖ ≤ M) {y} (hy : y ∈ π.region) :
    dist (G.op f y) (f y) ≤ H * π.cost * (π.cost * M * π.s ^ Fintype.card ι) := by
  obtain ⟨Q,hQ,he⟩ := π.truncation hf hm hb hn
  have hp := mul_nonneg (mul_nonneg (zero_le_one.trans π.one_le_cost) hm.le)
    (pow_nonneg π.s_pos.le (Fintype.card ι))
  refine Ultra.trans ?_ (((dist_comm ..).trans_le (he y hy)).trans
    (le_mul_of_one_le_left hp h.total))
  have ht := mul_nonneg (zero_le_one.trans h.total) hp
  rw [← G.reconstruct hQ y, dist_eq_norm, op, op]
  simp only [← Finset.sum_sub_distrib,← mul_sub]
  exact Ultra.sum ht (fun i _ => Ultra.sum ht (fun k _ => Ultra.mul (h.edge i k hy)
    ((dist_eq_norm ..).symm.trans_le (he _ (G.mem i k).1))))

end Bound
end Grid
end Projection

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

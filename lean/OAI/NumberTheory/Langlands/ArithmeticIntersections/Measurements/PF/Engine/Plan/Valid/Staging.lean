module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.ToGauge

/-!
# Validity and reserves at nodes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan

open Mask
variable {I J W L : Type} {K : GField}
variable [Fintype I] [Fintype J]
namespace Valid

variable {p : Plan I J W L K} (hp : p.Valid)
include hp

lemma v_neg (i) : p.v i < 0 := mul_neg_of_neg_of_pos (by norm_num) (hp.b_pos i)

lemma u_lt (i) : p.u i < p.v i := by
  unfold u v; linarith [hp.b_pos i]

lemma shift_head (i) : p.head i + p.b i < p.v i := by
  unfold head v
  linarith [hp.near i,(hp.small i).2,hp.b_pos i]

lemma head_v (i) : p.head i < p.v i := by
  linarith [hp.shift_head i,hp.b_pos i]

variable (B : Band)

lemma v_pad (i s j) : p.v i < (p.mid B).d i s j := by
  simp only [mid,stage,zero_mul,sub_zero]
  unfold v
  linarith [hp.pad_bound i s j,(hp.small i).1]

lemma v_left (i s j) : p.v i < (p.left B).d i s j := by
  simp only [left,stage,Pi.zero_apply,add_zero]
  unfold v
  linarith [hp.pad_bound i s j,hp.leak_lt i s j]

private lemma zero (a) : ∃ j, (a:ℝ) • p.m.w j = 0 := by
  obtain ⟨j,h⟩ := hp.model.zero_mem
  exact ⟨j, by rw [h,smul_zero]⟩

lemma mid_valid : (p.mid B).Valid :=
  have hn i := (hp.head_v i).trans (hp.v_neg i)
  ⟨B.pos,B.lt,hp.t_pos,hp.zero _,hn,hn,
    fun i s j => by simpa [mid,stage] using hp.pad_shift i s j,
    fun i s j => (hp.head_v i).trans (hp.v_pad B i s j)⟩

lemma left_valid : (p.left B).Valid := by
  have hn (i) : (p.left B).h i < p.v i := by
    simp only [left,stage,Pi.zero_apply,add_zero,v]
    linarith [hp.near i,hp.b_pos i]
  have h i := (hn i).trans (hp.v_neg i)
  refine ⟨B.pos,B.lt,hp.t_pos,hp.zero _,h,h,?_, fun i s j =>
    (hn i).trans (hp.v_left B i s j)⟩
  intro i s j
  simp only [left,stage,Pi.zero_apply,add_zero]
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg hp.t_pos (hp.pad_neg ..)).trans
    (hp.leak_shift_pos ..))

lemma base_valid {a} (ha : 0 < a) : (p.base B a).Valid := by
  have hn (i) : (p.base B a).h i < 0 := by
    simpa [base,stage] using mul_neg_of_pos_of_neg ha (hp.head_neg i)
  refine ⟨B.pos,B.lt,ha,hp.zero _,hn,hn,?_,?_⟩
  · intro i s j
    simpa [base,stage] using mul_neg_of_pos_of_neg ha (hp.pad_neg i s j)
  · intro i s j
    simpa [base,stage] using mul_lt_mul_of_pos_left (hp.head_pad i s j) ha


variable {q : Nat.Primes} (σ : K →+* QpBar q)

lemma y_norm (i l) : ‖σ (p.y i l)‖ ≤ 1 :=
  integral_norm (hp.integral ..) _

lemma n_pos (i) : 0 < p.o.n i := hp.quoteOK.disk.gauges.pos i

private lemma valid (h : I → ℝ)
    (hw : ∀ i z, p.o.Lower i z → 0 < p.o.diff h i z)
    (hm : ∀ i z, p.o.Lower i z →
      ‖σ ((p.o.Q i).coeff z)‖ < Real.exp (p.o.diff h i z)) :
    (p.tape.map σ).Valid h where
  letter := hp.y_norm σ
  monic i := by
    change ((p.o.Q i).map σ).coeff (p.o.topTerm i) = _
    rw [MvPolynomial.coeff_map, hp.quoteOK.disk.gauges.top, map_one]
  weight i z hz hne := by
    refine sub_pos.mp (hw i z ⟨hne,?_⟩)
    change z ∈ ((p.o.Q i).map σ).support at hz
    rwa [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, map_ne_zero_iff _ σ.injective] at hz
  pos := hp.n_pos
  margin i z hne := by
    change ‖((p.o.Q i).map σ).coeff z‖ < Real.exp (p.o.diff h i z)
    rw [MvPolynomial.coeff_map]
    by_cases hz : (p.o.Q i).coeff z = 0
    · rw [hz,map_zero,norm_zero]; exact Real.exp_pos _
    exact hm i z ⟨hne,hz⟩

lemma good_valid (hq : q ∈ p.o.good) {h : I → ℝ}
    (hw : ∀ i z, p.o.Lower i z → 0 < p.o.diff h i z) :
    (p.tape.map σ).Valid h :=
  hp.valid σ h hw fun i z hz => (hq σ i z).trans_lt (Real.one_lt_exp_iff.mpr (hw i z hz))


omit hp [Fintype J] in
private lemma scaled_diff (a : ℝ) (i z) :
    p.o.diff (fun i => a * p.m.h i) i z = a * p.o.diff p.m.h i z := by
  unfold Wide.Gauges.diff
  rw [mul_sub, Finset.mul_sum]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm ..)
    (mul_left_comm ..)

private lemma scaled_weight {a} (ha : 0 < a) (i z) (hz : p.o.Lower i z) :
    0 < p.o.diff (fun i => a * p.m.h i) i z := by
  rw [scaled_diff]
  exact mul_pos ha (hp.quoteOK.disk.gauges.triangular i z hz)

lemma tape_mid (hq : q ∈ p.o.good) :
    (p.tape.map σ).Valid (p.mid B).h :=
  hp.good_valid σ hq hp.weight

lemma tape_left (hq : q ∈ p.o.good) :
    (p.tape.map σ).Valid (p.left B).h := by
  have he : (p.left B).h = (fun i => p.t * p.m.h i) := by simp [left,stage]
  rw [he]
  exact hp.good_valid σ hq (hp.scaled_weight hp.t_pos)

lemma reserve_mid (hq : q ∈ p.o.good) :
    (p.mid B).Reserve (p.tape.map σ) p.v p.u := by
  refine ⟨hp.head_v,hp.u_lt,hp.v_pad B,?_⟩
  have he : p.v = (fun i => (2 * p.t * p.σ₀) * p.m.h i) := by
    funext i; unfold v b; ring
  rw [he]
  exact (hp.good_valid σ hq (hp.scaled_weight
    (mul_pos (mul_pos (by norm_num) hp.t_pos) hp.reserve))).margin


lemma tape_measure (hq : q ∈ p.r.E) (hg : 0 < p.γ q) :
    (p.tape.map σ).Valid (p.base B (p.γ q)).h := by
  have he : (p.base B (p.γ q)).h = (fun i => p.γ q * p.m.h i) := by simp [base,stage]
  rw [he]
  refine hp.valid σ _ (hp.scaled_weight hg) ?_
  intro i z hz
  rw [scaled_diff]
  exact hp.quoteOK.disk.gauges.strict q hq hg σ i z hz

lemma good (hq : q ∉ p.r.E ∨ p.γ q = 0) : q ∈ p.o.good :=
  hp.quoteOK.disk.gauges.small q hq

end Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan

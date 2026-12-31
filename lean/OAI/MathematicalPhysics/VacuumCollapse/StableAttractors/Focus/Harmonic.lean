module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Rows
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Tone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Circle evaluation and finite series

Each tick evaluates to a trigonometric polynomial. Extraction by finite
Fourier sum. Finite series also have exact evaluation in the dual numbers,
or as plots affine in the variation parameter.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
open scoped Accelerate FastAdditive

namespace Tick

variable {x y z : Tick}

theorem Mix.mono (h : Mix x y z) (p : ℝ × ℝ) :
    z.mono p = x.mono p * y.mono p := by
  simp only [Tick.mono, ← h.n, ← h.d, pow_add]
  ring

@[simp] theorem mono_zero (p : ℝ × ℝ) : mono 0 p = 1 := by simp [mono]

end Tick

namespace Tone

variable {i j l : Tone}

theorem Mix.cis (h : Mix i j l) (θ : ℝ) : l.cis θ = i.cis θ * j.cis θ := by
  simp only [Tone.cis, ← h.k, Int.cast_add, mul_add, add_mul, Complex.exp_add]

@[simp] theorem zero_cis (θ : ℝ) : cis 0 θ = 1 := by simp [cis]
@[simp] theorem cis_zero (i : Tone) : i.cis 0 = 1 := by simp [cis]
@[simp] theorem cis_opp (i : Tone) (θ : ℝ) :
    i.opp.cis θ = star (i.cis θ) := by simp [cis, ← Complex.exp_conj]
@[simp] theorem norm_cis (i : Tone) (θ : ℝ) : ‖i.cis θ‖ = 1 := by
  simp [cis, Complex.norm_exp]

theorem cis_add (i : Tone) (θ φ : ℝ) : i.cis (θ + φ) = i.cis θ * i.cis φ := by
  simp [cis, mul_add, Complex.exp_add]

@[simp] theorem cis_two_pi (i : Tone) : i.cis (2 * Real.pi) = 1 := by
  unfold cis
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I i.k using 2
  ring

theorem cis_periodic (i : Tone) : Function.Periodic i.cis (2 * Real.pi) := by
  intro θ; rw [cis_add, cis_two_pi, mul_one]

/-- Finite Fourier orthogonality on a tick. -/
theorem dft (h : i.tick = j.tick) {m : ℕ} (hm : 2*i.n < m) :
    (∑ l ∈ Finset.range m, star (i.cis (2 * Real.pi * l / m)) *
      j.cis (2 * Real.pi * l / m)) =
        if i = j then (m : ℂ) else 0 := by
  have ha : |j.k-i.k| < m := by
    have : i.n = j.n := congrArg Tick.n h
    obtain ⟨_, _, _⟩ := i.admits
    obtain ⟨_, _, _⟩ := j.admits
    rw [abs_lt]; omega
  have he : i = j ↔ j.k-i.k = 0 :=
    ⟨by rintro rfl; simp, fun e => ext_tick h (sub_eq_zero.mp e).symm⟩
  simp only [he]
  rw [← dft_orth (by omega) _ ha]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← cis_opp, cis, cis, ← Complex.exp_add, k_opp]
  congr 1
  push_cast
  ring

end Tone

namespace Rows

/-! ### Harmonic evaluation -/

variable {R : Type*}

section Add
variable [AddCommGroup R] [Module ℂ R]

theorem harmonic_periodic (t : Tick) (f : Rows R) :
    Function.Periodic (fun θ => harmonic t θ f) (2 * Real.pi) := by
  intro θ; simp [harmonic, Tone.cis_add]

variable (t : Tick) (θ : ℝ)

@[simp] theorem zero_harmonic (f : Rows R) :
    harmonic 0 θ f = coef 0 f := by simp [harmonic]

@[simp] theorem harmonic_zero : harmonic t θ (0 : Rows R) = 0 := by simp [harmonic]

@[simp] theorem harmonic_add (f g : Rows R) :
    harmonic t θ (f+g) = harmonic t θ f + harmonic t θ g := by
  simp [harmonic, smul_add, Finset.sum_add_distrib]

@[simp] theorem harmonic_neg (f : Rows R) :
    harmonic t θ (-f) = -harmonic t θ f := by simp [harmonic, Finset.sum_neg_distrib]

@[simp] theorem harmonic_oneAt (i : Tone) (a : R) :
    harmonic t θ (oneAt i a) = if i.tick = t then i.cis θ • a else 0 := by
  simp [harmonic, smul_ite]

theorem harmonic_congr {f g : Rows R}
    (h : ∀ i : Tone, i.tick = t → coef i f = coef i g) :
    harmonic t θ f = harmonic t θ g :=
  Finset.sum_congr rfl fun i hi => congrArg _ (h i (Tick.mem_tones.mp hi))

theorem coef_eq_dft (f : Rows R) (i : Tone) {m : ℕ} (hm : 2*i.n < m) :
    coef i f = (m : ℂ)⁻¹ • ∑ j ∈ Finset.range m, star (i.cis (2 * Real.pi * j / m)) •
      harmonic i.tick (2 * Real.pi * j / m) f := by
  symm
  simp only [harmonic, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem i (by simp)]
  · have hn : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [Tone.dft rfl hm, ite_eq_left rfl, inv_mul_cancel₀ hn, one_smul]
  · intro j hj hij
    rw [Tone.dft (Tick.mem_tones.mp hj).symm hm, ite_eq_right (Ne.symm hij), mul_zero, zero_smul]

theorem harmonic_inj {i : Tone} {f g : Rows R}
    (h : ∀ θ, harmonic i.tick θ f = harmonic i.tick θ g) :
    coef i f = coef i g := by
  rw [coef_eq_dft f i (Nat.lt_succ_self _), coef_eq_dft g i (Nat.lt_succ_self _)]
  simp only [h]

@[simp] theorem harmonic_atPt {X : Type*} (x : X) (f : Rows (X → R)) :
    harmonic t θ (atPt x f) = harmonic t θ f x := by
  simp [harmonic, Finset.sum_apply]

end Add

section Ring
variable [CommRing R] [Algebra ℂ R]

@[simp] theorem harmonic_C (t : Tick) (θ : ℝ) (a : R) :
    harmonic t θ (C a) = if t = 0 then a else 0 := by
  change harmonic t θ (oneAt 0 a) = _
  rw [harmonic_oneAt]; simp [eq_comm]

theorem harmonic_mul (t : Tick) (θ : ℝ) (f g : Rows R) :
    harmonic t θ (f*g) =
      ∑ p ∈ t.splits, harmonic p.1 θ f * harmonic p.2 θ g := by
  simp only [harmonic, coef_mul, Finset.smul_sum, Finset.sum_mul_sum,
    ← Finset.sum_product']
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun ⟨_, (i, j)⟩ _ => ⟨(i.tick, j.tick), (i, j)⟩)
    (fun ⟨_, (i, j)⟩ _ => ⟨Tone.joint i j, (i, j)⟩)
    ?_ ?_ ?_ ?_ ?_
  all_goals simp only [Finset.mem_sigma, Finset.mem_product, Tick.mem_tones,
    Tick.mem_splits, Tone.mem_splits]
  · rintro ⟨k, i, j⟩ ⟨rfl, m⟩
    exact ⟨m.tick, trivial, trivial⟩
  · rintro ⟨⟨x, y⟩, i, j⟩
    dsimp only
    rintro ⟨m, rfl, rfl⟩
    exact ⟨(Tone.tick_joint ..).trans m.joint_eq,
      Tone.mix_joint (m.d.trans_le (by cases t.δ <;> decide))⟩
  · rintro ⟨k, i, j⟩ ⟨_, m⟩
    rw [m.joint_eq]
  · rintro ⟨⟨x, y⟩, i, j⟩
    dsimp only
    rintro ⟨_, rfl, rfl⟩
    rfl
  · rintro ⟨k, i, j⟩ ⟨_, m⟩
    rw [m.cis, smul_mul_smul_comm]

variable [StarRing R] [StarModule ℂ R]

theorem harmonic_dagger (t : Tick) (θ : ℝ) (f : Rows R) :
    harmonic t θ (dagger f) = star (harmonic t θ f) := by
  have ho : ∀ i ∈ t.tones, i.opp ∈ t.tones := by simp
  rw [harmonic, harmonic, star_sum]
  refine Finset.sum_bij' (fun i _ => i.opp) (fun i _ => i.opp) ho ho
    (fun _ _ => rfl) (fun _ _ => rfl) fun i _ => ?_
  rw [coef_dagger, star_smul, Tone.cis_opp, star_star]

theorem Reality.star_harmonic {f : Rows R} (hf : Reality f) (t : Tick) (θ : ℝ) :
    star (harmonic t θ f) = harmonic t θ f := by
  rw [← harmonic_dagger, reality_iff.mp hf]

end Ring

/-! ### Finite series evaluation -/

section Add
variable [AddCommGroup R] [Module ℂ R] {f g : Rows R}

theorem evalC_periodic (z : ℝ × ℝ) (f : Rows R) :
    Function.Periodic (fun θ => evalC z θ f) (2 * Real.pi) := by
  intro θ; simp [evalC, Tone.cis_add]

variable (z : ℝ × ℝ) (θ : ℝ)

theorem evalC_sum (s : Finset Tone) (h : ∀ i ∉ s, coef i f = 0) :
    evalC z θ f = ∑ i ∈ s, (i.tick.mono z * i.cis θ) • coef i f := by
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  by_contra hn
  apply hi
  simp [h i hn]

theorem evalC_through {n : ℕ} (hf : f.DegreeLE n) :
    evalC z θ f = ∑ i ∈ Tone.through n, (i.tick.mono z * i.cis θ) • coef i f :=
  evalC_sum z θ _ fun i hi => hf i (by simpa using hi)

theorem evalC_ticks (s : Finset Tick) (h : ∀ i : Tone, i.tick ∉ s → coef i f = 0) :
    evalC z θ f = ∑ t ∈ s, (t.mono z : ℂ) • harmonic t θ f := by
  rw [evalC_sum z θ (s.biUnion Tick.tones), Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [harmonic, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [smul_smul, Tick.mem_tones.mp hi]
  · exact fun _ _ _ _ h => Finset.disjoint_left.mpr fun _ h1 h2 =>
      h ((Tick.mem_tones.mp h1).symm.trans (Tick.mem_tones.mp h2))
  · simpa using h

theorem evalC_degree {n : ℕ} (hf : f.DegreeLE n) :
    evalC z θ f =
      ∑ t ∈ Finset.Iic (⟨n, true⟩ : Tick), (t.mono z : ℂ) • harmonic t θ f :=
  evalC_ticks z θ _ fun i h => hf i (by simpa [Tick.le_iff] using h)

theorem evalC_trunc (t : Tick) (f : Rows R) :
    evalC z θ (trunc t f) =
      ∑ x ∈ Finset.Iic t, (x.mono z : ℂ) • harmonic x θ f := by
  rw [evalC_ticks z θ (Finset.Iic t) (f := trunc t f) (by simp +contextual)]
  refine Finset.sum_congr rfl fun x hx => congrArg _ ?_
  exact harmonic_congr x θ fun i hi =>
    through_trunc _ _ i (hi.trans_le (Finset.mem_Iic.mp hx))

@[simp] theorem evalC_zero : evalC z θ (0 : Rows R) = 0 := by simp [evalC]

theorem evalC_add (hf : Finite f) (hg : Finite g) :
    evalC z θ (f+g) = evalC z θ f + evalC z θ g := by
  obtain ⟨m, hm⟩ := hf.degreeLE
  obtain ⟨n, hn⟩ := hg.degreeLE
  have ha := hm.mono (le_max_left m n)
  have hb := hn.mono (le_max_right m n)
  rw [evalC_through _ _ (ha.add hb), evalC_through _ _ ha, evalC_through _ _ hb]
  simp [smul_add, Finset.sum_add_distrib]

@[simp] theorem evalC_oneAt (i : Tone) (a : R) :
    evalC z θ (oneAt i a) = (i.tick.mono z * i.cis θ) • a := by
  rw [evalC_sum _ _ {i}]
  · simp
  · simp +contextual

theorem evalC_atPt {X : Type*} {f : Rows (X → R)} (hf : Finite f) (x : X) :
    evalC z θ (atPt x f) = evalC z θ f x := by
  obtain ⟨m, hm⟩ := hf.degreeLE
  have hp : DegreeLE (atPt x f) m := fun i hi => congrFun (hm i hi) x
  rw [evalC_through _ _ hm, evalC_through _ _ hp]
  simp [Finset.sum_apply]

theorem evalC_origin (hf : Finite f) :
    evalC 0 θ f = coef 0 f := by
  obtain ⟨n, hn⟩ := hf.degreeLE
  rw [evalC_degree _ _ hn, Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  · rintro ⟨m, b⟩ _ h
    cases m <;> cases b
    · exact (h rfl).elim
    all_goals simp [Tick.mono]

end Add

theorem Reality.star_evalC [CommRing R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
    {f : Rows R} (hf : Reality f) (fin : Finite f) (z : ℝ × ℝ) (θ : ℝ) :
    star (evalC z θ f) = evalC z θ f := by
  obtain ⟨n, hn⟩ := fin.degreeLE
  rw [evalC_degree _ _ hn]
  simp [star_sum, hf.star_harmonic]

section Dual

open DualNumber

variable [CommRing R] [Algebra ℂ R] {f g : Rows R}

/-- Exact finite evaluation, keeping the variation (dual number). -/
def evalD (x θ : ℝ) (f : Rows R) : R[ε] :=
  ⟨evalC (x, 0) θ f, evalC (x, 1) θ f - evalC (x, 0) θ f⟩

variable (x θ : ℝ)

set_option backward.isDefEq.respectTransparency.types false in
theorem evalD_add (hf : Finite f) (hg : Finite g) :
    evalD x θ (f+g) = evalD x θ f + evalD x θ g := by
  ext <;> simp [evalD, evalC_add _ _ hf hg, add_sub_add_comm]

@[simp] theorem evalD_zero : evalD x θ (0 : Rows R) = 0 := by
  ext <;> simp [evalD]

set_option backward.isDefEq.respectTransparency.types false in
theorem evalD_oneAt (i : Tone) (a : R) :
    evalD x θ (oneAt i a) =
      let b := ((x : ℂ)^i.n * i.cis θ) • a
      if i.δ then ⟨0, b⟩ else ⟨b, 0⟩ := by
  cases h : i.δ <;> simp [evalD, Tick.mono, h]

theorem evalD_C (a : R) : evalD x θ (C a) = ⟨a, 0⟩ := by
  simpa using! evalD_oneAt x θ 0 a

set_option backward.isDefEq.respectTransparency.types false in
private theorem evalD_oneAt_mul (i j : Tone) (a b : R) :
    evalD x θ (oneAt i a * oneAt j b) =
      evalD x θ (oneAt i a) * evalD x θ (oneAt j b) := by
  rw [evalD_oneAt, evalD_oneAt]
  by_cases h : i.δ = true ∧ j.δ = true
  · rw [oneAt_mul_eq_zero h.1 h.2, evalD_zero]
    ext <;> simp [h.1, h.2]
  have hm := Tone.mix_joint (i := i) (j := j) (by
    revert h
    cases i.δ <;> cases j.δ <;> decide)
  rw [oneAt_mul hm, evalD_oneAt, hm.cis, ← hm.n, pow_add, mul_mul_mul_comm,
    ← smul_mul_smul_comm]
  cases hi : i.δ <;> cases hj : j.δ
  case true.true => exact (h ⟨hi, hj⟩).elim
  all_goals ext <;> simp [Tone.joint, hi, hj]

theorem evalD_mul (hf : Finite f) (hg : Finite g) :
    evalD x θ (f*g) = evalD x θ f * evalD x θ g := by
  refine hf.induction (fun f => evalD x θ (f*g) = evalD x θ f * evalD x θ g) ?_ ?_
  · intro i a
    let f := oneAt i a
    refine hg.induction (fun g => evalD x θ (f*g) = evalD x θ f * evalD x θ g)
      (fun j b => evalD_oneAt_mul ..) ?_
    intro g h hg hh p q
    have hf := Finite.oneAt i a
    rw [mul_add, evalD_add _ _ (hf.mul hg) (hf.mul hh), evalD_add _ _ hg hh, p, q, mul_add]
  · intro f h hf hh p q
    rw [add_mul, evalD_add _ _ (hf.mul hg) (hh.mul hg), evalD_add _ _ hf hh, p, q, add_mul]

theorem evalC_eq (y : ℝ) (hf : Finite f) :
    evalC (x, y) θ f = (evalD x θ f).fst + (y : ℂ) • (evalD x θ f).snd := by
  refine hf.induction (fun f => evalC (x, y) θ f =
    (evalD x θ f).fst + (y : ℂ) • (evalD x θ f).snd) ?_ ?_
  · intro i a
    rw [evalC_oneAt, evalD_oneAt]
    cases h : i.δ <;> simp [Tick.mono, h, smul_smul]
    congr 1
    ring
  · intro f g hf hg p q
    rw [evalC_add _ _ hf hg, p, q, evalD_add _ _ hf hg]
    simp [smul_add, add_add_add_comm]

theorem evalC_mul_primal (hf : Finite f) (hg : Finite g) :
    evalC (x, 0) θ (f*g) = evalC (x, 0) θ f * evalC (x, 0) θ g :=
  congrArg TrivSqZeroExt.fst (evalD_mul x θ hf hg)

/-- Exact finite evaluation relation. -/
def evalDPoly [Algebra ℚ R] : ER.PolyRel Unit (Rows R) R[ε] where
  rel _ f a := Finite (f ()) ∧ evalD x θ (f ()) = a
  zero _ := ⟨.zero, evalD_zero x θ⟩
  rat q := ⟨.C _, evalD_C x θ (algebraMap ℚ R q)⟩
  add := by
    rintro _ f g _ _ ⟨hf, rfl⟩ ⟨hg, rfl⟩
    exact ⟨hf.add hg, evalD_add _ _ hf hg⟩
  mul := by
    rintro _ _ f g _ _ ⟨hf, rfl⟩ ⟨hg, rfl⟩
    exact ⟨hf.mul hg, evalD_mul _ _ hf hg⟩

end Dual
end Rows

namespace Sheet
open Rows

theorem eval_eq {f : Sheet} (hf : Finite f) (z : ℝ × ℝ) (θ : ℝ) (y : X 4) :
    eval z θ f y = (evalC z θ (atPt y f)).re := by
  rw [evalC_atPt _ _ hf]
  rfl

theorem eval_periodic (f : Sheet) (z : ℝ × ℝ) (y : X 4) :
    Function.Periodic (fun θ => eval z θ f y) (2 * Real.pi) := by
  intro θ
  simpa only [eval] using congrArg (fun g => (g y).re) (evalC_periodic z f θ)

theorem ofReal_eval {f : Sheet} (h : Finite f) (y : X 4)
    (hr : Reality (atPt y f)) (z : ℝ × ℝ) (θ : ℝ) :
    (eval z θ f y : ℂ) = evalC z θ (atPt y f) := by
  rw [eval_eq h, Complex.conj_eq_iff_re.mp (hr.star_evalC (h.atPt y) z θ)]

end Sheet

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

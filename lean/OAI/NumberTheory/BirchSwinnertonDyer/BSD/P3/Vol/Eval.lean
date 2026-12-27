module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Interpolate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMWeight.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Evaluation with exponential type

For a family with moment bounds carried by intervals `[a,b]`,
evaluation at `z` incurs weight shift at most
`max (-a*z.re) (-b*z.re)`, assuming all three parameters are
moderate (so one can always adjoin their log sizes).

For this estimate, replace the series by its atomic interpolation
matching through a degree proportional to the argument size
`(1+‖z‖) max |a| |b|`. The atoms give the correct shift by inspection.
For the remainder we once again have moment bounds, and the zero
low coefficients mean a crude factorial estimate now suffices.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P3.Vol

namespace Formal

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  [Linear ℝ C] [CostLinear ℝ C] [Linear ℂ C] [CostLinear ℂ C]
  {A B : C}

public lemma hasSum_atom (t : ℝ) (f : A ⟶ B) (z : ℂ) :
    HasSum (fun n => z^n • atom t f n) (Complex.exp (-t*z) • f) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine ((NormedSpace.expSeries_div_hasSum_exp _).smul_const f).congr_fun (fun n => ?_)
  rw [atom_apply, ← IsScalarTower.algebraMap_smul ℂ (_ : ℝ) f, smul_smul, mul_comm _ z, mul_pow]
  simp [mul_div_assoc]

public lemma eval_atom (t : ℝ) (f : A ⟶ B) (z : ℂ) :
    eval (atom t f) z = Complex.exp (-t*z) • f :=
  (hasSum_atom ..).tsum_eq

public lemma eval_time (t : ℝ) (A : C) (z : ℂ) :
    eval (time A t) z = Complex.exp (-t*z) • 𝟙 A :=
  eval_atom ..

private lemma hasSum_interpolate (a b : ℝ) (d : ℕ) (f : Series A B) (z : ℂ) :
    HasSum (fun k => z^k • interpolate a b d f k)
      (∑ j, Complex.exp (-chebNode a b d j * z) • moment f (chebDual a b d j)) := by
  simp_rw [interpolate, sum_apply, Finset.smul_sum]
  exact hasSum_sum (fun _ _ => hasSum_atom ..)

end Formal

/-- Exponential type shift at `z` for support interval `[a,b]`. -/
@[expose] public def typeShift (a b : ℝ) (z : ℂ) :=
  max (-a*z.re) (-b*z.re)

public lemma le_typeShift {a b t : ℝ} (ht : t ∈ Set.Icc a b) (z : ℂ) :
    -t*z.re ≤ typeShift a b z := by
  rcases le_total 0 z.re with h | h
  · exact (mul_le_mul_of_nonneg_right (neg_le_neg ht.1) h).trans (le_max_left ..)
  · exact (mul_le_mul_of_nonpos_right (neg_le_neg ht.2) h).trans (le_max_right ..)

public lemma typeShift_of_nonneg {a b : ℝ} (hab : a ≤ b) {z : ℂ} (hz : 0 ≤ z.re) :
    typeShift a b z = -a*z.re :=
  max_eq_left (mul_le_mul_of_nonneg_right (neg_le_neg hab) hz)

public lemma typeShift_of_nonpos {a b : ℝ} (hab : a ≤ b) {z : ℂ} (hz : z.re ≤ 0) :
    typeShift a b z = -b*z.re :=
  max_eq_right (mul_le_mul_of_nonpos_right (neg_le_neg hab) hz)

/-- The shift inequality, given a majorant on the closed interval. -/
public lemma typeShift_le {a b r : ℝ} (hab : a ≤ b) {z : ℂ}
    (h : ∀ t ∈ Set.Icc a b, -t*z.re ≤ r) :
    typeShift a b z ≤ r :=
  max_le (h a ⟨le_rfl, hab⟩) (h b ⟨hab, le_rfl⟩)

namespace PMWeight

private def size (a b : ℝ) (z : ℂ) := (1+‖z‖) * max |a| |b|

private lemma neg_size_le (a b : ℝ) (z : ℂ) :
    -size a b z ≤ typeShift a b z := by
  rw [size, mul_comm]
  refine le_trans ?_ (le_max_left ..)
  rw [neg_mul, neg_le_neg_iff]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (le_max_left ..)
    ((Complex.abs_re_le_norm z).trans (le_add_of_nonneg_left zero_le_one))
    (by positivity) (by positivity)

private def degree (a b : ℝ) (z : ℂ) := ⌈(Real.exp 2 + 1) * size a b z⌉₊

variable {I : Type*} {C : I → Type*} [∀ i, Category (C i)] [∀ i, Preadditive (C i)]
  [∀ i, CostCat (C i)] [∀ i, Linear ℝ (C i)] [∀ i, CostLinear ℝ (C i)]
  {A B : ∀ i, C i}
  {u a b w : I → ℝ} {F : ∀ i, Series (A i) (B i)}
  {z : I → ℂ}

private lemma dual (hf : PMWeight u a b w F)
    {d : I → ℕ} (hd : Moderate u (fun i => d i)) :
    Weight (fun j : Σ i, Fin (d i + 1) => u j.1) (fun j => w j.1)
      (fun j => moment (F j.1) (chebDual (a j.1) (b j.1) (d j.1) j.2)) :=
  let r : (Σ i, Fin (d i + 1)) → I := Sigma.fst
  (hf.reindex r).test_chebDual (n := fun j => d j.1) Sigma.snd (hd.comp r)

private lemma interpolate (hf : PMWeight u a b w F) (hab : ∀ i, a i ≤ b i)
    {d : I → ℕ} (hd : Moderate u (fun i => d i)) :
    PMWeight u a b w (fun i => Formal.interpolate (a i) (b i) (d i) (F i)) := by
  refine PMWeight.sum (by simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]; growth_bound)
    ((PMWeight.atom _ ?_).relax (fun j => (chebNode_mem (hab j.1) j.2).1)
      (fun j => (chebNode_mem (hab j.1) j.2).2))
  exact hf.dual hd

variable [∀ i, Linear ℂ (C i)] [∀ i, CostLinear ℂ (C i)]

private lemma eval_interpolate_sum (hf : PMWeight u a b w F) (hab : ∀ i, a i ≤ b i)
    (z : I → ℂ) {d : I → ℕ} (hd : Moderate u (fun i => d i)) :
    Weight u (fun i => typeShift (a i) (b i) (z i) + w i)
      (fun i => ∑ j, Complex.exp (-chebNode (a i) (b i) (d i) j * z i) •
        moment (F i) (chebDual (a i) (b i) (d i) j)) := by
  refine ScaledWeight.sum ?_ ((hf.dual hd).smul ?_)
  · simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]; growth_bound
  · intro j
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.mul_re]
    simpa using le_typeShift (chebNode_mem (hab j.1) j.2) (z j.1)

private lemma coeff_high (hf : PMWeight u a b w F)
    {k : I → ℕ} (hk : Moderate u (fun i => k i))
    (hk' : ∀ i, degree (a i) (b i) (z i) < k i) :
    Weight u (fun i => (typeShift (a i) (b i) (z i) + w i) - k i)
      (fun i => z i ^ k i • F i (k i)) := by
  refine ((hf.coeff_decay hk (fun i => 2 + ell ‖z i‖)).smul
    (b := fun i => k i * ell ‖z i‖) ?_).of_le ?_
  · intro i
    rw [norm_pow, Real.exp_nat_mul, exp_ell, abs_norm]
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  · intro i
    rw [Real.exp_add, exp_ell, abs_norm, mul_assoc (Real.exp 2)]
    change _ + (Real.exp 2 * size (a i) (b i) (z i) - _ + _) ≤ _
    have h : (Real.exp 2 + 1) * size (a i) (b i) (z i) ≤ (k i : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (hk' i).le)
    linarith only [h, neg_size_le (a i) (b i) (z i)]

private lemma remainder (hf : PMWeight u a b w F)
    (hh : ∀ i k, k ≤ degree (a i) (b i) (z i) → F i k = 0) :
    Weight (Grading.nat u).param
      ((Grading.nat u).decay (fun i => typeShift (a i) (b i) (z i) + w i))
      (fun j => z j.1 ^ j.2 • F j.1 j.2) := by
  let q (j : Σ _ : I, ℕ) := j.2 ≤ degree (a j.1) (b j.1) (z j.1)
  change Weight (fun j : Σ _ : I, ℕ => |u j.1| + ell j.2)
    (fun j => (typeShift (a j.1) (b j.1) (z j.1) + w j.1) - j.2) _
  refine ScaledWeight.cases q ?_ ?_
  · refine ScaledWeight.zero.congr fun j => ?_
    rw [hh _ _ j.2, smul_zero]
  · exact ((hf.reindex (fun j : {x // ¬ q x} => j.1.1)).mono
      (v := fun j => |u j.1.1| + ell j.1.2) (by growth_bound)).coeff_high
        (z := fun j => z j.1.1) (k := fun j => j.1.2) (by growth_bound) (fun j => lt_of_not_ge j.2)

private lemma eval_of_le (hf : PMWeight u a b w F) (hab : ∀ i, a i ≤ b i)
    (ha : Moderate u a) (hb : Moderate u b)
    (hz : Moderate u (fun i => ‖z i‖)) :
    Weight u (fun i => typeShift (a i) (b i) (z i) + w i)
      (fun i => Formal.eval (F i) (z i)) := by
  let d (i : I) := degree (a i) (b i) (z i)
  have hd : Moderate u (fun i => d i) := by
    have h : Moderate u (fun i => (Real.exp 2 + 1) * size (a i) (b i) (z i) + 1) := by
      unfold size; growth_bound
    refine h.of_le' fun i => ?_
    rw [Nat.abs_cast]
    exact (Nat.ceil_lt_add_one (by unfold size; positivity)).le
  let g (i : I) := Formal.interpolate (a i) (b i) (d i) (F i)
  have hg : PMWeight u a b w g := hf.interpolate hab hd
  have hr := (hf.sub hg).remainder (z := z) (fun i k hk => sub_eq_zero.mpr
    ((hf.carried i).interpolate (d i) k hk))
  let R (i : I) (k : ℕ) := z i ^ k • (F i - g i) k
  refine ((Weight.tsum (F := R) (Grading.nat u) hr).add (hf.eval_interpolate_sum hab z hd)).congr
    (fun i => ?_)
  symm
  refine (((Weight.summable (F := R) (Grading.nat u) hr i).hasSum.add
    (Formal.hasSum_interpolate (a i) (b i) (d i) (F i) (z i))).congr_fun ?_).tsum_eq
  intro k
  change z i ^ k • F i k = z i ^ k • (F i k - g i k) + z i ^ k • g i k
  rw [smul_sub, sub_add_cancel]

/-- Evaluation estimate given a majorant on the real support. -/
public lemma eval_le (hf : PMWeight u a b w F)
    (ha : Moderate u a) (hb : Moderate u b)
    (hz : Moderate u (fun i => ‖z i‖)) {v : I → ℝ}
    (h : ∀ i t, t ∈ Set.Icc (a i) (b i) → -t*(z i).re + w i ≤ v i) :
    Weight u v (fun i => Formal.eval (F i) (z i)) := by
  refine ScaledWeight.cases (fun i => a i ≤ b i) ?_ ?_
  · let r : {i // a i ≤ b i} → I := Subtype.val
    refine ((hf.reindex r).eval_of_le (fun i => i.2) (ha.comp r) (hb.comp r)
      (z := fun i => z (r i)) (hz.comp r)).of_le (fun i => ?_)
    rw [← le_sub_iff_add_le]
    exact typeShift_le i.2 (fun _ ht => le_sub_iff_add_le.mpr (h _ _ ht))
  · refine ScaledWeight.zero.congr fun i => ?_
    rw [hf.eq_zero _ (lt_of_not_ge i.2)]
    simp [Formal.eval]

/-- Moment bounds give evaluation bounds with the exponential type shift. -/
public lemma eval (hf : PMWeight u a b w F)
    (ha : Moderate u a) (hb : Moderate u b)
    (hz : Moderate u (fun i => ‖z i‖)) :
    Weight u (fun i => typeShift (a i) (b i) (z i) + w i)
      (fun i => Formal.eval (F i) (z i)) :=
  hf.eval_le ha hb hz fun _ _ ht => add_le_add_left (le_typeShift ht _) _

end PMWeight
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer

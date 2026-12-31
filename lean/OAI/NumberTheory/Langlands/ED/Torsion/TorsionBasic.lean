module

public import OAI.NumberTheory.Langlands.ED.Torsion
public import OAI.NumberTheory.Langlands.ED.Division.DivisionBasic
public import OAI.NumberTheory.Langlands.ED.Width.WidthBasic

/-! # Torsion functional calculus -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Torsion

open Division
open scoped Matrix

variable [Division] [TorsionData]
variable {d e : Type} [Fintype d] [Fintype e] {W V : Width d} {u v : (d → P) → K0}

@[simp] lemma arEval_castArrow {W' V' : Width d} (h : W = W') (h' : V = V')
    (f : Arrow W V) : arEval (castArrow h h' f) = arEval f := by subst_vars; rfl

/-- Evaluation of a width-tagged section. -/
def secEval (s : Sec d) : (d → P) → K0 := arEval s.arr

variable [TorsionLaws]

@[simp] lemma secEval_symbol (f : Arrow W V) : secEval (symbol f) = arEval f := by
  change arEval (castArrow (add_neg_cancel W) rfl (tensor f (Division.id (-W)))) = _
  rw [arEval_castArrow, TorsionLaws.eval_tensor, TorsionLaws.eval_id, mul_one]

@[simp] lemma secEval_one : secEval (1 : Sec d) = 1 := TorsionLaws.eval_id 0

@[simp] lemma secEval_mul (s t : Sec d) :
    secEval (s * t) = secEval s * secEval t := by
  change arEval (castArrow (zero_add _) rfl (tensor s.arr t.arr)) = _
  rw [arEval_castArrow, TorsionLaws.eval_tensor]
  rfl

lemma secEval_changeVars (s : Sec d) (T : Matrix d e GaussRat) (x) :
    secEval (changeVars T s) x = secEval s (T *ᵥ x) := by
  rw [changeVars, secEval_symbol, TorsionLaws.eval_pull]; rfl

lemma sec_ext {s t : Sec d} (hw : s.width = t.width) (he : secEval s = secEval t) : s = t := by
  rcases s with ⟨W, f⟩; rcases t with ⟨V, g⟩
  change W = V at hw
  subst hw
  have e := TorsionLaws.injective _ _ he
  congr

lemma arEval_mem (f : Arrow W V) : arEval f ∈ gamma (V - W) := by
  rw [sub_eq_add_neg]
  exact ⟨(symbol f).arr, secEval_symbol f⟩

lemma gamma_eq_range (W V : Width d) :
    gamma (V - W) = LinearMap.range (arEval (W := W) (V := V)) := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    refine ⟨castArrow (zero_add _) (sub_add_cancel ..) (tensor f (Division.id W)), ?_⟩
    rw [arEval_castArrow, TorsionLaws.eval_tensor, TorsionLaws.eval_id, mul_one]
  · rintro _ ⟨f, rfl⟩
    exact arEval_mem f

lemma gamma_one : (1 : (d → P) → K0) ∈ gamma 0 :=
  ⟨_, TorsionLaws.eval_id _⟩

lemma gamma_mul (hu : u ∈ gamma W) (hv : v ∈ gamma V) : u * v ∈ gamma (W + V) := by
  obtain ⟨f, rfl⟩ := hu
  obtain ⟨g, rfl⟩ := hv
  simpa only [TorsionLaws.eval_tensor, add_zero, sub_zero] using arEval_mem (tensor f g)

lemma gamma_pull (hu : u ∈ gamma W) (T : Matrix d e GaussRat) :
    (fun x => u (T *ᵥ x)) ∈ gamma (W.pull T) := by
  obtain ⟨f, rfl⟩ := hu
  simpa only [← funext (TorsionLaws.eval_pull T f), Width.zero_pull, sub_zero]
    using arEval_mem (Division.pull T f)

lemma gamma_box (hu : u ∈ gamma W) {V : Width e} {v} (hv : v ∈ gamma V) :
    (fun x => u (x ∘ Sum.inl) * v (x ∘ Sum.inr)) ∈ gamma (W.sum V) := by
  obtain ⟨f, rfl⟩ := hu
  obtain ⟨g, rfl⟩ := hv
  simpa only [← funext (TorsionLaws.eval_box f g), Width.sum_zero_zero, sub_zero]
    using arEval_mem (box f g)

/-- Künneth induction on evaluated sections. -/
lemma gamma_box_induction [Laws] {V : Width e} {w} (hw : w ∈ gamma (W.sum V))
    {motive : ((d ⊕ e → P) → K0) → Prop}
    (box : ∀ u ∈ gamma W, ∀ v ∈ gamma V,
      motive (fun x => u (x ∘ Sum.inl) * v (x ∘ Sum.inr)))
    (add : ∀ a b, motive a → motive b → motive (a + b)) :
    motive w := by
  replace hw : w ∈ gamma (W.sum V - (0 : Width d).sum (0 : Width e)) := by simpa
  rw [gamma_eq_range] at hw
  obtain ⟨f, rfl⟩ := hw
  induction f using box_induction with
  | box f g =>
    rw [funext (TorsionLaws.eval_box f g)]
    exact box _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
  | add _ _ h h' => rw [map_add]; exact add _ _ h h'

variable {r s : ℚ} {f g : P → K0}

lemma unary_one : (1 : P → K0) ∈ unary 0 := by
  rw [mem_unary, zero_smul]
  exact gamma_one

lemma unary_mul (hf : f ∈ unary r) (hg : g ∈ unary s) :
    f * g ∈ unary (r + s) := by
  rw [mem_unary] at *
  rw [add_smul]
  exact gamma_mul hf hg

lemma gamma_of_unary (hf : f ∈ unary r) (p : d → P) :
    (fun x => f (p ⬝ᵥ x)) ∈ gamma (r • Width.sq p) := by
  rw [mem_unary] at hf
  have h := gamma_pull hf (Matrix.of fun _ => p)
  rw [Width.smul_pull, show Width.pull (1 : Width Unit) (Matrix.of fun _ => p) =
    Width.sq p from Width.ext (by simp [Width.pull_val, Matrix.mul_apply])] at h
  exact h

lemma unary_scale (hf : f ∈ unary r) (m : ℚ) :
    (fun x => f (m * x)) ∈ unary (m ^ 2 * r) := by
  have h := gamma_of_unary hf (fun _ : Unit => m)
  have hw : Width.sq (fun _ : Unit => (m : P)) = (m ^ 2) • 1 := by
    refine Width.ext (fun ⟨⟩ ⟨⟩ => ?_)
    change star (m : P) * m = m ^ 2 • (1 : P)
    simp [sq, Rat.smul_def]
  rw [hw, smul_smul, mul_comm] at h
  simpa [mem_unary, dotProduct] using h

lemma unary_scale_iff {m : ℚ} (hm : m ≠ 0) :
    (fun x => f (m * x)) ∈ unary (m ^ 2 * r) ↔ f ∈ unary r := by
  refine ⟨fun h => ?_, fun h => unary_scale h m⟩
  simpa [hm] using unary_scale h m⁻¹

lemma unary_theta : thetaFn ∈ unary 1 := by
  simpa using TorsionLaws.tower 1 TorsionLaws.theta_mem

lemma unary_thetaX : thetaX ∈ unary 2 := by
  simpa using TorsionLaws.tower 2 TorsionLaws.thetaX_mem

lemma gamma_theta (p : d → P) :
    (fun x => thetaFn (p ⬝ᵥ x)) ∈ gamma (Width.sq p) := by
  simpa using gamma_of_unary unary_theta p

lemma gamma_thetaX (p : d → P) :
    (fun x => thetaX (p ⬝ᵥ x)) ∈ gamma ((2 : ℚ) • Width.sq p) :=
  gamma_of_unary unary_thetaX p

/-- Unary membership iff represented at a finite level. -/
lemma unary_iff :
    f ∈ unary r ↔ ∃ (m : ℕ), 0 < m ∧ ∃ n : ℤ, (m : ℚ) ^ 2 * r = n ∧
      (fun x => f (m * x)) ∈ sectionSpace n := by
  constructor
  · intro hf
    have e : (r.den : ℚ) ^ 2 * r = ((r.den * r.num : ℤ) : ℚ) := by
      rw [sq, mul_assoc, Rat.den_mul_eq_num]
      simp
    have h := unary_scale hf r.den
    rw [e] at h
    obtain ⟨m, hm, hm'⟩ := TorsionLaws.descend h
    refine ⟨r.den * m, mul_pos r.den_pos hm, (m : ℤ) ^ 2 * (r.den * r.num), ?_, ?_⟩
    · rw [mul_comm r.den, Nat.cast_mul, mul_pow, mul_assoc, e]
      simp
    · simpa [mul_assoc] using hm'
  · rintro ⟨m, hm, n, e, h⟩
    apply (unary_scale_iff (m := m) (by positivity)).mp
    rw [e]
    simpa using TorsionLaws.tower n h

end OAI.NumberTheory.Langlands.ED.Torsion

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Face
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Letter

/-!
# Pixel: observables at higher levels

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {l m : LieQuotient K} {α : TimeGroup K → ℝ}

lemma Letter.mono (h : Letter l α) (e : l ≤ m) : Letter m α := by
  obtain ⟨C,h⟩ := h
  let φ := LieQuotient.projOfLE e
  let f : LieAlg m.G →L[ℝ] LieAlg l.G :=
    ⟨(LieAlg.map φ).toLinearMap, LieAlg.continuous_map φ⟩
  let a := 1 + ‖f‖
  have c : 0 ≤ C := zero_le_one.trans h.one_le
  have ha : 1 ≤ a := le_add_of_nonneg_right (norm_nonneg _)
  have ca : C ≤ C*a := le_mul_of_one_le_right c ha
  refine ⟨C*a,h.one_le.trans ca,h.continuous,
    fun x => (h.bound x).trans (by gcongr), ?_⟩
  intro x y X hx
  have e' (k : K) (p : m.proj k = LieAlg.exp X) :
      l.proj k = LieAlg.exp (f X) := by
    change _ = LieAlg.exp (LieAlg.map φ X)
    rw [LieAlg.exp_map, ← p]
    exact (LieQuotient.projOfLE_proj ..).symm
  refine (h.lip x y (f X) (hx.imp (e' _) (e' _))).trans ?_
  rw [mul_right_comm C a, mul_assoc _ a]
  rw [mul_add a]
  gcongr
  · exact le_mul_of_one_le_left (abs_nonneg _) ha
  · exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

lemma Letter.fiber (h : Letter l α) {x y}
    (e : TimeGroup.map l.proj x = TimeGroup.map l.proj y) : α x = α y := by
  obtain ⟨_,h⟩ := h
  have e₁ : x.1 = y.1 := (congrArg Prod.fst e :)
  have e₂ : l.proj x.2 = l.proj y.2 := (congrArg Prod.snd e :)
  have := h.lip x y 0 (Or.inl (by simp [e₂]))
  simpa [e₁, sub_eq_zero] using this

lemma cuff_lip (x y) : |cuff x - cuff y| ≤ 5*|x-y| := by
  have z : 0 ≤ 5*|x-y| := by positivity
  refine (abs_min_sub_min_le_max ..).trans (max_le (by simp) ?_)
  refine (abs_max_sub_max_le_max ..).trans (max_le (by simp) ?_)
  rw [← mul_sub, abs_mul, sub_sub_sub_cancel_left, abs_sub_comm |y|]
  norm_num
  exact abs_abs_sub_abs_le_abs_sub ..

def tint (o : Option ℝ) (α : TimeGroup K → ℝ) : TimeGroup K → ℝ :=
  match o with
  | none => α
  | some t => cuffed t α

lemma continuous_tint (h : Continuous α) (o) : Continuous (tint o α) := by
  cases o; exact h; exact continuous_cuffed h _

private lemma chip {x C A : ℝ} (hx : 0 ≤ x) (h : exp x ≤ A) :
    exp (C*x) ≤ A ^ ⌈C⌉₊ := by
  calc
    _ ≤ exp (⌈C⌉₊ * x) := by gcongr; exact Nat.le_ceil _
    _ = _ := exp_nat_mul _ _
    _ ≤ _ := by gcongr

def capObs (C A : ℝ) := 6 * (C * A ^ ⌈C⌉₊)

lemma Readable.tint_rate {C A} (h : Readable l C α)
    (o) (x y) (X) (step : StepBy l x y X)
    (a : exp |x.1.toAdd| ≤ A) (b : exp |y.1.toAdd| ≤ A) :
    |tint o α x - tint o α y| ≤ capObs C A * (|x.1.toAdd - y.1.toAdd| + ‖X‖) := by
  let d := |x.1.toAdd - y.1.toAdd| + ‖X‖
  let z := C * A ^ ⌈C⌉₊
  have c := zero_le_one.trans h.one_le
  have nn := (exp_pos _).le.trans a
  have pd : 0 ≤ d := by unfold d; positivity
  have pz : 0 ≤ z := by unfold z; positivity
  have lr : |α x - α y| ≤ z * d := by
    apply (h.lip _ _ _ step).trans
    unfold z d
    gcongr
    apply chip (by positivity)
    rcases le_total |x.1.toAdd| |y.1.toAdd| with e | e
    · rwa [max_eq_right e]
    · rwa [max_eq_left e]
  have byy : |α y| ≤ z := (h.bound y).trans (mul_le_mul_of_nonneg_left
    (chip (by positivity) b) c)
  change _ ≤ 6*z*d
  cases o with
  | none => exact lr.trans (mul_le_mul_of_nonneg_right (by linarith) pd)
  | some t =>
    have le : |cuff (x.1.toAdd - t) - cuff (y.1.toAdd - t)| ≤ 5*d := by
      apply (cuff_lip ..).trans
      rw [sub_sub_sub_cancel_right]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)
    apply (pair_prod ..).trans
    rw [abs_of_nonneg (cuff_nonneg _)]
    calc
      _ ≤ 1 * (z*d) + (5*d) * z := add_le_add
        (mul_le_mul (cuff_le_one _) lr (abs_nonneg _) zero_le_one)
        (mul_le_mul le byy (abs_nonneg _) (by positivity))
      _ = _ := by ring


end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

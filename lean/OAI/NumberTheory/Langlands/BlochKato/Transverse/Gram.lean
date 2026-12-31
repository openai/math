module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Link
public import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# The cross-frame Gram expression
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open scoped RealInnerProductSpace

variable {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E] [CutOK E]
variable {W T K J : Type} [Fintype W] [Fintype T] [Fintype K] [Fintype J]

def echoGram (a : J → Curve m) (h : Curve m) (f : J → Score2 E) (y : Score2 E) :=
  (∑ j, ∑ k, ⟪a j, a k⟫ * (f j).pair (f k)) +
  2 * (∑ j, ⟪a j, h⟫ * (f j).pair y) +
  ‖h‖ ^ 2 * y.pair y

omit [CutOK E] in
lemma echoGram_eval (μ : W → ℝ) (a : J → Curve m) (h : Curve m)
    (f : J → Score2 E) (y : Score2 E) (x : J → W → ℝ) (z : W → ℝ)
    (self : ∀ j k, (f j).pair (f k) = ∑ i, μ i * (x j i * x k i))
    (echo : ∀ j, ⟪a j, h⟫ ≠ 0 → (f j).pair y = ∑ i, μ i * (x j i * z i))
    (yy : y.pair y = ∑ i, μ i * (z i * z i)) :
    echoGram a h f y = bill μ (fun i => mixSlots a x i + z i • h) := by
  have e (j) : ⟪a j, h⟫ * (f j).pair y = ⟪a j,h⟫ * ∑ i, μ i * (x j i * z i) := by
    by_cases w : ⟪a j,h⟫ = 0
    · simp [w]
    rw [echo j w]
  simp only [echoGram, self, e, yy, Finset.mul_sum]
  conv_lhs =>
    lhs
    lhs; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs =>
    lhs
    congr
    · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  unfold bill
  apply Finset.sum_congr rfl; intro i _
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← real_inner_self_eq_norm_sq (mixSlots a x i)]
  simp only [mixSlots, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      rw [real_inner_comm (a j) (a k)]
      ring
    · apply Finset.sum_congr rfl; intro j _
      ring
  · ring

@[fun_prop]
lemma continuous_echoGram {X : Type*} [TopologicalSpace X] (a : J → Curve m) (h : Curve m)
    {f : X → J → Score2 E} {y : X → Score2 E}
    (hf : Continuous f) (hy : Continuous y) :
    Continuous (fun x => echoGram a h (f x) (y x)) := by
  simp only [echoGram, ← Score2.pairing_eq, pairing]
  fun_prop

omit [Fintype K] in
lemma Linked.echo {B : CellFrame E W} {C : CellFrame E T} {w : W → K} {t : T → K} {μ}
    (l : Linked B C w t μ) (a : J → Curve m) (h : Curve m)
    (x : J → W → ℝ) (z : T → ℝ)
    (match' : ∀ j, ⟪a j, h⟫ ≠ 0 → ∃ y : T → ℝ, B.point (x j) = C.point y ∧
      ∀ i i', w i = t i' → x j i = y i') :
    echoGram a h (fun j => B.point (x j)) (C.point z) =
      bill μ (fun p => mixSlots a x p.1 + z p.2 • h) := by
  refine echoGram_eval μ a h _ _ (fun j p => x j p.1) (fun p => z p.2) ?_ ?_ ?_
  · intro j k
    rw [CellFrame.pair_point, ← l.west (fun i => x j i * x k i)]
  · intro j hj
    obtain ⟨y,e,m⟩ := match' j hj
    rw [e, CellFrame.pair_point, ← l.east (fun i => y i * z i)]
    apply Finset.sum_congr rfl; intro p _
    by_cases k : μ p = 0
    · simp [k]
    rw [m _ _ (l.eq p k)]
  · rw [CellFrame.pair_point, ← l.east (fun i => z i * z i)]

def pick (s : m.Index) : Curve m := Curve.valueEquiv.symm (Pi.single s 1)

lemma inner_pick (s) (h : Curve m) : ⟪pick s, h⟫ = h.curv s := by
  rw [real_inner_comm, ← Curve.pair_eq_inner]
  simp [pick, Curve.pair, Pi.single_apply]

def script (a : J → Curve m) : m.Index ⊕ J → Curve m :=
  Sum.elim pick (-a)

omit [Fintype W] in
lemma mix_script (a : J → Curve m) (y : W → Curve m) (x : J → W → ℝ) (i) :
    mixSlots (script a) (Sum.elim (viewRay y) x) i = y i - mixSlots a x i := by
  rw [mixSlots, Fintype.sum_sum_type]
  simp only [script, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, smul_neg,
    Finset.sum_neg_distrib, sub_eq_add_neg, mixSlots]
  congr 1
  apply Curve.valueEquiv.injective
  ext s
  rw [map_sum, Finset.sum_apply]
  simp [viewRay, pick, Pi.single_apply]

end OAI.NumberTheory.Langlands.BlochKato.Transverse

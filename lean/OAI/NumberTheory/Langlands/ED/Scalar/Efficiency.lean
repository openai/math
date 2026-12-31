module

public import OAI.NumberTheory.Langlands.ED.Scalar.Ambient

/-!
# Efficient approximation in height space

Doubling-and-averaging preserves the vector and halves its norm defect. Cf.
Paper 2, density argument and uses in reverse heights.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Scalar

open ArithmeticIntersections
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable {R : Arith} {s : Scalar R} (hs : s.Valid)
variable {d e : Type} [Fintype d] [Fintype e]

include hs

omit [Division.Laws] in
theorem Horizontal.gram_subst {A : Diagram d R.B} (ha : s.Horizontal A)
    (L : Matrix e d GaussRat) (x y : e → ℂ) :
    gram (A.subst L) x y = gram A (rowAct L x) (rowAct L y) :=
  (ha.subst hs L).gram_compare hs ha (.subst (fun _ _ => Set.mem_univ _)) x y

namespace IsHeight

variable {E : Space R} (k : s.IsHeight E)
include k

private theorem halve {A : Diagram Unit R.B} (ha : s.Horizontal A) :
    ∃ B : Diagram Unit R.B, s.Horizontal B ∧ E.vec B 1 = E.vec A 1 ∧
      gram B 1 1 = (gram A 1 1 + (‖E.vec A 1‖ ^ 2 : ℝ)) / 2 := by
  have h := ha.cross hs ha
  have hx := ha.product_cross hs ha
  let x : Unit ⊕ Unit → GaussRat := fun _ => 1 / 2
  have hv : GaussRat.toComplex ∘ x = (1 / 2 : ℂ) • (leftRow 1 + rightRow 1) := by
    ext (_ | _) <;> simp [leftRow, rightRow, x, map_ofNat]
  refine ⟨_, h.subst hs (row x), ?_, ?_⟩
  · apply ext_inner_left ℂ
    intro y
    refine closure_minimal ?_ (isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) (k.dense y)
    rintro _ ⟨C,hc,rfl⟩
    change ⟪_, _⟫_ℂ = _
    rw [id_eq, k.inner_vec (h.subst hs (row x)) hc, k.inner_vec ha hc, h.pair_row hs hc, hv,
      h.pair_smul hs hc, ha.pair_sum hs ha hx hc]
    ring
  · rw [h.gram_subst hs, rowAct_row, hv, h.gram_smul_left hs, h.gram_smul_right hs,
      ha.gram_plus hs, ← k.inner_vec ha ha]
    rw [map_div₀, map_one, map_ofNat, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    ring!

theorem refine_unary {A : Diagram Unit R.B} (ha : s.Horizontal A) {ε : ℝ} (he : 0 < ε) :
    ∃ B : Diagram Unit R.B, s.Horizontal B ∧ E.vec B 1 = E.vec A 1 ∧
      (gram B 1 1).re - ‖E.vec A 1‖ ^ 2 < ε := by
  have h (n : ℕ) :
      ∃ B : Diagram Unit R.B, s.Horizontal B ∧ E.vec B 1 = E.vec A 1 ∧
        (gram B 1 1).re - ‖E.vec A 1‖ ^ 2 = ((gram A 1 1).re - ‖E.vec A 1‖ ^ 2) / 2 ^ n := by
    induction n with
    | zero => exact ⟨_, ha, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨B, hb, b, e⟩ := ih
      obtain ⟨C, hc, c, j⟩ := halve hs k hb
      refine ⟨C, hc, c.trans b, ?_⟩
      rw [pow_succ _ n, ← div_div, ← e, j, b]
      simp [-Complex.ofReal_pow]
      ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (((gram A 1 1).re - ‖E.vec A 1‖ ^ 2) / ε)
    (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨B, hb, b, e⟩ := h n
  refine ⟨_, hb, b, ?_⟩
  rwa [e, div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ he]

theorem efficient (v : E.H) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Diagram Unit R.B, s.Horizontal A ∧
      (gram A 1 1).re + ‖v‖ ^ 2 - 2 * ⟪v, E.vec A 1⟫_ℝ < ε := by
  obtain ⟨_, ⟨A, ha, rfl⟩, h⟩ := Metric.mem_closure_iff.mp (k.dense v)
    (Real.sqrt (ε / 2)) (by positivity)
  obtain ⟨B, hb, b, e⟩ := refine_unary hs k ha (half_pos he)
  refine ⟨_, hb, ?_⟩
  rw [b]
  have g : dist v (E.vec A 1) ^ 2 < ε / 2 := by
    simpa only [Real.sq_sqrt (half_pos he).le] using
      pow_lt_pow_left₀ h dist_nonneg (by decide : 2 ≠ 0)
  rw [dist_eq_norm, norm_sub_sq_real] at g
  linarith

end IsHeight

variable [R.Coherent]

namespace Valid

theorem refine_unary {A : Diagram Unit R.B} (ha : s.Horizontal A) {ε : ℝ} (he : 0 < ε) :
    ∃ B : Diagram Unit R.B, s.Horizontal B ∧ s.vec B 1 = s.vec A 1 ∧
      (gram B 1 1).re - ‖s.vec A 1‖ ^ 2 < ε :=
  hs.isHeight.refine_unary hs ha he

theorem efficient (v : s.H) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Diagram Unit R.B, s.Horizontal A ∧
      (gram A 1 1).re + ‖v‖ ^ 2 - 2 * ⟪v, s.vec A 1⟫_ℝ < ε :=
  hs.isHeight.efficient hs v he

variable [DecidableEq d]

/-- Combine any finite list of unary marks into a family with the same diagonal
Gram entries and height vectors. -/
theorem combine (A : d → Diagram Unit R.B) (ha : ∀ i, s.Horizontal (A i)) :
    ∃ B : Diagram d R.B, s.Horizontal B ∧ ∀ i,
      s.vec B (Pi.single i 1) = s.vec (A i) 1 ∧
      gram B (Pi.single i 1) (Pi.single i 1) = gram (A i) 1 1 := by
  suffices ∀ t : Finset d, ∃ B : Diagram d R.B, s.Horizontal B ∧ ∀ i ∈ t,
      s.vec B (Pi.single i 1) = s.vec (A i) 1 ∧
      gram B (Pi.single i 1) (Pi.single i 1) = gram (A i) 1 1 by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction with
  | empty =>
    obtain ⟨A', ha', _⟩ := hs.efficient 0 one_pos
    exact ⟨_, ha'.subst hs 0, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨B, hb, b⟩ := ih
    let f : d → d ⊕ Unit := fun j => if j = i then .inr () else .inl j
    have h := hb.cross hs (ha i)
    have hx := hb.product_cross hs (ha i)
    refine ⟨_, h.subst hs (markMatrix f), ?_⟩
    intro j hj
    have he : rowAct (markMatrix f) (Pi.single j 1) = Pi.single (f j) 1 := by
      ext k
      simp [rowAct_apply, markMatrix_apply, eq_comm, Pi.single_apply]
    rw [h.vec_subst hs, h.gram_subst hs, he]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have hk : (Pi.single (f j) 1 : _ → ℂ) = rightRow 1 := by
        ext (_ | _) <;> simp [rightRow, f]
      rw [hk]
      exact ⟨hb.vec_right hs (ha j) hx _, hb.gram_right hs (ha j) hx _ _⟩
    · have hk : (Pi.single (f j) 1 : _ → ℂ) = leftRow (Pi.single j 1) := by
        have : j ≠ i := by rintro rfl; contradiction
        ext (_ | _) <;> simp [leftRow, f, this, Pi.single_apply]
      rw [hk, hb.vec_left hs (ha i) hx, hb.gram_left hs (ha i) hx]
      exact b j hj

theorem efficient_list (v : d → s.H) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Diagram d R.B, s.Horizontal A ∧ ∀ i,
      (gram A (Pi.single i 1) (Pi.single i 1)).re +
        ‖v i‖ ^ 2 - 2 * ⟪v i, s.vec A (Pi.single i 1)⟫_ℝ < ε := by
  choose A ha a using fun i => hs.efficient (v i) he
  obtain ⟨B, hb, b⟩ := hs.combine A ha
  exact ⟨B, hb, fun i => by rw [(b i).1, (b i).2]; exact a i⟩

end Valid
end OAI.NumberTheory.Langlands.ED.Scalar

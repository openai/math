module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Diagonalize
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-!
# Rank-one decomposition of graded Hermitian forms

In particular `HMat.Width.exists_sum_steps`: decompose an allowed positive
semidefinite width into a sum of steps, preserving support.
-/

public section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.HMat

section

variable {ι C : Type} {A : HMat ι} {s : Finset ι}

lemma Graded.exists_sum_sq {F : C → QField} {c : ι → C}
    (hA : A.Graded F c) (hs : A.On s) :
    ∃ (v : ι → QRow ι) (q : ι → ℝ),
      (∀ i, (v i).Graded F (fun _ => c i) c) ∧ (∀ i, (v i).Cols s) ∧
      (∀ i, (q i : ℍ) ∈ F (c i)) ∧
      (0 ≤ A → ∀ i, 0 ≤ q i) ∧
      A = ∑ i ∈ s, q i • (v i).sq := by
  obtain ⟨P,hP,d⟩ := hA.exists_diag s
  obtain ⟨R,hR,hPR,-⟩ := hP.symm
  refine ⟨fun i => QMat.unitRow i * R, (A.pull P).diagonal,
    fun i => (QMat.Graded.unitRow i).mul hR.graded, fun _ => hR.on.2.mul _,
    fun i => ?_, fun h i => diagonal_nonneg (pull_nonneg h P) i, ?_⟩
  · rw [coe_diagonal]; exact (hA.pull hP.graded).mem i i
  · simp only [QMat.sq_mul,QMat.sq_unitRow,← smul_pull,← sum_pull]
    rw [← d.eq_sum (on_pull A hP.on.2), ← pull_mul, hPR, hs.pull_diagId]

lemma Graded.exists_rat_sum_sq {c : ι → Color}
    (hA : A.Graded Color.coeff c) (hs : A.On s) :
    ∃ (v : ι → QRow ι) (q : ι → ℚ),
      (∀ i, (v i).Graded Color.coeff (fun _ => c i) c) ∧ (∀ i, (v i).Cols s) ∧
      (0 ≤ A → ∀ i, 0 ≤ q i) ∧
      A = ∑ i ∈ s, q i • (v i).sq := by
  obtain ⟨v,r,hg,hc,hm,hn,he⟩ := hA.exists_sum_sq hs
  have h (i) : ∃ q : ℚ, (q : ℝ) = r i :=
    (mem_qRatI_iff.mp (Color.coeff_le_qRatI _ (hm i))).1
  choose q hq using h
  refine ⟨v,q,hg,hc,fun h i => ?_,?_⟩
  · have : 0 ≤ (q i : ℝ) := (hq i).symm ▸ hn h i
    exact_mod_cast this
  · simpa only [← Rat.cast_smul_eq_qsmul ℝ,hq] using he

end

variable {A : HMat ℕ} {s : Finset ℕ}

lemma Width.exists_sum_steps (hA : A.Width s) (h : 0 ≤ A) :
    ∃ f : ℕ → HMat ℕ, (∀ i, (f i).Step) ∧ (∀ i, (f i).On s) ∧ A = ∑ i ∈ s, f i := by
  obtain ⟨v,q,hg,hc,hn,e⟩ := hA.allowed.exists_rat_sum_sq hA.on
  exact ⟨_, fun i => (hg i).step.rat_smul (hn h i), fun i => (hc i).sq.rat_smul _, e⟩

/-- Step induction for allowed PSD increments. -/
lemma Width.step_induction (hA : A.Width s) (h : 0 ≤ A)
    {P : HMat ℕ → Prop} (zero : P 0)
    (step : ∀ B D : HMat ℕ, B.Width s → 0 ≤ B → D.Step → D.On s →
      B+D ≤ A → P B → P (B+D)) :
    P A := by
  obtain ⟨f,hf,hc,e⟩ := hA.exists_sum_steps h
  have aux (t : Finset ℕ) (ht : ∑ i ∈ t, f i ≤ A) : P (∑ i ∈ t, f i) := by
    induction t using Finset.induction_on with
    | empty => simpa using zero
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, add_comm] at ht ⊢
      exact step _ _ (.sum fun i _ => (hf i).width (hc i))
        (Finset.sum_nonneg fun i _ => (hf i).nonneg) (hf i) (hc i) ht
        (ih ((le_add_of_nonneg_right (hf i).nonneg).trans ht))
  exact e.symm ▸ aux s e.ge

/-- Diagonalize simultaneously with a nonzero step; indeed, the latter
becomes a unary width. -/
lemma Graded.exists_diag_step (hA : A.Allowed) (h : 0 ≤ A)
    {D : HMat ℕ} (hD : D.Step) (hs : D.On s) (hz : D ≠ 0) :
    ∃ P : QMat ℕ ℕ, P.IsFrame Color.coeff OAI.NumberTheory.BSD.RADCOM.color s ∧ (A.pull P).Diagonal ∧
      ∃ i ∈ s, ∃ q : ℚ, 0 < q ∧ D.pull P = q • HMat.diagId {i} := by
  obtain ⟨c,u,q,hu,hc,hq,rfl⟩ := hD.exists_ray hs
  have ex : ∃ i, u () i ≠ 0 := by
    by_contra! hh
    have : u = 0 := QMat.ext fun _ i => hh i
    exact hz (by simp [this])
  obtain ⟨i,hi⟩ := ex
  obtain ⟨P,hP,d,e⟩ := hA.exists_diag_row h hu hc hi
  refine ⟨P,hP,d,i,hc hi,q,hq,?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ, smul_pull, ← QMat.sq_mul, e, QMat.sq_unitRow,
    Rat.cast_smul_eq_qsmul]

end OAI.NumberTheory.BSD.RADCOM.HMat

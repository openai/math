module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Chord
public import OAI.Probability.Langlands.Cov.Scale
import OAI.Probability.Langlands.Cov.Size
import OAI.Probability.Langlands.Cov.Smooth
import OAI.Probability.Langlands.Cov.LDL

/-!
# Small shear metric estimates

Matrices tiny and covariances tame.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Probability.Langlands
open EN Cov _root_.Filter Grant
open scoped Topology _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {g : Ground} {D : Hub} {r : ℝ}
variable {m n : Type} [Fintype m] [Fintype n]
variable [DecidableEq m] [DecidableEq n] {I : Type} {p : Run I}

private lemma smooth : ContDiffAt ℝ 1
    (fun A : Matrix n m ℂ => (lower A • (1 : Point (m ⊕ n))).val) 0 := by
  apply contDiffAt_smul _ contDiffAt_const
  simp only [coe_lower]
  let L : Matrix n m ℂ →ₗ[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℂ :=
    { toFun := fun A => Matrix.fromBlocks 0 0 A 0
      map_add' := by intros; ext (i|i) (j|j) <;> simp
      map_smul' := by intros; ext (i|i) (j|j) <;> simp }
  have e (A : Matrix n m ℂ) :
      Matrix.fromBlocks 1 0 A 1 = 1 + L.toContinuousLinearMap A := by
    change _ = _ + Matrix.fromBlocks _ _ _ _
    ext (i|i) (j|j) <;> simp [Matrix.one_apply]
  simp only [e]
  exact contDiffAt_const.add L.toContinuousLinearMap.contDiff.contDiffAt

variable {a : ℝ} {Q : I → Point m}

private lemma tame_small :
    Tame (p.scale a) Q ↔ ∃ x, p.M a x ∧ ∀ i, SmallPt (x i) (Q i) := by
  constructor
  · intro h
    have f : p.M a (fun i => ‖(Q i).val‖) := h.1
    have b : p.M a (fun i => ‖(Q i).val⁻¹‖) := by
      have z : p.M a (fun i => ‖((Q i).unit)⁻¹.val‖) := h.2
      simp only [Matrix.GeneralLinearGroup.coe_inv] at z
      exact z
    exact ⟨_,f.add b,fun i => ⟨le_add_of_nonneg_right (norm_nonneg _),
      le_add_of_nonneg_left (norm_nonneg _)⟩⟩
  · rintro ⟨x,mx,h⟩
    refine ⟨mx.lower ?_,mx.lower ?_⟩
    · exact .of_forall fun i => ⟨norm_nonneg _,(h i).unit.norm_le⟩
    · exact .of_forall fun i => ⟨norm_nonneg _,(h i).unit.inv_le⟩

lemma Tame.frame (q : Tame (p.scale a) Q) : Safe (p.scale a) (fun i => (Q i).frame) :=
  let ⟨_,mx,h⟩ := tame_small.mp q
  ⟨mx.lower (.of_forall fun i => ⟨norm_nonneg _,(h i).frame.norm_le⟩),
    mx.lower (.of_forall fun i => ⟨norm_nonneg _,(h i).frame.inv_le⟩)⟩

lemma Tame.scaled (q : Tame (p.scale a) Q) {t : I → ℝ}
    (h : p.M a (fun i => Real.exp |t i|)) :
    Tame (p.scale a) fun i => Cov.scale (t i) (Q i) := by
  obtain ⟨_,mx,e⟩ := tame_small.mp q
  refine tame_small.mpr ⟨_,(h.mul h).mul mx, fun i => ?_⟩
  rw [← Real.exp_add, ← two_mul]
  exact (e i).scale le_rfl

private lemma oneNear {A : I → Matrix n m ℂ} (h : p.N a (fun i => ‖A i‖)) :
    p.N a (fun i => dist (lower (A i) • (1 : Point (m ⊕ n))) 1) := by
  have d : Tendsto A p.f (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr h.limit
  obtain ⟨C,_,s,hs,e⟩ := exists_dist_bound
    (p := fun A : Matrix n m ℂ => lower A • (1 : Point (m ⊕ n))) smooth
  refine ((Run.M.const C).mn h).lower ((d.eventually hs).mono fun i hi => ⟨?_,?_⟩)
  · exact Point.dist_nonneg ..
  · simpa using e (A i) hi 0 (mem_of_mem_nhds hs)


lemma lowerNear (q : Tame (p.scale a) Q) {P : I → Point n} (u : Tame (p.scale a) P)
    {A : I → Matrix n m ℂ} (h : p.N a (fun i => ‖A i‖)) :
    p.N a (fun i =>
      dist (lower (A i) • (Q i).prod (P i)) ((Q i).prod (P i))) := by
  have f : p.M a (fun i => ‖(P i).frame⁻¹.val‖) := u.frame.2
  have b : p.M a (fun i => ‖(Q i).frame.val‖) := q.frame.1
  have t : p.N a (fun i => ‖(P i).frame⁻¹.val * A i‖) :=
    (f.mn h).lower (.of_forall fun _ => ⟨norm_nonneg _, Matrix.frobenius_norm_mul ..⟩)
  have v : p.N a (fun i => ‖(P i).frame⁻¹.val * A i * (Q i).frame.val‖) :=
    (t.nm b).lower (.of_forall fun _ => ⟨norm_nonneg _, Matrix.frobenius_norm_mul ..⟩)
  refine (oneNear v).congr (.of_forall fun i => ?_)
  have e : (Q i).prod (P i) =
      ((Q i).frame.prod (P i).frame) • (1 : Point (m ⊕ n)) := by
    have one : (1 : Point (m ⊕ n)) = (1 : Point m).prod 1 := Point.ext (by simp)
    rw [one, prod_smul_prod, Point.frame_smul_one, Point.frame_smul_one]
  dsimp only
  rw [e, ← mul_smul, lower_mul_prod, mul_smul, Cov.dist_smul]

/-- Probe time at rank j. -/
def pulse (j : ℤ) (k : ℕ) : ℝ := j * (k:ℝ) ^ (0.82:ℝ)

/-- Inflate by rank. -/
def loud (j : ℤ) (k : ℕ) (Q : Point m) := Cov.scale (pulse j k) Q

omit [Fintype m] [DecidableEq m] in
lemma loud_zero (k : ℕ) (Q : Point m) : loud 0 k Q = Q := by simp [loud, pulse]

lemma pulse_m (p : Run I) (j : ℤ) :
    p.M 0.82 fun i => Real.exp |pulse j (p.k i)| :=
  (Run.M.self.pow j.natAbs).congr (.of_forall fun i => by
    dsimp only [pulse,EE]
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (_ : ℝ) ^ (0.82:ℝ) from by positivity),
      ← Real.exp_nat_mul]
    simp)

variable {j t : ℤ}

private lemma fall (p : Run I) (h : j < t) :
    p.N 0.813 fun i => Real.exp (-(pulse t (p.k i) - pulse j (p.k i))) := by
  have e : (1:ℝ) ≤ (t : ℝ) - j := by exact_mod_cast (show 1 ≤ t - j by omega)
  refine (Run.N.inv (by norm_num) (by norm_num : (0.813:ℝ) < 0.82)).lower
    (.of_forall fun i => ⟨(Real.exp_pos _).le, ?_⟩)
  rw [EE, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff, pulse, pulse, ← sub_mul]
  exact le_mul_of_one_le_left (by positivity) e

lemma Tame.weaken (q : Tame (p.scale a) Q) {b : ℝ} (h : a ≤ b) :
    Tame (p.scale b) Q :=
  ⟨q.1.mono (p.scales h), q.2.mono (p.scales h)⟩

lemma Tame.louder (q : Tame (p.scale 0.813) Q) (j : ℤ) :
    Tame (p.scale 0.82) (fun i => loud j (p.k i) (Q i)) :=
  (q.weaken (by norm_num)).scaled (pulse_m p j)

def softAmp (p : Run I) (j t : ℤ) (A : I → Matrix n m ℂ) : Prop :=
  (j < t ∧ Budget (p.scale 0.813) A) ∨ p.N 0.82 (fun i => ‖A i‖)

variable {A : I → Matrix n m ℂ}

omit [DecidableEq m] [DecidableEq n] in
lemma softAmp.budget (h : softAmp p j t A) : Budget (p.scale 0.813) A :=
  h.elim And.right fun e =>
    show p.M 0.813 (fun i => ‖A i‖) from e.m

omit [DecidableEq m] [DecidableEq n] in
private lemma split_loud (Q : Point m) (P : Point n) (j t : ℤ) (k : ℕ) :
    (loud j k Q).prod (loud t k P) =
      Cov.scale (pulse j k) (Q.prod (Cov.scale (pulse t k - pulse j k) P)) := by
  rw [loud, loud, scale_prod, ← scale_add, add_sub_cancel]

lemma slight (q : Tame (p.scale 0.813) Q) {P : I → Point n}
    (u : Tame (p.scale 0.813) P) (h : softAmp p j t A) :
    (sharp p).Pays fun i =>
      let B := (loud j (p.k i) (Q i)).prod (loud t (p.k i) (P i))
      dist (lower (A i) • B) B := by
  dsimp only
  apply pays_small
  rcases h with ⟨lt, b⟩|s
  · simp only [split_loud, ← scale_smul, dist_scale, dist_lower_prod_scale]
    refine (lowerNear q u ?_).weaken (by norm_num)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (fall p lt).nm b
  · exact (lowerNear (q.louder _) (u.louder _) s).weaken (by norm_num)


end OAI.NumberTheory.Langlands.BlochKato.Cal

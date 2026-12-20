module
public import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Polarize
public import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Mass
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Dimension
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.ParaSym
import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymPos

/-!
# Real Gram rank bound

Given a mass and the tree budget bound at direction x, the Gram of
columns tested along x has real rank at most 4a.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Gram

open Energy

variable {I : Type} [Fintype I]

section Unflatten

variable {A : SymMat I}

open QMat in
/-- By congruence to a projector, make trace and squared Frobenius norm
both equal to rank. -/
private theorem make_iso (h : 0 ≤ A) :
    ∃ N : Matrix I I ℝ, let B := SymMat.pull N A;
      B.mat.trace = (SymMat.toHMat A).mat.rank ∧ B.dot B = B.mat.trace := by
  obtain ⟨M,hM⟩ := SymMat.exists_gram h
  let X := ofReal M
  obtain ⟨N,hN⟩ := (exists_ofReal_iff X.pinv).mpr (entriesIn_ofReal M).pinv
  let B := SymMat.pull N A
  have hA : (SymMat.toHMat A).mat = X.adj * X := by
    rw [HMat.mat_toHMat, hM, ofReal_mul, ← adj_ofReal]
  have hB : (SymMat.toHMat B).mat = X.colProj := by
    dsimp only [B]
    rw [SymMat.toHMat_pull, HMat.mat_pull, hN, hA,
      ← QMat.mul_assoc, ← adj_mul, QMat.mul_assoc, mul_pinv_self,
      adj_colProj, colProj_mul_self]
  refine ⟨N, ?_, ?_⟩
  · rw [← SymMat.tr_toHMat]
    change (SymMat.toHMat B).mat.tr = _
    rw [hA, hB, tr_colProj, rank_adj_mul_self]
  · rw [SymMat.dot_eq]
    have he : B.mat * B.mat = B.mat := by
      apply ofReal_injective
      rw [ofReal_mul, ← HMat.mat_toHMat, hB, colProj_mul_self]
    rw [he]

private def TraceBound (A : SymMat I) (β : ℝ) (x : I → I → ℝ) : Prop :=
  β * (∑ i, A.ev (x i) (x i)) ^ 2 ≤
    4 * ∑ i, ∑ j, A.ev (x i) (x j) ^ 2

variable {β : ℝ}

private theorem smul_traceBound {x} (h : TraceBound A β x) (r : ℝ) :
    TraceBound A β (r • x) := by
  have he (i j) : A.ev ((r • x) i) ((r • x) j) = r ^ 2 * A.ev (x i) (x j) := by
    simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  unfold TraceBound
  simp only [he, mul_pow, ← Finset.mul_sum]
  rw [mul_left_comm β, mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

private theorem extend_traceBound
    (h : ∀ x : I → I → ℤ, TraceBound A β (fun i j => (x i j : ℝ))) :
    ∀ x, TraceBound A β x := by
  intro x
  refine of_scaled_integers (fun y : I × I → ℝ =>
    TraceBound A β (fun i j => y (i,j))) ?_ ?_ (Function.uncurry x)
  · unfold TraceBound
    simp only [SymMat.ev_eq, dotProduct, Matrix.mulVec]
    apply isClosed_le <;> fun_prop
  · intro r _ y
    exact smul_traceBound (h (Function.curry y)) r

private theorem traceBound_rank_le {a : ℕ} (ha : 0 < a) (hA : 0 ≤ A)
    (h : ∀ x : I → I → ℤ, TraceBound A (a:ℝ)⁻¹ (fun i j => (x i j : ℝ))) :
    (SymMat.toHMat A).mat.rank ≤ 4 * a := by
  classical
  obtain ⟨N,ht,hd⟩ := make_iso hA
  let B := SymMat.pull N A
  have he : (a:ℝ)⁻¹ * B.mat.trace ^ 2 ≤ 4 * B.dot B := by
    have hx := extend_traceBound h (fun i => N.mulVec (Pi.single i 1))
    rw [SymMat.dot_entries]
    simpa only [TraceBound, ← SymMat.ev_pull, SymMat.ev_single,
      Matrix.trace, Matrix.diag_apply, sq] using hx
  rw [hd, ht, inv_mul_le_iff₀ (by positivity)] at he
  let d := (SymMat.toHMat A).mat.rank
  change d ≤ 4 * a
  by_cases h0 : d = 0
  · simp [h0]
  have hle : (d:ℝ) ≤ 4 * a := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by positivity)
    change (d:ℝ)^2 ≤ a * (4 * d) at he
    linarith
  exact_mod_cast hle

end Unflatten

/-- Real Gram rank bound for a direction x, expressed as quaternion rank
of the entrywise real part.

Inputs: single mass value in joint support; state for each formal word
(geometrically evaluation of **twice** the word) with pencil moves;
feasible cost at this value and direction.
-/
theorem rank_bound {S : Type*} [AddCommMonoid S] [SplitRel S]
    {f : ThetaWord I → S} (h : Pencils f)
    {v : Mass I} (hv : IsMass v) {a : ℕ} (ha : 0 < a)
    {x : QCol I}
    (hc : GradesTo.Feasible (f 0) f
      (cost (fun u => (v u).quad x) (a:ℝ)⁻¹)) :
    ((v 1).pull (QMat.diag (fun i => x i ()))).rePart.mat.rank ≤ 4 * a := by
  let p (u) := (v u).quad x
  let A := HMat.real ((v 1).pull (QMat.diag (fun i => x i ())))
  have hA : 0 ≤ A := HMat.real_nonneg (HMat.pull_nonneg (mass_nonneg hv 1) _)
  let int (t : I → ℤ) (i) : ℝ := t i
  have he (t : I → ℤ) :
      p (Channel.ofInt t) = A.ev (int t) (int t) := mass_int_quad hv t x
  have he' (s t : I → ℤ) :
      polar p (Channel.ofInt s) (Channel.ofInt t) = A.ev (int s) (int t) := by
    have h₁ : Channel.ofInt s + Channel.ofInt t = Channel.ofInt (s+t) := by
      funext i
      simp
    have h₂ : int (s+t) = int s + int t := by funext i; simp [int]
    have hz := plus_two_polar p (Channel.ofInt s) (Channel.ofInt t)
    rw [h₁, he, he, he, h₂] at hz
    simp only [map_add, LinearMap.add_apply, smul_eq_mul] at hz
    linarith [A.ev_comm (int s) (int t)]
  rw [← HMat.toHMat_real]
  apply traceBound_rank_le ha hA
  intro t
  have hp : Para p := hv.para x
  have ha' : 0 ≤ (a:ℝ)⁻¹ := by positivity
  obtain ⟨q,hq⟩ := ticket h hp.zero ha' hc
  have htr := hq.trace_sq hp (hv.i_mul x) (hv.nonneg x) ha' (fun i => Channel.ofInt (t i))
  simp only [he, he'] at htr
  exact htr

end OAI.NumberTheory.BSD.RADCOM.C11.Gram

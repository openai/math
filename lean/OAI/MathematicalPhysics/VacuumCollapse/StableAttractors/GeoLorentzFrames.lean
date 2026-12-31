module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPull4
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoLorentzComplete
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzProject
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import Mathlib.Tactic.FinCases
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Adapted orthonormal and null frames

Orthogonal completion gives orthonormal frames with prescribed first column,
implying determinant sign. Similarly for null frames with prescribed first
and last columns by completing the null pair, with positive orientation
achieved by a reflection if needed. Smooth correction from the completion
theory gives local families of adapted frames and uniform estimates on
compact sets of inputs.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter Topology

variable {n : ℕ}

open Mat

private lemma det_of_pull {d : ℕ} {g F b : Mat d} (e : g.pull F = b) (hb : b.det ≠ 0) :
    F.det ≠ 0 := by
  intro z
  apply hb
  rw [← e, det_pull, z, sq, zero_mul, mul_zero]

/-! ## Orthonormal frames -/

namespace OrthoFrame

variable {g F : Mat (n+1)}

lemma det (h : OrthoFrame g F) : F.det ≠ 0 := by
  exact det_of_pull h (temporal_mink n).lorentz.det

lemma pull_inv (h : OrthoFrame g F) : (mink n).pull F.inv = g := by
  rw [← h, pull_inv_cancel _ h.det]

lemma lorentz (h : OrthoFrame g F) : IsLorentz g := by
  rw [← h.pull_inv]
  exact (temporal_mink n).lorentz.pull (by simp [h.det])

lemma bil_mv (h : OrthoFrame g F) (u v : X (n+1)) :
    g.bil (F.mv u) (F.mv v) = (mink n).bil u v := by
  rw [← pull_bil, h]

lemma bil_col (h : OrthoFrame g F) (i j : Fin (n+1)) :
    g.bil (F.col i) (F.col j) = mink n i j :=
  pull_eq_iff.mp h i j

lemma inv_mv (h : OrthoFrame g F) (v : X (n+1)) (i : Fin (n+1)) :
    F.inv.mv v i = mink n i i * g.bil (F.col i) v := by
  obtain ⟨x, rfl⟩ := mv_surjective h.det v
  rw [col_eq_mv, h.bil_mv, bil_axis_left, mink_mv, inv_mv_mv h.det]
  cases i using Fin.cases <;> simp [mink, X.tail]

lemma future_mv {τ : X (n+1)} (h : OrthoFrame g F) (ho : Oriented g τ)
    (hf : Future g τ (F.col 0)) (u : X (n+1)) :
    Future g τ (F.mv u) ↔ Future (mink n) dtCov u := by
  have neg : g.bil (F.col 0) (F.col 0) < 0 := by rw [h.bil_col]; simp [mink]
  have ne : F.col 0 ≠ 0 := fun e => neg.ne (by rw [e, bil_zero_left])
  have t : Timelike g τ (F.col 0) := ⟨neg, ho.dot_pos hf ne⟩
  have b : g.bil (F.col 0) (F.mv u) = -(dtCov ⬝ᵥ u) := by
    rw [col_eq_mv, h.bil_mv, bil_axis_left, mink_mv, X.cons_zero, dtCov_dot]
  constructor
  · intro f
    exact ⟨by rw [← h.bil_mv]; exact f.1, neg_nonpos.mp (b ▸ ho.bil_nonpos hf f)⟩
  exact fun f => ho.future_of_le t (by rw [h.bil_mv]; exact f.1)
    (by rw [b]; exact neg_nonpos.mpr f.2)

end OrthoFrame

section
variable {g : Mat (n+1)} {u : X (n+1)}

private def line (u : X (n+1)) : Mat (n+1) 1 := fun i _ => u i

private def assemble (u : X (n+1)) (B : Mat (n+1) n) : Mat (n+1) :=
  fun i => X.cons (u i) (B i)

private lemma line_det (hu : g.bil u u = -1) : (g.pull (line u)).det ≠ 0 := by
  rw [det, Matrix.det_fin_one, toMatrix_apply, ← bil_col]
  change g.bil u u ≠ 0
  rw [hu]
  exact neg_ne_zero.mpr one_ne_zero

private lemma assembled (hs : g.Symm) (hu : g.bil u u = -1)
    {B : Mat (n+1) n} (hc : Completes g (line u) B) :
    OrthoFrame g (assemble u B) ∧ (assemble u B).col 0 = u := by
  have z : (assemble u B).col 0 = u := funext fun j => X.cons_zero (u j) (B j)
  have e (i : Fin n) : (assemble u B).col i.succ = B.col i :=
    funext fun j => X.cons_succ (u j) (B j) i
  have orth (i) : g.bil u (B.col i) = 0 := hc.col 0 i
  refine ⟨pull_eq_iff.mpr ?_, z⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [z, hu]; simp [mink]
  · rename_i j
    rw [z, e, orth, mink, ite_eq_right (Fin.succ_ne_zero j).symm]
  · rw [z, e, hs.bil, orth]; simp [mink]
  · rw [e, e, pull_eq_iff.mp hc.gram]; simp [mink, Mat.one_apply]

end

lemma IsLorentz.exists_frame_at {g : Mat (n+1)} (h : IsLorentz g)
    {u : X (n+1)} (hu : g.bil u u = -1) : ∃ F : Mat (n+1), OrthoFrame g F ∧ F.col 0 = u := by
  have t : ∃ x, (g.pull (line u)).bil x x < 0 := by
    refine ⟨axis _ 0, ?_⟩
    rw [bil_axis_axis, ← bil_col]
    change g.bil u u < 0
    rw [hu]; exact neg_one_lt_zero
  obtain ⟨B, c⟩ := exists_completes (Nat.add_comm n 1) h (line_det hu) t
  exact ⟨_, assembled h.symm hu c⟩

lemma IsLorentz.exists_frame {g : Mat (n+1)} (h : IsLorentz g) : ∃ F, OrthoFrame g F := by
  obtain ⟨u, hu⟩ := h.exists_neg
  have e : g.bil ((Real.sqrt (-g.bil u u))⁻¹ • u) ((Real.sqrt (-g.bil u u))⁻¹ • u) = -1 := by
    rw [bil_smul_left, bil_smul_right, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt (neg_nonneg.mpr hu.le), inv_neg, neg_mul, inv_mul_cancel₀ hu.ne]
  obtain ⟨F, f, _⟩ := h.exists_frame_at e
  exact ⟨F, f⟩

lemma IsLorentz.det_neg {d : ℕ} {g : Mat d} (h : IsLorentz g) : g.det < 0 := by
  cases d with
  | zero =>
    obtain ⟨u, hu⟩ := h.exists_neg
    exact (hu.ne (by rw [Subsingleton.elim u 0, bil_zero_left])).elim
  | succ d =>
    obtain ⟨F, f⟩ := h.exists_frame
    by_contra! nn
    have ge : 0 ≤ (g.pull F).det := by rw [det_pull]; exact mul_nonneg nn (sq_nonneg _)
    rw [f, mink_det] at ge
    exact neg_one_lt_zero.not_ge ge

/-- Local family of orthonormal frames with prescribed first column. -/
lemma OrthoFrame.local_family {g F : Mat (n+1)} (h : OrthoFrame g F) :
    ∃ B : Mat (n+1) → X (n+1) → Mat (n+1), B g (F.col 0) = F ∧
      CAt ⊤ (Function.uncurry B) (g, F.col 0) ∧
      ∀ᶠ p : Mat (n+1) × X (n+1) in 𝓝 (g, F.col 0),
        p.1.Symm → p.1.bil p.2 p.2 = -1 →
        OrthoFrame p.1 (B p.1 p.2) ∧ (B p.1 p.2).col 0 = p.2 := by
  let B : Mat (n+1) n := fun i => X.tail (F i)
  have c : Completes g (line (F.col 0)) B := by
    apply Completes.of_col <;> intro i j
    · change g.bil (F.col 0) (F.col j.succ) = 0
      rw [h.bil_col, mink, ite_eq_right (Fin.succ_ne_zero j).symm]
    · change g.bil (F.col i.succ) (F.col j.succ) = _
      rw [h.bil_col]; simp [mink, Mat.one_apply]
  have det := line_det ((h.bil_col 0 0).trans (by simp [mink]))
  let pack (p : Mat (n+1) × X (n+1)) := (p.1, line p.2, B)
  have r : CAt ⊤ pack (g, F.col 0) := by
    refine contDiffAt_fst.prodMk (ContDiffAt.prodMk (CAt.mat_iff.mpr ?_) contDiffAt_const)
    exact fun i _ => contDiffAt_pi.mp contDiffAt_snd i
  have ev := c.finish_ok det
  refine ⟨fun b u => assemble u (finish b (line u) B), ?_, ?_, ?_⟩
  · dsimp only
    rw [c.finish_eq det]
    exact funext fun i => X.cons_tail (F i)
  · have hc : CAt ⊤ (fun p => finish p.1 (line p.2) B) (g, F.col 0) :=
      ev.self_of_nhds.1.comp (f := pack) (g, F.col 0) r
    apply CAt.mat_iff.mpr
    intro i j
    cases j using Fin.cases <;> simp only [Function.uncurry, assemble, X.cons_zero, X.cons_succ]
    · exact contDiffAt_pi.mp contDiffAt_snd i
    · exact hc.entry _ _
  filter_upwards [r.continuousAt.eventually ev] with p hp hs hu
  exact assembled hs hu (hp.2 hs)

/-! ## Null frames -/

private lemma null_mv (v : X 4) : nullMink.mv v = ![v 3, v 1, v 2, v 0] := by
  funext i
  rw [mv_apply]
  fin_cases i <;> simp [nullMink]

private lemma null_sq : nullMink.mm nullMink = one 4 := by
  apply ext_mv
  intro v
  rw [mm_mv, null_mv, null_mv, one_mv]
  funext i
  fin_cases i <;> rfl

lemma nullMink_inv : nullMink.inv = nullMink := inv_eq_left_inv null_sq

lemma nullMink_bil (u v : X 4) :
    nullMink.bil u v = u 0 * v 3 + u 1 * v 1 + u 2 * v 2 + u 3 * v 0 := by
  rw [bil_eq_dot, null_mv]
  simp [dotProduct, Fin.sum_univ_four]

lemma nullMink_lorentz : IsLorentz nullMink := by
  let k : X 4 := X.cons 1 (Pi.single 0 1)
  let l : X 4 := X.cons (-1/2) (Pi.single 0 (1/2))
  have h := (temporal_mink 3).lorentz
  obtain ⟨F, f, _, _⟩ := h.complete_null (k := k) (l := l)
    (by norm_num [mink_bil, k])
    (by norm_num [mink_bil, l])
    (by norm_num [mink_bil, k, l])
  have d := det_of_pull f (det_ne_of_left_inv null_sq)
  unfold NullFrame at f
  exact f ▸ h.pull d

lemma nullMink_det : nullMink.det = -1 := by
  have e := congrArg Mat.det null_sq
  rw [det_mm, det_one, ← sq] at e
  have n := neg_nonneg.mpr nullMink_lorentz.det_neg.le
  rw [← neg_eq_iff_eq_neg, ← sq_eq_sq₀ n zero_le_one, neg_sq, one_pow, e]

variable {g F : Mat 4} {k l : X 4}

namespace NullFrame

lemma det (h : NullFrame g F) : F.det ≠ 0 := det_of_pull h nullMink_lorentz.det

lemma pull_inv (h : NullFrame g F) : nullMink.pull F.inv = g := by
  rw [← h, pull_inv_cancel _ h.det]

lemma lorentz (h : NullFrame g F) : IsLorentz g := by
  rw [← h.pull_inv]
  exact nullMink_lorentz.pull (by simp [h.det])

lemma bil_mv (h : NullFrame g F) (u v : X 4) :
    g.bil (F.mv u) (F.mv v) = nullMink.bil u v := by
  rw [← pull_bil, h]

lemma bil_col (h : NullFrame g F) (i j : Fin 4) :
    g.bil (F.col i) (F.col j) = nullMink i j :=
  pull_eq_iff.mp h i j

lemma inv_eq (h : NullFrame g F) : F.inv = nullMink.mm (F.tp.mm g) := by
  apply inv_eq_left_inv
  rw [mm_assoc, mm_assoc]
  change nullMink.mm (g.pull F) = _
  rw [h, null_sq]

/-- Local family of null frames with prescribed first column. -/
lemma local_family (h : NullFrame g F) :
    ∃ B : Mat 4 → X 4 → Mat 4, B g (F.col 0) = F ∧
      CAt ⊤ (Function.uncurry B) (g, F.col 0) ∧
      ∀ᶠ p : Mat 4 × X 4 in 𝓝 (g, F.col 0),
        p.1.Symm → p.1.bil p.2 p.2 = 0 →
        NullFrame p.1 (B p.1 p.2) ∧ (B p.1 p.2).col 0 = p.2 := by
  obtain ⟨P, p⟩ := exists_project
  obtain ⟨e, ev⟩ := p g F h
  let i (z : Mat 4 × X 4) := (z.1, z.2, F)
  have c : CAt ⊤ i (g, F.col 0) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
  refine ⟨fun b k => P (b, k, F), e, ev.self_of_nhds.1.comp (f := i) _ c, ?_⟩
  exact (c.continuousAt.eventually ev).mono fun _ h => h.2

end NullFrame

lemma IsLorentz.exists_nullPair (h : IsLorentz g) (hk : g.bil k k = 0) (hne : k ≠ 0) :
    ∃ l, g.bil l l = 0 ∧ g.bil k l = 1 := by
  obtain ⟨u, hu⟩ := h.exists_neg
  exact exists_dual_light h.symm hk (u := u) fun e =>
    (h.pos hu hne ((h.symm.bil u k).trans e)).ne' hk

private def reflSign (i : Fin 4) : ℝ := if i = 1 then -1 else 1

private def reflect : Mat 4 := fun i j => if i = j then reflSign i else 0

private lemma reflect_det : reflect.det = -1 := by
  have : reflect.toMatrix = Matrix.diagonal reflSign := by
    ext; rw [Matrix.diagonal_apply]; rfl
  rw [det, this, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_four, reflSign]

private lemma reflect_col (i : Fin 4) (ne : i ≠ 1) :
    reflect.col i = axis _ i := by
  funext j
  change (if j = i then _ else _) = (Pi.single i 1 : X 4) j
  by_cases e : j = i
  · simp [e, reflSign, ne]
  simp [e]

private lemma reflect_pull : nullMink.pull reflect = nullMink := by
  have e (v : X 4) (i : Fin 4) : reflect.mv v i = reflSign i * v i := by
    simp [mv_apply, reflect, ite_mul]
  apply ext_bil
  intro v w
  rw [pull_bil, nullMink_bil, nullMink_bil]
  simp [e, reflSign]

lemma IsLorentz.exists_nullFrame_pair (h : IsLorentz g) (hk : g.bil k k = 0)
    (hl : g.bil l l = 0) (hp : g.bil k l = 1) :
    ∃ F : Mat 4, NullFrame g F ∧ F.col 0 = k ∧ F.col 3 = l ∧ 0 < F.det := by
  obtain ⟨F, f, k', l'⟩ := h.complete_null hk hl hp
  rcases f.det.lt_or_gt with neg | pos
  · refine ⟨F.mm reflect, ?_, ?_, ?_, ?_⟩
    · rw [NullFrame, pull_mm, f, reflect_pull]
    · rw [col_mm, reflect_col _ (by decide), ← col_eq_mv, k']
    · rw [col_mm, reflect_col _ (by decide), ← col_eq_mv, l']
    · rwa [det_mm, reflect_det, mul_neg_one, neg_pos]
  exact ⟨F, f, k', l', pos⟩

lemma IsLorentz.exists_nullFrame (h : IsLorentz g) (hk : g.bil k k = 0) (hne : k ≠ 0) :
    ∃ F : Mat 4, NullFrame g F ∧ F.col 0 = k ∧ 0 < F.det := by
  obtain ⟨l, hl, hp⟩ := h.exists_nullPair hk hne
  obtain ⟨F, f, e, _, p⟩ := h.exists_nullFrame_pair hk hl hp
  exact ⟨F, f, e, p⟩

lemma exists_nullFrame_bounded (C : ℝ) :
    ∃ B : ℝ, ∀ g : Mat 4, IsLorentz g → ‖g‖ + ‖g.inv‖ ≤ C →
      ∀ k, g.bil k k = 0 → len k = 1 →
        ∃ F : Mat 4, NullFrame g F ∧ F.col 0 = k ∧ 0 < F.det ∧ ‖F‖ + ‖F.inv‖ ≤ B := by
  have sphere : IsCompact {k : X 4 | len k = 1} :=
    (isCompact_closedBall 0 1).of_isClosed_subset
      (isClosed_eq continuous_len continuous_const)
      (fun k hk => mem_closedBall_zero_iff.mpr ((norm_le_len k).trans (le_of_eq hk)))
  have K := ((isCompact_lorentz 4 C).prod sphere).inter_right
    (isClosed_eq (smooth_bil.continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)))
      (continuous_const (y := (0 : ℝ))))
  let P (B : ℝ) (z : Mat 4 × X 4) :=
    ∃ F, NullFrame z.1 F ∧ F.col 0 = z.2 ∧ 0 < F.det ∧ ‖F‖ + ‖F.inv‖ ≤ B
  refine (exists_uniform_of_compact (P := P) K ?_).imp fun _ h g hg size k hk unit =>
    h.2 (g, k) ⟨⟨⟨hg, size⟩, unit⟩, hk⟩
  rintro ⟨g, k⟩ ⟨⟨⟨hg, _⟩, unit⟩, hk⟩
  obtain ⟨F, f, rfl, p⟩ := hg.exists_nullFrame hk
    (len_pos.mp (one_pos.trans_eq (Eq.symm unit)))
  obtain ⟨A, e, c, ev⟩ := f.local_family
  have ct : Tendsto (Function.uncurry A) (𝓝 (g, F.col 0)) (𝓝 F) :=
    c.continuousAt.tendsto.trans_eq (congrArg nhds e)
  refine ⟨‖F‖ + ‖F.inv‖ + 1, ?_⟩
  filter_upwards [ev,
    ((continuous_det.tendsto F).comp ct).eventually (lt_mem_nhds p),
    (ct.norm.add ((Mat.continuousAt_inv f.det).tendsto.comp ct).norm).eventually
      (ge_mem_nhds (lt_add_one _))] with z ez p bd hz B le
  obtain ⟨fr, q⟩ := ez hz.1.1.1.symm hz.2
  exact ⟨_, fr, q, p, le_trans bd le⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

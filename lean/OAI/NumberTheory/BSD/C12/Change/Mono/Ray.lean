module
public import OAI.NumberTheory.BSD.C12.Change.Mono.Triple
public import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.AG.FMat.PDLift
import OAI.NumberTheory.BSD.AG.Widths.Restrict

/-!
# Ray geometry

* Rays (`P.ray c u`, u positive) are cofinal, even at positive integral u.
* Any width, after adding sufficiently many delta, dominates a ray.
* Conversely every ray has diagonal predecessors: as ε→0+, one may approach
  the ray's base by split diagonals with positive trace on the test and
  dominated by the ray.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C12.Change.Triple

open scoped ComplexOrder

variable (P : Triple)

theorem ray_step (c u : ℚ) : P.ray c u + P.delta = P.ray c (u+1) := by
  rw [ray,ray,add_smul,one_smul,add_assoc]

theorem delta_nonneg : 0 ≤ P.delta :=
  FMat.outer_nonneg _

theorem diag_def (d a b : ℚ) :
    P.diag d a b = d • P.x.sq + (a • P.t.a.sq + b • P.t.b.sq) := by
  simp only [diag, EP.Test.diag, Rat.cast_smul_eq_qsmul]

theorem proj_eq :
    projW P.scope = P.x.sq + (P.t.a.sq + P.t.b.sq) := by
  rw [← sum_sq, Finset.sum_union P.parts.disj]
  simp [EP.Test.scope, P.t.ne]

private theorem tilt_nonneg :
    0 ≤ (2:ℚ) • P.delta + (2:ℚ) • P.x.sq - P.t.a.sq := by
  refine le_of_le_of_eq (FMat.outer_nonneg (P.x.row + P.x.row - P.t.a.row)) ?_
  simp only [two_smul]
  ext i j : 1
  simp [Axis.sq, delta, FMat.outer_apply]
  ring


private theorem smul_nn {W : Width} (hw : 0 ≤ W) {q : ℚ} (h : 0 ≤ q) :
    0 ≤ q • W := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact smul_nonneg (by exact_mod_cast h) hw

theorem ray_prev {c u ε : ℚ} (he : 0 ≤ ε) (hu : ε ≤ u) :
    P.diag (5*c-ε) (-c+ε/2) c ≤ P.ray c u := by
  rw [← sub_nonneg]
  refine (add_nonneg (smul_nn P.delta_nonneg (sub_nonneg.mpr hu))
    (smul_nn P.tilt_nonneg (by positivity : 0 ≤ ε/2))).trans_eq ?_
  rw [ray_eq, diag_def, diag_def]
  module

/-- The positive-trace condition is wide open. -/
theorem diag_prev {a b : ℚ} (h : 0 < a + b) (d : ℚ) :
    ∃ d' a' b', 0 < a' + b' ∧ (P.diag d a b - P.diag d' a' b').PD P.scope := by
  let r := (a+b)/4
  refine ⟨d-r, a-r, b-r, by dsimp only [r]; linarith, ?_⟩
  have e : P.diag d a b - P.diag (d-r) (a-r) (b-r) = r • projW P.scope := by
    rw [diag_def,diag_def,proj_eq]; module
  have hr : 0 < r := by dsimp [r]; linarith
  rw [e, ← Rat.cast_smul_eq_qsmul ℝ]
  exact FMat.PD.proj.smul (by exact_mod_cast hr)


/-- A cofinal sequence of the special rays. -/
def ladder (n : ℕ) : Width :=
  P.ray n ((4*n + 1 : ℕ) : ℚ)

theorem ladder_valid (n : ℕ) : GoodWidthIn P.scope (P.ladder n) :=
  P.ray_valid ..

theorem ladder_large (n : ℕ) : n • projW P.scope ≤ P.ladder n := by
  rw [← sub_nonneg, ← Nat.cast_smul_eq_nsmul ℚ]
  refine (add_nonneg P.delta_nonneg
    (smul_nn P.tilt_nonneg (by positivity : 0 ≤ 2 * (n:ℚ)))).trans_eq ?_
  rw [ladder,ray_eq,diag_def,proj_eq]
  push_cast
  module

theorem ladder_cofinal {W : Width} (hw : GoodWidthIn P.scope W) :
    ∃ n : ℕ, W ≤ P.ladder n := by
  obtain ⟨n,hn⟩ := (tendsto_natCast_atTop_atTop.eventually
    (FMat.PD.proj.eventually_le_smul hw.2 hw.1.herm)).exists
  rw [Nat.cast_smul_eq_nsmul] at hn
  exact ⟨n, hn.trans (P.ladder_large n)⟩

theorem ray_le_late {W : Width} (hw : GoodWidthIn P.scope W) :
    ∃ (n : ℕ) (c : ℚ), P.ray c 1 ≤ W + n • P.delta := by
  obtain ⟨m,hm⟩ := P.ladder_cofinal hw.neg
  refine ⟨1+(4*m+1),-m, ?_⟩
  rw [← sub_nonneg, add_smul, one_smul, ← Nat.cast_smul_eq_nsmul ℚ]
  refine (sub_nonneg.mpr hm).trans_eq ?_
  rw [ladder, ray, ray]
  module

end OAI.NumberTheory.BSD.C12.Change.Triple

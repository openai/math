module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPull4
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzNormal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Completing partial frames

Given a nondegenerate family, we want orthonormal (positive) columns
perpendicular to it. We can correct guesses by orthogonal projection then
Cholesky-normalization, smoothly, near any successful choice. Global
pointwise existence when the ambient metric is Lorentzian and the family
spans a timelike vector, by taking any basis for the kernel of the projection
and normalizing.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter Topology

variable {d m n : ℕ}

variable {g : Mat d} {A : Mat d m} {B : Mat d n}

lemma col_mm (A : Mat d m) (B : Mat m n) (i : Fin n) :
    (A.mm B).col i = A.mv (B.col i) := rfl

lemma col_eq_mv (B : Mat d n) (i : Fin n) :
    B.col i = B.mv (axis _ i) :=
  funext fun j => (mv_axis_apply B _ j).symm

lemma bil_col (g : Mat d) (B : Mat d n) (i j : Fin n) :
    g.bil (B.col i) (B.col j) = g.pull B i j := by
  rw [col_eq_mv, col_eq_mv, ← pull_bil, bil_axis_axis]

lemma pull_eq_iff {C : Mat m} : g.pull A = C ↔ ∀ i j, g.bil (A.col i) (A.col j) = C i j := by
  simp only [bil_col, funext_iff]

/-- A family of orthonormal columns perpendicular to `A`. -/
structure Completes (g : Mat d) (A : Mat d m) (B : Mat d n) : Prop where
  orth (x y) : g.bil (A.mv x) (B.mv y) = 0
  gram : g.pull B = one n

lemma Completes.col (h : Completes g A B) (i : Fin m) (j : Fin n) :
    g.bil (A.col i) (B.col j) = 0 := by
  rw [col_eq_mv, col_eq_mv]
  exact h.orth _ _

lemma Completes.of_col (ho : ∀ i j, g.bil (A.col i) (B.col j) = 0)
    (hg : ∀ i j, g.bil (B.col i) (B.col j) = one n i j) : Completes g A B := by
  refine ⟨?_, pull_eq_iff.mpr hg⟩
  have e : A.tp.mm (g.mm B) = 0 := by
    funext i j
    change A.col i ⬝ᵥ g.mv (B.col j) = 0
    rw [← bil_eq_dot, ho]
  intro x y
  rw [bil_eq_dot, dotProduct_comm, ← dot_tp_mv, ← mm_mv g, ← mm_mv, e, zero_mv, dotProduct_zero]

/-- Remove the projection of each column onto the family A. -/
@[expose] def projectAway (g : Mat d) (A : Mat d m) (B : Mat d n) : Mat d n :=
  B - A.mm ((g.proj A).mm B)

/-- Smooth correction to orthonormal columns, provided the projection gives a positive family. -/
def finish (g : Mat d) (A : Mat d m) (B : Mat d n) : Mat d n :=
  let C := projectAway g A B
  C.mm (g.pull C).chol.inv

private lemma project_eq (h : Completes g A B) (ha : (g.pull A).det ≠ 0) :
    projectAway g A B = B := by
  apply ext_mv
  intro x
  rw [projectAway, sub_mv, mm_mv, mm_mv,
    (proj_zero_iff ha _).mpr (fun y => h.orth y x), mv_zero, sub_zero]

lemma Completes.project_posDef (h : Completes g A B) (ha : (g.pull A).det ≠ 0) :
    (g.pull (projectAway g A B)).PosDef := by
  rw [project_eq h ha, h.gram]; exact PosDef.one

lemma Completes.finish_eq (h : Completes g A B) (ha : (g.pull A).det ≠ 0) :
    finish g A B = B := by
  simp [finish, project_eq h ha, h.gram, chol_one]

private lemma normalize (ho : ∀ x y, g.bil (A.mv x) (B.mv y) = 0)
    (hp : (g.pull B).PosDef) : Completes g A (B.mm (g.pull B).chol.inv) where
  orth x y := by rw [mm_mv, ho]
  gram := by rw [pull_mm, hp.pull_chol_inv]

private lemma project_reg (ha : (g.pull A).det ≠ 0) (B : Mat d n) :
    CAt ⊤ (fun p => projectAway p.1 p.2.1 p.2.2) (g, A, B) := by
  have g' : CAt ⊤ Prod.fst (g, A, B) := contDiffAt_fst
  have a : CAt ⊤ (fun p => p.2.1) (g, A, B) := contDiffAt_snd.fst
  have b : CAt ⊤ (fun p => p.2.2) (g, A, B) := contDiffAt_snd.snd
  have pr : CAt ⊤ (fun p => p.1.proj p.2.1) (g, A, B) :=
    (proj_reg ha).comp (f := fun p => (p.1, p.2.1)) (g, A, B) (g'.prodMk a)
  exact b.sub (a.mm (pr.mm b))

lemma finish_ok_of_project (ha : (g.pull A).det ≠ 0)
    (hp : (g.pull (projectAway g A B)).PosDef) :
    ∀ᶠ p in 𝓝 (g, A, B), CAt ⊤ (fun q => finish q.1 q.2.1 q.2.2) p ∧
      (p.1.Symm → Completes p.1 p.2.1 (finish p.1 p.2.1 p.2.2)) := by
  have g' : CAt ⊤ Prod.fst (g, A, B) := contDiffAt_fst
  have ct := (g'.pull (project_reg ha B)).continuousAt
  filter_upwards [(g'.pull contDiffAt_snd.fst).det.continuousAt.eventually_ne ha,
    ct.eventually hp.eventually_chol_reg,
    ct.eventually (hp.chol_reg.det.continuousAt.eventually_ne hp.det_chol_pos.ne'),
    ct.eventually hp.eventually] with p ha' reg det' pos
  constructor
  · have r := project_reg ha' p.2.2
    exact r.mm (CAt.matInv (reg.comp p (CAt.pull contDiffAt_fst r)) det')
  intro hs
  apply normalize _ (pos (hs.pull _))
  intro x y
  rw [projectAway, sub_mv, mm_mv, mm_mv]
  exact orth_proj ha' _ _

lemma Completes.finish_ok (h : Completes g A B) (ha : (g.pull A).det ≠ 0) :
    ∀ᶠ p in 𝓝 (g, A, B), CAt ⊤ (fun q => finish q.1 q.2.1 q.2.2) p ∧
      (p.1.Symm → Completes p.1 p.2.1 (finish p.1 p.2.1 p.2.2)) :=
  finish_ok_of_project ha (h.project_posDef ha)

lemma exists_completes (hd : d = m + n) (hg : IsLorentz g) (ha : (g.pull A).det ≠ 0)
    (ht : ∃ x, (g.pull A).bil x x < 0) : ∃ B : Mat d n, Completes g A B := by
  let L := (g.proj A).clm.toLinearMap
  have rank (k : ℕ) : Module.finrank ℝ (X k) = k :=
    (Module.finrank_fintype_fun_eq_card ℝ).trans (Fintype.card_fin _)
  have ran : L.range = ⊤ := LinearMap.range_eq_top.mpr fun x =>
    ⟨A.mv x, show (g.proj A).mv _ = x by rw [← mm_mv, proj_mm ha, one_mv]⟩
  have dim := L.finrank_range_add_finrank_ker
  rw [ran, finrank_top, rank, rank] at dim
  let i := LinearEquiv.ofFinrankEq (R := ℝ) (X n) L.ker (by rw [rank]; omega)
  let B := ofCLM ((L.ker.subtype.comp i.toLinearMap).toContinuousLinearMap)
  have mv (y) : B.mv y = i y := mv_ofCLM _ y
  have orth (x y) : g.bil (A.mv x) (B.mv y) = 0 := by
    rw [mv]
    exact (proj_zero_iff ha _).mp (i y).property x
  refine ⟨_, normalize orth ⟨hg.symm.pull _, fun y ne => ?_⟩⟩
  obtain ⟨x, hx⟩ := ht
  rw [pull_bil] at hx ⊢
  refine hg.pos hx ?_ (orth _ _)
  rw [mv]
  exact fun e => (i.map_ne_zero_iff.mpr ne) (Subtype.ext e)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat

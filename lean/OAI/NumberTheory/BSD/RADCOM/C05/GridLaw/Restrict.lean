module

public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Law
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.API
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic

/-!
# Prefix restriction of limiting moment laws
-/

noncomputable section
open MeasureTheory Filter Topology
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.BSD.RADCOM.C05

namespace OAI.NumberTheory.BSD.RADCOM.C05.GridLaw
public section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {k : Kinds} {p : Pairs} {n m : ℕ} {β : ℝ} {M : ℕ → ℝ}
  {μ : Measure X} {ν : Measure Y}
  {g : X → HMat ℕ} {h : Y → HMat ℕ}

theorem IsShift.restrict (H : IsShift k p n M μ g) (m : ℕ) :
    IsShift k p m M μ (fun a ↦ (g a).pull (.diagId (p.axes m))) where
  valid a := ⟨HMat.on_pull_diagId .., HMat.Graded.pull (H.valid a).width (.diagId _)⟩
  hasMom := H.hasMom.comp (g := fun A ↦ A.pull (.diagId (p.axes m))) (by fun_prop)
  moment j r s := by
    refine le_trans (HasMom.avg_mono ?_ ?_ fun a ↦ ?_) (H.moment j r s)
    · exact (H.hasMom.comp (g := fun A ↦ A.pull (.diagId (p.axes m))) (by fun_prop)).comp
        (g := fun A ↦ ‖A r s‖ ^ j) (by fun_prop)
    · exact H.hasMom.comp (g := fun A ↦ ‖A r s‖ ^ j) (by fun_prop)
    · refine pow_le_pow_left₀ (norm_nonneg _) ?_ j
      rw [HMat.pull_diagId_apply]
      split
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _

theorem Law.restrict (H : Law k p n β M μ ν g h)
    {pool} (hp : p.Valid k pool) (hm : m ≤ n) :
    Law k p m β M μ ν
      (fun a ↦ (g a).pull (.diagId (p.axes m)))
      (fun a ↦ (h a).pull (.diagId (p.axes m))) := by
  let cut (x : QCol ℕ) := QMat.diagId (p.axes m) * x
  have active {c x} (hx : Active k c x) : Active k c (cut x) :=
    QMat.Graded.mul (.diagId _) hx
  have eq (x y : QCol ℕ) :
      (cut x).adj * p.pairing n * cut y = x.adj * p.pairing m * y := by
    unfold cut
    rw [QMat.adj_mul, QMat.adj_diagId, QMat.mul_assoc x.adj,
      hp.diagId_mul_pairing hm, ← QMat.mul_assoc, QMat.mul_assoc x.adj,
      hp.pairing_mul_diagId le_rfl]
  refine ⟨H.lane.restrict m, H.step.restrict m, ?_, ?_⟩
  · intro k c x hx
    simp only [HMat.pull_quad]
    exact H.orth c (cut ∘ x) ⟨fun i ↦ active (hx.active i), fun i j hi hj ↦
      (eq _ _).trans (hx.eq_zero i j hi hj)⟩
  · intro x y hx hy
    simpa only [eq, HMat.pull_quad] using H.mixed _ _ (active hx) (active hy)

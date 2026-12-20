module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.API
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval.Filling
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval.Product
import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.API
import OAI.NumberTheory.BSD.RADCOM.C12.Line.HN
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-! Evaluation gives a basis stage. -/

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase

open Coh Sheet CategoryTheory Filter
open scoped Quaternion

variable {W D : Coh} {a : ℕ} {I : Type} [Fintype I] {Z Z' : Type*}
  {c : CalBase W a I Z} {κ : Type*} {p : c.Germ κ}
  {r : κ → Z' → Z} {H : Ultrafilter κ} {s : Z' → ℍ}
  (T : Tower)

open Pen Topology

namespace Germ

private lemma width : sumWidth.Width {1,3} :=
  have h : (QMat.unitRow 1).Ray .M := QMat.Graded.unitRow (c := color) 1
  have h' : (QMat.unitRow 3).Ray .M := QMat.Graded.unitRow (c := color) 3
  (h.add h').width ((QMat.cols_unitRow (by simp)).add (QMat.cols_unitRow (by simp)))

namespace Good

variable [CubeLaw] [T.Bridge] [W.Linear KB] (h : p.Good r H s)
include h

private lemma unary_d (i ρ) :
    Tendsto (fun k => W.d ((p.unaryPen T r i ρ k).obj (.diagId {1})))
      H (𝓝 (‖p.reading s ρ i‖ ^ 2)) := by
  refine (h.unary ρ i).congr' ?_
  filter_upwards [h.unary_pic T i 1] with k e
  rw [one_pow, one_smul, one_smul] at e
  exact ((h.ex ..).d_congr e).symm

private lemma pair_d (i j ρ τ) :
    Tendsto (fun k => W.d ((p.pairPen T r i j ρ τ k).obj sumWidth))
      H (𝓝 (‖p.reading s ρ i + p.reading s τ j‖ ^ 2)) := by
  refine (h.pair ρ τ i j).congr' ?_
  filter_upwards [h.pair_pic T i j] with k e
  exact ((h.ex_pair ..).d_congr e).symm

variable [Pen.Laws] [FamilyService] [UPTheory] [Small.{1} κ]
  [T.Laws] [T.Levels] [W.Core] [D.Core] [D.Linear KB]
  (M : Limit H (fun _ => W) D) [M.Linear KB]

lemma stage : (p.stage r (p.unaryE T) M).Good s := by
  have pass (i ρ) :=
    (h.sandwich T i ρ).admissible.bPass M.toUltra {1}
  have fam (i ρ) := (h.sandwich T i ρ).family M
  have hz : 0 ∈ all {1} := HMat.Width.zero
  refine ⟨h.basis, fam, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro i ρ
    apply (pass i ρ).neutral hz
    refine Eventually.of_forall fun k => ?_
    dsimp only [unaryPen, pen, unaryE, Stencil.eval]
    rw [Stencil.line_zero]
    exact h.neutral k _
  · intro i ρ
    refine tendsto_nhds_unique ((pass i ρ).r hz)
      (tendsto_const_nhds.congr fun k => ((h.sandwich T i ρ).rank k 0).symm)
  · intro i ρ
    exact tendsto_nhds_unique ((pass i ρ).d (HMat.Width.diagId _)) (h.unary_d T i ρ)
  · intro i j ρ τ
    obtain ⟨a,e⟩ := h.joint T i j ρ τ
    have hp := h.sandwich_pair T i j ρ τ
    have pp := hp.admissible.bPass M.toUltra {1,3}
    have hj := (fam j τ).ren swap_color (fun j hj => by
      change swap j ∈ ({1} : Finset ℕ)
      rw [Finset.mem_singleton.mp hj]
      simp [swap])
    have hd : Disjoint ({1} : Finset ℕ) {3} := by simp
    have eq : ({1,3} : Finset ℕ) = {1} ∪ {3} := by decide
    exact (d_prod_of_joint (M := M) (pass i ρ) ((pass j τ).ren swap_color) pp
      (fam i ρ) hj (hp.family M) hd eq e width).trans
      (tendsto_nhds_unique (pp.d width) (h.pair_d T i j ρ τ))

end Good
end Germ

public theorem evaluation [CubeLaw] [Pen.Laws] [FamilyService] : EvalThm where
  eval := by
    intros
    rename_i h
    exact ⟨_, h.usable _, h.stage _ _⟩

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase

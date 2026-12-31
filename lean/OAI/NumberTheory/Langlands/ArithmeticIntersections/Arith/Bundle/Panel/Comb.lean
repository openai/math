module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.Move
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PanelTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor

public import OAI.NumberTheory.Langlands.Score.SbScore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Panel slopes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel

open scoped Ac

variable {R : Arith}

section

variable [R.Coherent] {A B : R.Bundle}

abbrev comb (x : A.Panel) : Score A.Cut := x.bundle.hn

variable {x : A.Panel} {y : B.Panel}

theorem comb_gt_map {f : Mor A.obj B.obj} (h : x ≤ y.pre f) (t : ℝ) :
    (A.map B f).push (x.comb.gt t) ≤ y.comb.gt t := by
  have hf : f.Sends x.sb y.sb := h
  have e := congrArg (x.bundle.map B) hf.restrict_incl
  rw [map_seq _ y.bundle, map_seq _ A, y.map_incl, x.map_incl] at e
  simp at e
  rw [← e, Score.gt]
  rw [Mor.gc]
  refine iSup_le fun s => iSup_le fun hs => ?_
  rw [← Mor.gc]
  exact (map_hn _ _ _ _).trans (Score.ge_le_gt _ hs)

theorem comb_mono : Monotone (fun x : A.Panel => x.comb) := by
  intro x y h
  rw [Score.le_iff_gt]
  intro t
  simpa using comb_gt_map (f := aid _) (x := x) (y := y) (by simpa) t

theorem comb_gt_move (e : IsoA A.obj B.obj) (x : A.Panel) (t : ℝ) :
    (move e x).comb.gt t = (A.map B e.hom).push (x.comb.gt t) := by
  refine le_antisymm ?_ (comb_gt_map ?_ _)
  · change _ ≤ (A.mapIso B e).hom.push _
    rw [IsoA.push_eq_pull, ← Mor.gc]
    exact comb_gt_map (f := e.inv) le_rfl t
  · rw [move_apply, undo]

end

theorem comb_top [R.Coherent] (A : R.Bundle) :
    (⊤ : A.Panel).comb = A.hn := by
  have e : (⊤ : A.Panel).bundle.degree = A.degree := by
    ext p
    change (⊤ : A.Panel).bundle.d _ = A.d _
    rw [← d_form, ← A.d_form]
    change (⊤ : A.Panel).form.d _ = _
    rw [form_top]
  exact congrArg Degree.hn e

variable [R.Compatible] {A B : R.Bundle}

theorem comb_tensor (x : A.Panel) (y : B.Panel) :
    (x.tensor y).comb = x.comb.tensor y.comb := by
  have e : (x.tensor y).bundle.degree = (x.bundle.tensor y.bundle).degree := by
    ext p
    change (x.tensor y).bundle.d _ = (x.bundle.tensor y.bundle).d _
    rw [← d_form, ← (x.bundle.tensor y.bundle).d_form, ← tensor_form]
    change (x.tensor y).form.d _ = _
    rw [form_tensor]
    rfl
  exact (congrArg Degree.hn e).trans (x.bundle.hn_tensor _)

theorem comb_gt_cyl (x : A.Panel) (h : B.Neutral) (t : ℝ) :
    (x.tensor (⊤ : B.Panel)).comb.gt t = (x.comb.gt t).tensor ⊤ := by
  rw [comb_tensor,comb_top,B.hn_eq_zero.mpr h,Score.tensor,IndepPair.tensor_zero,
    RankHom.gt_mapScore,Sb.tensor_top]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel

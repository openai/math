module
public import OAI.NumberTheory.BSD.RADCOM.C13.Amp.BoostDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Amp.Lift
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C13.Amp.Restore
import OAI.NumberTheory.BSD.RADCOM.C13.Amp.LiftDegree
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD
import OAI.NumberTheory.BSD.RADCOM.C13.MixedBasic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Cost

/-!
# Amplification by lifting
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Amp

open Sheet OAI.NumberTheory.HeckeWeil.AR Pen

variable {T : Tower} {W : Coh} {d : ℕ}
variable {M : Marks d} {B : Pen T W.C} {N : HMat ℕ → W.G.Cut}
variable {ta tw : ℚ} {ν ρ : ℝ}

namespace Context

variable (h : Context M B ta tw ν ρ N) (r : Row B)
variable [T.Laws] [Steps] [W.Metric]
include h

private lemma charge {u v} (hu : u ∈ B.dom) (hp : (W.slope (B.obj u)).put 0 = 0)
    (hv : v-r.y ∈ B.dom) {g} (hg : g ∈ T.H (v-u)) (i : Fin d)
    {c e : ℚ} (hc : 0 ≤ c) (he : 0 ≤ e) :
    let k := kick M i c e
    (c * ν - e) * r.miss N u v g ≤
      B.cutDeg N (k+u) - W.deg (B.obj (k+u)) (r.lift N (k+u) (k+v) g) + B.qdeg N u := by
  have reg : (B.slice M.free u).RegCut (fun w => r.lift N (w+u) (w+v) g) := by
    intro w hw
    apply h.lift_reg r hw.2
    rw [add_sub_assoc]
    exact ((h.free_slice hv).ge hw.1).2
  have energy := h.energy _ hu reg (h.reg.slice ..) (h.lift_free r hu hv hg)
    (h.lex.slice ..) (fun _ _ => inf_le_left) i hc he
  dsimp only [cutDeg, slice_obj] at energy
  simp only [zero_add] at energy
  have le := (h.lift_reg r hu hv g).deg_le_d hp
  dsimp only [Row.miss, kick, qdeg, Coh.qdeg, cutDeg]
  linarith only [energy, le]

omit h [T.Laws] [Steps] [W.Metric] in
private lemma kick_width (M : Marks d) (i : Fin d) (c e : ℚ) :
    (kick M i c e).Width M.free := by
  rw [kick, QMat.sq_unitRow, QMat.sq_unitRow]
  exact (((HMat.Width.diagId _).mono (by simp)).rat_smul _).sub
    (((HMat.Width.diagId _).mono (by simp)).rat_smul _)

variable {a w : Fin d → ℚ} (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i)
include ha hw

private lemma charge_center (hm : M.diag a w-r.y ∈ B.dom) (t)
    {J} (hJ : J.Step) (onJ : J.On B.supp) {g} (hg : g ∈ T.H J) (i)
    {c e : ℚ} (hc : 0 ≤ c) (he : 0 ≤ e) :
    let k := kick M i c e
    let S := k + M.center a w t
    let V := k + (M.center a w t + J)
    (c * ν - e) * r.miss N (M.diag a w) (M.diag a w+J) g ≤
      B.cutDeg N S - W.deg (B.obj S) (r.lift N S V g) + B.qdeg N (M.diag a w) := by
  have hu := h.center ha hw t
  have eq : (M.center a w t).onSet M.markers = (M.diag a w).onSet M.markers :=
    (h.marks.center_onSet_markers ..).trans (M.width_diag ..).on.onSet_eq.symm
  have hv : M.center a w t-r.y ∈ B.dom := by
    have y := (h.width hu).sub (r.step.width r.on_)
    rw [h.supp] at y
    rw [h.dom_eq] at hm ⊢
    apply mixedDom.change hm y
    rw [HMat.onSet_sub, HMat.onSet_sub, eq]
  have cons : B.qdeg N (M.center a w t) = B.qdeg N (M.diag a w) :=
    congrArg₂ (· - ·) (h.conserved ha hw t) (h.conservedN ha hw t)
  rw [h.miss_eq r onJ hJ hg hm hv eq.symm, ← cons]
  apply h.charge r hu (h.put ha hw t) _ _ i hc he
  · rw [add_sub_right_comm]
    exact h.add_step hv onJ hJ
  · simpa

variable [W.Strict] {j : Fin d} {q : ℚ} (hq : 0 < q)
    (ey : r.y = q • (QMat.unitRow (M.Y j)).sq)
include hq ey

lemma lifting (hm : M.diag a w-r.y ∈ B.dom)
    {v} (hb : Boost M ta tw ν a w r.y (v-M.diag a w))
    (hv : v-r.y ∈ B.dom) {g} (hg : g ∈ T.H (v-M.diag a w)) :
    (B.gen.map (M.diag a w) v g).map (N (M.diag a w)) ≤ r.span N v := by
  obtain ⟨b,w',hx,hy,boost⟩ := hb
  obtain ⟨L,gain⟩ := h.lift_gain_uniform r hx hy hq ey
  have hu := h.diag ha hw
  rw [← gap_eq_zero]
  apply le_antisymm _ (gap_nonneg ..)
  rw [← h.miss_gap r hu]
  let loss := r.miss N (M.diag a w) v g
  by_contra! hp : 0 < loss
  let D := L + B.qdeg N (M.diag a w)
  obtain ⟨K,hK⟩ := exists_gt (D / (loss/2))
  obtain ⟨i,c,e,t,t',J,P,hc,he,hbig,hJ,onJ,hP,onP,le,eq⟩ := boost (max 0 K)
  rw [← h.supp] at onJ
  have gt := (div_lt_iff₀ (half_pos hp)).mp
    (hK.trans_le ((le_max_right ..).trans hbig))
  have small {s} (hs : s ∈ T.H J) :
      r.miss N (M.diag a w) (M.diag a w + J) s < loss / 2 := by
    have hS := ((h.free_slice (h.center ha hw t)).ge (kick_width M i c e)).2
    have ch := h.charge_center r ha hw hm t hJ onJ hs i hc he
    have low := ch.trans (add_le_add (gain t' hS eq s (by simpa)) le_rfl)
    exact lt_of_mul_lt_mul_left (low.trans_lt gt) ((le_max_left ..).trans hbig)
  obtain ⟨s,s',p⟩ := T.exists_pencil hJ
  have hm' : M.diag a w + J - r.y ∈ B.dom := by
    rw [add_sub_right_comm]
    exact h.add_step hm onJ hJ
  exact (h.restore r hu hm' hv hJ hP onP le p hg).not_gt
    ((add_lt_add (small p.left) (small p.right)).trans_eq (add_halves loss))

omit ey in
lemma boosted {y Q v : HMat ℕ}
    (ey : y = q • (QMat.unitRow (M.Y j)).sq)
    (onY : y.On B.supp) (hy : y.Step)
    (hm : M.diag a w-y ∈ B.dom)
    (hb : Boost M ta tw ν a w y (v-M.diag a w))
    (hz : (v-M.diag a w).Step)
    (hQ : Q ∈ B.dom) (ev : v = Q+y+y)
    (pv : (W.slope (B.obj v)).put 0 = 0)
    (pQ : (W.slope (B.obj Q)).put 0 = 0) :
    B.qdeg N (M.diag a w) ≤ 2 * B.qdeg N (Q+y) := by
  subst v
  obtain ⟨s,t,p⟩ := T.exists_pencil hy
  let row : Row B := ⟨y,s,t,onY,hy,p⟩
  have hv : Q+y+y-y ∈ B.dom := by simpa using h.nextY row hQ
  obtain ⟨_,_,p'⟩ := T.exists_pencil hz
  refine le_trans ?_ (h.cost_span row hQ pQ)
  exact h.lex.qdeg_le_of_pencil h.toLex.toSeparated h.reg (h.diag ha hw) (h.of_mid row hv)
    hz p' (h.span_reg row hv) (h.span_le row hv)
    (h.lifting row ha hw hq ey hm hb hv p'.left)
    (h.lifting row ha hw hq ey hm hb hv p'.right) pv

end Context
end OAI.NumberTheory.BSD.RADCOM.C13.Amp

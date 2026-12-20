module
public import OAI.NumberTheory.BSD.RADCOM.C13.Amp.Lift
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Cost
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Plus

/-!
# Degree bound for the lifting condition

Inductively estimate degree losses in the middle object of a
pencil sequence. Transfer bound to the target, then to any
source of a section into that target.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Amp

open Sheet OAI.NumberTheory.HeckeWeil.AR Pen

variable {T : Tower} {W : Coh} {d : ℕ}
variable {M : Marks d} {B : Pen T W.C} {N : HMat ℕ → W.G.Cut}
variable {ta tw : ℚ} {ν ρ : ℝ}

namespace Row

variable (r : Row B)

private abbrev mid (Q) := B.obj (Q+r.y) ⊞ B.obj (Q+r.y)

private abbrev out (Q) := W.η.arr (B.row Q r.y r.s r.t)

private abbrev box (X : HMat ℕ → W.G.Cut) (Q) :=
  (B.gen.obj (Q+r.y)).box (B.gen.obj (Q+r.y)) (X (Q+r.y)) (X (Q+r.y))

/-- In the pencil sequence at Q: for any cut of the middle object
mapping into X, imposing X on both coordinates loses at most K. -/
private structure Loss (X : HMat ℕ → W.G.Cut) (Q : HMat ℕ) (K : ℝ) : Prop where
  reg : W.Reg (r.mid Q) (r.box X Q)
  bound {C} : W.Reg (r.mid Q) C → (r.out Q).map C ≤ X (Q+r.y+r.y) →
    W.deg (r.mid Q) C ≤ W.deg (r.mid Q) (C ⊓ r.box X Q) + K

private lemma out_row [W.Strict] (Q) : r.out Q = B.gen.row Q r.y r.s r.t := by
  rwₒ [out, Pen.row, Map.arr_copair, Map.arr_negT]
  rfl

private lemma out_box [W.Strict] (X Q) :
    (r.out Q).map (r.box X Q) = r.span X (Q+r.y+r.y) := by
  rw [r.out_row, box, map_row_box, span, add_sub_cancel_right]

variable {r} {X Y : HMat ℕ → W.G.Cut} {Q} {K L : ℝ}

private lemma Loss.congr (h : r.Loss X Q K)
    (e : X (Q+r.y) = Y (Q+r.y)) (f : X (Q+r.y+r.y) = Y (Q+r.y+r.y)) :
    r.Loss Y Q K where
  reg := by rw [box, ← e]; exact h.reg
  bound hc hc' := by rw [box, ← e]; exact h.bound hc (f.symm ▸ hc')

private lemma Loss.inf (hx : r.Loss X Q K) (hy : r.Loss Y Q L) :
    r.Loss (X ⊓ Y) Q (K+L) := by
  have e : r.box (X ⊓ Y) Q = r.box X Q ⊓ r.box Y Q := Ob.box_inf ..
  refine ⟨e.symm ▸ hx.reg.inf hy.reg, ?_⟩
  intro C hc hc'
  rw [e, ← inf_assoc, add_comm K, ← add_assoc]
  exact (hx.bound hc (hc'.trans inf_le_left)).trans
    (add_le_add (hy.bound (hc.inf hx.reg) ((Arr.map_mono _ inf_le_left).trans
      (hc'.trans inf_le_right))) le_rfl)

end Row

namespace Context

variable (h : Context M B ta tw ν ρ N) (r : Row B)
variable {Q : HMat ℕ}
include h

private lemma loss_full [W.Strict] (hq : Q ∈ B.dom) : r.Loss B.gen.full Q 0 := by
  have x := h.bun.regCut_full (h.nextY r hq)
  refine ⟨x.box x, ?_⟩
  intro C hc _
  rw [add_zero, Row.box, Pen.full, Ob.box_full_full, gen_obj, inf_eq_left.mpr hc.le_plus]

section

variable (hq : Q ∈ B.dom)
include hq

private lemma exactAt : B.ExAt Q r.y r.s r.t := h.exAt hq r.on_ r.step r.pen

private lemma deg_preimage {A} (x : W.Reg (B.obj (Q+r.y+r.y)) A) :
    W.deg (r.mid Q) ((r.out Q).comap A) =
      W.deg (B.obj (Q+r.y+r.y)) A + W.d (B.obj Q) := by
  have e := h.exactAt r hq
  rw [Row.out, x.deg_comap_of_epi (B.row_on ..) e.epi,
    ← e.eq, W.charge.im, W.charge.arr_mono e.mono, src_col]
  rfl

variable [W.Metric] (hp : (W.slope (B.obj Q)).put 0 = 0)
include hp

private lemma deg_mid {C} (x : W.Reg (r.mid Q) C) :
    W.deg (r.mid Q) C ≤ W.d (B.obj Q) + W.deg (B.obj (Q+r.y+r.y)) ((r.out Q).map C) := by
  have e := h.exactAt r hq
  exact (W.deg_exact (B.col_on ..) (B.row_on ..) e.toExact e.mono x).trans
    (add_le_add ((x.comap (h.bun hq) (B.col_on ..)).deg_le_d hp) le_rfl)

variable [W.Strict]

private lemma deg_box :
    2 * B.cutDeg N (Q+r.y) ≤ W.d (B.obj Q) +
      W.deg (B.obj (Q+r.y+r.y)) (r.span N (Q+r.y+r.y)) := by
  have x := h.reg (h.nextY r hq)
  rw [← r.out_box, cutDeg, two_mul, ← x.deg_box x]
  exact h.deg_mid r hq hp (x.box x)

lemma cost_span :
    W.qdeg (B.obj (Q+r.y+r.y)) (r.span N (Q+r.y+r.y)) ≤ 2 * B.qdeg N (Q+r.y) := by
  change _ - _ ≤ 2 * (W.d _ - B.cutDeg N _)
  linarith only [(h.exactAt r hq).d_affine, h.deg_box r hq hp]

private lemma loss_primary {X} (x : Primary M B ta tw X) :
    r.Loss X Q (W.d (B.obj Q) - B.cutDeg X Q + diff₂ (B.cutDeg X) Q r.y) := by
  have hv := h.nextY r hq
  have hw := h.nextY r hv
  have z := x.reg hv
  refine ⟨z.box z, ?_⟩
  have eq : (r.out Q).map (r.box X Q) = X (Q+r.y+r.y) := by
    rw [r.out_row]
    refine le_antisymm (x.flat.map_row hv hw r.pen) ?_
    rw [Row.box, map_row_box]
    exact x.flat.generate hq hv hw r.step r.pen
  intro C hc hc'
  have bx : W.Reg (r.mid Q) (r.box X Q) := z.box z
  have d := h.deg_mid r hq hp (hc.sup bx)
  rw [Arr.map_sup, eq, sup_eq_right.mpr hc'] at d
  have e : W.deg (r.mid Q) (r.box X Q) = _ := z.deg_box z
  unfold diff₂ cutDeg
  linarith only [d, W.supermod hc bx, e]

private lemma span_gain {K A} (loss : r.Loss N Q K)
    (x : W.Reg (B.obj (Q+r.y+r.y)) A)
    (le : r.span N (Q+r.y+r.y) ≤ A) (le' : A ≤ N (Q+r.y+r.y)) :
    W.deg (B.obj (Q+r.y+r.y)) A ≤
      W.deg (B.obj (Q+r.y+r.y)) (r.span N (Q+r.y+r.y)) + K := by
  have boxle : r.box N Q ≤ (r.out Q).comap A := by
    rw [← Arr.map_le_iff_le_comap, r.out_box]
    · exact le
    · rw [Row.out, Map.src_arr, src_row]
      exact loss.reg.le
  have pre : W.Reg (r.mid Q) ((r.out Q).comap A) :=
    x.comap loss.reg.bundle (B.row_on ..)
  have loss' := loss.bound pre (by rw [Arr.map_comap]; exact inf_le_right.trans le')
  rw [h.deg_preimage r hq x, inf_eq_right.mpr boxle] at loss'
  have d := h.deg_mid r hq hp loss.reg
  rw [r.out_box] at d
  linarith only [loss', d]

private lemma lift_gain {K} (loss : r.Loss N Q K)
    {u} (hu : u ∈ B.dom) {g} (hg : g ∈ T.H (Q+r.y+r.y-u)) :
    B.cutDeg N u - W.deg (B.obj u) (r.lift N u (Q+r.y+r.y) g) ≤ K := by
  have hv := h.nextY r hq
  have hw := h.nextY r hv
  have hv' : Q+r.y+r.y-r.y ∈ B.dom := by simpa using hv
  have x := h.reg hu
  have y := h.span_reg r hv'
  have bound := h.span_gain r hq hp loss
    (y.sup (x.map (h.bun hw) (B.map_on _ _ g))) le_sup_left
    (sup_le (h.span_le r hv') (h.lex.action hu hw hg))
  rw [Row.lift, gen_map, cutDeg]
  linarith only [bound, W.map_supermod (B.map_on _ _ g) x y]

end

variable [W.Metric] [W.Strict] {a w : Fin d → ℚ}

private lemma exists_loss (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i)
    {i} {q : ℚ} (hq : 0 < q) (ey : r.y = q • (QMat.unitRow (M.Y i)).sq) :
    ∃ K, ∀ t, r.Loss N (M.center a w t) K := by
  refine h.joint.induct (P := fun X => ∃ K, ∀ t, r.Loss X (M.center a w t) K)
    ⟨_, fun t => h.loss_full r (h.center ha hw t)⟩ ?_ ?_ ?_
  · intro X x
    let D := M.diag a w
    refine ⟨W.d (B.obj D) - B.cutDeg X D + diff₂ (B.cutDeg X) D r.y, fun t => ?_⟩
    have hc := h.center ha hw t
    have e : (M.center a w t).onSet M.markers = D.onSet M.markers :=
      (h.marks.center_onSet_markers ..).trans (M.width_diag a w).on.onSet_eq.symm
    have s := x.second _ hc D (h.diag ha hw) e i hq
    dsimp only at s
    rw [← ey] at s
    have l := h.loss_primary r hc (h.put ha hw t) x
    have ed := h.conserved ha hw t
    dsimp only at ed
    rwa [ed, x.conserved ha hw t, s] at l
  · rintro _ _ ⟨_,hx⟩ ⟨_,hy⟩
    exact ⟨_, fun t => (hx t).inf (hy t)⟩
  · rintro _ _ e ⟨_,hx⟩
    refine ⟨_, fun t => (hx t).congr (e ?_) (e ?_)⟩
    · exact h.nextY r (h.center ha hw t)
    · exact h.nextY r (h.nextY r (h.center ha hw t))

lemma lift_gain_uniform (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i)
    {i} {q : ℚ} (hq : 0 < q) (ey : r.y = q • (QMat.unitRow (M.Y i)).sq) :
    ∃ K, ∀ t {u v}, u ∈ B.dom → v = M.center a w t + r.y + r.y →
      ∀ g ∈ T.H (v-u),
        B.cutDeg N u - W.deg (B.obj u) (r.lift N u v g) ≤ K := by
  obtain ⟨K,hK⟩ := h.exists_loss r ha hw hq ey
  use K
  rintro t u _ hu rfl g hg
  exact h.lift_gain r (h.center ha hw t) (h.put ha hw t) (hK t) hu hg

end Context
end OAI.NumberTheory.BSD.RADCOM.C13.Amp

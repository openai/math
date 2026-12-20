module

public import OAI.NumberTheory.BSD.C11.A.Slate.Surface
public import OAI.NumberTheory.BSD.C11.A.Center.Cost
public import OAI.NumberTheory.BSD.C11.GradeColumn.Sheet
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.BSD.C05.Energy.Grad.Grade
import OAI.NumberTheory.BSD.C11.D.Joint.ChartRepeat
import OAI.NumberTheory.BSD.C11.A.Center.Initial
import OAI.NumberTheory.BSD.C11.Script.MeanCell
import OAI.NumberTheory.BSD.C11.Script.BookTensor
import OAI.NumberTheory.BSD.C11.Script.GradeBook

/-!
# Variance cost repeated on columns

For a flat net with a Slate's bundle laws known on its principal cells,
we bound the visible variances on a column lift and linearization, using
a diamond on the net and direct-sum splitting on the column.

In addition we identify summed variance costs under tensoring and
apply these results to column grades over a Pick.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD

open HeckeWeil.AR ShaFiniteness

variable {I : Type} [PartialOrder I]

namespace Net.Flat

open LowerSet

variable {L : Type*} [RankLat L] {N : Net I L} {D : Degree L}
variable (h : N.Flat D)
include h

lemma lawBetween_single {i s t} (hst : Single i s t) :
    D.lawBetween (N s) (N t) = D.lawBetween (N.lo i) (N.hi i) := by
  have e := D.lawBetween_diamond_eq (h.reg (Iic i)) (h.reg s) (h.diamond _ _).eq
  rw [← map_inf, ← map_sup, inf_comm, sup_comm, hst.inf_Iic, hst.sup_Iic] at e
  exact e.symm

lemma law_cell [Fintype I] (i : I) :
    (D.cell h.gradingRegular (N.idxEquiv i)).law = D.lawBetween (N.lo i) (N.hi i) := by
  rw [D.law_cell]
  exact h.lawBetween_single (single_grading i)

end Net.Flat

variable [Fintype I]
variable {G : Stage} [G.Full]

namespace Mural.Columns

variable {X Y : G.Obj} {m : Mural I X Y} {s : Sheet X} {t : Sheet Y} {e : s.idx ≃ t.idx}
variable {n : Mural I s.obj t.obj} (h : m.Columns s t e n)
include h

lemma law_cell {D : ColumnChart X} (hd : m.net.Flat D.base)
    (hb : D.base.RegularUSC) (hs : (D.d s).RegularUSC) (i : I) :
    ((D.d s).cell (h.flat hd).gradingRegular (n.net.idxEquiv i)).law =
      (D.base.lawBetween (m.net.lo i) (m.net.hi i)).amp (Nat.card s.idx) := by
  let := Fintype.ofFinite s.idx
  have hf := h.flat hd
  refine Law.ext_call fun x => ?_
  rw [hf.law_cell, hs.call_lawBetween (hf.reg_lo i) (n.net.lo_le_hi _) (hf.reg_hi i),
      Law.call_amp _ (by positivity),
      hb.call_lawBetween (hd.reg_lo i) (m.net.lo_le_hi _) (hd.reg_hi i)]
  simp only [Net.lo, Net.hi, h.net, Stage.Obj.Iso.cut_eq_map]
  simpa [Net.lo, Net.hi, Nat.card_eq_fintype_card] using
    (D.piSplit s).callBetween (fun _ => hd.reg_lo i) (fun _ => m.net.lo_le_hi _) x

end Mural.Columns

open scoped ENNReal

namespace Degree

variable {L : Type*} [RankLat L]

def gradeVar (D : Degree L) (g : Grading L) : ℝ≥0∞ :=
  ∑ i, (D.lawBetween (g.lo i) (g.hi i)).eVar

variable {D : Degree L} {g : Grading L}

lemma gradeVar_cell (hg : D.GradingRegular g) :
    D.gradeVar g = ∑ i, (D.cell hg i).law.eVar := by
  simp only [gradeVar, D.law_cell]

lemma RegularUSC.gradeVar_lt_top (h : D.RegularUSC) (hg : D.GradingRegular g) :
    D.gradeVar g < ∞ ↔ (D.graded hg).Finite := by
  simp only [gradeVar_cell hg, ENNReal.sum_lt_top, Finset.mem_univ, forall_true_left,
    Law.eVar_lt_top, ← (h.cell hg _).finite_iff, Degree.graded, finite_pi]

lemma Finite.energy_shift_eq (h : D.Finite) (s : ℝ) :
    2 * (D.shift s).energy =
      D.law.eVar.toReal + total L * (D.mean + s)^2 := by
  have he := Law.second_eq h.sq_law
  rw [h.second_law, Law.avg, h.mean_law, h.mass_law, ← Degree.mean] at he
  rw [D.energy_shift h, mul_add, he, Law.eVar_toReal, ← D.total_mul_mean]
  ring

lemma energy_gShift {hg : D.GradingRegular g} (h : (D.graded hg).Finite)
    (s : g.I → ℝ) :
    2 * (D.gShift hg s).energy =
      (D.gradeVar g).toReal + ∑ i, total (g.Cell i) * (D.cellMean g i + s i)^2 := by
  have f := (finite_pi _).mp h
  rw [gShift, energy_pi _ (fun i => (f i).shift _), Finset.mul_sum,
      gradeVar_cell hg, ENNReal.toReal_sum (fun i _ => (Law.eVar_lt_top.mpr (f i).sq_law).ne),
      ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [(f i).energy_shift_eq, mean_cell]

end Degree

namespace C11.Slate

variable [G.Tensor] {κ : Type} {X : G.Obj} (S : Slate X κ)
variable (w : Word X κ)

/-- Sum of unnormalized bundle variances on principal cells. -/
def bundleVar (N : Net I w.obj.Cut) (x : QCol w.axis) : ℝ≥0∞ :=
  ∑ i, (S.bLaw w x (N.lo i) (N.hi i)).eVar

variable [G.TensorFlat] [G.TensorVol] [Fintype κ] [DecidableEq κ]
variable {S} {β : Set.Ioc (0:ℝ) 1}

lemma Blue.sheet_variance [Paints.DraftAPI] (h : S.Blue β)
    {Y : G.Obj} {m : Mural I w.obj Y}
    {s : Sheet w.obj} {t : Sheet Y} {e : s.idx ≃ t.idx}
    {n : Mural I s.obj t.obj} (hc : m.Columns s t e n)
    (x : QCol w.axis) (hd : m.net.Flat ((S.col w).base.probe x)) :
    (((S.col w).d s).probe x).gradeVar n.net.grading ≤
      Nat.card s.idx * S.bundleVar w m.net x := by
  change (((S.col w).probe x).d s).gradeVar _ ≤ _
  change m.net.Flat ((S.col w).probe x).base at hd
  rw [Degree.gradeVar_cell (hc.flat hd).gradingRegular, bundleVar, Finset.mul_sum,
      ← Equiv.sum_comp n.net.idxEquiv]
  have hb := h.regularUSC_base w x
  have hs := h.regularUSC w s x
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hc.law_cell hd hb hs, Law.eVar_amp, ENNReal.ofReal_natCast]
  exact mul_le_mul_right (h.law_spec.eVar_le w x hb (hd.reg_lo _) (hd.reg_hi _)
    (m.net.lo_le_hi _)) _

namespace Blue

variable (h : S.Blue β)
include h

private lemma sum_mass (N : Net I w.obj.Cut) (x : QCol w.axis)
    (hn : N.QFlat (S.col w).base) :
    ∑ i, ENNReal.ofReal (S.bLaw w x (N.lo i) (N.hi i)).mass = 1 := by
  simp_rw [h.law_spec.mass w x (hn.reg_lo _) (hn.reg_hi _) (N.lo_le_hi _)]
  change ∑ i, ENNReal.ofReal (N.wt i) = _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => N.wt_nonneg i), N.sum_wt_top]
  simp [w.obj_vol_one h.vol]

private lemma bundleVar_tens {J : Type} [PartialOrder J] [Fintype J]
    (v : Word X κ)
    (N : Net I w.obj.Cut) (M : Net J v.obj.Cut)
    (hn : N.QFlat (S.col w).base) (hm : M.QFlat (S.col v).base)
    (x : QCol w.axis) (y : QCol v.axis) :
    S.bundleVar (w.add v) (N.tens M) (Matrix.fromRows x y) =
      S.bundleVar w N x + S.bundleVar v M y := by
  simp only [bundleVar, Fintype.sum_prod_type, Net.tens_lo, Net.tens_hi]
  simp_rw [h.law_spec.tensor w v x y (hn.reg_lo _) (hn.reg_hi _) (N.lo_le_hi _)
    (hm.reg_lo _) (hm.reg_hi _) (M.lo_le_hi _)]
  simp only [Law.eVar_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [h.sum_mass w N x hn, h.sum_mass v M y hm, mul_one, one_mul]

lemma bundleVar_zero (N : Net I w.obj.Cut) (hn : N.QFlat (S.col w).base) :
    S.bundleVar w N 0 = 0 := by
  unfold bundleVar
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h.law_spec.bLaw_zero w (hn.reg_lo _) (hn.reg_hi _) (N.lo_le_hi _),
    Law.eVar_amp, Law.eVar_one, mul_zero]

omit h [G.TensorFlat] [G.TensorVol] [Fintype κ] [DecidableEq κ] in
private lemma bundleVar_matches {J : Type} [PartialOrder J] [Fintype J]
    {Y : G.Obj} {m : Mural I w.obj Y} {n : Mural J w.obj Y} {e : I ≃o J}
    (hm : m.Matches n e (.refl _) (.refl _)) (x : QCol w.axis) :
    S.bundleVar w m.net x = S.bundleVar w n.net x :=
  Fintype.sum_equiv e.toEquiv _ _ fun i => by
    simp [← hm.lo, ← hm.hi]

lemma bundleVar_book {Y : G.Obj} {m : Mural I X Y}
    (b : Book m) (hm : m.net.QFlat S.toScript.base.base)
    (u : Duo X Y κ) (x : QCol u.axis) :
    S.bundleVar u.left (b.mur u).net x =
      ∑ i, S.bundleVar (.one ..) m.net (u.localize x i) := by
  induction u using Duo.induction with
  | one =>
    refine (bundleVar_matches (S := S) (.one ..) b.one x).trans ?_
    exact (Fintype.sum_unique (fun _ : Unit => S.bundleVar (.one ..) m.net x)).symm
  | add u v hu hv =>
    refine (bundleVar_matches (S := S) (u.add v).left (b.add _ _) x).trans ?_
    rw [Mural.net_tens, ← Matrix.fromRows_toRows x]
    refine (h.bundleVar_tens u.left v.left _ _
      (h.warps.qFlat b hm u) (h.warps.qFlat b hm v) ..).trans ?_
    rw [hu, hv]
    exact (Fintype.sum_sum_type (fun i : u.idx ⊕ v.idx => S.bundleVar (.one ..) m.net
      ((u.add v).localize (Matrix.fromRows x.toRows₁ x.toRows₂) i))).symm
  | perm u v e hu =>
    let y := x.submatrix (u.permAxis v.toShape e) id
    have hv : S.bundleVar u.left (b.mur u).net y = S.bundleVar v.left (b.mur v).net x := by
      have hq := h.warps.qFlat b hm u
      have p := b.perm u v e
      unfold bundleVar
      refine Fintype.sum_equiv (u.permCells v.toShape e).toEquiv _ _ fun j => ?_
      rw [show y = x.submatrix (u.left.permAxis v.left.toShape e) id from rfl,
          h.law_spec.perm u.left v.left e x (hq.reg_lo _) (hq.reg_hi _) ((b.mur u).net.lo_le_hi _)]
      rw [Stage.Obj.Iso.cut_eq_map, Stage.Obj.Iso.cut_eq_map, p.lo, p.hi]
      rfl
    rw [← hv, hu]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [show u.localize y i = _ from u.localize_perm v.toShape e x i]

end Blue
end C11.Slate

namespace C11.Pick

variable [G.Tensor] {ℓ : Type} (P : Pick G ℓ)

def varAt (x : QCol P.ι) : ℝ≥0∞ :=
  P.S.bundleVar (.one ..) P.net x

/-- Sum of letter bundle variance costs. -/
def wordVar (w : Shape (Fin 2)) (x : QCol w.axis) : ℝ≥0∞ :=
  ∑ i, P.varAt (P.m * w.localize x i)

namespace Good

variable [G.TensorFlat] [G.TensorVol] {P} {β : Set.Ioc (0:ℝ) 1} (h : P.Good β)
include h

lemma varAt_zero : P.varAt 0 = 0 :=
  h.blue.bundleVar_zero (.one ..) P.net h.flat

lemma varAt_lt_top (x) : P.varAt x < ∞ :=
  ENNReal.sum_lt_top.mpr fun l _ => lt_top_iff_ne_top.mpr (h.bVar l x)

lemma wordVar_lt_top (w : Shape (Fin 2)) (x) : P.wordVar w x < ∞ :=
  ENNReal.sum_lt_top.mpr fun _ _ => h.varAt_lt_top _

open Paints

variable (b : Book P.mural) (w : Duo P.X P.Y (Fin 2))
    {s : Sheet w.left.obj} {t : Sheet w.right.obj}
    {e : s.idx ≃ t.idx} {n : Mural (w.idx → P.L) s.obj t.obj}

lemma column_regular (hc : (b.mur w).Columns s t e n) :
    ((P.initial.col w.left).d s).GradingRegular n.net.grading :=
  (h.column_flat b w hc).gradingRegular

variable [DraftAPI]

private lemma gradeVar_original (hc : (b.mur w).Columns s t e n)
    (x : QCol (w.rebase P.ι).axis) :
    (((P.S.col (w.left.rebase P.ι)).d s).probe x).gradeVar n.net.grading ≤
      Nat.card t.idx * ∑ i, P.varAt ((w.rebase P.ι).localize x i) := by
  have hq := h.blue.warps.qFlat b h.flat (w.rebase P.ι)
  have hle := h.blue.sheet_variance (w.rebase P.ι).left (columns_rebase b w hc) x (hq.probe x)
  rw [h.blue.bundleVar_book b h.flat, Nat.card_congr e] at hle
  exact hle

lemma gradeVar (hc : (b.mur w).Columns s t e n) (x : QCol w.axis) :
    (((P.initial.col w.left).d s).probe x).gradeVar n.net.grading ≤
      Nat.card t.idx * P.wordVar w x := by
  rw [P.initial_d, QDegree.probe_rebase]
  refine (h.gradeVar_original b w hc (w.up P.m * x)).trans_eq ?_
  simp_rw [w.localize_up_mul]
  rfl

lemma finite_graded_original (hc : (b.mur w).Columns s t e n)
    (x : QCol (w.rebase P.ι).axis) :
    ((((P.S.col (w.left.rebase P.ι)).d s).probe x).graded
      (g := n.net.grading) (h.column_regular b w hc)).Finite :=
  ((h.blue.regularUSC (w.left.rebase P.ι) s x).gradeVar_lt_top _).mp <|
    (h.gradeVar_original b w hc x).trans_lt <|
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
        (ENNReal.sum_lt_top.mpr fun _ _ => h.varAt_lt_top _)

lemma gradeVar_toReal (hc : (b.mur w).Columns s t e n) (x : QCol w.axis) :
    ((((P.initial.col w.left).d s).probe x).gradeVar n.net.grading).toReal ≤
      Nat.card t.idx * (P.wordVar w x).toReal := by
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (h.wordVar_lt_top w x)).ne
    (h.gradeVar b w hc x)
  simpa using hle

end Good
end C11.Pick
end OAI.NumberTheory.BSD

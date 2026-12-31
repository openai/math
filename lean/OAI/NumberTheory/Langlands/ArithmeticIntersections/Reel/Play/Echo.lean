module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Play
public import OAI.NumberTheory.Langlands.STFun.LocalTensor.LocalExactFGTensor
public import OAI.NumberTheory.Langlands.FBLMSCell
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.CLaws
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
Cell dictionary for extending ordinary FB along a length-preserving Play.
See also LocalExactCForm for operations without basing.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Play

open CategoryTheory.Langlands Geometry.Langlands Langlands

open Langlands.LForm Langlands.EBT.Cell
open scoped Langlands.Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LengthComplete C]
  {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LocalCore D]
    [SemTensor D] [TailTensor D] [LengthComplete D]
  [GenericKit.{0}]
variable (p : Play C D) {P Q R : FG C} {L N : LForm P} {M : LForm Q} (x : Cell L)

omit [LengthComplete C] [LengthComplete D] [GenericKit] in
lemma scale : p.F.Scales 1 :=
  ⟨p.good.exact, fun _ => (p.len_eq _).trans (one_mul _).symm, zero_le_one⟩

@[expose] section

abbrev fg := p.good.fg p.scale

abbrev form (L : LForm P) : LForm (p.fg P) := p.good.form p.scale L

abbrev echo (x : Cell L) : Cell (p.form L) := p.good.cell p.scale x

end

lemma exact_fg : p.fg.Exact := p.good.fg_exact p.scale

lemma isometry_echo : Isometry (p.echo (L := L)) := p.good.cell_isometry p.scale

lemma echo_zero : p.echo (0 : Cell L) = 0 := p.good.cell_zero p.scale

lemma gap_echo (y) : gap (p.echo x) (p.echo y) = gap x y := p.good.cell_gap ..

lemma rdist_echo (y) : rdist (p.echo x) (p.echo y) = rdist x y := by
  simp only [rdist, gap_echo]

lemma rk_echo : rk (p.echo x) = rk x := by
  have a := p.gap_echo x 0
  have b := p.gap_echo 0 x
  simp [gap, echo_zero, inf_comm] at a b
  linarith

lemma echo_shift (t) : p.echo (shift x t) = shift (p.echo x) t := p.good.cell_shift ..

lemma echo_sup (y) : p.echo (x ⊔ y) = p.echo x ⊔ p.echo y := p.good.cell_sup ..

lemma echo_inf (y) : p.echo (x ⊓ y) = p.echo x ⊓ p.echo y := p.good.cell_inf ..

omit [LocalCore C] [SemTensor C] [TailTensor C] in
lemma back (e : N = L) : EBT.Same (Finish.mk L) (Finish.mk N) := by
  subst e
  exact .refl _

omit [LocalCore C] [SemTensor C] [TailTensor C] in
lemma rk_back (e : N = L) : rk (rebase (back e) x) = rk x := by
  subst e
  rfl

lemma echo_reframe (e : IsoA P Q) :
    p.echo (Cell.reframe e x) =
      rebase (back (p.good.form_reframe p.scale L e)) (Cell.reframe (p.fg.iso e) (p.echo x)) :=
  EBT.Cell.ext (p.good.cform_reframe p.scale x.val e)

lemma same_form (h : EBT.Same (Finish.mk L) (Finish.mk N)) :
    EBT.Same (Finish.mk (p.form L)) (Finish.mk (p.form N)) := by
  unfold form
  rwa [← p.good.cform_mk, ← p.good.cform_mk, p.good.cform_same]

lemma echo_rebase (h : EBT.Same (Finish.mk L) (Finish.mk N)) :
    p.echo (rebase h x) = rebase (p.same_form h) (p.echo x) := rfl

lemma echo_project {f : Mor P Q} (h : f.Epic) :
    p.echo (Cell.project h x) = rebase (back (p.good.form_project p.scale L h))
      (Cell.project (p.exact_fg.map_epic h) (p.echo x)) :=
  EBT.Cell.ext (p.good.cform_project p.scale x.val h)

lemma echo_restrict {f : Mor Q P} (h : f.Monic) :
    p.echo (Cell.restrict h x) = rebase (back (p.good.form_restrict p.scale L h))
      (Cell.restrict (p.exact_fg.map_monic h) (p.echo x)) :=
  EBT.Cell.ext (p.good.cform_restrict p.scale x.val h)

lemma echo_tensor (y : Cell M) :
    p.echo (Cell.tensor x y) = rebase (back (p.good.form_tensor p.scale L M))
      (Cell.reframe (p.good.mul p.scale P Q) (Cell.tensor (p.echo x) (p.echo y))) :=
  EBT.Cell.ext (p.good.cform_tensor p.scale x.val y.val)

lemma form_sum (L : LForm P) (M : LForm Q) : p.form (L.sum M) =
    ((p.form L).sum (p.form M)).reframe (p.fg.bipIso P Q).symm := by
  unfold form fg
  rw [← p.good.form_sum]
  simp [← LForm.reframe_trans]

lemma echo_sum (y : Cell M) :
    p.echo (Cell.sum x y) = rebase (back (p.form_sum L M))
      (Cell.reframe (p.fg.bipIso P Q).symm (Cell.sum (p.echo x) (p.echo y))) := by
  apply EBT.Cell.ext
  change p.good.cform _ (CForm.sum x.val y.val) = CForm.reframe (p.fg.bipIso P Q).symm
    (CForm.sum (p.good.cform _ x.val) (p.good.cform _ y.val))
  unfold fg
  rw [← p.good.cform_sum, CForm.reframe_symm]

lemma echo_asCell [LMS.CompletionTheory.{0}] {A : Row (FB C)} (u : FB.system C A) :
    p.echo (A.asCell u) = rebase (back (p.good.form_base p.scale A.obj))
      ((p.rows.row A).asCell (p.emb u)) := by
  refine A.dense_point.induction_on u (isClosed_eq ?_ ?_) ?_
  · exact p.isometry_echo.continuous.comp A.asCell.continuous
  · exact (isometry_rebase _).continuous.comp
      ((p.rows.row A).asCell.continuous.comp (p.emb.isometry A).continuous)
  intro T
  rw [p.emb_pt, Row.asCell_point, Row.asCell_point]
  apply EBT.Cell.ext
  change p.good.cform _ (Finish.mk ((baseChart _).put T)) =
    Finish.mk ((baseChart _).put (p.good.bl T))
  simp [p.good.cform_mk, Chart.put, baseChart, p.good.form_bl]

variable [BT.AptAPI.{0}]

lemma echo_interp (y : Cell L) (t) :
    p.echo (interp x y t) = interp (p.echo x) (p.echo y) t := by
  have := BT.cat (Cell L)
  have := BT.cat (Cell (p.form L))
  exact p.isometry_echo.interp x y t

end Play

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

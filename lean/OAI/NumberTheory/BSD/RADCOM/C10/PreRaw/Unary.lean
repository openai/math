module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Slopes
import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter
import OAI.NumberTheory.BSD.RADCOM.Pressure.Host
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Unary readout; coefficient action on the letter; lifted spectator actions
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]
namespace Letter
variable {E : Engine} (L : Letter E)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [Nonempty I] [Nonempty J] [Nonempty K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem reg_letter {u} : L.quat.letter.row.Reg u ↔ E.Regular L.s L.a u := by
  change (L.vd L.X.oneCol.asWord).Reg u ↔ _
  rw [Ob.Col.asWord_oneCol]
  exact L.unary.reg.trans (L.live.reg_rename _ L.sub_one L.sub_one_rev)

theorem hor_letter (x) :
    L.hor L.X.oneCol.asWord (combine fun _ => x) =
      E.D.D (E.obj L.s (allH (pad L.a x)) (-L.g.quad x)) := by
  rw [hor, Ob.Col.asWord_oneCol, L.valid.horizontal_oneCol,
    L.realize.wordObj_unary _ (), L.obj]
  rfl

private theorem push_one (x : QCol L.σ) :
    (QMat.select (Prod.mk () : L.σ → Unit × L.σ)).adj * x = combine (fun _ : Unit => x) := by
  have q : (QMat.select (Prod.mk () : L.σ → Unit × L.σ)).adj = QMat.select Prod.snd := by
    refine QMat.ext ?_
    rintro ⟨⟨⟩,i⟩ j
    simp [QMat.adj_apply, QMat.select_apply, eq_comm]
    split <;> simp
  rw [q]
  exact QMat.ext (QMat.select_mul_apply Prod.snd x)

theorem degree_letter {u} (hu : L.quat.letter.row.Reg u) :
    L.quat.letter.row.deg u = (E.vertical L.s L.a L.g).deg u := by
  apply HMat.eq_of_quad
  intro x
  change (((L.vd L.X.oneCol.asWord).deg u).select (Prod.mk ())).quad x = _
  have h : (L.vd L.X.oneCol.asWord).Reg u := hu
  rw [HMat.select,HMat.push_quad,L.push_one, ← L.deg h, L.hor_letter,
    L.live.degree (E.atH _ x) L.g (L.reg_letter.mp hu)]

theorem full_horizontal (A : (L.W I).Col) (m) :
    (L.realize.horizontal A m).FullOn A.total.full := by
  have f := L.valid.form_amp m A
  have g := Coh.chart_law E.D
  rw [← f.eta]
  exact ⟨Coh.chart_closed _ f.bundle, g.full f.bundle, fun h => g.le h⟩

theorem full_hor (A : (L.W I).Col) (x) : (L.hor A x).FullOn A.total.full :=
  L.full_horizontal A _

theorem slope_display (A : (L.W I).Col) (x) :
    (L.display.h A x).slope = (L.hor A x).slope :=
  Deg.slope_comap_Iic (fun _ => (L.full_hor A x).le) (fun _ => rfl)

theorem slope_letter (x) :
    (L.display.h L.X.oneCol.asWord (combine fun _ => x)).slope =
      (((E.S.read L.a L.s.y).h x).seg L.s.s.lo L.s.s.hi).shift (-L.g.quad x) := by
  rw [L.slope_display, L.hor_letter]
  exact L.live.slope ..

theorem slope_one (x) :
    ((L.display.one Unit).h x).slope = (L.display.h L.X.oneCol.asWord x).slope := by
  rw [Ob.Col.asWord_oneCol]
  rfl

theorem coeff {f} (hf : L.s.Arrow L.s f) (x) :
    (L.quat.words.letter x).Integral L.X.oneCol L.X.oneCol f :=
  (Chart.rebase_integral_iff (c := L.quat.words.chart (fun _ : Unit => x)) L.X.word_unary f).mpr
    (L.integral L.unary L.unary (hf.rename _) (combine fun _ => x))

theorem spectates {p : E.P L.C} {Y} {z : E.Φ.Link} (h : p.On Y) (e : L.s = p.amp z) :
    L.quat.words.Spectates Y z := by
  intro I _ _ _ x a ha
  have hf := h.spectate z ha
  rw [← e] at hf
  have g := L.frame (L.W I).oneCol
  have i := g.table.ofRoot.comp (hf.comp g.table.toRoot)
  have o := L.on.root I
  rw [Arr.comp_id (hf.on.src.trans o.obj), Arr.id_comp (hf.on.tgt.trans o.obj)] at i
  exact L.integral g g i (combine x)

end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine

module
public import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Step
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.API
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Fine
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.SecService
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathFacts
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeEmbed
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Integrality
import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnLemmas
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.SecCom
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Tight

/-!
# Section degree bounds and the transverse equality

At samples: gauged path sections have degree zero. Grading-then-limit
sections thus have nonnegative degree uncentered. When matched, they
have explicit degree-shift to the centered system, zero transverse to
the path. By centered neutrality this gives equality.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet OAI.NumberTheory.HeckeWeil.AR C11EC AG

section
variable {C : Sheet} [C.Ab] [C.Linear KB] {W : C.Ob}
variable [Chart.FreeTheory]
variable {I : Type} [Fintype I] {P : GaugeOp W I} {c : Chart W.columnShell ℝ}

theorem GaugeOp.Fine.sec_nonneg [SecService] [PathFacts]
    (h : P.Fine c) (hc : c.Law) (col : c.Columns) (zero : ∀ A, c.d A = 0)
    (hi : P.Integral c.free W.familyBase)
    (a v) {B d} (ht : IsTwist B d) (hd : 0 < d) {V : Finset Γ} (hv : d < V.card) :
    c.Reg (W.colsCol V) (P.sec a v B d V) ∧
      0 ≤ c.deg (W.colsCol V) (P.sec a v B d V) := by
  have ii : P.Integral c W.oneCol :=
    fun _ => hc.embed_integral.mp (hi _)
  have ig (t) : c.Isom W.oneCol W.oneCol (P.arrow t) := by
    apply hc.embed_isom.mp
    exact (h.gauged t).change_src h.good.law
      (hi.objL h.good.law h.good.full h.good.presentable (P.base_spec t))
  have tight := P.tight_secArr_integral hc ii ht hd a v hv
    (col.stable (W.colsCol (Fin d.toNat))) (col.stable (W.colsCol V)) ig
  have mono := (SecService.sec P).mono_secArr ht hd a v hv
  exact ⟨tight.im hc, ((tight.deg_im_mono hc mono).trans (zero _)).ge⟩

variable [C.Length] [C.Complete] [Label.ColumnShift.API]
variable {α : Type} [MeasurableSpace α] [Nonempty α] {L : Label W.End α}
  {d : Chart W.columnShell ℝ} {g : α → ℝ}

theorem GaugeOp.Fine.comm_shift (h : P.Fine c)
    (s : L.ColumnShift c d g) (E) : P.Comm (L.event E) := by
  have aux {p : W.End} (r : c.Rational W.oneCol W.oneCol p.arr) :
      Commute (L.event E) p := by
    have m := s.inter r
    rw [L.column_oneCol] at m
    exact Ob.Hom.ext (m.comm E).symm
  exact ⟨fun _ => aux (h.rational_actor s.law _), fun _ => aux (h.rational_arrow s.law _)⟩

theorem GaugeOp.Fine.of_shift (h : P.Fine c)
    (s : L.ColumnShift c d g) : P.Fine d :=
  h.transfer ⟨s.law', s.reg_eq, fun i => s.free_int.mp i, fun t => s.free_tight.mp t⟩

end

section
variable {Ω : Type*} {C : Ω → Sheet} [∀ n, (C n).Linear KB] {X : ∀ n, (C n).Ob}
variable {D : Sheet} [D.Linear KB] [D.Length] [D.Ranked] {W : D.Ob}
variable {α Λ : Type} [MeasurableSpace α] [Nonempty α]
variable {I : Type} [Fintype I]
variable {P : ∀ n, GaugeOp (X n) I} {Q : GaugeOp W I} {gr : GrAssign X W}
  {sel : Selector W.End Λ} {L : Label W.End α} {T : Λ → Matrix I I ℤ}

theorem GrAssign.MatchAt.eventRanks [GaugeOp.SecService]
    {v} (m : gr.MatchAt P sel T Q v) (sym : ∀ t, (T t).IsSymm)
    (comm : ∀ E, Q.Comm (L.event E)) (a) {B d V} (ht : IsTwist B d)
    (h : Large T v d V) :
    L.EventRanks (W.colsCol V) sel (gr.grSec P a v B d V) (fun t => d + qval (T t) v) := by
  intro t E he
  rw [Label.proj_column]
  change len (((L.event E).cols V).arr.map _) = _
  have aux (Y) :
      ((L.event E).cols V).arr.map (((sel {t}).cols V).arr.map Y) =
      ((L.event E).cols V).arr.map Y := by
    rw [← Arr.map_comp, ← Ob.Hom.arr_mul, ← Ob.Hom.cols_mul, he]
  rw [← aux, m a ht h t, aux]
  exact (comm E).len_map_sec (ht.add (isTwist_adj (sym t) _ _)) (h.pos_add t) a v (h.lt_add t)

end

namespace Assign.Valid

variable [UPTheory] {u : Ultrafilter ℕ} {C D : Sheet}
  [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB]
  [D.Ab] [D.Tensor] [D.Rectangle] [D.Length] [D.Complete] [D.Linear KB] [D.Linear ℂ]
  {F : (UP u (fun _ => C)).Map D} [F.PP] [F.Sym]
  {β : Beta} {S : Finset TBin} [Nonempty S] {s : ℕ → Sample C β}
  {w : Step F β} {L : Label w.l.tgt.End GVal} {A : Assign s w}
variable [Chart.FreeTheory] [GaugeOp.SecService] [PathFacts] [Label.ColumnShift.API]
variable (ha : A.Valid S s w L) (hw : w.Valid s) (hl : GradeStep S s w L)
include ha hw hl

section Word

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {P : ∀ n, GaugeOp ((s n).W.word I) (I × Fin 2)}
  (hp : ∀ n p, (P n).Fine ((s n).plane.words.chart p))
  (hi : ∀ n p, (P n).Integral ((s n).plane.words.chart p).free ((s n).W.word I).familyBase)
include hp hi

theorem nonneg (a v) {B d V} (ht : IsTwist B d)
    (h : Large (wordBin (S := S)) v d V) (p : I → PProbe) :
    let X := (A.word I).grSec P a v B d V
    let z := (w.l.tgt.word I).colsCol V
    (w.unc.words.chart p).Reg z X ∧ (w.cen.words.chart p).Reg z X ∧
      0 ≤ (w.unc.words.chart p).deg z X := by
  intro X z
  obtain ⟨r,g⟩ : (w.unc.words.chart p).Reg z X ∧
      0 ≤ (w.unc.words.chart p).deg z X :=
    ha.lower I V (fun n q =>
      let j := hw.seq.plane.stage n
      (hp n q).sec_nonneg (j.law.law _) (j.law.columns _) (j.total _) (hi n q) a v ht h.pos h.lt) p
  have e : (w.cen.words.chart p).Reg = (w.unc.words.chart p).Reg :=
    (hl.coupled.columnShift hw.cen.law hw.unc.law (PProbe.qs p) (PProbe.xs p)).reg_eq
  exact ⟨r, by rwa [e], g⟩

variable [D.ProductLength] [CoupledPlane.API]

theorem transverse {Q : GaugeOp (w.l.tgt.word I) (I × Fin 2)}
    (comm : ∀ E, Q.Comm ((L.power I).event E)) {v}
    (m : (A.word I).MatchAt P (L.wordSel S I) wordBin Q v)
    (a) {B d V} (ht : IsTwist B d)
    (h : Large (wordBin (S := S)) v d V)
    {p : I → PProbe} (perp : ∀ i, ∑ j, (v (i, j) : ℝ) * (p i).x j = 0) :
    let X := (A.word I).grSec P a v B d V
    let z := (w.l.tgt.word I).colsCol V
    (w.unc.words.chart p).deg z X = 0 ∧ (w.cen.words.chart p).deg z X = 0 := by
  intro X z
  obtain ⟨ru,rc,g⟩ := ha.nonneg hw hl hp hi a v ht h p
  have e := hl.coupled.degree_shift v d (q := PProbe.qs p) (x := PProbe.xs p) ru
    (m.eventRanks (ha.setup I).symm comm a ht h)
  have sum : (∑ i, (∑ j, (v (i,j) : ℝ) * PProbe.xs p (i,j)) ^ 2) = 0 := by
    simp [PProbe.xs, perp]
  rw [sum, mul_zero, add_zero] at e
  have zero : (w.cen.words.chart p).deg z X = 0 :=
    le_antisymm (hw.cen.nonpos p rc) (g.trans_eq e)
  exact ⟨e.trans zero, zero⟩

end Word

variable [D.ProductLength] [CoupledPlane.API]

theorem letter_transverse
    {P : ∀ n, GaugeOp (s n).W (Fin 2)}
    (hp : ∀ n p, (P n).Fine ((s n).plane.words.letter p))
    (hi : ∀ n p, (P n).Integral ((s n).plane.words.letter p).free (s n).W.familyBase)
    {Q : GaugeOp w.l.tgt (Fin 2)} (comm : ∀ E, Q.Comm (L.event E)) {v}
    (m : A.letter.MatchAt P (L.gradeSel S) (fun t => t.val) Q v)
    (a) {B d V} (ht : IsTwist B d) (h : Large (fun t : S => t.val) v d V)
    {p : PProbe} (perp : ∑ j, (v j : ℝ) * p.x j = 0) :
    let X := A.letter.grSec P a v B d V
    let z := w.l.tgt.colsCol V
    (w.cen.words.letter p).Reg z X ∧ (w.cen.words.letter p).deg z X = 0 := by
  intro X z
  obtain ⟨ru,g⟩ : (w.unc.words.letter p).Reg z X ∧
      0 ≤ (w.unc.words.letter p).deg z X :=
    ha.lower_letter V (fun n q =>
      let j := hw.seq.plane.stage n
      (hp n q).sec_nonneg (j.law.law_letter _) (j.law.columns_letter _)
        (Words.ZeroTotal.letter j.total _) (hi n q) a v ht h.pos h.lt) p
  have e := hl.coupled.letter_degree_shift v d ru
    (m.eventRanks ha.setup_letter.symm comm a ht h)
  rw [perp, zero_pow (by decide), mul_zero, add_zero] at e
  rw [← (hl.coupled.letter_columnShift hw.cen.law hw.unc.law p).reg_eq] at ru
  exact ⟨ru, le_antisymm (Words.Nonpos.letter hw.cen.nonpos p ru) (g.trans_eq e)⟩

end Assign.Valid
end OAI.NumberTheory.BSD.RADCOM.C11

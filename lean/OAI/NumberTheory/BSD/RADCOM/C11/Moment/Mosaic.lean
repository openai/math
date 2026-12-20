module
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Directions
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.PlaneEval
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Patch
public import OAI.NumberTheory.BSD.RADCOM.Selector.Stack
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeEmbed
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnLemmas
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.API
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Integrality

/-!
# The ribbon in the limit

Take the selector patch of all limit ribbons.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet C11EC

variable {β : Beta} {C : Sheet} [C.Ab] [C.Linear KB]

abbrev std (W : C.Ob) (ι : Type) [Finite ι] : W.columnShell.Free :=
  W.columnShell.embed (W.colsCol ι)

section
variable {W : C.Ob} {I : Type} [Fintype I] {A : Matrix I (Fin 2) ℤ}
    {p q} [DecidableEq Γ] {c : Incidence A p q} {B T} {r : Realization c B T}
    [Chart.FreeTheory] {P : GaugeOp W I} {d : Chart W.columnShell ℝ}

omit [DecidableEq Γ] in
theorem EvalHyp.rat_mtrx (h : EvalHyp P d)
    {ι κ : Type} [Finite ι] [Finite κ] (M : Matrix κ ι KB) :
    d.free.Rational (std W ι) (std W κ) (W.mtrx M) :=
  h.law.embed_rational.mpr
    (h.columns.integral_mtrx h.law (h.scalars trivial) M).toRational

theorem Ribbon.Eval.rat_Y {R} (hr : Ribbon.Eval R r P d.Reg) (h : EvalHyp P d) :
    d.free.Rational R.Y (std W (middle B)) (W.cols (middle B)).id := by
  rw [hr.Y_eq]
  have h1 := h.rat.obj h.good.law h.good.full h.good.presentable
    (s := W.colsStack (middle B)) (fun _ => rfl) (P.frame_spec r.H)
  have h2 := h.rat.amp h.good.law h.good.full
    (s := W.colsStack (middle B)) (fun _ => rfl)
  have h3 := h.law.embed_stable.mpr (h.columns.stable (W.colsCol (middle B)))
  exact h1.rerat_tgt h.good.law (h2.isom_total h.good.law h3).toRational

end

variable [C.Length] [C.Complete] [C.Tensor] [C.Rectangle] {W : C.Ob}
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {ε : I → ℤ}
variable {c : Chamber} {S : Finset TBin} [Nonempty S] [DecidableEq Γ]

structure Mosaic (sys : c.System S ε)
    (w : Plane β W) (L : Label W.End GVal) (Q : WordOps W) where
  law_w : w.Law
  valid_Q : Q.Valid w.words
  patch : Patch ((W.word I).columnShell.free (w.chart I).Reg) (I → S)
  law (p : I → PProbe) : patch.Law (w.words.chart p).free
  std_sel (ι : Type) [Finite ι] :
    patch.sel (std (W.word I) ι) = (L.wordSel S I).cols ι
  R : (I → S) → Ribbon C (W.word I).columnShell.Free
  eval (t) : (R t).Eval (sys.lim t) (Q.point I) (w.chart I).Reg

namespace Mosaic
variable {sys : c.System S ε} {w : Plane β W} {L : Label W.End GVal} {Q : WordOps W}
variable (m : Mosaic sys w L Q)

def ribbon := m.patch.ribbon m.R

lemma P_eq (i) : m.ribbon.P i = std (W.word I) (sys.inc.pos i).ambient :=
  m.patch.obj_const' (fun t => (m.eval t).P_eq i)

lemma N_eq (i) : m.ribbon.N i = std (W.word I) (sys.inc.neg i).ambient :=
  m.patch.obj_const' (fun t => (m.eval t).N_eq i)

include m in
lemma hyp (p : I → PProbe) : EvalHyp (Q.point I) (w.words.chart p) :=
  EvalHyp.word m.law_w m.valid_Q p

lemma R_exact (t) (p : I → PProbe) : (m.R t).Exact (w.words.chart p).free :=
  (m.eval t).exact _ rfl (m.hyp p)

lemma cutP (i) : (m.ribbon.a i).im =
    ((L.wordSel S I).cols (sys.inc.pos i).ambient).glue
      (fun t => (sys.inc.pos i).sec (Q.point I) (wordBin t)) := by
  rw [← m.std_sel]
  simp_rw [← fun t => (m.eval t).cutP i]
  exact (m.law 0).im_glue (fun t => (m.eval t).P_eq i)
    (fun t => ((m.R_exact t 0).tight_a i).toRational)

lemma cutN (i) : (m.ribbon.b i).ker =
    ((L.wordSel S I).cols (sys.inc.neg i).ambient).glue
      (fun t => (sys.inc.neg i).sec (Q.point I) (wordBin t)) := by
  rw [← m.std_sel]
  simp_rw [← fun t => (m.eval t).cutN i]
  exact (m.law 0).ker_glue (fun t => (m.eval t).N_eq i)
    (fun t => ((m.R_exact t 0).tight_b i).toRational)

variable [Chart.FreeTheory]

lemma coeff (i j) : m.ribbon.c i j = (W.word I).mtrx (sys.inc.coeff i j) :=
  (m.law 0).const (fun t => (m.eval t).P_eq i) (fun t => (m.eval t).N_eq j)
    (fun t => (m.eval t).coeff i j) ((m.hyp 0).rat_mtrx _)

lemma exact_word (p : I → PProbe) : m.ribbon.Exact (w.words.chart p).free := by
  apply (m.law p).exact (fun t => m.R_exact t p)
  intro i j t
  rw [(m.eval t).P_eq, (m.eval t).N_eq, (m.eval t).coeff]
  exact (m.hyp p).rat_mtrx _

omit [C.Ab] [C.Linear KB] [C.Length] [C.Complete] [C.Rectangle] [Chart.FreeTheory] [DecidableEq Γ] in
lemma probe_test_sq_free (z) :
    ((probe I w).free.test (β.sq z) :
      Chart ((W.word I).columnShell.free (w.chart I).Reg) ℝ) =
    (w.words.chart (fun _ : I => ⟨1,z⟩)).free :=
  (Chart.free_test (probe I w) _).symm.trans
    (congrArg Chart.mk (congrArg (fun d (A : (W.word I).columnShell.Free) => d.free.D A) (probe_test_sq I w z)))

lemma exact (X) (hX : 0 ≤ X) : m.ribbon.Exact ((probe I w).free.test X) := by
  refine Ribbon.all_exact ?_ ?_ _ hX
  · intro z
    erw [probe_test_sq_free]
    exact (m.law _).law
  · intro z
    erw [probe_test_sq_free]
    exact m.exact_word _

lemma Y_rat (t) :
    (w.words.chart (0 : I → PProbe)).free.Rational (m.R t).Y
      (std (W.word I) (middle (c.shift t))) ((W.word I).cols (middle (c.shift t))).id :=
  (m.eval t).rat_Y (m.hyp 0)

lemma Y_sel (t E) :
    (m.patch.sel (m.R t).Y E).arr =
      ((L.wordSel S I).cols (middle (c.shift t)) E).arr := by
  rw [← m.std_sel]
  have h := (m.law 0).natural (m.Y_rat t)
  have hh := h.comm E
  have := h.on
  rwₒ [Arr.id_comp, Arr.comp_id] at hh
  exact hh

theorem exists_mosaic [Label.ColumnShift.API] [Evaluator]
    {cen : Plane β W} (hc : cen.words.Law) (hw : w.Law)
    (hl : CoupledPlane S cen w L) (hq : Q.Valid w.words)
    (hs : ∀ t : I → S, (wordBin t).IsSymm) :
    Nonempty (Mosaic sys w L Q) := by
  choose R hR using fun t => (Evaluator.evaluate (sys.lim t) (hs t)
    (Q.point I) (w.chart I).Reg).2
  let patch : Patch ((W.word I).columnShell.free (w.chart I).Reg) (I → S) := {
    sel := fun A => ((L.power I).free A).selOf _ (GVal.bins_measurable S)
    q := (w.chart I).famShapes }
  have h (p : I → PProbe) :=
    Label.ColumnShift.symm (hl.columnShift hc hw.law (PProbe.qs p) (PProbe.xs p))
  refine ⟨hw, hq, patch, fun p => ?_, ?_, R, hR⟩
  · refine ⟨Chart.FreeTheory.law (h p).law, Chart.FreeTheory.full (h p).law, ?_, ?_⟩
    · exact fun ha E => (h p).free_integral ha (GVal.bins S ⁻¹' E)
    · exact fun hf => ⟨hf.on, fun E => ((h p).free_inter hf).comm (GVal.bins S ⁻¹' E)⟩
  · intro ι _
    apply Selector.ext; intro E; apply Ob.Hom.ext
    change ((L.power I).free ((W.word I).columnShell.embed ((W.word I).colsCol ι))).proj (GVal.bins S ⁻¹' E) = _
    rw [(h 0).embed]
    exact Label.proj_column _ _ _

end Mosaic
end OAI.NumberTheory.BSD.RADCOM.C11.Moment

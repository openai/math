module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.Fits
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Sandwich
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ChartAPI
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Good
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Twist
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.GoodBasic
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Naturality
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.EvalExact
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnLemmas

/-!
# Evaluating bundle sandwiches

Scores for two lines control the intermediate vector bundle.
Amplify the line scores, then compare the evaluations by tight
maps intertwining the amplified labels. Bounds are integrated on
the law with *intermediate* amplification factor, costing nothing
for large rank of the outer estimates.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Op
open Sheet AG

variable {k : Type} [Field k] {X : Space k} {C : Sheet}
  [C.Linear k] [C.Length] [C.Complete]
  {W : C.Ob} {S : Shell C} {c : Chart S ℝ} {q : S.Shapes} {F : S.F}
  {P : Op W X}
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : C.Stack ι} {t : C.Stack κ} {U : Bundle X ι}
  {α : Type} [MeasurableSpace α] [Nonempty α] {J : Label W.End α}

omit [DecidableEq ι] in
lemma intertwines_arr (hz : ∀ E, P.Centralizes (J.event E))
    (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W) (e g f) :
    (J.column ⟨_,s,hs⟩).Intertwines (J.column ⟨_,t,ht⟩) (P.arr s t e g f) := by
  refine ⟨⟨rfl,rfl⟩, fun E => ?_⟩
  rw [J.proj_column, J.proj_column]
  exact (s.opMat_natural t s t (P.mat e g f) (P.mat e g f)
    (fun _ => J.proj E) (fun _ => J.proj E)
    (fun i => by rw [hs]; exact J.on_proj E)
    (fun i => by rw [ht]; exact J.on_proj E)
    (fun _ _ => congrArg Ob.Hom.arr (hz E _).eq)).symm

variable [C.Ab]

lemma Good.integral_label (h : P.Good c q F) (hz : ∀ E, P.Centralizes (J.event E))
    (hi : J.Integral c F)
    (hs : ∀ i, s.part i = W) {e} (he : P.Frame U e) :
    (J.column ⟨_,s,hs⟩).Integral c (P.obj q F s U e) := by
  intro E
  rw [J.proj_column]
  exact h.integral_diag_of_centralizes (hz E) (hi E) hs he

variable [Label.Scored.ChartAPI]

lemma Good.exists_scored_copies (h : P.Good c q F)
    {L : Line X} {u} (hu : P.LFrame L u) {a : α → ℝ}
    (ha : J.Scored (c.D (P.objL q F L u)) a)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ e, P.Frame ((Bundle.free X ι).twist L) e ∧
      (J.cols ι).Scored (c.D (P.obj q F (W.colsStack ι) ((Bundle.free X ι).twist L) e)) a := by
  refine ⟨u • 1, (P.frame_one (ι := ι)).twist hu, ?_⟩
  rw [J.cols_eq_label]
  exact Label.Scored.stack h.law (h.stable_free_twist hu (fun _ => rfl))
    ha.measurable (fun _ => ha)

theorem Good.sandwich [Label.Sandwich.API] (h : P.Good c q F)
    (hz : ∀ E, P.Centralizes (J.event E)) (hi : J.Integral c F)
    (hs : ∀ i, s.part i = W) {e} (he : P.Frame U e)
    {L M : Line X} (fit : U.Fits L M)
    {u v} (hu : P.LFrame L u) (hv : P.LFrame M v) {a b : α → ℝ}
    (ha : J.Scored (c.D (P.objL q F L u)) a)
    (hb : J.Scored (c.D (P.objL q F M v)) b) :
    (J.column ⟨_,s,hs⟩).Sandwich (c.D (P.obj q F s U e)) a b := by
  obtain ⟨A,_,_,f,hf,ef⟩ := fit.lower
  obtain ⟨B,_,_,g,hg,mg⟩ := fit.upper
  obtain ⟨_,hA,sA⟩ := h.exists_scored_copies hu ha A
  obtain ⟨_,hB,sB⟩ := h.exists_scored_copies hv hb B
  have atype (i) : (W.colsStack A).part i = W := rfl
  have btype (i) : (W.colsStack B).part i = W := rfl
  exact Label.Sandwich.of_tight h.law (h.integral_label hz hi hs he)
    (h.tight_epi atype hs hA he hf ef) (P.arr_epi atype hs hA he hf ef)
    (intertwines_arr hz atype hs ..) sA
    (h.tight_mono hs btype he hB hg mg) (P.arr_mono hs btype he hB hg mg)
    (intertwines_arr hz hs btype ..) sB

end OAI.NumberTheory.BSD.RADCOM.C11.Op

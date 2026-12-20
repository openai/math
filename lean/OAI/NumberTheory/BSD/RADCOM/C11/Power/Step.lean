module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Stable
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Grade
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry
import OAI.NumberTheory.BSD.RADCOM.C11.Power.PowerFacts
import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColAmp
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Amp
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackStack

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Diag
universe u

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W T D : Coh} [W.Here] [T.Here] [D.Here]
  {F : W.Strong T} {L : Joint U T D} [Shifted L]
  {G : QGroup} {P γ : Type} [Zero P] [Finite γ] {f : D.G.Fil γ}
  {t : P → Z G → P} {σ : P → γ → ℝ} {r r' : Realize G F L P}
  {w : Words f.base P} {w' : Words f.gr P}

/-- In an H-compatible configuration we require witness compatibility too. -/
structure PairGrade (f : D.G.Fil γ) (s : γ → ℝ) (H : Prop)
    (A A' : D.C.Ob) (Q Q' : Pack F L) : Prop where
  bundle : BundleGrade f s A A'
  pack : H → PackGrade f s Q Q'

structure RealStep (f : D.G.Fil γ) (t : P → Z G → P) (σ : P → γ → ℝ)
    (w : Words f.base P) (w' : Words f.gr P) (r r' : Realize G F L P) : Prop where
  old : r.Valid f.base
  agrees : r.Agrees w t
  law : w.Law
  grade : w.Grades f σ w'
  zero : σ 0 = 0
  blank : r'.blank.NL
  letter (m) : PairGrade f (σ (WaveCfg.effective U t m)) m.IsH
    (r.obj m) (r'.obj m) (r.pack m) (r'.pack m)

structure Agreement (X : D.G.Ob) (d : Deg D.G.Cut ℝ) (H : Prop)
    (A : D.C.Ob) (Q : Pack F L) : Prop where
  form : D.Form A X
  base : Q.base = X
  tgt : H → Q.tgt = A
  reg {x} : d.Reg x → D.Reg A x
  eq {x} : d.Reg x → d.deg x = D.deg A x
  wit {x} : H → d.Reg x → Q.Wit x

variable {I : Type} [Fintype I]

namespace Agreement
omit [Shifted L]

variable {d : Deg D.G.Cut ℝ} {H : Prop} {A : D.C.Ob} {Q : Pack F L}

lemma ok (h : Agreement f.base d H A Q) (hf : d.Filters f) (i) :
    D.chart.SliceOK A (f.cell i) :=
  ⟨hf.valid.cell i, (hf.valid.host i).trans h.form.eta.symm,
    h.reg (hf.lo i), h.reg (hf.hi i)⟩

omit [D.Here] in
lemma wit_ok (h : Agreement f.base d H A Q) (hf : d.Filters f) (hH : H) (i) :
    Q.SliceOK (f.cell i) :=
  ⟨hf.valid.cell i, (hf.valid.host i).trans h.base.symm,
    h.wit hH (hf.lo i), h.wit hH (hf.hi i)⟩

variable [FreeUl U] [Pack.Theory.{u}] {X : D.G.Ob} {ww : Words X P}
  (hv : r.Valid X) (h : r.Agrees ww t)
include hv h

section
variable [DecidableEq I] [Nonempty I]

lemma amp (B : (X.word I).Col) (m : I → WaveMode G ι P) :
    Agreement B.total ((ww.chart (WaveCfg.probes U t m)).D B) (∀ i, (m i).IsH)
      (r.ampObj B m) (r.ampPack B m) :=
  ⟨hv.form_amp m B, hv.ampPack_base m B, hv.ampPack_tgt B,
    h.reg B m, h.eq B m, h.wit B m⟩

private lemma word (m : I → WaveMode G ι P) :
    Agreement (X.word I) (ww.chart (WaveCfg.probes U t m)).row (∀ i, (m i).IsH)
      (r.wordObj m) (r.wordPack m) := by
  have e := amp hv h (X.word I).oneCol m
  rw [hv.ampObj_oneCol] at e
  exact ⟨e.form, hv.wordPack_base m, r.wordPack_tgt, e.reg, e.eq,
    fun hm hx => (hv.ampPack_oneCol m).wit (e.wit hm hx)⟩
end

private lemma letter (m : WaveMode G ι P) :
    Agreement X (ww.letter (m.effective U t)).row m.IsH (r.obj m) (r.pack m) := by
  have e := word hv h (fun _ : Unit => m)
  rw [r.wordObj_unary _ (), r.wordPack_unary _ ()] at e
  rw [Words.letter_row]
  exact ⟨hv.form m, hv.pack_base m, r.pack_tgt, e.reg, e.eq,
    fun hm => e.wit (fun _ => hm)⟩

end Agreement

namespace RealStep

lemma valid (h : RealStep f t σ w w' r r') : r'.Valid f.gr :=
  ⟨h.blank, fun m => (h.letter m).bundle.form⟩

variable [FreeUl U] [Pack.Theory.{u}] [Coh.ChartTheory]

lemma exists_step (hv : r.Valid f.base) (ha : r.Agrees w t)
    (hl : w.Law) (hg : w.Grades f σ w') (hz : σ 0 = 0) :
    ∃ r', RealStep f t σ w w' r r' := by
  have a := Agreement.letter hv ha
  have pack (m) := fun hm => PackGrade.exists_grade hg.valid (a m).base
    ((a m).wit_ok (hg.filters _) hm) (σ (m.effective U t))
  obtain ⟨B, hb, hn⟩ := pack .blank trivial
  choose H hH using fun p => pack (.H p) trivial
  choose V hV using fun p z => BundleGrade.exists_grade hg.valid (a (.V p z)).form
    ((a _).ok (hg.filters _)) (σ (WaveCfg.effective U t (.V p z)))
  refine ⟨⟨B, H, V⟩, hv, ha, hl, hg, hz, hn hv.blank hz, ?_⟩
  intro m
  cases m with
  | blank => exact ⟨hb.bundle, fun _ => hb⟩
  | H p => exact ⟨(hH p).1.bundle, fun _ => (hH p).1⟩
  | V p z => exact ⟨hV p z, fun h => False.elim h⟩

variable (h : RealStep f t σ w w' r r')
include h

private lemma thin :
    ∀ (I : Type) [Fintype I] [Nonempty I] (m : I → WaveMode G ι P),
      PairGrade (f.thin I) (wordShift σ (WaveCfg.probes U t m)) (∀ i, (m i).IsH)
        (r.wordObj m) (r'.wordObj m) (r.wordPack m) (r'.wordPack m) := by
  refine GoodSplit.induction _ ?_ ?_
  · intro I _ _ m
    have a := h.letter (m default)
    have e : wordShift σ (WaveCfg.probes U t m) =
        σ ((m default).effective U t) ∘ Equiv.piUnique _ := by
      funext x
      simp [wordShift]
    rw [Fil.thin_unique, e, r.wordObj_unary _ default, r'.wordObj_unary _ default,
      r.wordPack_unary _ default, r'.wordPack_unary _ default]
    exact ⟨a.bundle.reindex _, fun hm => (a.pack (hm _)).reindex _⟩
  · intro I J K _ _ _ _ _ _ hj hk e he m
    have a := hj (m ∘ e ∘ Sum.inl)
    have b := hk (m ∘ e ∘ Sum.inr)
    have es : wordShift σ (WaveCfg.probes U t m) =
        (fun p => wordShift σ (WaveCfg.probes U t (m ∘ e ∘ Sum.inl)) p.1
          + wordShift σ (WaveCfg.probes U t (m ∘ e ∘ Sum.inr)) p.2)
          ∘ (splitPi e (fun _ => γ)) := by
      funext x
      unfold wordShift
      rw [← e.sum_comp, Fintype.sum_sum_type]
      rfl
    unfold Realize.wordObj Realize.wordPack
    rw [Fil.thin_good _ he, es, he.ten, he.ten, he.ten, he.ten]
    refine ⟨(a.bundle.tensor b.bundle).reindex _, fun hm => ?_⟩
    exact ((a.pack (fun _ => hm _)).tensor (b.pack (fun _ => hm _))).reindex _

variable [DecidableEq I] [Nonempty I]

private lemma word (m : I → WaveMode G ι P) :
    PairGrade (f.power I) (wordShift σ (WaveCfg.probes U t m)) (∀ i, (m i).IsH)
      (r.wordObj m) (r'.wordObj m) (r.wordPack m) (r'.wordPack m) := by
  let p := WaveCfg.probes U t m
  have a : Agreement (f.power I).base (w.chart p).row _ _ _ :=
    Agreement.word h.old h.agrees m
  have g := h.thin I m
  have ov := h.grade.valid.over_power I
  have hp := (h.grade.link p).filters
  have ht := h.law.filters_thin h.grade.toFilters p
  have tight (i) := h.law.degree_thin h.grade.toFilters p i
  simp_rw [a.eq (ht.hi _), a.eq (ht.lo _), a.eq (hp.hi _), a.eq (hp.lo _)] at tight
  refine ⟨g.bundle.compare ov rfl (a.ok hp) tight, fun hm =>
    (g.pack hm).compare ov rfl (a.wit_ok hp hm) ?_⟩
  rw [a.tgt hm]
  exact tight

lemma amp (B : (f.gr.word I).Col) (m : I → WaveMode G ι P) :
    let A := (f.base.word I).colsCol B.I
    PairGrade ((f.power I).toCol B) (wordShift σ (WaveCfg.probes U t m)) (∀ i, (m i).IsH)
      (r.ampObj A m) (r'.ampObj B m) (r.ampPack A m) (r'.ampPack B m) := by
  intro A
  have a : Agreement ((f.power I).toCol B).base _ _ _ _ := Agreement.amp h.old h.agrees A m
  have hc := (h.grade.valid.power I).colAmp_toCol B
  have hf := (h.grade.link (WaveCfg.probes U t m)).amp_filters hc
  obtain ⟨e, he⟩ := hc
  have g := h.word m
  constructor
  · exact g.bundle.amp he (((h.old.form_word m).stable_amp A).reindex e)
      ((h.valid.form_word m).stable_amp B) (a.ok hf)
  · exact fun hm => (g.pack hm).amp he
      ((Pack.stable_amp _ A (h.old.wordPack_base m)).reindex e)
      (Pack.stable_amp _ B (h.valid.wordPack_base m)) (a.wit_ok hf hm)

end RealStep
end OAI.NumberTheory.BSD.RADCOM.C11

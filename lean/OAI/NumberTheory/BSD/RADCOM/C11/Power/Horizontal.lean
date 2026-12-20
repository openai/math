module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Step
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Echelon
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.DegreeBasic
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Length
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Total
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColAmp

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Coh Diag OAI.NumberTheory.HeckeWeil.AR
universe u

section
variable {D : Coh} [D.Here] {γ : Type} [Finite γ] {f : D.G.Fil γ}
  {s : γ → ℝ} {A B : D.C.Ob} {x : D.G.Cut}

namespace BundleGrade

variable (h : BundleGrade f s A B)
include h

lemma echelon (hx : D.Reg B x) :
    D.Reg B (f.stack.echelon x) ∧ D.deg B x ≤ D.deg B (f.stack.echelon x) :=
  let ⟨_, _, hb⟩ := h.slicing
  hb.echelon hx

variable [Coh.ChartTheory]

lemma filters : (D.D A).Filters f :=
  let ⟨_, ha, _⟩ := h.slicing
  ⟨h.valid, fun i => (ha i).lo D.chart_law, fun i => (ha i).hi D.chart_law⟩

lemma reg_split (hx : f.stack.Split x) : D.Reg B x ↔ ∀ i, D.Reg A (f.pull i x) := by
  obtain ⟨a, ha, hb⟩ := h.slicing
  have ht (i) : (f.stack.pr i).map x ≤ (f.stack.part i).full := by wt
  have e := hb.reg_box_iff ht
  rw [hx.box_eq] at e
  refine e.trans (forall_congr' fun i => ?_)
  rw [Place.reg_shift]
  exact ((ha i).pull_iff D.chart_law (by rw [h.valid.obj]; exact ht _)).symm

lemma reg (hx : ((D.D A).gradeFil f s).Reg x) : D.Reg B x :=
  (h.reg_split hx.1).mpr hx.2

lemma deg (hx : ((D.D A).gradeFil f s).Reg x) :
    D.deg B x = ((D.D A).gradeFil f s).deg x := by
  let := Fintype.ofFinite γ
  obtain ⟨a, ha, hb⟩ := h.slicing
  have hr (i) : D.Reg (a i) ((f.stack.pr i).map x) :=
    ((ha i).pull_iff D.chart_law (by rw [h.valid.obj]; wt)).mp (hx.2 i)
  have e := hb.deg_box fun i => (Place.reg_shift ..).mpr (hr i)
  rw [hx.1] at e
  rw [e, Deg.gradeFil_deg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Place.deg_shift _ _ (hr i), D.place_weight, one_mul, h.valid.len_pull, smul_eq_mul]
  exact congrArg₂ (· + ·) ((ha i).deg D.chart_law (hr i)) (mul_comm ..)

end BundleGrade
end

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W T D : Coh} [W.Here] [T.Here] [D.Here]
  {F : W.Strong T} {L : Joint U T D} [Shifted L]
  {G : QGroup} {P γ : Type} [Zero P] [Finite γ] {f : D.G.Fil γ}
  {t : P → Z G → P} {σ : P → γ → ℝ} {r r' : Realize G F L P}
  {w : Words f.base P} {w' : Words f.gr P}
  [Pack.Theory.{u}] [FreeUl U]

namespace PackGrade

variable {Q Q' : Pack F L} {s : γ → ℝ} (h : PackGrade f s Q Q') {x : D.G.Cut}
include h

lemma wit (hx : f.stack.Split x) : Q'.Wit x ↔ ∀ i, Q.Wit (f.pull i x) := by
  obtain ⟨a, ha, hb⟩ := h.slicing
  have ht (i) : (f.stack.pr i).map x ≤ (f.stack.part i).full := by wt
  have e := hb.box_iff ht
  rw [hx.box_eq] at e
  refine e.trans (forall_congr' fun i => ?_)
  rw [Pack.Wit.shift_iff]
  exact ((ha i).pull_iff (by rw [h.valid.obj]; exact ht _)).symm

lemma echelon (hn : Q'.NL) (hx : Q'.Wit x) : Q'.Wit (f.stack.echelon x) := by
  refine f.stack.echelon_induction Q'.Wit hx (fun i y hy => ?_)
  have hp : Q'.Graph Q' (f.stack.proj i) := (h.stable.inc i).comp (h.stable.pr i)
  exact hn.sup (hn.inf hy (hn.comap hn hp Q'.wit_bot)) (hn.map hn hp hy)

end PackGrade

variable [Coh.ChartTheory]

private lemma PairGrade.agrees {d d' : Deg D.G.Cut ℝ} {s : γ → ℝ} {H : Prop}
    {A A' : D.C.Ob} {Q Q' : Pack F L} (h : PairGrade f s H A A' Q Q')
    (hd : d'.Same (d.gradeFil f s)) (hf : d.Filters f)
    (ha : Agreement f.base d H A Q) {x} (hx : d'.Reg x) :
    D.Reg A' x ∧ d'.deg x = D.deg A' x ∧ (H → Q'.Wit x) := by
  have hv := (hd.iff _).mp hx
  have hh : ((D.D A).gradeFil f s).Reg x := ⟨hv.1, fun i => ha.reg (hv.2 i)⟩
  refine ⟨h.bundle.reg hh, ?_, fun hH => ((h.pack hH).wit hv.1).mpr (fun i => ha.wit hH (hv.2 i))⟩
  let := Fintype.ofFinite γ
  rw [hd.eq hx, h.bundle.deg hh, Deg.gradeFil_deg, Deg.gradeFil_deg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha.eq (hv.2 i), ha.eq (hf.lo i)]
  rfl

namespace Words.Grades

omit [UPTheory] [D.Here] [Zero P] [Pack.Theory.{u}] [Coh.ChartTheory]
variable (h : w.Grades f σ w') {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (p : I → P) (B : (f.gr.word I).Col)
include h

lemma toCol_same : ((w'.chart p).D B).Same
    (((w.chart p).D ((f.base.word I).colsCol B.I)).gradeFil
      ((f.power I).toCol B) (wordShift σ p)) :=
  (h.link p).same ((h.link p).filters.valid.colAmp_toCol B)

lemma toCol_filters :
    ((w.chart p).D ((f.base.word I).colsCol B.I)).Filters ((f.power I).toCol B) :=
  (h.link p).amp_filters ((h.link p).filters.valid.colAmp_toCol B)

end Words.Grades

lemma RealStep.agreement (h : RealStep f t σ w w' r r') : r'.Agrees w' t := by
  have step {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (B : (f.gr.word I).Col) (m) :=
    fun x => (h.amp B m).agrees (h.grade.toCol_same _ B) (h.grade.toCol_filters _ B)
      (Agreement.amp h.old h.agrees ((f.base.word I).colsCol B.I) m) (x := x)
  exact ⟨fun B m _ hx => (step B m _ hx).1,
    fun B m _ hx => (step B m _ hx).2.1,
    fun B m _ hm hx => (step B m _ hx).2.2 hm⟩

omit [UPTheory] [D.Here] [Pack.Theory.{u}] [Coh.ChartTheory]

@[expose] def Vis.grade (f : D.G.Fil γ) (v : Vis f.base) : Vis f.gr where
  mem {I} _ _ _ B x := ((f.power I).toCol B).stack.Split x ∧
    ∀ i, v.mem ((f.base.word I).colsCol B.I) (((f.power I).toCol B).pull i x)

lemma Vis.Valid.grade {v : Vis f.base} (h : v.Valid w) (hg : w.Grades f σ w') :
    (v.grade f).Valid w' where
  reg {I} _ _ _ p B x hx :=
    have hr := ((hg.toCol_same p B).iff x).mp hx
    ⟨hr.1, fun i => h.reg (hr.2 i)⟩
  le hx := hx.1.le_full
  inf {I} _ _ _ B x y hx hy := by
    refine ⟨hx.1.inf hy.1, fun i => ?_⟩
    rw [(hg.toCol_filters 0 B).valid.pull_inf i hx.1 hy.1]
    exact h.inf (hx.2 i) (hy.2 i)
  sup {I} _ _ _ B x y hx hy := by
    refine ⟨hx.1.sup hy.1, fun i => ?_⟩
    rw [(hg.toCol_filters 0 B).valid.pull_sup]
    exact h.sup (hx.2 i) (hy.2 i)

end OAI.NumberTheory.BSD.RADCOM.C11

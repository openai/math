module
public import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Step
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.CatService
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.API
import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Assign.Core
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColOver
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColAmp
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.DegreeBasic
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Route
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsFunctor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet OAI.NumberTheory.HeckeWeil.AR C11EC Filter

namespace Assign

private def good {C : Sheet} {M : Type*} [Zero M] [LE M] {W : C.Ob}
    (d : Chart W.columnShell M) (ι : Type) [Finite ι] (U : C.Cut) : Prop :=
  d.Reg (W.colsCol ι) U ∧ 0 ≤ d.deg (W.colsCol ι) U

private theorem rebased {C : Sheet} {W X : C.Ob} (h : W = X)
    (d : Chart W.columnShell ℝ) (ι : Type) [Finite ι] (U : C.Cut) :
    good (d.rebase h) ι U ↔ good d ι U := by
  subst X
  rfl

private theorem graded_good
    {C : Sheet} [C.Length] {γ : Type} [Finite γ]
    {f : C.Fil γ}
    {d : Chart f.base.columnShell ℝ} {c : Chart f.gr.columnShell ℝ}
    (hc : ∃ _ : LinearOrder γ, f.Chain)
    (hd : d.Law) (hl : Chart.GradeLink f d 0 c)
    {ι : Type} [Finite ι] {U : C.Cut} (hu : good d ι U) :
    good c ι ((f.cols ι).cut U) := by
  obtain ⟨_,hf⟩ := hc
  have hw := hl.amp_filters (hf.colAmp_cols rfl rfl ι)
  have law := hd.law (hd.ok hu.1)
  have reg := ((hl.cols ι).iff _).mpr (law.gradeFil_reg_cut hw _ hu.1)
  exact ⟨reg, hu.2.trans ((law.le_gradeFil hw (hf.cols ι) hu.1 (hd.le hu.1)).trans
    ((hl.cols ι).eq reg).ge)⟩

variable {C D : Sheet}

private theorem plane_good [C.Tensor] {β : Beta} {W : C.Ob} (v : Plane β W)
    (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (ι : Type) [Finite ι] (U : C.Cut) :
    good (v.chart I) ι U ↔ ∀ p : I → _, good (v.words.chart p) ι U :=
  ⟨fun h p => ⟨h.1, Energy.Form.nonneg_iff_quad.mp (h.2 (PProbe.qs p)) (PProbe.xs p)⟩,
   fun h => ⟨(h 0).1, fun q => Energy.Form.nonneg_iff_quad.mpr fun x =>
     (h (PProbe.arr q x)).2⟩⟩

private theorem letter_good [C.Tensor] {W : C.Ob} (v : Words W PProbe)
    (ι : Type) [Finite ι] (U : C.Cut) :
    (∀ p, good (v.letter p) ι U) ↔ ∀ p : Unit → _, good (v.chart p) ι U := by
  simp only [Words.letter, Chart.unword, rebased]
  exact ⟨fun h p => h (p ()), fun h p => h (fun _ => p)⟩

private theorem split_map [C.Tensor] [C.Rectangle] (W : C.Ob)
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {e : I ⊕ J ≃ K} (he : GoodSplit e)
    (ι κ : Type) [Finite ι] [Finite κ] (U V : C.Cut) :
    ((W.wordSplit e).inv.cols (ι × κ)).map
        ((W.word I).rowsTensor (W.word J) ι κ U V) =
      (W.word I).rowsTensor (W.word J) ι κ U V := by
  have eq : W.wordSplit e = (W.word I * W.word J).id := by
    rw [Ob.wordSplit, Ob.splitTen, ← he.list, weave_self _ (Finset.nodup_toList _),
      Finset.ten_toList, he.ten]
  have iid (X : C.Ob) : X.id.inv = X.id := X.iso_id.inv_eq_of_left rfl (Arr.comp_id rfl)
  rw [eq, iid, Arr.cols_id, Ob.map_id,
      inf_eq_left.mpr (Ob.rowsTensor_le_full ..)]

variable [UPTheory] {u : Ultrafilter ℕ}
    [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.PureRects]
    [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB]
    [D.Ab] [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength]
    [D.Complete] [D.Linear KB] [D.Linear ℂ]
    {F : (UP u (fun _ => C)).Map D}
    [F.Total] [F.PP] [F.Sym] [F.LengthPreserving] [F.Linear KB]
    {β : Beta} {S : Finset TBin} [Nonempty S] {s : ℕ → Sample C β}
    {P : ∀ n, PiData (s n).W} {w : Step F β} {L : Label w.l.tgt.End GVal}

private structure ByGrade (a : Assign s w) : Prop where
  letter : a.letter.ByGrade (fun n => (s n).fil) w.l
  word (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (a.word I).ByGrade (fun n => (s n).fil.power I) (w.l.word I)

-- Common sheet and map hypotheses across the private proof.
set_option linter.unusedSectionVars false

namespace ByGrade

variable {a : Assign s w} (ha : ByGrade a)
    (hs : Sample.ValidSeq u S s) (hw : w.Valid s)
    (hp : PiData.ValidSeq u S s P) (hl : GradeStep S s w L)


include ha

include hl in
private theorem keeps_letter (E) : a.letter.Keeps (L.event E) := by
  obtain ⟨_,hp⟩ := hl.internal E
  exact ha.letter.keeps hp

include hl in
private theorem keeps (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (E) :
    (a.word I).Keeps ((L.power I).event E) := by
  obtain ⟨_,hp⟩ := hl.internal_word I E
  exact (ha.word I).keeps hp

include hw in
private theorem lower (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (ι : Type) [Finite ι] {U : ℕ → C.Cut}
    (h : ∀ n (p : I → _), good ((s n).plane.words.chart p) ι (U n)) :
    ∀ p : I → _, good (w.unc.words.chart p) ι ((a.word I).cut ι U) := by
  have hg := ha.word I
  have he : (w.l.word I).Endpoints (fun n => (s n).gr.word I) (w.l.tgt.word I) :=
    ⟨.of_forall hg.src,hg.tgt⟩
  refine (plane_good ..).mp (hw.link_unc.lower (he.col_cols ι) (hg.graded ι U)
    (.of_forall fun n => (plane_good ..).mpr (fun p => ?_)))
  have law := (hw.seq.plane.stage n).law.law p
  have link := (hw.seq.graded n).unc.link p
  rw [show wordShift (γ := (s n).chain.ι) 0 p = 0 from
    funext fun _ => Finset.sum_eq_zero (fun _ _ => rfl)] at link
  exact graded_good (hg.chain n) law link (h n p)

omit ha in
private theorem extend {α : Type} (V : Finset α) (q : TBin → ℤ)
    (t : S) (R : Finset α) (hr : R ⊆ V) (hq : (R.card : ℤ) = q t)
    (hp : ∀ s : S, 0 < q s) (hv : ∀ s : S, q s < V.card) :
    ∃ r : TBin → Finset α, r t = R ∧ (∀ s ∈ S, r s ⊆ V) ∧
      ∀ s ∈ S, ((r s).card : ℤ) = q s := by
  have key (s : TBin) : ∃ A : Finset α, (s = t.val → A = R) ∧
      (s ∈ S → A ⊆ V ∧ (A.card : ℤ) = q s) := by
    by_cases hts : s = t.val
    · subst s
      exact ⟨_, fun _ => rfl, fun _ => ⟨hr,hq⟩⟩
    by_cases hs : s ∈ S
    · have hp' : 0 < q s := hp ⟨s,hs⟩
      have hv' : q s < V.card := hv ⟨s,hs⟩
      obtain ⟨A,ha,e⟩ := Finset.exists_subset_card_eq (s := V) (n := (q s).toNat) (by omega)
      exact ⟨_,fun h => (hts h).elim, fun _ => ⟨ha, by omega⟩⟩
    · exact ⟨R,fun _ => rfl, fun h => (hs h).elim⟩
  choose f hf hg using key
  exact ⟨f,hf _ rfl, fun s h => (hg s h).1, fun s h => (hg s h).2⟩

include hs hp hl in
private theorem detect :
    a.letter.Detect (fun n => (P n).point) (L.gradeSel S) (fun t => t.val) := by
  intro b v hv B d V ht h t R hR hcard
  obtain ⟨r,hrt,hsub,hq⟩ := extend V (fun T => d + qval T v)
    t R hR hcard h.pos_add h.lt_add
  let U n := (P n).point.sec b v B d V
  refine Cut.len_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto'
    (ha.letter.loss (hl.sel {t}) hR U)
    (hp.tendsto_loss b v B d V hv ht h r hsub hq) (fun n => ?_)) (Cut.len_nonneg _))
  refine Finset.sum_le_sum (fun i _ => ?_)
  simp only [Sample.fil, FChain.toFil_lo, FChain.toFil_hi]
  split
  · next e =>
      change ((s n).t i).clamp S = t at e
      have e' : (s n).t i = t.val :=
        (TBin.clamp_val S (hs.labels.t_mem n i)).symm.trans (congrArg Subtype.val e)
      rw [e', hrt]
  · exact siteLoss_nonneg _ _ _ _ ((s n).chain.le i)

variable [PowerService]

private theorem cut_unique (I : Type) [Fintype I] [DecidableEq I] [Unique I]
    {ι : Type} [Finite ι] {U : ℕ → C.Cut}
    (hu : ∀ n, U n ≤ ((s n).W.cols ι).full) :
    (a.word I).cut ι U = a.letter.cut ι U := by
  have hg := (ha.word I).graded ι U
  rw [show w.l.word I = w.l from Finset.ten_univ_unique _ default] at hg
  refine (hg.congr ?_).unique (ha.letter.graded ι U)
  exact .of_forall fun n => (PowerService.facts (ha.letter.fil n)).unique I ι (U n) (hu n)

private theorem unique (I : Type) [Fintype I] [DecidableEq I] [Unique I] :
    a.letter.Reindex (a.word I) (fun n => (s n).W.id) w.l.tgt.id := by
  intro ι _ U hu
  simp only [Arr.cols_id, Ob.map_id, inf_eq_left.mpr (hu _), ha.cut_unique I hu]
  exact inf_le_left

include hw in
private theorem lower_letter (ι : Type) [Finite ι] {U : ℕ → C.Cut}
    (h : ∀ n p, good ((s n).plane.words.letter p) ι (U n)) :
    ∀ p, good (w.unc.words.letter p) ι (a.letter.cut ι U) := by
  have hin (n) := (letter_good ..).mp (h n)
  have hu (n) : U n ≤ ((s n).W.cols ι).full := by
    rw [← (s n).W.word_unary]
    exact ((hw.seq.plane.stage n).law.law _).le (hin n 0).1
  rw [letter_good, ← ha.cut_unique Unit hu]
  exact ha.lower hw Unit ι hin

private theorem product {I J K : Type}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype K] [DecidableEq K] [Nonempty K]
    {e : I ⊕ J ≃ K} (he : GoodSplit e) :
    (a.word I).Product (a.word J) (a.word K)
      (fun n => ((s n).W.wordSplit e).inv) (w.l.tgt.wordSplit e).inv := by
  intro ι κ _ _ U V hu hv
  simp only [split_map _ he]
  refine (ha.word K).cut_tensor (ha.word I) (ha.word J) (he.ten (fun _ => w.l))
    _ _ _ _ _ (fun n => ?_)
  exact (PowerService.facts (ha.letter.fil n)).rowsTensor he ι κ (hu n) (hv n)

include hw hp hl in
private theorem valid [CoupledPlane.API] : a.Valid S s w L where
  setup_letter := {
    valid := ha.letter.valid KB
    keeps _ := ha.keeps_letter hl _
    symm t := hp.symm _ t.property
    moment := hl.coupled.sel_moment
  }
  keeps_letter := ha.keeps_letter hl
  setup I _ _ _ := {
    valid := (ha.word I).valid KB
    keeps _ := ha.keeps hl I _
    symm := wordBin_symm hp.symm
    moment := hl.coupled.wordSel_moment
  }
  keeps := ha.keeps hl
  unique := ha.unique
  product := ha.product
  actual I _ _ _ ι _ U _ := (ha.word I).graded ι U
  lower_letter := ha.lower_letter hw
  lower := ha.lower hw

omit ha in
include hw in
private theorem exists_rel : ∃ a : Assign s w, a.ByGrade := by
  have chain n := (hw.seq.graded n).fil
  refine ⟨⟨.byGrade (fun n => (s n).fil) w.l,
    fun I _ _ _ => .byGrade (fun n => (s n).fil.power I) (w.l.word I)⟩, ?_, ?_⟩
  · exact GrAssign.byGrade_spec (fun n => ⟨_,chain n⟩) (fun _ => rfl)
      (congrFun hw.link_unc.src) rfl
  · intro I _ _ _
    exact GrAssign.byGrade_spec
      (fun n => (PowerService.facts (chain n).toValid).chain (chain n) I)
      (fun _ => rfl) (fun n => by rw [w.l.src_word I, hw.link_unc.src]; rfl)
      (w.l.tgt_word I)

end ByGrade
end Assign

public theorem assign_theorem [PowerService] [CoupledPlane.API] :
    AssignTheorem where
  exists_assign _ hs hw hp hl := by
    obtain ⟨a, ha⟩ := Assign.ByGrade.exists_rel hw
    exact ⟨a, ha.valid hw hp hl, ha.detect hs hp hl⟩

end OAI.NumberTheory.BSD.RADCOM.C11

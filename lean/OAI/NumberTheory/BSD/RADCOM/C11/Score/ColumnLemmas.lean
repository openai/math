module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Column
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Stable
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat

/-!
# Direct sum of labels

* `Stack.label` projector and law
* `Label.plus` binary
* `Label.column`, `Label.cols`
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {C : Sheet} [C.Length] [C.Ranked]
variable {X Y X' Y' : C.Ob}
variable {α β : Type*} [MeasurableSpace α] [Nonempty α] [MeasurableSpace β] [Nonempty β]

namespace Sheet.Stack

variable {ι : Type}

omit [Nonempty α] in
private lemma exists_label [Fintype ι] (s : C.Stack ι) (L : ∀ i, Label (s.part i).End α) :
    ∃ M : Label s.total.End α,
      (∀ i, (L i).Intertwines M (s.inc i)) ∧ M.law = ∑ i, (L i).law := by
  let M : Label s.total.End α := {
    event E := ⟨s.diag s (fun i => (L i).proj E), s.diag_on ..⟩
    law := ∑ i, (L i).law
    event_univ := by
      apply Ob.Hom.ext
      simp
    event_compl := by
      intro E hE
      apply Ob.Hom.ext
      change s.diag .. = _ - _
      have ei (i) : (s.part i).id :ₒ s.part i ⟶ s.part i := ⟨rfl,rfl⟩
      simp_rw [Label.proj_compl _ hE, s.diag_sub s (fun i => (ei i).par ((L i).on_proj E)), diag_id]
      rfl
    event_inter := by
      intro E F hE hF
      apply Ob.Hom.ext
      simp only [Label.proj_inter _ hE hF, Ob.Hom.arr_mul]
      exact (s.diag_comp_diag s s (fun i => (L i).on_proj F) _).symm
    event_nonmeas := by
      intro E hE
      apply Ob.Hom.ext
      simp only [Label.proj_nonmeas _ hE, diag_zero]
      rfl
    law_apply := by
      intro E hE
      rw [Measure.finsetSum_apply, Ob.Hom.rr_eq]
      dsimp only
      rw [len_diag s s (fun i => (L i).on_proj E),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => Arr.len_nonneg _)]
      simp only [Label.law_apply _ hE, Label.rr_event]
  }
  exact ⟨M, fun i => ⟨s.inc_on i, fun E =>
    (s.diag_inc s (fun j => (L j).on_proj E) i).symm⟩, rfl⟩

section
variable [Finite ι] (s : C.Stack ι) (L : ∀ i, Label (s.part i).End α)

lemma label_inc (i) : (L i).Intertwines (s.label L) (s.inc i) := by
  let := Fintype.ofFinite ι
  exact Label.pick_spec ((s.exists_label L).imp fun _ => And.left) i

lemma proj_label (E) : (s.label L).proj E = s.diag s (fun i => (L i).proj E) :=
  s.inc_ext ((s.label L).on_proj E) (s.diag_on ..) fun i => by
    rw [← (s.label_inc L i).comm, s.diag_inc s (fun j => (L j).on_proj E)]

lemma cut_label (E) : (s.label L).cut E = s.box (fun i => (L i).cut E) := by
  rw [Label.cut, proj_label, im_diag _ _ (fun i => (L i).on_proj E)]
  rfl

lemma label_pr (i) : (s.label L).Intertwines (L i) (s.pr i) :=
  ⟨s.pr_on i, fun E => by rw [proj_label, s.pr_diag s (fun j => (L j).on_proj E)]⟩

lemma label_eq_of_inc {M : Label s.total.End α}
    (h : ∀ i, (L i).Intertwines M (s.inc i)) : s.label L = M := by
  refine Label.ext_proj' fun E =>
    s.inc_ext ((s.label L).on_proj E) (M.on_proj E) fun i => ?_
  rw [← (s.label_inc L i).comm, (h i).comm]

lemma label_eq_of_pr {M : Label s.total.End α}
    (h : ∀ i, M.Intertwines (L i) (s.pr i)) : s.label L = M := by
  refine Label.ext_proj' fun E =>
    s.pr_ext ((s.label L).on_proj E) (M.on_proj E) fun i => ?_
  rw [(s.label_pr L i).comm, (h i).comm]

lemma map_label {f : α → β} (hf : Measurable f) :
    (s.label L).map f = s.label (fun i => (L i).map f) :=
  (s.label_eq_of_inc _ fun i => (s.label_inc L i).map hf).symm

lemma label_diag {t : C.Stack ι} {M : ∀ i, Label (t.part i).End α}
    {f} (h : ∀ i, (L i).Intertwines (M i) (f i)) :
    (s.label L).Intertwines (t.label M) (s.diag t f) := by
  refine ⟨s.diag_on .., fun E => ?_⟩
  rw [proj_label, proj_label, s.diag_comp_diag s t (fun i => (L i).on_proj E),
    s.diag_comp_diag t t (fun i => (h i).on)]
  exact congrArg _ (funext fun i => (h i).comm E)

lemma label_commutes {M : ∀ i, Label (s.part i).End β}
    (h : ∀ i, (L i).Commutes (M i)) :
    (s.label L).Commutes (s.label M) := by
  apply (Label.commutes_iff _ _).mpr
  intro E F
  rw [s.proj_label M]
  exact ((s.label_diag L fun i => (h i).intertwines_proj F).comm E).symm

lemma label_box {U} (h : ∀ i, (L i).Stable (U i)) :
    (s.label L).Stable (s.box U) := by
  refine ⟨s.box_le_full _, fun E => ?_⟩
  rw [s.proj_label, s.map_diag_box s (fun i => (L i).on_proj E)]
  exact s.box_mono (fun i => (h i).map_le E)

end

lemma law_label [Fintype ι] (s : C.Stack ι) (L : ∀ i, Label (s.part i).End α) :
    (s.label L).law = ∑ i, (L i).law := by
  obtain ⟨M,h,h'⟩ := s.exists_label L
  rw [s.label_eq_of_inc L h, h']

end Sheet.Stack

namespace Label

variable (L : Label X.End α) (M : Label Y.End α)

omit [Nonempty α] in
lemma Intertwines.congr_same {L M} {f : C.Arr} (h : Intertwines (X := X) (Y := Y) (α := α) L M f)
    {L' : Label X'.End α} {M' : Label Y'.End α} (hl : L.Same L') (hm : M.Same M') :
    L'.Intertwines M' f := by
  cases hl using Same.recRefl
  cases hm using Same.recRefl
  exact h

omit [Nonempty α] in
def pairParts : ∀ i, Label ((Stack.pair X Y).part i).End α
  | false => L
  | true => M

/-- Direct sum label. -/
def plus : Label (X ⊞ Y).End α :=
  (Stack.pair X Y).label (L.pairParts M)

lemma proj_plus (E) : (L.plus M).proj E = L.proj E ⊞ M.proj E :=
  ((Stack.pair X Y).proj_label (L.pairParts M) E).trans
    (Stack.pair_diag _ _ _ _ (fun i => (L.pairParts M i).on_proj E))

lemma cut_plus (E) : (L.plus M).cut E = X.box Y (L.cut E) (M.cut E) := by
  rw [cut, proj_plus, Arr.im_plus, tgt_proj, tgt_proj]
  rfl

lemma law_plus : (L.plus M).law = L.law + M.law := by
  rw [plus, Stack.law_label, Fintype.sum_bool, add_comm]
  rfl

lemma map_plus {f : α → β} (hf : Measurable f) :
    (L.plus M).map f = (L.map f).plus (M.map f) := by
  refine ext_proj fun E hE => ?_
  simp only [proj_map _ hf hE, proj_plus]

lemma Intertwines.plus {L M} {L' : Label X'.End α} {M' : Label Y'.End α}
    {f g} (h : Intertwines (X := X) L L' f) (k : Intertwines (X := Y) M M' g) :
    (L.plus M).Intertwines (L'.plus M') (f ⊞ g) := by
  refine ⟨h.on.plus k.on, fun E => ?_⟩
  rw [proj_plus, proj_plus,
    Arr.plus_comp_plus (by rw [tgt_proj,h.on.src]) (by rw [tgt_proj,k.on.src]),
    Arr.plus_comp_plus (by rw [h.on.tgt,src_proj]) (by rw [k.on.tgt,src_proj]),
    h.comm, k.comm]

lemma intertwines_inl : L.Intertwines (L.plus M) (X.inl Y) :=
  (Stack.pair X Y).label_inc (L.pairParts M) false

lemma intertwines_inr : M.Intertwines (L.plus M) (X.inr Y) :=
  (Stack.pair X Y).label_inc (L.pairParts M) true

lemma intertwines_fst : (L.plus M).Intertwines L (X.fst Y) :=
  (Stack.pair X Y).label_pr (L.pairParts M) false

lemma intertwines_snd : (L.plus M).Intertwines M (X.snd Y) :=
  (Stack.pair X Y).label_pr (L.pairParts M) true

variable (A : X.Col)

lemma column_inc (i) : L.Intertwines (L.column A) (A.inc i) :=
  (A.stack.label_inc (fun _ => L.rehost _) i).congr_same (L.rehost_same (A.part i).symm) (.refl _)

lemma column_pr (i) : (L.column A).Intertwines L (A.pr i) :=
  (A.stack.label_pr (fun _ => L.rehost _) i).congr_same (.refl _) (L.rehost_same (A.part i).symm)

lemma column_eq {M : Label A.total.End α}
    (h : ∀ i, L.Intertwines M (A.inc i)) : L.column A = M :=
  A.stack.label_eq_of_inc _ (fun i =>
    (h i).congr_same (L.rehost_same (A.part i).symm).symm (.refl _))

lemma proj_column (E) : (L.column A).proj E = A.stack.diag A.stack (fun _ => L.proj E) := by
  rw [column, A.stack.proj_label]
  exact congrArg _ (funext fun i => L.proj_rehost (A.part i).symm E)

lemma cut_column (E) : (L.column A).cut E = A.stack.box (fun _ => L.cut E) := by
  rw [column, A.stack.cut_label]
  exact congrArg _ (funext fun i => (L.rehost_same (A.part i).symm).cut_eq E)

lemma law_column : (L.column A).law = Nat.card A.I • L.law := by
  let := Fintype.ofFinite A.I
  rw [column, A.stack.law_label, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i _ => (L.rehost_same (A.part i).symm).law_eq

lemma map_column {f : α → β} (hf : Measurable f) :
    (L.column A).map f = (L.map f).column A :=
  (column_eq _ _ fun i => (L.column_inc A i).map hf).symm

lemma Commutes.column {L : Label X.End α} {M : Label X.End β} (h : L.Commutes M) (A : X.Col) :
    (L.column A).Commutes (M.column A) := by
  unfold Label.column
  apply Stack.label_commutes
  intro i
  rw [A.part i, rehost_self, rehost_self]
  exact h

lemma column_oneCol : L.column X.oneCol = L :=
  column_eq _ _ (fun _ => L.intertwines_id)

lemma column_plus (B : X.Col) :
    L.column (A.plus B) = (L.column A).plus (L.column B) := by
  refine column_eq _ _ ?_
  intro i
  cases i with
  | inl i => exact (intertwines_inl _ _).comp (L.column_inc A i)
  | inr i => exact (intertwines_inr _ _).comp (L.column_inc B i)

variable (ι : Type) [Finite ι]

lemma proj_cols (E) : (L.cols ι).proj E = (L.proj E).cols ι := by
  rw [Arr.cols, src_proj, tgt_proj]
  exact L.proj_column (X.colsCol ι) E

lemma cut_cols (E) : (L.cols ι).cut E = (X.colsStack ι).box (fun _ => L.cut E) :=
  L.cut_column (X.colsCol ι) E

lemma law_cols : (L.cols ι).law = Nat.card ι • L.law :=
  L.law_column (X.colsCol ι)

lemma map_cols {f : α → β} (hf : Measurable f) : (L.cols ι).map f = (L.map f).cols ι :=
  L.map_column (X.colsCol ι) hf

lemma cols_eq_label : L.cols ι = (X.colsStack ι).label (fun _ => L) :=
  L.column_eq _ (fun i => (X.colsStack ι).label_inc (fun _ => L) i)

lemma Intertwines.cols {L : Label X.End α} {M : Label Y.End α} {f} (h : L.Intertwines M f)
    (ι : Type) [Finite ι] :
    (L.cols ι).Intertwines (M.cols ι) (f.cols ι) := by
  rw [cols_eq_label, cols_eq_label, Arr.cols, h.on.src, h.on.tgt]
  exact (X.colsStack ι).label_diag (t := Y.colsStack ι) (M := fun _ => M) (fun _ => L) (fun _ => h)

end Label
end OAI.NumberTheory.BSD.RADCOM

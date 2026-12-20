module

public import OAI.NumberTheory.BSD.RADCOM.C06.Label.LimSub
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnLemmas
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.PowerLemmas
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColOver
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Step

/-!
# Column and tensor power preservation of label convergence
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink.Lim
open Filter MeasureTheory TopologicalSpace

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {D : Sheet} [D.Length] {F : (UP U C).Map D} [F.PP]
variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
variable {X : ∀ i, (C i).Ob} {Y : D.Ob} {l m : F.UPLink}

section
variable [∀ i, (C i).Ranked] [D.Ranked] [PseudoMetrizableSpace α]
variable {L : ∀ i, Label (X i).End α} {M : Label Y.End α}

lemma of_proj_on (μ : Measure α) [IsFiniteMeasure μ]
    (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y)
    (h : ∀ s, ContinuitySet μ s → l.Arr l (fun i => (L i).proj s) (M.proj s)) :
    l.Lim L M := by
  refine of_cut_open hx hy (fun s hs => ?_)
  obtain ⟨t,e,ht⟩ := ContinuitySet.exists_iUnion μ hs
  conv_lhs => rw [e]
  refine M.cut_iUnion_le (fun n => (ht n).measurableSet) (fun n => ?_)
  refine (h _ (ht n)).im.eq.ge.trans (l.cut_mono (.of_forall fun i => ?_))
  exact (L i).cut_mono hs.measurableSet (by rw [e]; exact Set.subset_iUnion _ _)

lemma column [Nonempty α] {a : ∀ i, (X i).Col} {A : Y.Col}
    (h : l.Lim L M) (hc : l.Col m a A) :
    m.Lim (fun i => (L i).column (a i)) (M.column A) := by
  obtain ⟨e,hc⟩ := hc
  refine of_proj_on M.law hc.src hc.tgt (fun s hs => ?_)
  simp only [Label.proj_column]
  exact (hc.stacked.diag (d := fun _ => M.proj s) (r := fun i _ => (L i).proj s) hc.stacked
    (fun _ => h.proj hs)).congr
      (.of_forall fun i => Stack.reindex_diag (a i).stack (a i).stack (e i) (fun _ => (L i).proj s))

end

variable [∀ i, (C i).Complete] [D.Complete] [PolishSpace α]
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).Reg] [∀ i, (C i).ProductLength]
variable [D.Tensor] [D.Rectangle] [D.ProductLength] [F.Sym]
variable [Nonempty α] {L : ∀ i, Label (X i).End α} {M : Label Y.End α}

lemma power (h : l.Lim L M) (I : Type) [Fintype I] :
    (l.word I).Lim (fun i => (L i).power I) (M.power I) := by
  classical
  obtain rfl := h.tgt
  have hx : ∀ᶠ i in U, (l.word I).src i = (X i).word I :=
    h.src.mono fun i hi => by simp only [src_word, hi]
  have hy := l.tgt_word I
  refine of_coord hx hy (fun j => of_proj_on M.law hx hy (fun s hs => ?_))
  rw [show (fun i => (((L i).power I).coord j).proj s) = _
      from funext fun i => (L i).proj_coord_power j hs.measurableSet,
    M.proj_coord_power j hs.measurableSet]
  simp only [word, ← Finset.ten_toList]
  induction (Finset.univ (α := I)).toList with
  | nil =>
    simp only [List.ten_nil]
    exact Arr.one
  | cons k _ ih =>
    simp only [List.ten_cons]
    by_cases hk : k = j
    · simp only [hk, ↓reduceIte]
      exact (h.proj hs).mul ih
    · simp only [hk, ↓reduceIte]
      exact (Arr.id_of l h.src).mul ih

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink.Lim

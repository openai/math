module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
public import OAI.NumberTheory.Langlands.AcProjectors

/-!
# The projector formulation

A label satisfying the generic axioms identifies with a system of
projectors as in the definition of labels (generic part). In the boolean
rule the unit condition follows from rank or from the complement and
intersection laws with idempotence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open MeasureTheory.Langlands

open scoped Ac
open Set _root_.MeasureTheory

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

structure Projectors (l : t.Label G) where
  π (B : Box L) (w : ℝ) {s : Set G} (hs : MeasurableSet s) :
    Mor (t.S B w).gen (t.S B w).gen
  idem (B w) {s} (hs : MeasurableSet s) : (π B w hs).Idem
  compl (B w) {s} (hs : MeasurableSet s) : π B w hs.compl = aid _ - π B w hs
  inter (B w) {s r} (hs : MeasurableSet s) (hr : MeasurableSet r) :
    π B w (hs.inter hr) = π B w hs ≫ₐ π B w hr
  rank (B w) {s} (hs : MeasurableSet s) :
    R.rank (π B w hs).range.obj = (t.S B w).rank * (haarProb G).real s
  res {B C} (le : C ≤ B) (w) {s} (hs : MeasurableSet s) :
    π B w hs ≫ₐ t.resG B C w = t.resG B C w ≫ₐ π C w hs
  rad {p} (hp : p ∈ t.uses) (B) {u w} (le : u ≤ w) {s} (hs : MeasurableSet s) :
    π B u hs ≫ₐ t.radSG p B u w = t.radSG p B u w ≫ₐ π B w hs
  realizes (B w) {s} (hs : MeasurableSet s) : (π B w hs).range = l.cell B w s

variable {l : t.Label G} {B C : Box L} {w : ℝ} {s r : Set G}

namespace Projectors

variable (k : l.Projectors)

lemma ker (B w) (hs : MeasurableSet s) : (k.π B w hs).ker = l.cell B w sᶜ := by
  rw [← k.realizes B w hs.compl,k.compl B w hs,(k.idem B w hs).range_compl]

lemma comm (B w) (hs : MeasurableSet s) (hr : MeasurableSet r) :
    k.π B w hs ≫ₐ k.π B w hr = k.π B w hr ≫ₐ k.π B w hs := by
  rw [← k.inter, ← k.inter]
  congr 1
  exact inter_comm ..

lemma valid (k : l.Projectors) : l.Valid where
  inter B w _ _ hs hr := by
    rw [← k.realizes B w (hs.inter hr),k.inter B w hs hr,
      (k.idem B w hs).range_seq (k.idem B w hr) (k.comm B w hs hr),
      k.realizes,k.realizes]
  rank B w _ hs := by rw [← k.realizes B w hs,k.rank]
  res {B C} w _ le hs := by
    have h := (((k.idem B w hs).intertwiners (k.idem C w hs)).mp (k.res le w hs)).1
    rwa [Mor.sends_iff_push,k.realizes,k.realizes] at h
  rad {p} B {u w} _ hp le hs := by
    have h := (((k.idem B u hs).intertwiners (k.idem B w hs)).mp (k.rad hp B le hs)).1
    rwa [Mor.sends_iff_push,k.realizes,k.realizes] at h

lemma unique (k' : l.Projectors) (B w) (hs : MeasurableSet s) :
    k.π B w hs = k'.π B w hs :=
  (k.idem B w hs).ext (k'.idem B w hs)
    (by rw [k.realizes,k'.realizes]) (by rw [k.ker,k'.ker])

end Projectors

namespace Valid

variable (h : l.Valid)

def proj (B w) (hs : MeasurableSet s) : Mor (t.S B w).gen (t.S B w).gen :=
  Sb.projector (h.cell_compl B w hs)

lemma idem_proj (B w) (hs : MeasurableSet s) : (h.proj B w hs).Idem :=
  Sb.idem_projector _

lemma range_proj (B w) (hs : MeasurableSet s) :
    (h.proj B w hs).range = l.cell B w s :=
  Sb.range_projector _

lemma ker_proj (B w) (hs : MeasurableSet s) :
    (h.proj B w hs).ker = l.cell B w sᶜ :=
  Sb.ker_projector _

include h in
lemma cell_union (B w) (hs : MeasurableSet s) (hr : MeasurableSet r) :
    l.cell B w (s ∪ r) = l.cell B w s ⊔ l.cell B w r := by
  symm
  apply eq_of_le_of_rk_ge (sup_le
    (h.cell_mono B w hs (hs.union hr) subset_union_left)
    (h.cell_mono B w hr (hs.union hr) subset_union_right))
  have k := rk_sup_add_rk_inf (l.cell B w s) (l.cell B w r)
  rw [← h.inter B w hs hr,h.cell_rank B w (hs.inter hr),
    h.cell_rank B w hs,h.cell_rank B w hr] at k
  rw [h.cell_rank B w (hs.union hr)]
  linarith [congrArg ((t.S B w).rank * ·)
    (measureReal_union_add_inter (μ := haarProb G) (s := s) hr)]

lemma preserves (B w) (hs : MeasurableSet s) (hr : MeasurableSet r) :
    (h.proj B w hr).Sends (l.cell B w s) (l.cell B w s) := by
  rw [(h.idem_proj B w hr).invariant,h.range_proj,h.ker_proj,
    ← h.inter B w hs hr,← h.inter B w hs hr.compl,
    ← h.cell_union B w (hs.inter hr) (hs.inter hr.compl)]
  congr 1
  exact by rw [← inter_union_distrib_left,union_compl_self,inter_univ]

lemma comm (B w) (hs : MeasurableSet s) (hr : MeasurableSet r) :
    h.proj B w hs ≫ₐ h.proj B w hr = h.proj B w hr ≫ₐ h.proj B w hs := by
  rw [(h.idem_proj B w hs).intertwiners (h.idem_proj B w hs),h.range_proj,h.ker_proj]
  exact ⟨h.preserves B w hs hr,h.preserves B w hs.compl hr⟩

def projectors : l.Projectors where
  π B w _ hs := h.proj B w hs
  idem B w _ hs := h.idem_proj B w hs
  compl B w _ hs := (h.idem_proj B w hs.compl).ext (h.idem_proj B w hs).compl
    (by rw [h.range_proj,(h.idem_proj B w hs).range_compl,h.ker_proj])
    (by rw [h.ker_proj,compl_compl,(h.idem_proj B w hs).ker_compl,h.range_proj])
  inter B w _ _ hs hr := by
    have a := h.idem_proj B w hs
    have b := h.idem_proj B w hr
    have c := h.comm B w hs hr
    apply (h.idem_proj B w (hs.inter hr)).ext (a.seq b c)
    · rw [h.range_proj,a.range_seq b c,h.inter B w hs hr,h.range_proj,h.range_proj]
    · rw [h.ker_proj,a.ker_seq b c,compl_inter,h.cell_union B w hs.compl hr.compl,h.ker_proj,h.ker_proj]
  rank B w _ hs := by rw [h.range_proj,h.rank B w hs]
  res {B C} le w _ hs := by
    rw [(h.idem_proj B w hs).intertwiners (h.idem_proj C w hs),
      h.range_proj,h.range_proj,h.ker_proj,h.ker_proj,
      Mor.sends_iff_push,Mor.sends_iff_push]
    exact ⟨h.res w le hs,h.res w le hs.compl⟩
  rad {p} hp B {u w} le _ hs := by
    rw [(h.idem_proj B u hs).intertwiners (h.idem_proj B w hs),
      h.range_proj,h.range_proj,h.ker_proj,h.ker_proj,
      Mor.sends_iff_push,Mor.sends_iff_push]
    exact ⟨h.rad B hp le hs,h.rad B hp le hs.compl⟩
  realizes B w _ hs := h.range_proj B w hs

end Valid

lemma valid_iff_projectors : l.Valid ↔ Nonempty l.Projectors :=
  ⟨fun h => ⟨h.projectors⟩,fun ⟨k⟩ => k.valid⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

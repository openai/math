module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.KernelLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GenericPrep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-! Generic slot kernels: rectangle criterion, subdivision and radix behavior. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid

open MeasureTheory.Langlands

open Set _root_.MeasureTheory Profile
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} (hl : l.Valid) (ht : t.Valid) {B C D : Box L} {s s' : Set G}


private lemma rk_top (A : R.Bundle) : rk (⊤ : A.Cut) = A.rank :=
  Sb.rk_top _

private lemma codim_pull {X Y : R.G} {f : Mor X Y} (ep : f.Epic) (U : Sb Y) :
    rk (⊤ : Sb X) - rk (f.pull U) = rk (⊤ : Sb Y) - rk U := by
  simpa only [Mor.push_top,ep.range, gap, top_inf_eq] using (f.gap_gc ⊤ U).symm

private lemma codim_le {X : R.G} {U V : Sb X}
    (h : rk (⊤ : Sb X) - rk U ≤ rk (⊤ : Sb X) - rk V) : rk V ≤ rk U := by
  linarith

include hl

lemma cell_rank (B w) (hs : MeasurableSet s) :
    rk (l.cell B w s) = (t.S B w).rank * (haarProb G).real s :=
  hl.rank B w hs

lemma cell_empty (B w) : l.cell B w ∅ = ⊥ := by
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [hl.cell_rank _ _ .empty, Sb.rk_bot]
  simp

lemma cell_univ (B w) : l.cell B w univ = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [hl.cell_rank _ _ .univ, rk_top]
  simp

lemma cell_compl (B w) (hs : MeasurableSet s) :
    IsCompl (l.cell B w s) (l.cell B w sᶜ) := by
  have e : _ = (⊥ : (t.S B w).Cut) :=
    (hl.inter B w hs hs.compl).symm.trans (by rw [inter_compl_self,hl.cell_empty])
  refine ⟨disjoint_iff.mpr e, codisjoint_iff.mpr (eq_of_le_of_rk_ge le_top ?_)⟩
  have h := rk_sup_add_rk_inf (l.cell B w s) (l.cell B w sᶜ)
  rw [e, Sb.rk_bot, add_zero, hl.cell_rank _ _ hs,hl.cell_rank _ _ hs.compl] at h
  rw [rk_top,h,measureReal_compl hs]
  simp
  linarith

lemma cell_mono (B w) (hs : MeasurableSet s) (hs' : MeasurableSet s') (h : s ⊆ s') :
    l.cell B w s ≤ l.cell B w s' := by
  rw [← inf_eq_left, ← hl.inter B w hs hs', inter_eq_self_of_subset_left h]

lemma test_univ (B C w) : l.test B C w univ = (t.resG B C w).ker := by
  rw [test, compl_univ, hl.cell_empty, Mor.pull_bot]

include ht

lemma test_anti (w) (cd : C ≤ D) (db : D ≤ B)
    (hs : MeasurableSet s) (hs' : MeasurableSet s') (h : s ⊆ s') :
    l.test B D w s' ≤ l.test B C w s := by
  rw [test,test, ← ht.res_resG w db cd, Mor.seq_pull]
  exact Mor.pull_mono _ ((hl.cell_mono D w hs'.compl hs.compl (compl_subset_compl.mpr h)).trans
    (Mor.push_le_iff.mp (hl.res w cd hs.compl)))

lemma test_rank (w) (le : C ≤ B) (hs : MeasurableSet s) :
    rk (⊤ : (t.S B w).Cut) - rk (l.test B C w s) = t.mult * (C.bar hs).mass := by
  rw [test,codim_pull (ht.resG_epic le w), hl.cell_rank _ _ hs.compl,
    measureReal_compl hs, rk_top, ht.rankS, Box.mass_bar]
  simp
  ring

omit hl [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] in
private lemma test_self (l : t.Label G) (B w s) :
    l.test B B w s = l.cell B w sᶜ := by
  rw [test, ht.res_selfG, Mor.aid_pull]

private noncomputable def rect (hl : l.Valid) (ht : t.Valid) (B w) :
    RectFlags G (t.S B w).Cut B t.mult where
  test C := l.test B C w
  nonneg := ht.mult_pos.le
  anti := hl.test_anti ht w
  rank h _ hs := hl.test_rank ht w h hs
  sep c d dis := by rw [hl.test_univ,hl.test_univ]; exact ht.resG_ker_sup c d dis w
  compl hs := by rw [test_self ht,test_self ht]; exact (hl.cell_compl _ _ hs.compl).sup_eq_top

variable [LengthComplete R.G] {f : Profile G}

private lemma located (B w f) :
    (hl.rect ht B w).Located f (l.slotK B w f) := by
  obtain ⟨x,hx⟩ := (hl.rect ht B w).exists_located f
  have e : l.slotK B w f = x := Label.greatest_eq hx.greatest
  rwa [e]

lemma slot_laws (B w) : IsSlotKernel (l.slotK B w) B t.mult := by
  refine (hl.rect ht B w).laws (hl.located ht B w) ?_
  change l.test B B w univ = ⊥
  rw [test_self ht, compl_univ, hl.cell_empty]

lemma slot_bar (w) (le : C ≤ B) (hs : MeasurableSet s) :
    l.slotK B w (C.bar hs) = l.test B C w s :=
  (hl.located ht B w _).greatest.unique ((hl.rect ht B w).located_test le hs).greatest

lemma slot_bar_self (B w) (hs : MeasurableSet s) :
    l.slotK B w (B.bar hs) = l.cell B w sᶜ := by
  rw [hl.slot_bar ht w le_rfl, test_self ht]

lemma slot_profile (w) (le : C ≤ B) :
    l.slotK B w C.profile = (t.resG B C w).ker := by
  rw [Box.profile, hl.slot_bar ht w le, hl.test_univ]

lemma candidate_iff (B w f X) : l.candidate B w f X ↔ X ≤ l.slotK B w f :=
  ⟨fun h => (hl.located ht B w f).greatest.2 h,fun h => (hl.located ht B w f).cand.mono h⟩

lemma le_slot (B w f X)
    (h : ∀ C : Box L, C ≤ B → ∀ (s : Set G) (hs : MeasurableSet s),
      gap X (l.test B C w s) ≤ t.mult * (C.bar hs - f).mass) :
    X ≤ l.slotK B w f :=
  (hl.candidate_iff ht _ _ _ _).mp h

lemma slot_candidate (w f) (le : C ≤ B) (hs : MeasurableSet s) :
    gap (l.slotK B w f) (l.test B C w s) ≤ t.mult * (C.bar hs - f).mass :=
  (hl.located ht B w f).cand _ le _ hs

lemma slot_res_fit (w) (le : C ≤ B) (fit : f ≤ C.profile) :
    l.slotK B w f = (t.resG B C w).pull (l.slotK C w f) := by
  apply eq_of_le_of_rk_ge
  · rw [← Mor.push_le_iff]
    apply hl.le_slot ht
    intro D h s hs
    have e : (t.resG B C w).pull (l.test C D w s) = l.test B D w s := by
      rw [test,test, ← Mor.seq_pull, ht.res_resG _ le h]
    rw [Mor.gap_gc,e]
    exact hl.slot_candidate ht w f (h.trans le) hs
  · refine codim_le ?_
    rw [(hl.slot_laws ht B w).rank_fit (fit.trans (Box.profile_mono le)),
      codim_pull (ht.resG_epic le w), (hl.slot_laws ht C w).rank_fit fit]

lemma slot_res_pull (w) (le : C ≤ B) (f) :
    (t.resG B C w).pull (l.slotK C w f) = l.slotK B w (f ⊓ C.profile) := by
  rw [hl.slot_res_fit ht w le inf_le_right,(hl.slot_laws ht C w).clip]

lemma slot_res_push (w) (le : C ≤ B) (f) :
    (t.resG B C w).push (l.slotK B w f) = l.slotK C w f := by
  apply (ht.resG_epic le w).pull_injective
  rw [Mor.pull_push,hl.slot_res_pull ht w le,(hl.slot_laws ht B w).inf,
    hl.slot_profile ht w le]

lemma slot_rad_pull {p} (hp : p ∈ t.uses) (B) {u w} (h : u ≤ w) (f) :
    (t.radSG p B u w).pull (l.slotK B w f) = l.slotK B u f := by
  symm
  apply eq_of_le_of_rk_ge
  · rw [← Mor.push_le_iff]
    apply hl.le_slot ht
    intro C le s hs
    have sub : l.test B C u s ≤ (t.radSG p B u w).pull (l.test B C w s) := by
      rw [test,test, ← Mor.seq_pull, ht.radS_resG hp le h, Mor.seq_pull]
      exact Mor.pull_mono _ (Mor.push_le_iff.mp (hl.rad C hp h hs.compl))
    rw [Mor.gap_gc]
    exact (gap_anti_right sub _).trans (hl.slot_candidate ht u f le hs)
  · refine codim_le ?_
    rw [(hl.slot_laws ht B u).rank, codim_pull (ht.radSG_iso hp B h).epic,
      (hl.slot_laws ht B w).rank]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid

end

/-! Kernel on the source. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid

open Set _root_.MeasureTheory Profile
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} (hl : l.Valid) (ht : t.Valid) {B C D : Box L} {s s' : Set G}


variable [LengthComplete R.G] {w : ℝ} {f : Profile G}
include hl ht

private lemma cover (hw : 0 ≤ w) :
    Cover (fun B f => (t.evG B w).pull (l.slotK B w f)) t.mult where
  pos := ht.pos
  kernel B := {
    nonneg := ht.mult_pos.le
    zero := by rw [(hl.slot_laws ht B w).zero, Mor.pull_top]
    sup f g := by rw [(hl.slot_laws ht B w).sup,Mor.pull_inf]
    gap_le f g := (Mor.gap_pull ..).trans ((hl.slot_laws ht B w).gap_le f g)
  }
  clip B f := by rw [(hl.slot_laws ht B w).clip]
  res {B C f} le fit := by
    rw [hl.slot_res_fit ht w le fit, ← Mor.seq_pull, ht.ev_resG le hw]

lemma kernel_laws (hw : 0 ≤ w) : IsKernel (l.kernel w) t.mult :=
  (hl.cover ht hw).glued

lemma le_kernel_iff (hw : 0 ≤ w) (f) (X : (t.T w).Cut) :
    X ≤ l.kernel w f ↔ ∀ B, X ≤ (t.evG B w).pull (l.slotK B w f) :=
  (hl.cover ht hw).le_glue ..

lemma kernel_le (hw : 0 ≤ w) (f B) :
    l.kernel w f ≤ (t.evG B w).pull (l.slotK B w f) :=
  (hl.le_kernel_iff ht hw ..).mp le_rfl B

lemma kernel_fit (hw : 0 ≤ w) (fit : f ≤ B.profile) :
    l.kernel w f = (t.evG B w).pull (l.slotK B w f) :=
  (hl.cover ht hw).glue_fit fit

lemma kernel_clip (hw : 0 ≤ w) (f B) :
    l.kernel w (f ⊓ B.profile) = (t.evG B w).pull (l.slotK B w f) := by
  rw [hl.kernel_fit ht hw inf_le_right,(hl.slot_laws ht B w).clip]

lemma kernel_profile (hw : 0 ≤ w) (B : Box L) :
    l.kernel w B.profile = (t.evG B w).ker := by
  rw [hl.kernel_fit ht hw le_rfl,(hl.slot_laws ht B w).profile,Mor.pull_bot]

lemma kernel_rad_pull {p} (hp : p ∈ t.uses) {u} (hu : 0 ≤ u) (h : u ≤ w) (f) :
    (t.radTG p u w).pull (l.kernel w f) = l.kernel u f := by
  refine eq_of_forall_le_iff fun X => ?_
  rw [← Mor.push_le_iff, hl.le_kernel_iff ht (hu.trans h), hl.le_kernel_iff ht hu]
  refine forall_congr' fun B => ?_
  rw [Mor.push_le_iff, ← Mor.seq_pull, ht.radT_evG hp B hu h, Mor.seq_pull,
    hl.slot_rad_pull ht hp B h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid

end

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Change
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation
import OAI.NumberTheory.Langlands.RankHomLimit
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Comparing label cells and interpolation kernels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Change

open Arith
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {L : ℝ}


variable {m : AddMap R S} {r : ℝ} {t : Tape P L} {u : Tape Q L}
  (x : Change m r t u)

variable {G : Type} [MeasurableSpace G]

/-- Matching label cells. -/
def Cells (l : t.Label G) (l' : u.Label G) : Prop :=
  ∀ B w s, MeasurableSet s → l'.cell B w s = x.slot B w (l.cell B w s)

lemma slot_rank (B w X) :
    S.rank (x.slot B w X).obj = r * R.rank X.obj :=
  x.scales.rank_sub _ X

lemma slot_inf (B w X Y) :
    x.slot B w (X ⊓ Y) = x.slot B w X ⊓ x.slot B w Y :=
  m.exactG.subVia_inf _ X Y

lemma slot_injective (B w) : Function.Injective (x.slot B w) :=
  x.scales.faithfulG.subVia_injective _

lemma resG {B C w} :
    m.g.Carries (m.cmp _ _ (x.j B w)) (m.cmp _ _ (x.j C w))
      (t.resG B C w) (u.resG B C w) :=
  (m.carries_iff ..).mp x.res

lemma radSG {p B v w} :
    m.g.Carries (m.cmp _ _ (x.j B v)) (m.cmp _ _ (x.j B w))
      (t.radSG p B v w) (u.radSG p B v w) :=
  (m.carries_iff ..).mp x.radS

namespace Cells

variable {x} {l : t.Label G} {l' : u.Label G} (e : x.Cells l l')

include e

lemma test (B C w) {s} (hs : MeasurableSet s) :
    l'.test B C w s = x.slot B w (l.test B C w s) := by
  unfold Tape.Label.test
  rw [e C w _ hs.compl]
  exact (x.resG.subVia_pull m.exactG _).symm

omit e
mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Change.Cells.label_iff

variable [Group G] [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
include e

lemma valid_iff : l'.Valid ↔ l.Valid := by
  rw [label_iff, label_iff, x.uses]
  repeat' first
    | apply and_congr
    | with_reducible apply forall_congr'; intro _
  · rename_i B w s d hs hd
    rw [e _ _ _ hs, e _ _ _ hd, e _ _ _ (hs.inter hd), ← x.slot_inf]
    exact (x.slot_injective B w).eq_iff
  · rename_i B w s hs
    rw [e _ _ _ hs, x.slot_rank, x.scales.cmp_rank (t.S B w) (u.S B w) (x.j B w), mul_assoc]
    exact mul_right_inj' x.scales.pos.ne'
  · rename_i hs
    rw [e _ _ _ hs, e _ _ _ hs]
    unfold slot AddMap.subCmp
    rw [← x.resG.subVia_push m.exactG]
    exact x.scales.faithfulG.subVia_le_iff _
  · rename_i hs
    rw [e _ _ _ hs, e _ _ _ hs]
    unfold slot AddMap.subCmp
    rw [← x.radSG.subVia_push m.exactG]
    exact x.scales.faithfulG.subVia_le_iff _

lemma candidate {B w f X} (h : l.candidate B w f X) :
    l'.candidate B w f (x.slot B w X) := by
  intro C hc s hs
  rw [e.test _ _ _ hs, ← x.slot_inf, x.slot_rank, x.slot_rank, ← mul_sub, x.mult,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (h C hc s hs) x.scales.pos.le

lemma slotK_eq {B w f}
    (h : l.candidate B w f (l.slotK B w f))
    (h' : ∀ X, l'.candidate B w f X → X ≤ l'.slotK B w f)
    (hr : S.rank (l'.slotK B w f).obj = r * R.rank (l.slotK B w f).obj) :
    l'.slotK B w f = x.slot B w (l.slotK B w f) := by
  symm
  apply eq_of_le_of_rk_ge (h' _ (e.candidate h))
  exact (hr.trans (x.slot_rank _ _ _).symm).le

end Cells

variable [Group G] [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Slot kernels match. -/
def Slots (l : t.Label G) (l' : u.Label G) : Prop :=
  ∀ B w f, l'.slotK B w f = x.slot B w (l.slotK B w f)

namespace Slots

variable {x} {l : t.Label G} {l' : u.Label G} (h : x.Slots l l')

include h in
lemma mask (B w d) : l'.mask B w d = x.slot B w (l.mask B w d) := by
  unfold Tape.Label.mask
  split
  · exact h B w _
  · exact (m.g.subVia_bot _).symm

private lemma greatest_iInf {ι α : Type*} [CompleteLattice α] (f : ι → α) :
    Tape.Label.greatest (fun X => ∀ i, X ≤ f i) = ⨅ i, f i := by
  have g : IsGreatest {X | ∀ i, X ≤ f i} (⨅ i, f i) :=
    ⟨fun i => iInf_le _ i, fun _ hx => le_iInf hx⟩
  have ex := Exists.intro _ g
  rw [Tape.Label.greatest, dite_eq_left ex]
  exact IsGreatest.unique ex.choose_spec g

include h in
lemma kernel [Coherent R] [Coherent S] (w f) :
    l'.kernel w f = x.src w (l.kernel w f) := by
  unfold Tape.Label.kernel
  rw [greatest_iInf, greatest_iInf]
  change _ = (x.scales.hom (t.T w) (u.T w) (x.i w)) _
  rw [RankHom.map_iInf]
  refine iInf_congr fun B => ?_
  rw [h]
  exact (x.evG.subVia_pull m.exactG _).symm

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Change

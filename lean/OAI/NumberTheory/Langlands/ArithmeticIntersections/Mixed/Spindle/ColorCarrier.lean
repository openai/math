module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Palettes.Good.Palettes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Color
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.CutFam.Transport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Carrier law for color transport
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac
open Arith

variable {R : Arith}

open ETape Filter
noncomputable section

variable {s : Spindle R} {A : Palettes R} {S : Set GField} {r u w : ℝ}
variable {F K : GField} {B C : Box 0.54}

local notation "t" => s.complete A.P r
local notation "col" => s.color A.P r

structure Seated (s : Spindle R) (A : Palettes R) (S : Set GField) (r : ℝ) : Prop where
  good : A.Good S
  valid : s.Valid A S r
  tape : (s.complete A.P r).Valid
  ev (B : Box 0.54) {w : ℝ} : 0 ≤ w → ((s.complete A.P r).evG B w).range = s.box w B

namespace Seated

open MeasureTheory.Langlands

abbrev bar (B : Box 0.54) (Z : Set F.G) : Profile F.G :=
  B.bar Z.toFinite.measurableSet

lemma bar_refine (e : F ≤ K) (Z : Set F.G) :
    refineSlot e (bar B Z) = bar B (GField.res e ⁻¹' Z) := by
  unfold bar
  ext z
  rw [refineSlot_apply]
  by_cases h : z.1.toAdd ∈ B.band.region ∧ GField.res e z.2 ∈ Z
  · rw [B.bar_mem, B.bar_mem] <;> exact h
  · rw [B.bar_notMem, B.bar_notMem] <;> exact h

lemma bar_union (Z W : Set F.G) : bar B (Z ∪ W) = bar B Z ⊔ bar B W := by
  unfold bar
  refine le_antisymm (fun z => ?_) (sup_le (Box.bar_mono _ _ le_rfl Set.subset_union_left)
    (Box.bar_mono _ _ le_rfl Set.subset_union_right))
  by_cases h : z.1.toAdd ∈ B.band.region ∧ z.2 ∈ Z ∪ W
  · rw [B.bar_mem _ h]
    change _ ≤ B.bar _ z ⊔ B.bar _ z
    rcases h with ⟨a,b|b⟩
    · exact le_sup_of_le_left (B.bar_mem _ ⟨a,b⟩).ge
    · exact le_sup_of_le_right (B.bar_mem _ ⟨a,b⟩).ge
  rw [B.bar_notMem _ h]
  exact Profile.nonneg ..

def tailCell (B : Box 0.54) (Z : Set F.G) : (t).CutFam B :=
  fun w => ((t).evG B w).pull (s.slot w F (bar B Z))

variable (h : s.Seated A S r) (hf : F ∈ S)
include h hf

lemma active (hw : 0 ≤ w) : Price.IsActive (A F) (s.X w) r w (s.slot w F) :=
  (h.valid.holds hw).active hf

lemma slot_profile (hw : 0 ≤ w) : s.slot w F B.profile = s.box w B := by
  have k := (h.valid.holds hw).refine h.good.bot hf bot_le (bar B Set.univ)
  rw [bar_refine] at k
  exact k

local notation "TC" => tailCell (s := s) (A := A) (r := r)

variable (Z : Set F.G)

lemma tail_ev (hw : 0 ≤ w) :
    ((t).evG B w).push (TC B Z w) = s.slot w F (bar B Z) := by
  rw [tailCell, Mor.push_pull, h.ev B hw, ← h.slot_profile hf hw]
  exact inf_eq_left.mpr ((h.active hf hw).mono (Box.bar_le_profile _))

lemma rad_push (p) (hu : 0 ≤ u) (le : u ≤ w) (X : ((t).S B w).Cut)
    (e : ((t).evG B w).push X = s.slot w F (bar B Z)) :
    ((t).evG B u).push (((t).radSG p B u w).push X) = s.slot u F (bar B Z) := by
  rw [← Mor.seq_push, ← h.tape.ev_radTG p B hu le, Mor.seq_push, e]
  exact h.valid.push (hop p hu le) hf _

lemma tail (B : Box 0.54) : (TC B Z).InvariantTail := by
  filter_upwards [eventually_gt_atTop B.mass] with u hu p w le
  have u0 := B.mass_pos.le.trans hu.le
  apply (h.tape.evG_monic hu).push_injective
  rw [h.tail_ev hf Z u0]
  exact h.rad_push hf Z p u0 le _ (h.tail_ev hf Z (u0.trans le))

lemma invariant (B : Box 0.54) :
    CutFam.Invariant («t» := t) (B := B) (fun w => (col F).cell B w Z) :=
  (h.tail hf Z B).transport_invariant h.tape.toLaws

lemma rad (p) (le : u ≤ w) :
    ((t).radSG p B u w).push ((col F).cell B w Z) = (col F).cell B u Z :=
  h.invariant hf Z B p le

lemma cell_ev (hu : 0 ≤ u) :
    ((t).evG B u).push ((col F).cell B u Z) = s.slot u F (bar B Z) := by
  obtain ⟨w,le,eq⟩ := ((eventually_ge_atTop u).and
    ((h.tail hf Z B).eventually_transport h.tape.toLaws)).exists
  rw [← h.rad hf Z default le]
  apply h.rad_push hf Z default hu le
  change (col F).cell B w Z = _ at eq
  rw [eq, h.tail_ev hf Z (hu.trans le)]

lemma refine (hk : K ∈ S) (e : F ≤ K) : (col K).Refines (col F) e := by
  intro D x Y
  obtain ⟨v,hv,hx⟩ := exists_gt (max D.mass x) |>.imp fun _ => max_lt_iff.mp
  have v0 := D.mass_pos.le.trans hv.le
  rw [← h.rad hf Y default hx.le, ← h.rad hk _ default hx.le]
  congr 1
  apply (h.tape.evG_monic hv).push_injective
  rw [h.cell_ev hk _ v0, h.cell_ev hf _ v0, ← bar_refine]
  exact (h.valid.holds v0).refine hf hk e _

lemma union (W : Set F.G) :
    (col F).cell B u (Z ∪ W) = (col F).cell B u Z ⊔ (col F).cell B u W := by
  obtain ⟨v,hv,hx⟩ := exists_gt (max B.mass u) |>.imp fun _ => max_lt_iff.mp
  have v0 := B.mass_pos.le.trans hv.le
  rw [← h.rad hf Z default hx.le, ← h.rad hf W default hx.le, ← h.rad hf _ default hx.le,
    ← Mor.push_sup]
  congr 1
  apply (h.tape.evG_monic hv).push_injective
  rw [Mor.push_sup, h.cell_ev hf _ v0, h.cell_ev hf _ v0, h.cell_ev hf _ v0, bar_union]
  exact (h.active hf v0).slot_sup ..

lemma res (le : C ≤ B) :
    ((t).resG B C u).push ((col F).cell C u Z) ≤ (col F).cell B u Z := by
  obtain ⟨v,hv,hx⟩ := exists_gt (max B.mass u) |>.imp fun _ => max_lt_iff.mp
  have v0 := B.mass_pos.le.trans hv.le
  rw [← h.rad hf Z default hx.le (B := B), ← h.rad hf Z default hx.le (B := C),
    ← Mor.seq_push, ← h.tape.res_radSG default le hx.le, Mor.seq_push]
  apply Mor.push_mono
  rw [← (h.tape.evG_monic hv).pull_push ((col F).cell B v Z), ← Mor.push_le_iff,
    ← Mor.seq_push, h.tape.res_evG le v0, h.cell_ev hf _ v0, h.cell_ev hf _ v0]
  exact (h.active hf v0).mono (Box.bar_mono _ _ le Set.Subset.rfl)

open _root_.MeasureTheory in
omit h hf in
lemma mass_le : (bar B Z).mass ≤ B.mass := by
  rw [bar, Box.mass_bar]
  exact mul_le_of_le_one_right B.mass_pos.le measureReal_le_one

lemma rank : R.rank ((col F).cell B u Z).obj = ((t).S B u).rank * (haarProb F.G).real Z := by
  obtain ⟨v,hv,hx⟩ := exists_gt (max B.mass u) |>.imp fun _ => max_lt_iff.mp
  have v0 := B.mass_pos.le.trans hv.le
  rw [← h.rad hf Z default hx.le, h.tape.rankS]
  refine ((len R.G).sb_push_monic (h.tape.radSG_iso default B hx.le).monic _).trans ?_
  rw [← (len R.G).sb_push_monic (h.tape.evG_monic hv), h.cell_ev hf Z v0]
  refine ((h.active hf v0).slot_rank _).trans ?_
  rw [min_eq_right ((mass_le Z).trans hv.le), bar, Box.mass_bar, mul_assoc]
  rfl

end Seated

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

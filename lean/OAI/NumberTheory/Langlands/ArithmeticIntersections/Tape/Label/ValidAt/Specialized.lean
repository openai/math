module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Red
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GenericPrep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Specialized slot kernels, actual tape kernels

To get exactness of specialization on slot kernels (preserving all meets etc.),
we use the rectangular criterion on specialized tests. We only need one easy
lemma about this criterion: for a fixed cut, candidacy is closed under sup.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G}
variable (v : l.ValidAt p h)
include v

variable {B C : Box L} {s : Set G}

lemma disjoint (B w a b) (hs : MeasurableSet s) :
    l.spCell p B w a b s ⊓ l.spCell p B w a b sᶜ = ⊥ := by
  rcases le_total a b with hab|hba
  · exact v.localAt.disjoint _ _ hab hs
  symm
  refine eq_of_le_of_rk_ge bot_le ((rk_mono inf_le_left).trans ?_)
  rw [v.tape.places.rk_sp v.mem,rk_sb_bot,width,max_eq_right (sub_nonpos.mpr hba),zero_mul]

lemma cell_compl (B w a b) (hs : MeasurableSet s) :
    IsCompl (l.spCell p B w a b s) (l.spCell p B w a b sᶜ) := by
  refine ⟨disjoint_iff.mpr (v.disjoint _ _ _ _ hs),
    codisjoint_iff.mpr (eq_of_le_of_rk_ge le_top ?_)⟩
  have h₁ := rk_sup_add_rk_inf (l.spCell p B w a b s) (l.spCell p B w a b sᶜ)
  rw [v.disjoint _ _ _ _ hs,rk_sb_bot,add_zero] at h₁
  rw [h₁,v.tape.places.rk_sp v.mem,v.tape.places.rk_sp v.mem,v.tape.places.rk_top v.mem,
    ← mul_add, ← rk_sup_add_rk_inf,(v.label.cell_compl _ _ hs).inf_eq_bot,
    (v.label.cell_compl _ _ hs).sup_eq_top,Sb.rk_bot,add_zero]

variable [LengthComplete R.G]

lemma slot_res_pull (w a b) (le : C ≤ B) (f) :
    (t.resR p B C w a b).pull (l.spSlotK p C w a b f) =
      l.spSlotK p B w a b (f ⊓ C.profile) := by
  rw [spSlotK,spSlotK,← v.label.slot_res_pull v.tape w le]
  exact (v.tape.places.sp_pull v.mem (A := t.S B w) (B := t.S C w)
    (t.res B C w) (v.tape.resR_epic v.mem le w a b) _).symm

lemma slot_bar_self (B w a b) (hs : MeasurableSet s) :
    l.spSlotK p B w a b (B.bar hs) = l.spCell p B w a b sᶜ :=
  congrArg _ (v.label.slot_bar_self v.tape _ _ hs)

lemma slot_bar (w a b) (le : C ≤ B) (hs : MeasurableSet s) :
    l.spSlotK p B w a b (C.bar hs) = (t.resR p B C w a b).pull (l.spCell p C w a b sᶜ) := by
  rw [spSlotK,v.label.slot_bar v.tape w le]
  exact v.tape.places.sp_pull v.mem (A := t.S B w) (B := t.S C w)
    (t.res B C w) (v.tape.resR_epic v.mem le w a b) _

lemma slot_profile (w a b) (le : C ≤ B) :
    l.spSlotK p B w a b C.profile = (t.resR p B C w a b).ker := by
  rw [Box.profile,v.slot_bar w a b le,compl_univ,spCell,v.label.cell_empty,
    v.tape.places.sp_bot v.mem,Mor.pull_bot]

lemma slot_profile_self (B w a b) :
    l.spSlotK p B w a b B.profile = ⊥ := by
  rw [spSlotK,(v.label.slot_laws v.tape _ _).profile,v.tape.places.sp_bot v.mem]

lemma slot_rank (B w a b f) :
    rk (⊤ : Sb (P.reduce p a b (t.S B w).obj)) - rk (l.spSlotK p B w a b f) =
      width a b * t.mult * (f ⊓ B.profile).mass := by
  rw [v.tape.places.codim_sp v.mem,(v.label.slot_laws v.tape _ _).rank,mul_assoc]

omit v [LengthComplete R.G] in
private lemma wn (a b) : 0 ≤ width a b := le_max_right ..

lemma slot_gap_le (B w a b f g) :
    gap (l.spSlotK p B w a b f) (l.spSlotK p B w a b g) ≤
      width a b * t.mult * (g - f).mass := by
  rw [mul_assoc]
  exact (v.tape.places.gap_sp v.mem ..).trans
    (mul_le_mul_of_nonneg_left ((v.label.slot_laws v.tape B w).gap_le _ _) (wn a b))

lemma slot_laws (B w a b) :
    IsSlotKernel (l.spSlotK p B w a b) B (width a b * t.mult) where
  nonneg := mul_nonneg (wn ..) v.tape.mult_pos.le
  zero := by rw [spSlotK,(v.label.slot_laws v.tape _ _).zero,v.tape.places.sp_top v.mem]
  gap_le _ _ := v.slot_gap_le ..
  rank _ := v.slot_rank ..
  profile := v.slot_profile_self ..
  sup f g := by
    let sp := P.sp p a b (t.S B w)
    let K := l.spSlotK p B w a b
    have mono : Monotone sp := v.tape.places.sp_mono v.mem _ _ _
    refine eq_of_le_of_rk_ge ?_ ?_
    · rw [spSlotK,(v.label.slot_laws v.tape _ _).sup]
      exact le_inf (mono inf_le_left) (mono inf_le_right)
    let test C s := sp (l.test B C w s)
    have te {C} (le : C ≤ B) {s} (hs : MeasurableSet s) :
        test C s = l.spSlotK p B w a b (C.bar hs) :=
      congrArg sp (v.label.slot_bar v.tape w le hs).symm
    let r : RectFlags G _ B (width a b * t.mult) := {
      test := test
      nonneg := mul_nonneg (wn ..) v.tape.mult_pos.le
      anti := fun cd db hs ht sub => mono (v.label.test_anti v.tape w cd db hs ht sub)
      rank := by
        intro C c s hs
        unfold test sp
        rw [v.tape.places.codim_sp v.mem,v.label.test_rank v.tape w c hs,mul_assoc]
      sep := by
        intro C D c d dis
        rw [te c .univ,te d .univ]
        change l.spSlotK _ _ _ _ _ C.profile ⊔ l.spSlotK _ _ _ _ _ D.profile = ⊤
        rw [v.slot_profile w a b c,v.slot_profile w a b d]
        exact v.tape.resR_ker_sup v.mem c d dis ..
      compl := by
        intro s hs
        rw [te le_rfl hs,te le_rfl hs.compl,v.slot_bar_self,v.slot_bar_self]
        exact (v.cell_compl _ _ _ _ hs.compl).sup_eq_top
    }
    have cand (f) : r.Cand f (K f) := by
      intro C c s hs
      change gap _ (test _ _) ≤ _
      rw [te c hs]
      exact v.slot_gap_le ..
    have c : r.Cand (f ⊔ g) (K f ⊓ K g) :=
      ((cand f).mono inf_le_left).sup ((cand g).mono inf_le_right)
    have le : gap _ (test B univ) ≤ _ := c B le_rfl univ .univ
    have e : test B univ = ⊥ :=
      (te le_rfl .univ).trans (v.slot_profile_self ..)
    change gap _ (test B univ) ≤ _ * (B.profile - (f ⊔ g)).mass at le
    rw [e,gap,inf_bot_eq,rk_sb_bot,sub_zero,mass_sub, mul_sub,
      inf_comm B.profile,← v.slot_rank B w a b] at le
    have rank := v.slot_rank B w a b B.profile
    rw [v.slot_profile_self,rk_sb_bot,sub_zero,inf_idem] at rank
    rw [← rank, sub_sub_cancel] at le
    exact le

lemma slot_res_push (w a b) (le : C ≤ B) (f) :
    (t.resR p B C w a b).push (l.spSlotK p B w a b f) = l.spSlotK p C w a b f := by
  apply (v.tape.resR_epic v.mem le w a b).pull_injective
  rw [Mor.pull_push,v.slot_res_pull w a b le,(v.slot_laws B w a b).inf,
    v.slot_profile w a b le]

variable {q : Nat.Primes} {u w : ℝ}

lemma slot_rad (hq : q ∈ t.uses) (B) (le : u ≤ w) (a b f) :
    l.spSlotK p B u a b f ≤ (t.radSR p q B u w a b).pull (l.spSlotK p B w a b f) := by
  rw [← Mor.push_le_iff]
  refine v.tape.places.push_sp_le v.mem _ _ (t.radS q B u w) ?_
  exact Mor.push_le_iff.mpr (v.label.slot_rad_pull v.tape hq B le f).ge

lemma slot_rad_pull (hq : q ∈ t.uses) (ne : q ≠ p) (B) (le : u ≤ w) (a b f) :
    (t.radSR p q B u w a b).pull (l.spSlotK p B w a b f) = l.spSlotK p B u a b f := by
  symm
  rw [spSlotK,← v.label.slot_rad_pull v.tape hq B le]
  exact v.tape.places.sp_pull v.mem (A := t.S B u) (B := t.S B w) (t.radS q B u w)
    (v.tape.radSR_iso v.mem hq ne B le a b).epic _

variable {f : Profile G}

private lemma cover (hw : 0 ≤ w) (a b) :
    Cover (fun B f => (t.evR p B w a b).pull (l.spSlotK p B w a b f))
      (width a b * t.mult) where
  pos := v.tape.pos
  kernel B := {
    nonneg := (v.slot_laws B w a b).nonneg
    zero := by rw [(v.slot_laws B w a b).zero,Mor.pull_top]
    sup := fun f g => by rw [(v.slot_laws B w a b).sup,Mor.pull_inf]
    gap_le := fun f g => (torsion_gap_pull ..).trans (v.slot_gap_le ..)
  }
  clip B f := by rw [(v.slot_laws B w a b).clip]
  res := by
    intro B C f le fit
    rw [← v.tape.ev_resR p le hw,Mor.seq_pull,v.slot_res_pull w a b le,inf_eq_left.mpr fit]

lemma actual_laws (hw : 0 ≤ w) (a b) : IsKernel (l.actual p w a b) (width a b * t.mult) :=
  (v.cover hw a b).glued

lemma le_actual_iff (hw : 0 ≤ w) (a b f X) :
    X ≤ l.actual p w a b f ↔
      ∀ B, X ≤ (t.evR p B w a b).pull (l.spSlotK p B w a b f) :=
  (v.cover hw a b).le_glue ..

lemma actual_le (hw : 0 ≤ w) (a b f B) :
    l.actual p w a b f ≤ (t.evR p B w a b).pull (l.spSlotK p B w a b f) :=
  (v.le_actual_iff hw ..).mp le_rfl B

lemma actual_fit (hw : 0 ≤ w) (a b) (fit : f ≤ B.profile) :
    l.actual p w a b f = (t.evR p B w a b).pull (l.spSlotK p B w a b f) :=
  (v.cover hw a b).glue_fit fit

lemma actual_clip (hw : 0 ≤ w) (a b f) (B : Box L) :
    l.actual p w a b (f ⊓ B.profile) = (t.evR p B w a b).pull (l.spSlotK p B w a b f) := by
  rw [v.actual_fit hw a b inf_le_right,(v.slot_laws B w a b).clip]

lemma actual_profile (hw : 0 ≤ w) (a b) (B : Box L) :
    l.actual p w a b B.profile = (t.evR p B w a b).ker := by
  rw [v.actual_fit hw a b le_rfl,v.slot_profile_self,Mor.pull_bot]

lemma sp_le_actual (hw : 0 ≤ w) (a b f) :
    l.spKernel p w a b f ≤ l.actual p w a b f := by
  rw [v.le_actual_iff hw]
  intro B
  rw [← Mor.push_le_iff]
  exact v.tape.places.push_sp_le v.mem _ _ (t.ev B w)
    (Mor.push_le_iff.mpr (v.label.kernel_le v.tape hw ..))

lemma sp_eq_actual (hw : 0 ≤ w) (fit : f ≤ B.profile) {a b} (ep : (t.evR p B w a b).Epic) :
    l.spKernel p w a b f = l.actual p w a b f := by
  rw [spKernel,v.label.kernel_fit v.tape hw fit,v.actual_fit hw a b fit]
  exact v.tape.places.sp_pull v.mem (A := t.T w) (B := t.S B w) (t.ev B w) ep _

lemma actual_rad (hq : q ∈ t.uses) (hu : 0 ≤ u) (le : u ≤ w) (a b f) :
    l.actual p u a b f ≤ (t.radTR p q u w a b).pull (l.actual p w a b f) := by
  rw [← Mor.push_le_iff,v.le_actual_iff (hu.trans le)]
  intro B
  rw [Mor.push_le_iff, ← Mor.seq_pull,v.tape.radT_evR p hq B hu le,Mor.seq_pull]
  exact (v.actual_le hu a b f B).trans (Mor.pull_mono _ (v.slot_rad hq B le ..))

lemma actual_rad_pull (hq : q ∈ t.uses) (ne : q ≠ p) (hu : 0 ≤ u) (le : u ≤ w) (a b f) :
    (t.radTR p q u w a b).pull (l.actual p w a b f) = l.actual p u a b f := by
  refine le_antisymm ((v.le_actual_iff hu ..).mpr fun B => ?_) (v.actual_rad hq hu le ..)
  rw [← v.slot_rad_pull hq ne B le, ← Mor.seq_pull, ← v.tape.radT_evR p hq B hu le,
    Mor.seq_pull]
  exact Mor.pull_mono _ (v.actual_le (hu.trans le) ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt

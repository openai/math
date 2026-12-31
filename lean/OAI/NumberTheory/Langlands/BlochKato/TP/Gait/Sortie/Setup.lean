module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Battle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Speed
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.EntryDay

/-!
# Setup for the two-axis comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Scale Studio Wing Echo
open scoped Low

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {J : Type}

open Filter

variable (K I J) in
structure Setup where
  d : Desk K
  valid : d.Valid
  infinity : Place.infinite default ∈ d.S
  r : Radar K J
  stamps : r.S = d.S
  qp : ∀ t : Dial K I, t.OK → RowQP (t.span r)
  x : ℕ
  y : ℕ
  ne : x ≠ y
  l : Label K
  good : l.Valid
  h : ℕ

namespace Setup
variable (s : Setup K I J)

abbrev money : HB I := Desk.FlagCash I s.r s.l.e
abbrev span : HB I := hrate I (fun n => s.r.span n s.l.e)
abbrev track : Track K I := s.d.sortie I s.r s.x s.y s.l.e s.h

/-! ### Cut, comparison square, motion fee -/

abbrev edge := HS.const I s.l.e
abbrev cut : HD I K := seam s.x s.y s.edge

/-- Fee for movement at the low frequency. -/
abbrev fare : HD I K := s.track.fee s.r.S

/-- Budget taken off at infinity (depth plus fee). -/
abbrev depth : HB I := (s.h : HB I) + HB.natScale ^ 5

abbrev fort := s.d.Fort I s.r s.x s.y s.l.e
abbrev chute := s.d.Chute I s.r s.x s.y s.l.e s.h

/-- At the bottom we pay the fare, but also charge back a larger amount on all stamps. -/
def floor : HD I K :=
  s.d.base I + s.fare - mark s.x (HP.stamp s.d.S (HB.natScale ^ 8))

/-- On this side, only charge back at the finite stamps. -/
def wall : HD I K :=
  s.d.base I + s.fare - mark s.x (HP.stamp (window s.d.S) (HB.natScale ^ 8))

abbrev valley (i : ℕ) := s.d.Valley i (reach I)
abbrev hill (i : ℕ) := s.d.Hill I i
abbrev sky (i : ℕ) := s.d.Sky i (reach I)

end Setup

/-! ### Scales -/

abbrev N (I : Batch) : HB I := HB.natScale

section
variable (I)

lemma hot : Wing.Hot (N I) :=
  ⟨fun c => ((HB.draw_const c).le HB.draw_natScale).mpr
    ((tendsto_natCast_atTop_atTop.mono_left uf_le |>.eventually
      (eventually_ge_atTop c)).mono fun _ h _ => h)⟩

lemma warm (a : ℕ) : 0 ≤ N I ^ a := pow_nonneg (hot I).nn _

lemma large : N I ^ 30 ≤ reach I := by
  refine ((HB.draw_natScale.pow _).le (reach_draw I)).mpr
    (.of_forall fun n _ => ?_)
  exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ n) 30

lemma eight : N I ^ 8 ≤ reach I :=
  ((hot I).grow _ _ (by decide)).trans (large I)

end

namespace Setup
variable (s : Setup K I J)

lemma depth_nonneg : 0 ≤ s.depth :=
  add_nonneg (Nat.cast_nonneg _) (warm I 5)

lemma depth_le : s.depth ≤ N I ^ 8 :=
  calc
    _ ≤ 2 * N I ^ 5 := by
      rw [two_mul]
      refine add_le_add (le_trans ?_ ((hot I).poly 5 (by decide))) le_rfl
      simpa using (hot I).big s.h
    _ ≤ _ := (hot I).two _ _ (by decide)

/-! ### This low frequency -/

lemma dab : s.edge.Dab (HT.const I s.l.c) 0.06 (N I) :=
  (HS.Dab.const s.good.sash).grow ((hot I).big _)

lemma dial_ok : s.track.toDial.OK where
  ne := s.ne
  juiced := ⟨1, Eventually.of_forall fun n => ⟨by change n ≤ 10 * n; omega,
    by change n ≤ n ^ 1; simp⟩⟩
  draw := HB.draw_natScale
  edge := HS.draw_const _
  dab := ⟨_, s.dab.grow ((hot I).poly 2 (by decide))⟩

lemma span_draw : Draw s.span (s.track.span s.r) := by
  refine hrate_draw I (show QP' (fun n => s.r.span n s.l.e) from ?_)
  obtain ⟨c, hc, h⟩ := s.qp _ s.dial_ok
  refine QP.of_abs_le hc ?_
  ultra
  exact h.mono fun n hn => hn (I.first n)

lemma money_draw : Draw s.money (fun n _ => Desk.flagCash s.r s.l.e n) :=
  ((reach_draw I).add s.span_draw).add HB.draw_one

lemma money_span : s.span + 1 ≤ s.money :=
  add_le_add (le_add_of_nonneg_left (reach_nonneg I)) le_rfl

lemma money_least : reach I ≤ s.money := by
  have nn : 0 ≤ s.span :=
    (draw_zero.le s.span_draw).mpr (.of_forall fun _ _ => s.r.span_nonneg _ _)
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right nn) zero_le_one

lemma money_nonneg : 0 ≤ s.money :=
  (reach_nonneg I).trans s.money_least

end Setup

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie

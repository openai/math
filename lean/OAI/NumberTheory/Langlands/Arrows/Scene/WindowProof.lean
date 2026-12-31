module

public import OAI.NumberTheory.Langlands.Arrows.Scene.Windows
public import OAI.NumberTheory.Langlands.Arrows.Bridge

import OAI.NumberTheory.Langlands.Arrows.Scene.Display
import OAI.NumberTheory.Langlands.Arrows.Scene.LiftProof
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Windows from a display

Proof of `WindowTheorem` via `Bridge`. Shifts from
`Scene.Motion.liftWindow`.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Arrows.Scene.Display

open scoped Ac

variable {C : Ac.{0}} {S : Scene C} (P : S.Display)
variable (X : C) {a b c d : ℝ}

/-- Scalar band. -/
private abbrev band (S : Scene C) (X : C) (a b : ℝ) : S.Band X :=
  ⟨_, _, S.lo_le_hi (S.winSpan X a b), Span.bound (S.winSpan X a b)⟩

private abbrev r {a b} (u : Sb (P.win X a b)) : S.P X :=
  P.read (X := S.winSpan X a b) u

private theorem rinj : Function.Injective (P.r X (a := a) (b := b)) :=
  P.read_injective

private theorem rpush (h : a ≤ c) (k : b ≤ d) (u : Sb (P.win X a b)) :
    P.r X (((P.win X).ch a b c d).push u) = P.r X u ⊔ S.anchor X c :=
  P.read_push (band S X a b) (band S X c d) _ (S.base_winSpanCh X h k) u

private theorem rpull (h : a ≤ c) (k : b ≤ d) (u : Sb (P.win X c d)) :
    P.r X (((P.win X).ch a b c d).pull u) = P.r X u ⊓ S.anchor X (max a b) :=
  P.read_pull (band S X a b) (band S X c d) _ (S.base_winSpanCh X h k) u

private theorem rtop : P.r X (a := a) (b := b) ⊤ = S.anchor X (max a b) :=
  P.read_top _

private theorem rbot : P.r X (a := a) (b := b) ⊥ = S.anchor X a :=
  P.read_bot _

private theorem len (a b) :
    Langlands.len P.D (P.win X a b) = (max a b - a) * BT.mass (S.P X) := by
  refine (P.length (S.winSpan X a b)).trans ?_
  change rk (shift 0 _) - rk (shift 0 _) = _
  rw [rk_shift, rk_shift, add_sub_add_left_eq_sub, ← mul_sub, mul_comm]
  rfl

private theorem law : Win.Law (P.win X) (BT.mass (S.P X)) where
  len h := by rw [P.len, max_eq_right h]
  zero h := len_faithful _ _ (by rw [P.len, max_eq_left h, sub_self, zero_mul])
  cut {a b c} h k := by
    refine ⟨P.map_monic (band S X a b) (band S X a c) _ (S.base_winSpanCh X le_rfl k) rfl, ?_,
      P.map_epic (band S X a c) (band S X b c) _ (S.base_winSpanCh X h le_rfl) ?_⟩
    · rw [ExactA.iff_range, ← Mor.push_top, ← Mor.pull_bot]
      apply P.rinj X
      rw [P.rpush X le_rfl k, P.rpull X h le_rfl, P.rtop, P.rbot,
        max_eq_right h, max_eq_right (h.trans k),
        sup_eq_left.mpr (S.anchor_mono _ h), inf_eq_left.mpr (S.anchor_mono _ k)]
    · change S.anchor X (max a c) = S.anchor X (max b c)
      rw [max_eq_right (h.trans k), max_eq_right k]

private theorem sqTrans {D : Ac} [Abel D] {E F G Y Z : D} {i : Mor F E} {p : Mor F G}
    {j : Mor Z G} {q : Mor Z Y} (hi : i.Monic) (hp : p.Epic) (hj : j.Monic) (hq : q.Epic) :
    ∃ (U : D) (m : Mor U E) (e : Mor U Y), m.Monic ∧ e.Epic := by
  let B := p.pull j.range
  have r : (B.incl ≫ₐ p).range = j.range := by
    rw [Mor.range_seq, Sb.range_incl]
    exact hp.push_pull _
  obtain ⟨l, hl⟩ := hj.exists_lift _ r.le
  refine ⟨_, _, _, B.incl_monic.seq hi, Mor.Epic.seq (f := l) ?_ hq⟩
  rw [Mor.epic_iff_range, ← top_le_iff, ← hj.push_le_push, ← Mor.range_seq,
    hl, r, Mor.push_top]


private theorem denseWin (Y : P.D) :
    ∃ X a b, a ≤ b ∧ ∃ (Z : P.D) (i : Mor Z (P.win X a b)) (p : Mor Z Y),
      i.Monic ∧ p.Epic := by
  obtain ⟨M, _, _, _, hj, hq⟩ := P.dense Y
  let X := S.base M
  obtain ⟨a, b, ha, hb⟩ := Span.bound M
  let c := max a b
  have hac : a ≤ c := le_max_left ..
  refine ⟨X, a, c, hac, ?_⟩
  let z : S.Band X := ⟨S.lo M, S.hi M, S.lo_le_hi M, Span.bound M⟩
  let y : S.Band X :=
    ⟨S.anchor X a, z.hi, ha.trans z.le, _, _, le_rfl, hb⟩
  let x := band S X a c
  have k : y.hi ≤ x.hi :=
    hb.trans (S.anchor_mono X ((le_max_right ..).trans (le_max_right ..)))
  let f : Mor y.span x.span :=
    S.spanMor (aid X) (S.arrow.arr_id.mpr le_rfl) (S.arrow.arr_id.mpr k)
  let g : Mor y.span z.span :=
    S.spanMor (aid X) (S.arrow.arr_id.mpr ha) (S.arrow.arr_id.mpr le_rfl)
  exact sqTrans (P.map_monic y x f rfl rfl) (P.map_epic y z g rfl rfl) hj hq

private theorem rle {u v : Sb (P.win X a b)} :
    u ≤ v ↔ P.r X u ≤ P.r X v :=
  P.read_le.symm

private theorem rlow (u : Sb (P.win X a b)) :
    S.anchor X a ≤ P.r X u :=
  (P.read_mem u).1

private theorem sb (u : Sb (P.win X a b)) :
    (Langlands.len P.D).sb u = rk (P.r X u) - rk (S.anchor X a) :=
  P.len_sb u

private theorem anchorAdd (S : Scene C) (X : C) (a b : ℝ) :
    S.anchor X (a+b) = shift (S.anchor X a) b := (shift_shift ..).symm

private def clock
    (m : ∀ s {a b : ℝ}, Sb (P.win X a b) → Sb (P.win X (a+s) (b+s)))
    (e : ∀ s {a b : ℝ} (u : Sb (P.win X a b)), P.r X (m s u) = shift (P.r X u) s) :
    Win.Clock (P.win X) where
  move := m
  mono s {_ _ _ _} h := by rw [P.rle X, e, e]; exact shift_mono_left _ ((P.rle X).mp h)
  len_move s {_ _} u := by
    rw [P.sb, P.sb, e, anchorAdd, rk_shift, rk_shift, add_sub_add_right_eq_sub]
  move_push s {_ _ _ _} h k u := by
    apply P.rinj X
    rw [e, P.rpush X h k, P.rpush X (by gcongr) (by gcongr), e, anchorAdd, shift_sup]
  move_pull s {_ _ _ _} h k u := by
    apply P.rinj X
    rw [e, P.rpull X h k, P.rpull X (by gcongr) (by gcongr), e, max_add_add_right,
      anchorAdd, shift_inf]
  move_zero u := by
    apply P.rinj X
    rw [e, P.rpush X (by simp) (by simp), shift_zero, anchorAdd, shift_zero,
      sup_eq_left.mpr (P.rlow X u)]
  move_add s t {a b} u := by
    apply P.rinj X
    rw [P.rpush X (by rw [add_assoc]) (by rw [add_assoc]), e, e, e, shift_shift, anchorAdd,
      sup_eq_left.mpr (shift_mono_left _ (P.rlow X u))]
  advance s h {_ _} u := by
    rw [P.rle, P.rpush X (by simpa) (by simpa), e, anchorAdd]
    exact sup_le (le_shift _ h) (shift_mono_left _ (P.rlow X u))

private theorem realizeWindows [Bridge] (S : Scene C) : Nonempty S.Windows := by
  obtain ⟨P⟩ := S.hasDisplay
  choose l hl using P.hasLens
  change ∀ a b X (u : Sb (P.win X a b)),
    (l a b).read (X := X) u = P.r X u at hl
  have ex (s : ℝ) : ∃ (H : AF P.D P.D)
      (i : AI (P.win.seq (Win.map H)) (P.win.seq (Win.shift _ s))), H.Scales 1 ∧
      ∀ X {a b} (u : Sb (P.win X a b)),
        P.r X (((i.app X).hom.seg a b).push (H.sub u)) = shift (P.r X u) s := by
    obtain ⟨H, i, sc, h⟩ :=
      Motion.liftWindow (.id S) s (· + s) (fun _ _ k => add_le_add k le_rfl) (fun _ => rfl) P P
    exact ⟨H, i, sc, fun X {_ _} => h X _ _⟩
  choose H i sc m using ex
  refine ⟨{
    D := P.D
    win := P.win
    lens := l
    dense := P.denseWin
    law := P.law
    range_read := fun a b X => ?_
    read_push := fun h k u => ?_
    read_pull := fun h k u => ?_
    clock X := P.clock X _ (fun s => m s X)
    read_move := ?_
    shift := H
    shift_exact s := (sc s).exact
    len_shift s X := ((sc s).len_mul X).trans (one_mul _)
    iso := i
    move_eq := by intros; rfl
    backed := ⟨P, l, hl, rfl⟩
  }⟩
  · rw [funext (hl a b X)]
    exact P.range_read (S.winSpan X a b)
  · rw [hl, hl]
    exact P.rpush _ h k u
  · rw [hl, hl]
    exact P.rpull _ h k u
  · intro X s a b u
    rw [hl, hl]
    exact m s X u

end OAI.NumberTheory.Langlands.Arrows.Scene.Display

namespace OAI.NumberTheory.Langlands.Arrows.Scene

theorem windowProof [Bridge] : WindowTheorem where
  realize := Display.realizeWindows

end OAI.NumberTheory.Langlands.Arrows.Scene

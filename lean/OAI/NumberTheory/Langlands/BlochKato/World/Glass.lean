module

import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree

public import OAI.NumberTheory.Langlands.BlochKato.World.Mirror
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Read
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Window

import OAI.NumberTheory.Langlands.CopiesCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-!
# Comparison along evaluated rays through Mega

Specialization may fail to preserve joins and meets. We need only
the two-cut defect: length at a chosen evaluation of
sp(X) modulo sp(Y). If this agrees with the primal quantity in
reverse order, up to scale, then short-window readings give the mirror;
if for all evaluations we obtain aggregate inclusions too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

open Spines Arith

attribute [local instance] World.good

abbrev portPlace (p : Nat.Primes) := W.mega.m.place (E.prime p)

/-- Output on short or long windows in Mega. -/
abbrev spill (p : Nat.Primes) (P : Pack) (a b) (x) :=
  (W.spec p).sp a b W.mega.hub (W.mega.repCut (W.launch P x))

def Glass (p : Nat.Primes) (e : B.P.Eval p) (u : (W.portPlace p).Eval) : Prop :=
  ∀ (P : Pack) (a b), a ≤ b → ∃ C : ℝ, ∀ x y,
    u.gap (W.spill p P a b x) (W.spill p P a b y) =
      C * e.gap (W.spot p P (-b) (-a) y) (W.spot p P (-b) (-a) x)

private lemma copies_mono {S : PP Mat} (K : Finset Key) :
    Monotone (Cut.copies (S := S) K) :=
  fun _ _ le => sup_eq_right.mp (by rw [← Cut.copies_sup,sup_of_le_right le])

lemma launch_anti (P : Pack) : Antitone (W.launch P) :=
  fun _ _ le => W.mega.putCut_mono _ ((W.tap P).cut_mono (r.cut_le_cut.mpr le))

lemma spill_anti (p : Nat.Primes) (P : Pack) (a b) : Antitone (W.spill p P a b) :=
  fun _ _ le => (W.spec p).sp_mono a b _ (W.mega.repCut_mono (W.launch_anti P le))

variable {W} {p : Nat.Primes} {e : B.P.Eval p} {u : (W.portPlace p).Eval}
    {U : Space} {c : Glint W.mega.space U}

namespace Glass

variable [EvalRank] (g : W.Glass p e u) (rc : Reads (W.spec p) u c)
include g rc

private lemma transfer (P : Pack) {x y z} (le : z ≤ y) {δ : ℝ} (pos : 0 < δ)
    (gap : ∀ a b, a ≤ b → b - a ≤ δ →
      e.gap (W.spot p P a b y) (W.spot p P a b x) =
      e.gap (W.spot p P a b y) (W.spot p P a b z)) :
    (c.cut (W.printRF P x) ⊔ c.cut (W.printRF P y)).rk =
      (c.cut (W.printRF P z)).rk := by
  rw [printRF,printRF,printRF,Obs.cut_copies,Obs.cut_copies,Obs.cut_copies,← Cut.copies_sup,
    Cut.rk_copies,Cut.rk_copies,c.length]
  congr 1
  refine rc.binary _ _ pos fun h hh lt => ?_
  let t := W.spill p P (-h) 0
  obtain ⟨D,f⟩ := g P (-h) 0 (neg_nonpos.mpr hh)
  have eq : u.gap (t x) (t y) = u.gap (t z) (t y) := by
    rw [f,f,gap _ _ (by linarith) (by linarith)]
  have loc := (W.portPlace p).isLocal_reduce (-h) 0 W.mega.hub.obj
  rw [u.gap_eq loc,u.gap_eq loc,sup_of_le_left (W.spill_anti _ _ _ _ le)] at eq
  change u.len (t x ⊔ t y).obj = _
  rw [sub_left_inj.mp eq]
  unfold spill
  rw [u.len_sp,W.full.rank_repCut]
  simp [Arith.width,hh]

lemma mirror : W.Mirror p e c where
  le P {x y δ} pos gap := by
    rw [← sup_eq_right]
    symm
    refine Cut.eq_of_le_of_rk_ge le_sup_right (g.transfer rc P le_rfl pos ?_).le
    intro a b h s
    rw [gap a b h s,e.gap_of_le le_rfl]
  sup P {x y z} lx ly eq := by
    symm
    refine Cut.eq_of_le_of_rk_ge (sup_le
      (c.cut_mono (copies_mono _ (W.launch_anti _ lx)))
      (c.cut_mono (copies_mono _ (W.launch_anti _ ly))))
      (g.transfer rc P ly zero_lt_one ?_).ge
    intro a b _ _
    rw [eq,Place.Eval.gap,Place.Eval.gap,inf_comm (W.spot p P a b _) _,inf_left_comm _ _ _,inf_idem]

end Glass

variable (W)

/-- Glasses cover both evaluation spaces (no uniqueness required). -/
structure GlassCover (p : Nat.Primes) : Prop where
  front (e : B.P.Eval p) : ∃ u, W.Glass p e u
  back (u : (W.portPlace p).Eval) : ∃ e, W.Glass p e u

variable {W}
open _root_.MeasureTheory

lemma GlassCover.turn (g : W.GlassCover p) (P : Pack) {a b} (hab : a ≤ b) {x y}
    (le : W.spot p P (-b) (-a) x ≤ W.spot p P (-b) (-a) y) :
    (W.mega.window (W.spec p) a b).cut (W.printRF P y) ≤
      (W.mega.window (W.spec p) a b).cut (W.printRF P x) := by
  let w := W.mega.window (W.spec p) a b
  let v := W.portPlace p
  let X := w.sp (W.launch P y)
  let Y := w.sp (W.launch P x)
  rw [printRF,printRF,Obs.cut_copies,Obs.cut_copies]
  refine copies_mono _ (show X ≤ Y from inf_eq_left.mp ?_)
  by_contra ne
  have lt := w.dst.strict (lt_of_le_of_ne inf_le_left ne)
  let S := W.spill p P a b y
  let T := W.spill p P a b x
  change v.len (S ⊓ T).obj < v.len S.obj at lt
  have loc := v.isLocal_reduce a b W.mega.hub.obj
  refine lt.ne ?_
  rw [← v.integral_len (loc.of_monic (S ⊓ T).incl_monic),
    ← v.integral_len (loc.of_monic S.incl_monic)]
  apply integral_congr_ae
  filter_upwards with u
  symm
  rw [← sub_eq_zero]
  obtain ⟨e,he⟩ := g.back u
  obtain ⟨_,f⟩ := he P a b hab
  change u.gap S T = 0
  rw [f,e.gap_of_le le,mul_zero]

lemma Aligned.aperture [LengthComplete B.R.G] (h : W.Aligned)
    (g : W.GlassCover p) (P : Pack) {d} (hd : 0 < d) (hw : d ≤ P.size) :
    ∀ᶠ t : Strip (C.G k) in rightProbe, ∀ a b, a ≤ b → b - a ≤ d →
      (W.mega.window (W.spec p) a b).cut (Spines.light W.stage.slots 0 P t.profile) ≤
        (W.mega.window (W.spec p) a b).cut (W.radix p P d) := by
  filter_upwards [h.probe p P hd hw] with t fit
  intro a b hab len
  rw [h.light]
  exact g.turn P hab (fit _ _ (by linarith) (by linarith))

end OAI.NumberTheory.Langlands.BlochKato.World

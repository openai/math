module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.LiftSlot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction

/-!
# Exact passage from slots to panels

`Shown` records the point in the unbounded lattice representing
a cut in a `[-d,0]`-translate of a slot at finite width.
Once given all evaluations, the representation will be faithful.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track

open Filter RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}
variable (r : Track l h e)
variable {B C : Box L} {u w a b d s : ℝ}

def Shown (k : Balloon t p) (dt : b-a = d) (x : t.SlotCut p B w a b) (X : r.S) : Prop :=
  Sky.Stamp d (fun n => (t.evR p B (r.w n) (-d) 0).pull (k.up dt (r.w n) x)) X

lemma epic (B) (d) :
    ∀ᶠ n in far, (t.evR p B (r.w n) (-d) 0).Epic := by
  filter_upwards [r.late (B.age * logPrime p)] with n hn
  exact r.val.tape.evR_epic r.val.mem hn _ _

namespace Shown

variable {r} {k : Balloon t p} {dt : b-a = d}
variable {x y : t.SlotCut p B w a b} {X Y : r.S}
variable (hx : r.Shown k dt x X) (hy : r.Shown k dt y Y)
include hx

lemma stamp :
    Sky.Stamp d (fun n => (t.evR p B (r.w n) (-d) 0).pull (k.up dt (r.w n) x)) X := hx

include hy

lemma sup : r.Shown k dt (x ⊓ y) (X ⊔ Y) := by
  apply (hx.stamp.sup hy.stamp).cong
  filter_upwards [r.late w] with n wn
  rw [k.up_inf dt wn,Mor.pull_inf]

lemma inf : r.Shown k dt (x ⊔ y) (X ⊓ Y) := by
  apply (hx.stamp.inf hy.stamp).cong
  filter_upwards [r.epic B d] with n hn
  rw [k.up_sup,hn.pull_sup]

lemma gap : e.gap y x = gap X Y := by
  symm
  refine tendsto_nhds_unique (hx.stamp.gap hy.stamp) (tendsto_const_nhds.congr' ?_)
  filter_upwards [r.epic B d,r.late w] with n epi wn
  symm
  rw [← e.gap_gc (Place.isLocal_reduce ..) (Place.isLocal_reduce ..),
    epi.push_pull,k.gap dt wn]

lemma of_le (le : X ≤ Y) : e.gap y x = 0 := by
  rw [hx.gap hy, gap_eq, sup_eq_right.mpr le, sub_self]

end Shown

variable (k : Balloon t p) (dt : b-a = d)

lemma shown_top : r.Shown k dt (⊤ : t.SlotCut p B w a b) ⊥ := by
  apply Sky.stamp_bot.cong
  filter_upwards [r.late w] with n wn
  rw [k.up_top dt wn,Mor.pull_top]

variable [LengthComplete R.G] [EvalRank]

lemma shown_bot :
    r.Shown k dt (⊥ : t.SlotCut p B w a b) (r.panel d B.profile) := by
  apply (r.panel_profile d B).cong
  exact Eventually.of_forall fun n => by rw [k.up_bot,Mor.pull_bot]

lemma shown_res (bc : C ≤ B) :
    r.Shown k dt (t.resR p B C w a b).ker (r.panel d C.profile) := by
  apply (r.panel_profile d C).cong
  filter_upwards [r.late w,r.late 0] with n wn hz
  rw [← Mor.pull_bot,k.up_res dt wn bc,k.up_bot,← Mor.seq_pull,
    k.ht.ev_resR p bc hz, Mor.pull_bot]

lemma shown_ker (le : u ≤ w) (s0 : 0 ≤ s) (st : w-u = s * logPrime p) :
    (r.down s).Shown k dt (t.radSR p p B u w a b).ker (r.jump s (r.panel d B.profile)) := by
  apply ((r.panel_profile d B).pull (r.rad s)).cong
  filter_upwards [(r.down s).late u,(r.down s).late 0] with n un hz
  have dif : w-u = r.w n - (r.down s).w n := by simp [down,st]
  rw [k.up_ker dt le un dif,← Mor.pull_bot,← Mor.seq_pull,
    ← k.ht.radT_evR p k.hp B hz (r.down_le s0 n),Mor.seq_pull,Mor.pull_bot]
  rfl

lemma shown_range (le : u ≤ w) (s0 : 0 ≤ s) (st : w-u = s * logPrime p) (d0 : 0 ≤ d) :
    r.Shown k dt (t.radSR p p B u w a b).range (r.cam s d ⊓ r.panel d B.profile) := by
  apply ((r.stamp_cam s0 d0).inf (r.panel_profile d B)).cong
  filter_upwards [(r.down s).late u,(r.down s).late 0,(r.down s).epic B d] with n un hz epi
  have dif : w-u = r.w n - (r.down s).w n := by simp [down,st]
  have top := (Mor.push_top _).trans epi.range
  rw [k.up_range dt le un dif,← Mor.push_top,← top,← Mor.seq_push,
    ← k.ht.radT_evR p k.hp B hz (r.down_le s0 n),Mor.seq_push,Mor.pull_push,Mor.push_top]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track

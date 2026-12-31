module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Slice of passage laws needed for spindle transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

/-- Laws used around aggregation and spindle limit. -/
structure Ferry (p : Passage U R S) : Prop where
  ui {X : ∀ i, (R i).Bundle} : (∀ᶠ i in U.f, (X i).Neutral) → (∃ M, ∀ᶠ i in U.f, (X i).rank ≤ M) → UI U X
  neutral {X A} (b : Bridge p X A) : (∀ᶠ i in U.f, (X i).Neutral) → A.Neutral

  uniq {X A} {b : Bridge p X A} {c u v} : b.Cut c u → b.Cut c v → u = v
  rank {X A} {b : Bridge p X A} {c u} :
    b.Cut c u → Tendsto (fun i => rk (c i)) U.f (𝓝 (rk u))
  congr {X A} {b : Bridge p X A} {c u} {d : ∀ i, (X i).Cut} :
    b.Cut c u → Tendsto (fun i => dist (c i) (d i)) U.f (𝓝 0) → b.Cut d u

  top {X A} (b : Bridge p X A) : b.Cut (fun _ => ⊤) ⊤
  bot {X A} (b : Bridge p X A) : b.Cut (fun _ => ⊥) ⊥
  inf {X A} {b : Bridge p X A} {c d u v} :
    b.Cut c u → b.Cut d v → b.Cut (fun i => c i ⊓ d i) (u ⊓ v)
  sup {X A} {b : Bridge p X A} {c d u v} :
    b.Cut c u → b.Cut d v → b.Cut (fun i => c i ⊔ d i) (u ⊔ v)
  lower {X A} (b : Bridge p X A) {c : ∀ i, (X i).Cut} {r : ℝ} :
    (∀ᶠ i in U.f, (r : EReal) ≤ (X i).d (c i)) → ∃ u, b.Cut c u ∧ (r : EReal) ≤ A.d u

  aid {X A} (b : Bridge p X A) : b.mor b (fun _ => aid _) = aid _
  seq {X Y Z A B C} (b : Bridge p X A) (e : Bridge p Y B) (k : Bridge p Z C) (f g) :
    b.mor k (fun i => f i ≫ₐ g i) = b.mor e f ≫ₐ e.mor k g
  sub {X Y A B} (b : Bridge p X A) (e : Bridge p Y B) (f g) :
    b.mor e (fun i => f i - g i) = b.mor e f - b.mor e g

  push {X Y A B} {b : Bridge p X A} (e : Bridge p Y B) (f) {c u} :
    b.Cut c u → e.Cut
      (fun i => ((X i).map (Y i) (f i)).push (c i))
      ((A.map B (b.mor e f)).push u)
  pull {X Y A B} (b : Bridge p X A) {e : Bridge p Y B} (f) {d v} :
    e.Cut d v → b.Cut
      (fun i => ((X i).map (Y i) (f i)).pull (d i))
      ((A.map B (b.mor e f)).pull v)

namespace Ferry

variable {X Y Z : ∀ i, (R i).Bundle} {A B C : S.Bundle}
variable {p : Passage U R S} (w : Ferry p)
include w

theorem of_eventuallyEq {b : Bridge p X A} {c d u}
    (hc : b.Cut c u) (he : ∀ᶠ i in U.f, c i = d i) : b.Cut d u :=
  w.congr hc (tendsto_const_nhds.congr' (he.mono fun i h => by simp only [h, dist_self]))

theorem le {b : Bridge p X A} {c d u v}
    (hc : b.Cut c u) (hd : b.Cut d v) (hle : ∀ᶠ i in U.f, c i ≤ d i) : u ≤ v :=
  inf_eq_left.mp (w.uniq (w.of_eventuallyEq (w.inf hc hd) (hle.mono fun _ => inf_eq_left.mpr)) hc)

theorem ker (b : Bridge p X A) (e : Bridge p Y B) (f) :
    b.Cut
      (fun i => ((X i).map (Y i) (f i)).ker)
      (A.map B (b.mor e f)).ker := by
  simpa only [Mor.pull_bot] using w.pull b f (w.bot e)

theorem eq_mor {b : Bridge p X A} (e : Bridge p Y B) {c f g}
    (hc : b.Cut c ⊤)
    (h : ∀ᶠ i in U.f, c i ≤ ((X i).map (Y i) (f i - g i)).ker) :
    b.mor e f = b.mor e g := by
  rw [← sub_eq_zero, ← w.sub, ← Bundle.map_eq_zero]
  have hh := w.le hc (w.ker b e _) h
  exact (Mor.aid_seq _).symm.trans (Mor.range_le_ker_iff.mp (le_top.trans hh))

end Ferry

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

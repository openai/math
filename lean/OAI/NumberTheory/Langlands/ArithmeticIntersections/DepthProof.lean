module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track.SlotLoss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked

/-!
# Exactness

Loss lower bounds saturate the ordinary degree bound. Hence they are
equalities at every evaluation. This finishes the slot depth calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith _root_.MeasureTheory Filter RowGeometry

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {p : Nat.Primes}

namespace Arith.Place

variable {v : R.Place} {X : R.C}

lemma average_one (wt : v.weight = 1) (hx : v.IsLocal X) :
    ∫ e : v.Eval, e.len X ∂v.law = R.deg X := by
  rw [v.integral_len hx,← v.weight_mul_len,wt,one_mul]

lemma len_lower_exact (wt : v.weight = 1) (hx : v.IsLocal X) {c : ℝ}
    (lb : ∀ e : v.Eval, c ≤ e.len X) (ub : R.deg X ≤ c) :
    R.deg X = c ∧ ∀ e : v.Eval, e.len X = c := by
  have h : (∫ e : v.Eval, e.len X - c ∂v.law) = R.deg X - c := by
    rw [integral_sub (v.integrable_len _) (integrable_const _),average_one wt hx]
    simp
  have nn : 0 ≤ fun e : v.Eval => e.len X - c := fun e => sub_nonneg.mpr (lb e)
  have eq := le_antisymm ub (sub_nonneg.mp (h ▸ integral_nonneg nn))
  rw [eq,sub_self] at h
  have ae := (integral_eq_zero_iff_of_nonneg nn
    ((v.integrable_len X).sub (integrable_const c))).mp h
  have fn := (Continuous.ae_eq_iff_eq v.law
    ((Eval.continuous_len v X).sub continuous_const) continuous_const).mp ae
  exact ⟨eq,fun e => sub_eq_zero.mp (congrFun fn e)⟩

lemma le_window_one (wt : v.weight = 1) {a b : ℝ} {x y : Sb (v.reduce a b X)}
    (test : ∀ e : v.Eval, e.gap x y = 0) : x ≤ y := by
  have hx := v.isLocal_reduce a b X
  rw [← gap_nonpos,gap_eq,rk_sb,rk_sb,
    ← average_one wt (hx.of_monic (x ⊔ y).incl_monic),
    ← average_one wt (hx.of_monic y.incl_monic)]
  rw [show (fun e : v.Eval => e.len (x ⊔ y).obj) = fun e => e.len y.obj from funext fun e =>
    sub_eq_zero.mp ((e.gap_eq hx x y).symm.trans (test e)), sub_self]

end Arith.Place

namespace Tape

namespace Label

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {h : P.Eval p → G}

def ValidAt.testTrack (v : l.ValidAt p h) (e) : Track l h e where
  w n := n
  tends := tendsto_natCast_atTop_atTop.mono_left far_le
  val := v

end Label

namespace Valid

def scalarTrack (ht : t.Valid) (hp : p ∈ t.uses) (e : P.Eval p) :=
  (ht.trivial_at Unit hp (fun _ => ())).testTrack e

variable [LengthComplete R.G] [EvalRank]
variable (ht : t.Valid) (hp : p ∈ t.uses) {u w a b : ℝ}
include ht hp

lemma depth_at (B : Box L) (le : u ≤ w) (dep : B.upperDepth p (w-u) ≤ b-a) :
    (P.place p).kerDeg a b (t.radS p B u w) = (t.S B w).deg - (t.S B u).deg ∧
    ∀ e : (P.place p).Eval,
      e.len (t.radSR p p B u w a b).ker.obj = t.mult * B.moment * (w-u) := by
  have d := ((ht.runsAt_deg B).diff w u).trans (mul_comm ..)
  rw [d]
  exact Place.len_lower_exact (ht.places.weight hp)
    (((P.place p).isLocal_reduce a b _).of_monic (t.radSR p p B u w a b).ker.incl_monic)
    (fun e => (ht.scalarTrack hp e).ker_lower B le dep)
    (((P.place p).kerDeg_le (ht.sharp B hp le).generic a b).trans_eq d)

end Valid
end Tape

theorem tapeDepthProof [EvalRank] : HaveTapeDepth := by
  constructor
  intro R _ P L t ht
  refine ⟨?_,?_,?_⟩
  · intro p hp B u w le
    exact (ht.depth_at hp B le (a := 0) (sub_zero _).ge).1
  · intro p hp e B u w le a b dep
    exact (ht.depth_at hp B le dep).2 e
  · intro p hp B u w le s step a b win δ dep f
    have wt := ht.places.weight hp
    have h (e : P.Eval p) := (ht.scalarTrack hp e).age_gap B le step win dep
    exact ⟨Place.le_window_one wt fun e => (h e).1,
      Place.le_window_one wt fun e => (h e).2.1,
      Place.le_window_one wt fun e => (h e).2.2.1,
      Place.le_window_one wt fun e => (h e).2.2.2⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections

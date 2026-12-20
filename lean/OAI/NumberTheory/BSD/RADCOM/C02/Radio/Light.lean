module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Query

/-!
# Light blends on mixed comparisons

Each light lane is usable on the right. In particular it is uniformly close to an origin
lane in the strong sense of mutual center convertibility with a cost bound.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.CT

open Stamp OAI.NumberTheory.HeckeWeil.G OAI.NumberTheory.HeckeWeil.T Filter
open scoped Classical

variable {K R : Type} [Field K]

private lemma center_wire [Finite R] : (Gen.wire K R 0).Centered := by
  rintro p ⟨a, b, h⟩
  left
  by_contra h'
  exact h fun e => (h' e).elim

namespace Spin

variable {A : frame} {L : Type} [Field L]

lemma centered_lane (x : Spin A L) (f : L →+* K) (i) : (x.lane f i).Centered := by
  rintro p ⟨a, b, h⟩
  left
  by_contra h'
  exact h fun e => (h' e).elim

variable {x : Spin A L}

lemma map_inv (hx : x.Valid) (f : L →+* K) (y) [DecidableEq (A y)] :
    (x.mat y).map f * (x.inv y).map f = 1 :=
  (hx.map f).mi _

lemma lane_ne (hx : x.Valid) (f : L →+* K) (i) : (x.lane f i).T ≠ 0 := by
  intro h
  change (x.mat i.toY).map f = 0 at h
  simpa [h] using map_inv hx f i.toY


lemma close_lane (hx : x.Valid) (f : L →+* K) (i : Coord) (C : Tariff K) (b c : ℝ)
    (hs : ∀ j, |x.score i.toY j| ≤ b)
    (h : ∀ j k,
      C.scalar (f (x.mat i.toY j k)) ≤ ↑(c-b) ∧ C.scalar (f (x.inv i.toY j k)) ≤ ↑(c-b)) :
    Gen.Close C (x.lane f i) (Gen.wire K _ 0) c := by
  constructor
  · refine ⟨x.centered_lane .., center_wire,
      ((x.inv i.toY).map f).transpose, ⟨fun y z => ?_, fun r y => ?_⟩⟩
    · refine (h z y).2.trans (WithBot.coe_le_coe.mpr ?_)
      change c-b ≤ c-0+x.score i.toY z
      linarith [(abs_le.mp (hs z)).1]
    · change A i.toY at r y
      change ∑ᶠ z : A i.toY, ((x.inv i.toY).map f) z y * ((x.mat i.toY).map f) r z = (1 : Matrix _ _ K) r y
      rw [finsum_eq_sum_of_fintype, ← map_inv hx f i.toY, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · refine ⟨center_wire, x.centered_lane ..,
      ((x.mat i.toY).map f).transpose, ⟨fun y z => ?_, fun r y => ?_⟩⟩
    · refine (h z y).1.trans (WithBot.coe_le_coe.mpr ?_)
      change c-b ≤ c-x.score i.toY y+0
      linarith [(abs_le.mp (hs y)).2]
    · simp [lane, Gen.wire, finsum_eq_sum_of_fintype, Matrix.one_apply]


lemma Light.close {y : Blend A} (hy : y.Light) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ {Z : Type} [Field Z] [CharZero Z] (S : Setup Z Coord),
      SeqClose S (y.lane (Rat.castHom Z)) (origin Z _) b := by
  obtain ⟨b, hb⟩ := hy.bound
  obtain ⟨s, hs⟩ := hy.entries
  refine ⟨max b 0, le_max_right .., ?_⟩
  intro Z _ _ S c hc
  filter_upwards [eventually_all.mpr (fun q : (s : Finset ℚ) =>
    S.rat q _ (sub_pos.mpr ((le_max_left _ _).trans_lt hc)))] with i hi
  exact close_lane hy.toValid _ _ _ b c (hb i.toY)
    (fun j k => ⟨hi ⟨_, (hs i.toY j k).1⟩, hi ⟨_, (hs i.toY j k).2⟩⟩)

end Spin

variable {P τ : Type} {w : ℕ → P → World Coord} {D : Decor τ} {G : Grammar w}

lemma Query.ride_valid (q : Query G D) :
    ∃ b, 0 ≤ b ∧ ∀ i v, (q.ride i v).Valid (w i v).setup b := by
  obtain ⟨b, hb, h⟩ := q.light.close
  exact ⟨b, hb, fun i v => ⟨q.valid.caged i v, q.valid.live i v, h _⟩⟩

end OAI.NumberTheory.BSD.RADCOM.CT

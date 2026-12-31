module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Fuse
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Pulse
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import Mathlib.Tactic.LinearCombination

/-!
# Activating a band

At rate parameter t, thin the threshold law by the factor K t / T.
Off means a null activation (all cuts bottom). The pulses use our
spark readings as expected credits, and model increments simultaneously
realize both axes, for each draw.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open FinLaw

/-- Draw from p with probability r; otherwise the null threshold z. -/
def thin {α : Type*} (p : FinLaw α) (z : α) (r : ℝ) : FinLaw α :=
  if h : r ∈ Set.Icc 0 1 then
    let c := ofFintype (fun i : Bool => if i then r else 1-r)
      (by rintro (_|_); exact sub_nonneg.mpr h.2; exact h.1)
      (by simp)
    c.bind fun i => if i then p else single z
  else p

lemma expect_thin {α : Type*} (p : FinLaw α) (z : α) {r} (h : r ∈ Set.Icc 0 1) (f) :
    (thin p z r).expect f = r * p.expect f + (1-r) * f z := by
  rw [thin, dite_eq_left h]
  simp [expect_bind, expect_univ]

namespace Increment
variable {X : Type*} [PseudoMetricSpace X]

open Classical in
def tryLip (f : X → ℝ) (b : ℝ) : Increment X :=
  if h : 0 ≤ b ∧ ∀ x y, f x - f y ≤ b * dist x y then ⟨f, b, h.1, h.2⟩
  else ⟨0, 0, le_rfl, by simp⟩

end Increment

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)

variable {ι : Type}

def bits (f : ι → Score2 F.Generic) (r : ℝ) := fun i => (f i).ge r

def rate (s : Scale) (t : ℝ) (b : Band B) := t * s 2 / b.T

def idle (s : Scale) := s 2 + 1

def lottery (s : Scale) (t : ℝ) (b : Band B) (X : Score2 F.Generic) :=
  thin (survey (s 2) X.toScore) (idle s) (rate s t b)

open Classical in
def bump (b : Band B) (v : b.Cell → F.Generic) (i : Bool) : Increment (Score2 F.Generic) :=
  Increment.tryLip (D.boost b v i) (if ∀ c, v c = ⊥ then 0 else B.D.deg b.D i)

def spray (s : Scale) (t : ℝ) (b : Band B) (X : Score2 F.Generic)
    (f : b.Cell → Score2 F.Generic) : Pulse (Score2 F.Generic) where
  sample := lottery s t b X
  main r := D.bump b (bits f r) b.i
  spill r := D.bump b (bits f r) (!b.i)

def gleam (b : Band B) (Y : Score2 F.Generic) (f : b.Cell → Score2 F.Generic) :=
  b.p.expect fun c => D.matchlit b.i (b.d c) Y (f c)

structure Port (s : Scale) (t : ℝ) (b : Band B) (i : Bool)
    (X : Score2 F.Generic) (f : b.Cell → Score2 F.Generic) : Prop extends
    b.Hot s i, D.Shower s X f where
  lo : 0 ≤ t
  hi : t ≤ 1

variable {D} {s : Scale} {b : Band B} {i : Bool} {t : ℝ}
  {X : Score2 F.Generic} {f : b.Cell → Score2 F.Generic}

lemma Shower.idle {f : ι → Score2 F.Generic} (h : D.Shower s X f) (c) : bits f (idle s) c = ⊥ :=
  (h.brief c).range.ge_eq_bot (lt_add_one _)

lemma Port.dose (p : D.Port s t b i X f) : rate s t b ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg (mul_nonneg p.lo (s.nn _)) p.pos.le, (div_le_one p.pos).mpr ?_⟩
  exact (mul_le_of_le_one_left (s.nn _) p.hi).trans (s.mono.trans p.large)

lemma Port.thin (p : D.Port s t b i X f) (u : ℝ → ℝ) (hu : u (idle s) = 0) :
    (lottery s t b X).expect u = rate s t b * (survey (s 2) X.toScore).expect u := by
  rw [lottery, expect_thin _ _ p.dose, hu, mul_zero, add_zero]

variable [F.Sound] [ChargeAPI] [Scope.SunAPI]

lemma boost_bot (D : Deck F) {v : b.Cell → F.Generic} (h : ∀ c, v c = ⊥) (i Y) :
    D.boost b v i Y = 0 := by simp [boost, h, spark, D.tint_bot, Score2.pairing_eq, Score.pair_ind_bot]

lemma matchlit_eq (D : Deck F) (i d Y) {p : FinLaw ℝ} {K} (h : Samples p K X.toScore) :
    D.matchlit i d Y X = K * p.expect (fun r => D.spark i d Y (X.ge r)) := by
  have h' : Samples p K (D.view i d X).toScore := h.push _ (D.view_ge i d X)
  rw [matchlit, Score2.pairing_eq, h'.pair_right (D.view ..).l2.l1]
  simp only [D.view_ge, spark, Score2.pairing_eq, Score2.toScore_ind]

lemma Port.signal_full (p : D.Port s t b i X f) (Y) :
    b.T * D.gleam b Y f =
      s 2 * (survey (s 2) X.toScore).expect (fun r => D.boost b (bits f r) b.i Y) := by
  rw [gleam, p.expectation]
  simp_rw [D.matchlit_eq _ _ _ (p.samples _), boost, bits]
  rw [expect_sum _ _ (fun c r => B.D.deg (b.d c) b.i * D.spark b.i (b.d c) Y ((f c).ge r)),
    Finset.mul_sum]
  simp only [expect_const_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

variable (D) [Scope.RoomAPI]

lemma bump_ok (g : b.Good) (v : b.Cell → F.Generic) (i) :
    let r := D.bump b v i
    (∀ Y, r Y = D.boost b v i Y) ∧ r.bound ≤ B.D.deg b.D i ∧
      ((∀ c, v c = ⊥) → r.bound = 0) := by
  rw [bump]
  split
  · rename_i h
    rw [Increment.tryLip, dite_eq_left (show 0 ≤ (0:ℝ) ∧ _ from ⟨le_rfl, by simp [D.boost_bot h]⟩)]
    exact ⟨fun _ => rfl, g.degD i, fun _ => rfl⟩
  · rename_i h
    have lip (Y Z) : D.boost b v i Y - D.boost b v i Z ≤ B.D.deg b.D i * dist Y Z := by
      rw [boost, boost, ← Finset.sum_sub_distrib, ← b.sum_deg, Finset.sum_mul]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (D.spark_lip ..) (g.deg c i)
    rw [Increment.tryLip, dite_eq_left (And.intro (g.degD _) lip)]
    exact ⟨fun _ => rfl, le_rfl, fun v => False.elim (h v)⟩

variable {D}
namespace Port
variable (p : D.Port s t b i X f)
include p

lemma main (r Y) :
    (D.spray s t b X f).main r Y = D.boost b (bits f r) i Y := by
  rw [← p.side]
  exact (D.bump_ok p.toGood _ _).1 _

lemma spill (r Y) :
    (D.spray s t b X f).spill r Y = D.boost b (bits f r) (!i) Y := by
  rw [← p.side]
  exact (D.bump_ok p.toGood _ _).1 _

lemma signal (Y) : (D.spray s t b X f).signal Y = t * D.gleam b Y f := by
  rw [Pulse.signal]
  simp_rw [p.main]
  rw [← p.side]
  change (lottery ..).expect _ = _
  rw [p.thin _ (D.boost_bot p.idle ..), rate, div_mul_eq_mul_div, mul_assoc, ← p.signal_full]
  rw [mul_left_comm, mul_div_cancel_left₀ _ p.pos.ne']

lemma fused (h : D.Valid) (r) : D.Fused b (bits f r) :=
  h.fused p.toGood (p.coals r)

lemma test (h : D.Valid) :
    (D.spray s t b X f).Test (D.g F.free i) (t * s 2) (s (-1000)) where
  zero r := by simp [p.main, boost, D.spark_zero]
  zero_spill r := by simp [p.spill, boost, D.spark_zero]
  cost := by
    change (lottery s t b X).expect (fun r => (D.bump b (bits f r) b.i).bound) ≤ _
    rw [p.thin _ ((D.bump_ok p.toGood _ _).2.2 p.idle)]
    have e : rate s t b * b.T = t * s 2 := div_mul_cancel₀ _ p.pos.ne'
    exact (mul_le_mul_of_nonneg_left (expect_le _ (fun _ _ => (D.bump_ok p.toGood _ _).2.1))
      p.dose.1).trans_eq e
  leak r := (D.bump_ok p.toGood _ _).2.1.trans (p.leak.trans s.mono)
  adds r := by
    refine ⟨D.g (D.fuse b (bits f r)) i, D.g_dom .., fun Y hy => ?_⟩
    rw [p.main]
    exact (p.fused h r).exact_gain (D.g_dom _ F.free _ ▸ hy)

end Port
end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump

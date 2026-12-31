module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair.Gen.Flags
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair.Harness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair.Traffic
public import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Upper bound for generic arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair

open Arith MeasureTheory Filter
open scoped Ac NNReal _root_.Topology


namespace Gen

open CategoryTheory.Langlands Probability.Langlands

variable (R : Arith) [Compatible R] [SingAPI R.G]

def generic : Harness (rk (R := R)) where
  nonneg _ := R.rank_nonneg _
  one := R.rank_unit
  F X := {F : Score (Bundle.Cut X) // F.Bounded}
  unit := ⟨0, Score.bounded_zero⟩
  pair x y := ⟨x.1.tensor y.1, tensor_bounded x.2 y.2⟩
  law x y f := singLaw x.1 y.1 (arr f)
  finite _ _ _ := inferInstance
  identity x := singLaw_aid x.1
  zero x y := singLaw_zero x.1 y.1
  tensor x y u v f g := singLaw_tensor x.1 y.1 u.1 v.1 (arr f) (arr g)
  add x y f g := singCall_add x.2.l2.l1 y.2.l2.l1 (arr f) (arr g)
  seq x y z f g := singCall_seq x.2.l2.l1 y.2.l2.l1 z.2.l2.l1 (arr f) (arr g)
  assoc x y z := (singCall_eq_zero_iff
    (tensor_bounded (tensor_bounded x.2 y.2) z.2).l2.l1
    (tensor_bounded x.2 (tensor_bounded y.2 z.2)).l2.l1 _ _).mpr
      (Mor.scoreCost_iso (IsoA.score_tAssoc ..)).1

variable {R} {A B : Cat R}

def wear (ha : Bundle.BoundedSlopes A) (c : ℝ≥0) (s : ℝ) :
    (generic R).F A :=
  ⟨flag A c s, flag_bounded ha ..⟩

/-- The convention for powered elementary flags agrees with power in scores
(external tensor, unit scored zero). -/
lemma flag_power (ha : Bundle.BoundedSlopes A) (c : ℝ≥0) (s : ℝ) (p : Shape) :
    ((generic R).power p (wear ha c s)).1 =
      flag (p.eval (fun _ => A)) c (Fintype.card p.pos * s) := by
  induction p with
  | one =>
    rw [Harness.card_one, Nat.cast_zero, zero_mul]
    exact (flag_one c).symm
  | leaf => rw [Harness.card_leaf, Nat.cast_one, one_mul]; rfl
  | pair p q hp hq =>
    rw [Harness.card_pair, Nat.cast_add, add_mul]
    change (((generic R).power p (wear ha c s)).1).tensor
      (((generic R).power q (wear ha c s)).1) = _
    rw [hp, hq]
    exact flag_pair ..

lemma Honors.gate {T : PairTest A B} {g : Garb T} {c e : ℝ≥0} {s r : ℝ}
    (h : Honors g c e s r)
    (a : (generic R).F A) (b : (generic R).F B)
    (ha : a.1 = flag A c s) (hb : b.1 = flag B e r)
    (f : Mor A B) (z : ℝ) :
    callPayoff (law g f) z ≤ Fintype.card T.L *
      (rk T.U * (rk T.Y * callPayoff ((generic R).law a b f) z)) := by
  refine (generic R).gate T f a b ⟨_,h.X⟩ ⟨_,h.Y⟩ ⟨_,h.U⟩ ⟨_,h.V⟩
    (fun i => ?_) (fun i => ?_) z
  · refine (singCall_eq_zero_iff h.X.l2.l1 (tensor_bounded h.U a.2).l2.l1
      (arr (T.enter i)) _).mpr ?_
    rw [ha]
    exact h.enter _
  · refine (singCall_eq_zero_iff (tensor_bounded b.2 h.Y).l2.l1 h.V.l2.l1
      (arr (T.exit i)) _).mpr ?_
    rw [hb]
    exact h.exit _

lemma base_cap (ha : Bundle.BoundedSlopes A) (hb : Bundle.BoundedSlopes B)
    (f : Mor A B) (c e : ℝ≥0) (s r : ℝ) :
    Capped (baseLaw f c e s r) :=
  cap_sing (flag_bounded ha ..) (flag_bounded hb ..) _

lemma Offer.upper {I : Type} {t : Timer I} {p : I → Shape}
    {T : Tests p A B} {g : ∀ i, Garb (T i)}
    {f : Mor A B} {c e : ℝ≥0} {s r u β ε : ℝ}
    (h : Offer t f c e s r g u β ε)
    (hp : ∀ i, Fintype.card (p i).pos = t.n i)
    (ha : Bundle.BoundedSlopes A) (hb : Bundle.BoundedSlopes B)
    {d : ℝ} (hd : 0 ≤ d) :
    ↑(u + d*(β-ε)) ≤ thermal (baseLaw f c e s r) d := by
  let a i := (generic R).power (p i) (wear ha c s)
  let b i := (generic R).power (p i) (wear hb e r)
  obtain ⟨δ,hδ,pass⟩ := h.gain
  refine h.traffic.consume tendsto_id (base_cap ha hb ..)
    (fun _ => baseLaw f c e s r)
    (fun i => (generic R).law (a i) (b i) (PairTest.powersMap p f i))
    (fun _ _ => tendsto_const_nhds)
    (fun i => cap_sing (a i).2 (b i).2 _) ?_ hδ ?_ hd
  · intro i d _
    rw [id_eq, ← hp]
    exact (generic R).moment _ (wear ha c s) (wear hb e r) f d
  · filter_upwards [pass,h.honors] with i hi k
    refine hi.trans (k.gate (a i) (b i) ?_ ?_ _ _)
    · rw [Timer.N, ← hp]; exact flag_power ha _ _ _
    · rw [Timer.N, ← hp]; exact flag_power hb _ _ _

end Gen

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair

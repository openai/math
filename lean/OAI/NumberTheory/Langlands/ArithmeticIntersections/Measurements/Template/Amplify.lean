module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Tape
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Round.Doubles
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gauss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Defined

/-!
# Amplification of packet payloads

At each order we recover with control cost independent of order and
linearly many anchors. Amplification negates the overhead.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal Oscillator
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {s : Scale} {C : Ac.{0}} [Tensor C]
  {good : C → Prop} {N : Type} {q : Scene C (RayStar N) good}
  {I : Incarnation s C (QpBar p)}
  {f : Frame s} {r : Reader s (QpBar p) N q.data} {R : Reserve f r}

namespace Round.Tape

variable {a b : Round I R} {c : Code p s} {D D' : ℕ} {H P P' : ℝ}

def rotor (v : a.Tape c) (P H : ℝ) (j : c.J) : a.Rotor where
  offer := v.offer j
  budget := P - (v.offer j).rate + H
  gate b u i := Matrix.of fun y x =>
    ∑ l, (c.route y.2.1 x.2.1 j l * v.pad u i x.2.1 j l y.1 x.1) •
      v.stamp i x.2.1 j l b u y.2.2 x.2.2

variable {v : a.Tape c}

lemma within (ha : a.Valid) (read : c.Reads f (2 * D) H) (h : v.Works D P) (j) :
    (v.rotor P H j).Within (P + H) := by
  refine ⟨h.offer j, ?_, by simp [rotor]; linarith⟩
  refine Deck.legal_of _ _ ?_ ?_ ?_ ?_
  · rintro (d | (d | d))
    · exact ha.now d
    · rfl
    · exact ha.legal.time d
  · obtain ⟨d, hd⟩ := h.degree
    use d
    filter_upwards [hd] with i hi t y x
    simp only [rotor, Matrix.of_apply]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro l _
    exact (MvPolynomial.totalDegree_smul_le (_ : QpBar p) _).trans (hi ..)
  · filter_upwards [read.fixed, h.fixed,
      eventually_all.mpr (fun u => (h.pads u).fixed)] with E hr hv hp
    filter_upwards [hr, hv, eventually_all.mpr hp] with i m n k t y x
    simp only [rotor, Matrix.of_apply, Algebra.smul_def]
    exact defined_sum (fun l _ => (defined_C (E.mul_mem (m ..) (k ..))).mul (n _ _ _ _ _ _ _))
  · intro ε he
    have pos : (0 : ℝ) < f.m := Nat.cast_pos.mpr f.m_pos
    filter_upwards [read.cost, h.cost, f.mul_k,
      eventually_all.mpr (fun u => (h.pads u).cost _ (div_pos he pos))]
      with i m n e k t y x
    rw [← e, Nat.cast_mul, ← mul_assoc, neg_mul, div_mul_cancel₀ _ pos.ne'] at k
    simp only [rotor, Matrix.of_apply, Algebra.smul_def]
    refine gauss_sum (fun l _ =>
      ((gauss_C ((m ..).mul (k ..))).mul (n _ _ _ _ _ _ _)).mono ?_)
    unfold goal Offer.delta
    exact le_of_eq (by ring)

lemma recovers (read : c.Reads f (2 * D) H) (h : v.Works D P) :
    Recovers (v.rotor P H) := by
  filter_upwards [h.track, eventually_all.mpr (fun u => (h.pads u).band)] with
    i m n b u y x h k Y X
  have combo := Grid.Band.smul (n u k y x) (m k b u Y X)
  rw [← add_mul, ← two_mul] at combo
  have e := read.lift h k combo
  simp only [paint, track] at e
  refine Eq.trans ?_ (e.trans ?_)
  · rw [Mat.id_apply, Matrix.one_apply]
    split
    · rw [mul_one]
    · rw [mul_zero, zero_smul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, Finset.sum_smul, Rotor.spun, rotor, Matrix.of_apply,
      map_sum, map_smul, Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm]

def pair (v : a.Tape c) (w : b.Tape c) : (a.pair b).Tape c where
  offer j := (v.offer j).pair (w.offer j)
  pad u := (v.pad u.1).pair (w.pad u.2)
  stamp i k j l d u := Matrix.of fun y x =>
    MvPolynomial.rename ((left a b).inl (right a b)) (v.stamp i k j l d.1 u.1 y.1 x.1) *
    MvPolynomial.rename ((left a b).inr (right a b)) (w.stamp i k j l d.2 u.2 y.2 x.2)

lemma goal_pair (v : a.Tape c) (w : b.Tape c) (j d u) :
    (v.pair w).goal (P + P') j d u = v.goal P j d.1 u.1 + w.goal P' j d.2 u.2 := by
  simp only [goal, Offer.delta, pair, Round.pair, Offer.pair, Cap.pairPack]
  ring

lemma track_pair (v : a.Tape c) (w : b.Tape c) (i k d u y x) :
    (v.pair w).track i k d u y x =
      fun z => MvPolynomial.rename Sum.inl (v.track i k d.1 u.1 y.1 x.1 z) *
        MvPolynomial.rename Sum.inr (w.track i k d.2 u.2 y.2 x.2 z) := by
  funext z
  rcases z with _ | ⟨j, l⟩ <;>
    simp only [track, Round.pair, pair, Cap.pairPack, Offer.pair,
      paint, Matrix.of_apply, map_mul] <;>
    exact congrArg₂ (· * ·) (Cap.plug_inl ..) (Cap.plug_inr ..)

lemma works_pair (t : Tuned I R) (ha : a.Valid) (hb : b.Valid)
    {w : b.Tape c} (m : v.Works D P) (n : w.Works D' P') :
    (v.pair w).Works (D + D') (P + P') where
  offer j := (m.offer j).pair t ha hb (n.offer j)
  pads u := (m.pads u.1).pair (n.pads u.2)
  fixed := by
    filter_upwards [m.fixed, n.fixed] with E e g
    filter_upwards [e, g] with i hi ki k j l d u y x
    exact ((hi _ _ _ _ _ _ _).rename _).mul ((ki _ _ _ _ _ _ _).rename _)
  degree := by
    obtain ⟨e, he⟩ := m.degree
    obtain ⟨g, hg⟩ := n.degree
    use e + g
    filter_upwards [he, hg] with i hi ki k j l d u y x
    simp only [pair, Matrix.of_apply, add_mul]
    exact (MvPolynomial.totalDegree_mul ..).trans (add_le_add
      ((MvPolynomial.totalDegree_rename_le ..).trans (hi ..))
      ((MvPolynomial.totalDegree_rename_le ..).trans (ki ..)))
  cost := by
    filter_upwards [m.cost, n.cost] with i hi ki k j l d u y x
    rw [goal_pair, add_mul]
    simp only [pair, Matrix.of_apply]
    refine Gauss.mul ?_ ?_
    · exact (hi _ _ _ _ _ _ _).rename (fun _ => (Cap.weight_inl (a.left b) (a.right b) _).ge)
    · exact (ki _ _ _ _ _ _ _).rename (fun _ => (Cap.weight_inr (a.left b) (a.right b) _).ge)
  track := by
    filter_upwards [m.track, n.track] with i hi ki k d u y x
    rw [track_pair, add_mul]
    exact ((hi ..).map (MvPolynomial.rename Sum.inl).toLinearMap).mul
      ((ki ..).map (MvPolynomial.rename Sum.inr).toLinearMap)

variable [Helpers] {w : Finset (Book N)} {x : ℝ}

lemma amplify (t : Tuned I R) (ha : a.Licensed) (hw : a.Covers w)
    (xle : (x : EReal) ≤ a.probe.price) (m : v.Works D P) (n : ℕ) (hn : 0 < n) :
    ∃ (b : Round I R) (u : b.Tape c), b.Licensed ∧ b.Covers w ∧
      ((n * x : ℝ) : EReal) ≤ b.probe.price ∧ u.Works (n * D) (n * P) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨_, _, ha, hw, by simpa, by simpa⟩
  | succ n _ ih =>
    obtain ⟨b, u, hb, hw', le, g⟩ := ih
    refine ⟨_, u.pair v, hb.pair t ha, hw'.pair hw, ?_, ?_⟩
    · rw [price_pair t hb.toValid ha.toValid, Nat.cast_succ, add_mul, one_mul, EReal.coe_add]
      exact add_le_add le xle
    · simpa [add_mul] using works_pair t hb.toValid ha.toValid g m

lemma at_order [Settlement] (t : Tuned I R) (ha : a.Licensed) (hw : a.Covers w)
    (xle : (x : EReal) ≤ a.probe.price) (m : v.Works D P) (n : ℕ) (hn : 0 < n)
    (read : c.Reads f (2 * (n * D)) H) (r : ℕ) (rpos : 0 < r) (hr : Nat.card c.J ≤ r * n) :
    x - P ≤ (H + q.width w * Real.log r) / n + q.width w * (Real.log n / n) := by
  obtain ⟨b, u, hb, hw', le, g⟩ := amplify t ha hw xle m n hn
  have h := EReal.coe_le_coe_iff.mp (le.trans
    (Settlement.bound t hb.toValid hw' (within hb.toValid read g) (recovers read g)))
  have lg : Real.log (Nat.card c.J) ≤ Real.log ((r * n : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (Nat.card c.J) with z | z
    · simpa only [z, Nat.cast_zero, Real.log_zero] using Real.log_natCast_nonneg (r * n)
    · exact Real.log_le_log (by positivity) (by exact_mod_cast hr)
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at lg
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ (by positivity : 0 < (n : ℝ))]
  linarith [mul_le_mul_of_nonneg_left lg (q.law.width_nonneg w)]

end Round.Tape

open scoped Topology in
public theorem amplifier [Settlement] [Helpers] : Amplifier where
  bound {p} _ {s C} _ {good N q I f r R a P} t ha streams := by
    by_contra! h
    obtain ⟨x, hx, xlt⟩ := EReal.exists_between_coe_real h
    obtain ⟨H, D, packs⟩ := streams
    obtain ⟨w, hw⟩ := a.exists_covers
    have hl : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hg : Tendsto
        (fun n : ℕ => (H + q.width w * Real.log (D + 1 : ℕ)) / n + q.width w * (Real.log n / n))
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add (hl.const_mul (q.width w))
    refine (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hx)).not_ge (ge_of_tendsto hg ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨d, c, v, card, read, m⟩ := packs n hn
    exact Round.Tape.at_order t ha hw xlt.le m n hn read (D + 1) (Nat.succ_pos _)
      (card.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

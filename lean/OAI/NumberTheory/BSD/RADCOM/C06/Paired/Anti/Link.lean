module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Slot
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Gauss
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Matches
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.EC.Local.FrobSector

/-!
# Crossing the vertical lane

At the inert prime, Frobenius translates the Gaussian site match
into the one of opposite sign. Build the link from crossing morphisms.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired

open SF Curve Sheet Coh
open scoped Quaternion

def plusSite (i : Site) : Site :=
  ⟨kbRootI.point i, by
    obtain ⟨k,h⟩ := i.property
    change (2^k : ℕ) • i.val = 0 at h
    refine ⟨k, show (2^k : ℕ) • kbRootI.point i = 0 from ?_⟩
    rw [← map_nsmul, h, map_zero]⟩

def minusSite (i : Site) : Site := -plusSite i

lemma plus_minus (i) : plusSite (minusSite i) = i := by
  apply Subtype.ext
  change kbRootI.point (-(kbRootI.point i)) = _
  rw [map_neg, RootI.point_point, neg_neg]

lemma minus_plus (i) : minusSite (plusSite i) = i := by
  apply Subtype.ext
  change -(kbRootI.point (kbRootI.point i)) = _
  rw [RootI.point_point, neg_neg]

namespace Seat.OK

variable {p : Finset Pos} {s : Seat p} (h : s.OK) (E : Curve)
include h

private lemma pairColor (j) (hj : j ∈ zAxes s.pin.pair) : OAI.NumberTheory.BSD.RADCOM.color j = .M :=
  h.color_mem (zAxes_mono s.pin.pair_subset hj)

lemma minus_gaussian : Gaussian s E qi minusSite where
  sign := Or.inr rfl
  perm := ⟨Function.LeftInverse.injective plus_minus, Function.RightInverse.surjective minus_plus⟩
  wall g := by
    have x := a_mem_zAxes.mpr s.pin.pair_sw.left
    have y := a_mem_zAxes.mpr s.pin.pair_sw.right
    rw [minusSite, sub_neg_eq_add]
    exact ((E.hit (a := .M) _ _ y (h.pairColor _ y)).add
      (E.hit _ _ x (h.pairColor _ x)).rotate).matches h.pairColor

lemma plus_gaussian : Gaussian s E (-qi) plusSite where
  sign := Or.inl rfl
  perm := ⟨Function.LeftInverse.injective minus_plus, Function.RightInverse.surjective plus_minus⟩
  wall g := by
    have x := a_mem_zAxes.mpr s.pin.pair_sw.left
    have y := a_mem_zAxes.mpr s.pin.pair_sw.right
    rw [row, QMat.scalar_neg, QMat.neg_mul, ← sub_eq_add_neg]
    exact ((E.hit (a := .M) _ _ y (h.pairColor _ y)).sub
      (E.hit _ _ x (h.pairColor _ x)).rotate).matches h.pairColor

end Seat.OK

section Frobenius

variable {p : Nat.Primes} (inert : p.val % 4 = 3)
include inert

private lemma conjugates (v : Abs (some p)) (j : RootI KB) :
    j.map v.frob = -j := by
  rcases (j.map v.frob).eq_or_eq_neg j with e | e
  swap; · exact e
  have e' : v.frob j.val = j.val := congrArg RootI.val e
  have norm : v.abs j.val = 1 := by
    have a : v.abs j.val ^ 2 = 1 := by rw [← map_pow, j.sq, v.abs.map_neg, map_one]
    nlinarith only [a, v.abs.nonneg j.val]
  have two : v.abs 2 = 1 := by
    simpa using (v.nat_unit 2).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have pow : j.val ^ p.val = -j.val := by
    rw [show p.val = (2 * 2) * (p.val / 4) + (2+1) by omega, pow_add,
      pow_mul, pow_mul, pow_succ _ 2, j.sq]
    simp
  have lt := v.isFrob_frob j.val norm.le
  rw [e', pow, sub_neg_eq_add, ← two_mul, map_mul, two, norm, one_mul] at lt
  exact (lt_irrefl _ lt).elim

private lemma intertwine (v : Abs (some p)) (i j : Site)
    (h : aux.gal v.frob i.val = j.val) :
    aux.gal v.frob (minusSite i).val = (plusSite j).val := by
  change aux.gal v.frob (-kbRootI.point i.val) = kbRootI.point j.val
  rw [map_neg, ← h]
  change -aux.map (v.frob : KB →+* KB) _ = _
  rw [RootI.map_point, conjugates inert v, RootI.neg_point, neg_neg]; rfl

lemma sends (good : aux.Good p) (v : Abs (some p)) (j : Site) :
    ∃ (i : Site) (S : Zone p), v ∈ S ∧ S.Sends 1 i j ∧
      S.Sends 1 (minusSite i) (plusSite j) := by
  obtain ⟨x,hx⟩ := (aux.gal v.frob).surjective j
  have hi := (aux.gal_dyadic v.frob x).mp (hx.symm ▸ j.property)
  obtain ⟨F,f⟩ := aux.exists_frob_sector good hi
  have h (u) (hu : u ∈ (v.restr F).zone) : aux.gal u.frob x = j.val :=
    (by simpa only [zpow_one] using f u v (AV.mem_zone.mp hu) 1 :
      aux.gal u.frob x = aux.gal v.frob x).trans hx
  refine ⟨⟨x,hi⟩,_,AV.mem_zone.mpr (rfl : _ = v.restr F),?_,?_⟩
  · intro u hu
    rw [zpow_one]
    exact h u hu
  · intro u hu
    rw [zpow_one]
    exact intertwine inert u _ _ (h u hu)

end Frobenius

namespace Leg

variable {p : Finset Pos} {T : Tower} {W : Coh} [W.Coords] [EvalTheory]
  {P : GoodSet} [W.RRegular P] {v : VMark T .M W P} {m : Matchup T W Site}
  {L U : Leg v p m} {K : ℝ}

def cross (L U : Leg v p m) (u) :=
  (W.rf (v.V.obj u)).cross m.p m.d U.k.B L.k.B 1

structure Duel (L U : Leg v p m) (K : ℝ) : Prop where
  lo : L.Ready K
  hi : U.Ready K
  seat : U.seat = L.seat
  lower : L.q = -qi
  upper : U.q = qi
  plus : L.mate = plusSite
  minus : U.mate = minusSite
  inert : m.p.val % 4 = 3
  double : L.k.Double U.k m.p
  aligned : Box.Aligned m.p m.d U.k.B L.k.B

namespace Duel
variable (d : L.Duel U K)
include d

lemma lane : U.lane = L.lane := by
  rw [Leg.lane, Leg.lane, base, base, d.double.scale, d.seat]

lemma rank : U.yRank = 2 * L.yRank := by
  rw [yRank, yRank, d.double.scale, d.seat, d.double.mass]
  ring

lemma hom : U.vert.HomOn L.vert (L.cross U) U.lane where
  on {u} _ :=
    ((W.isRF (v.V.obj u)).isCross d.lo.prime d.lo.pos.le d.aligned.cross).on 1
  natural {u u' t} _ _ _ :=
    (W.isRF (v.V.obj u)).cross_nat d.lo.prime d.lo.pos.le d.aligned.cross
      (W.isRF (v.V.obj u')).toWeakRF
      ((W.rack P).isHom_raw_of_on (v.V.map_on u u' t)) 1

lemma epi (u) : (L.cross U u).Epi :=
  (W.isRF (v.V.obj u)).epi_cross d.lo.prime d.lo.pos.le d.aligned.cross 1

variable [T.CoreBridge]

private lemma shift {a} (ha : a ∈ yAxes p) {i j : Site} {S : Zone m.p}
    (send : S.Sends 1 i j) (b : ℝ) :
    (L.cross U m.finish ⊚ W.project S U.player.endY).map
        (U.vPacket m.finish a i b) ≤ L.vPacket m.finish a j b := by
  have dp := d.lo.finish_dp
  have obj : U.player.endY = (W.place m.p).red m.d (v.q.S m.finish U.k.B 1) :=
    congrArg _ (d.hi.v_obj dp)
  have packet := d.lo.ses.strong.full.packet dp.wallPD.valid dp.pd (.axis ha)
  rw [cross, d.lo.ses.strong.obj dp, obj]
  exact packet.map_cross d.lo.prime d.lo.pos.le d.aligned d.double.band_one send 1 b

lemma link : L.player.Link U.player (L.cross U) where
  sub := d.lane.subset
  hom := d.hom
  epi _ := d.epi _
  matchRect j := by
    obtain ⟨i,S,focus,x,y⟩ := sends d.inert (d.lo.ses.good .M _ d.lo.prime) m.ω.focus j
    refine ⟨i,S,focus,?_⟩
    change Arr.map _ ((U.vGaze _).rect i) ≤ (L.vGaze _).rect j
    simp only [vGaze, Gaze.rect, d.seat, d.plus, d.minus, d.double.scale, Arr.map_sup]
    exact sup_le_sup
      (d.shift (b_mem_yAxes.mpr L.seat.pin.x_mem) x _)
      (d.shift (b_mem_yAxes.mpr L.seat.pin.y_mem) y _)

end Duel
end Leg
end OAI.NumberTheory.BSD.RADCOM.Paired

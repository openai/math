module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Front.Good.FrontMaps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Frame.Good.DescendSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Square
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Front invariants, local and generic
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac
open Arith

variable {R : Arith}

open Offset Filter

variable {P : PrimePlaces R} {s : Spindle R} {r : ℝ}
  {B C D : Box 0.54} {p q : Nat.Primes} {u v w : ℝ}

namespace Front.Good

variable {f : Front s} (h : f.Good P r)
include h

theorem res_sat (w) (le : C ≤ B) : (f.out.res B C w).SatMono :=
  (h.frame ..).satMono (h.frame ..) (h.maps_res w le)
    ((large w B.mass).mono fun _ ha => h.box.up_sat le ha)

theorem sharp (p B) (le : u ≤ w) : (P.place p).Sharp (f.out.rad p B u w) := by
  obtain ⟨i,hi⟩ := away p
  obtain ⟨a,hau,haw,hs,ha,he⟩ := ((h.frame B u).leg.and ((h.frame B w).leg.and
    ((large_prop u (h.tail.sharp B p)).and ((large u B.mass).and (h.maps_rad p B le))))).exists
  have e := add_le_add_left le a
  refine sharp_square (h.places.coprime trivial trivial hi)
    (hs _ e) (haw i) (hau i).generic (he i).symm ?_
  change _ = R.deg (f.S B u).obj - R.deg (f.S B w).obj
  rw [h.deg B u ha, h.deg B w (ha.trans_le e)]
  ring

theorem lower (p B) (le : u ≤ w) :
    (P.place p).VanishesTo (f.out.rad p B u w) (B.lowerDepth p (w-u)) := by
  obtain ⟨i,hi⟩ := away p
  obtain ⟨a,haw,hs,he⟩ := ((h.frame B w).leg.and
    ((large_prop u (h.tail.lower B p)).and (h.maps_rad p B le))).exists
  rw [← add_sub_add_right_eq_sub w u a]
  exact vanishesTo_square (h.places.coprime trivial trivial hi)
    (hs _ (add_le_add_left le a)) (haw i) (he i).symm

theorem rank (B w) : (f.S B w).rank = r * B.mass := by
  rw [Bundle.rank_eq_rk]
  obtain ⟨a,hs,ha⟩ := ((h.frame B w).leg.and (large w B.mass)).exists
  exact ((len R.G).isIso (hs false).generic).symm.trans (h.box.rk ha)

theorem evG (B) (hw : 0 ≤ w) :
    ((f.S B w).map (s.X w) (f.out.ev B w)).range = s.box w B := by
  obtain ⟨a,ha,hb,hs,he⟩ := ((large w B.mass).and ((eventually_ge_atTop 0).and
    ((h.frame B w).leg.and (h.maps_ev B hw)))).exists
  have i : ((s.tail B (w+a)).map (f.S B w) (f.leg B w false a)).IsIso :=
    (IsoA.inv_isIso _).seq ((hs false).generic.seq (IsoA.hom_isIso _))
  have eq : f.leg B w false a ≫ₐ f.out.ev B w =
      s.inTail B (w+a) ≫ₐ s.radT (prime false) w (w+a) := he false
  rw [← i.epic.range_seq, Bundle.map_seq_map, eq, Bundle.map_seq _ (s.X (w+a)),
    Mor.range_seq, h.box.in_range ha, h.box.box_radT _ _ hw (le_add_of_nonneg_right hb)]

theorem ev_sat (hw : B.mass < w) : (f.out.ev B w).SatMono := by
  have m : (f.out.ev B w).Monic := by
    apply ((f.S B w).monic_map_iff (s.X w) _).mp
    apply (len_faithful R.G).monic_of_rk
    change R.rank (Mor.range _).obj = (f.S B w).rank
    rw [h.evG B (width hw), h.box.box_rank hw, h.rank]
  refine ⟨m, ((s.X w).d_fiber_eq_iff).mp ?_⟩
  rw [Bundle.fiber_range (f.S B w), h.evG B (width hw), R.deg_range_of_monic m, h.box.d_eq hw]
  change _ = ((R.deg (f.S B w).obj : ℝ) : EReal)
  rw [h.deg B w hw, sub_self, mul_zero, sub_zero]

theorem price : ∃ C, (f.out.tape P r).Cheap C := by
  obtain ⟨C,hC⟩ := h.box.price
  refine ⟨C, fun B w => ?_⟩
  obtain ⟨v,hv⟩ := exists_gt B.mass
  have le := hC v B hv
  rw [h.box.d_eq hv, EReal.coe_le_coe_iff] at le
  change -R.deg (f.S B w).obj ≤ r * B.moment * _
  rw [h.deg B w hv]
  linarith only [le]

end Front.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lane.LaneBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.LaneTheory.LaneAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.OnCuts
import OAI.NumberTheory.Langlands.SatMonoReduce
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Emitter crossings between slots and cells

The abstract lane results (`../Lane/LaneBasic`) apply to the actual slots and color
cells of emitter tapes. In particular crossing paths are unique and monic, compatible
with all natural interval operations, and for any cells existence of crossing maps is
equivalent to incidence of their evaluation ranges at broad widths.

Completes `ETape.LaneTheory`.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac
open Filter

variable {R : Arith}

namespace ETape

variable {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
  {p q : Nat.Primes} {v : R.Place}
  {B C : Box L} {a b u w : ℝ} {j : ℤ}

namespace Laws

variable (ht : t.Laws)
include ht

theorem lane_good (hv : (P.place q).Coprime v) (B) :
    (t.lane B).Good v t.radT q where
  ev p _ _ := ht.ev_radT p B
  rad_self p := ht.radS_self p B
  rad_trans p _ _ _ := ht.radS_trans p B
  rad_comm p r _ _ _ _ := ht.radS_comm p r B
  iso h _ := (ht.sharp q B h).away hv ..
  broad _ :=
    (eventually_gt_atTop B.mass).mono fun _ h => (ht.ev_sat h).reduce_monic v ..

theorem crosses_cross (h : Cross p j B C a b) :
    (t.lane C).Crosses (t.lane B) (P.place p) a b (fun w ↦ t.cross p B C w a b) where
  ev hw := ht.cross_ev h hw
  rad q _ _ := ht.cross_radS q h

theorem crosses_res (h : C ≤ B) (p a b) :
    (t.lane C).Crosses (t.lane B) (P.place p) a b (fun w ↦ t.resR p B C w a b) where
  ev hw := ht.res_evR p h hw a b
  rad q _ _ hw := ht.res_radSR p q h hw a b

end Laws

theorem Valid.cross_monic (ht : t.Valid) (h : Cross p j B C a b) (w) :
    (t.cross p B C w a b).Monic := by
  obtain ⟨q,ne⟩ := exists_ne p
  exact (ht.crosses_cross h).monic
    (ht.lane_good (ht.coprime ne) _) (ht.lane_good (ht.coprime ne) _) h.le w

namespace Color.Valid

variable {F : GField} {c : t.Color F}
variable (hc : c.Valid)
include hc

open Classical in
theorem rad_incl (p B s) (h : u ≤ w) :
    (c.lane B s).rad p u w ≫ₐ (c.sat B u s).incl =
      (c.sat B w s).incl ≫ₐ t.radS p B u w := by
  have hh := (hc.rational B w s).subLift_incl (hc.rational B u s)
    (Mor.push_le_iff.mp (hc.rad p B s h))
  have he : ∃ f, f ≫ₐ (c.sat B u s).incl = (c.sat B w s).incl ≫ₐ t.radS p B u w :=
    ⟨_,hh⟩
  dsimp [lane]
  rw [dite_eq_left he]
  exact he.choose_spec

variable (ht : t.Laws)
include ht

theorem rad_eq (p B s) (h : u ≤ w) :
    (t.radSG p B u w).push (c.cell B w s) = c.cell B u s := by
  by_contra ne
  have lt := (len_faithful R.G).sb_strictMono _ ((hc.rad p B s h).lt_of_ne ne)
  rw [(len R.G).sb_push_monic (ht.radSG_iso p B h).monic] at lt
  change R.rank (c.cell _ _ _).obj < R.rank (c.cell _ _ _).obj at lt
  rw [hc.rank, hc.rank, ht.rankS, ht.rankS] at lt
  exact (lt_irrefl _ lt)

theorem cell_sharp (p B s) (h : u ≤ w) :
    (P.place p).Sharp ((c.lane B s).rad p u w) := by
  let x := hc.rational B w s
  let y := hc.rational B u s
  have e : (c.lane B s).rad p u w = x.subLift y (t.radS p B u w) :=
    y.subIncl_monic.cancel.mp ((hc.rad_incl p B s h).trans
      (x.subLift_incl y (Mor.push_le_iff.mp (hc.rad p B s h))).symm)
  have k : (t.radSG p B u w).pull (c.cell B u s) = c.cell B w s := by
    rw [← hc.rad_eq ht p B s h, (ht.radSG_iso p B h).monic.pull_push]
  have hf := ht.sharp p B h
  rw [e]
  exact (x.tailLE_sub y (P.place p) hf.generic k).sharp hf

theorem lane_good (hv : (P.place q).Coprime v) (B s) :
    (c.lane B s).Good v t.radT q where
  ev p u w hu h := by
    change ((c.sat B w s).incl ≫ₐ t.ev B w) ≫ₐ _ = _ ≫ₐ (c.sat B u s).incl ≫ₐ t.ev B u
    rw [← Mor.seq_assoc ((c.lane B s).rad ..), hc.rad_incl p B s h, Mor.seq_assoc, Mor.seq_assoc,
      ht.ev_radT p B hu h]
  rad_self p u := by
    apply (c.sat B u s).incl_monic.cancel.mp
    rw [hc.rad_incl p B s le_rfl, ht.radS_self, Mor.seq_aid, Mor.aid_seq]
  rad_trans p u x w hu hx := by
    apply (c.sat B u s).incl_monic.cancel.mp
    rw [Mor.seq_assoc, hc.rad_incl p B s hu, hc.rad_incl p B s (hu.trans hx),
      ← Mor.seq_assoc, hc.rad_incl p B s hx, Mor.seq_assoc, ht.radS_trans p B hu hx]
  rad_comm p r u x y w hx hy h := by
    have hxw : x ≤ w := by linarith only [hy,h]
    have hyw : y ≤ w := by linarith only [hx,h]
    apply (c.sat B u s).incl_monic.cancel.mp
    rw [Mor.seq_assoc, Mor.seq_assoc, hc.rad_incl p B s hx, hc.rad_incl r B s hy,
      ← Mor.seq_assoc, hc.rad_incl r B s hxw, ← Mor.seq_assoc ((c.lane B s).rad ..),
      hc.rad_incl p B s hyw, Mor.seq_assoc, Mor.seq_assoc, ht.radS_comm p r B hx hy h]
  iso h _ := by
    have inst (w) : Arith.IsBundle ((c.lane B s).X w) :=
      inferInstanceAs (Arith.IsBundle (hc.rational B w s).subbundle.obj)
    exact (hc.cell_sharp ht q B s h).away hv ..
  broad {a b} _ := (eventually_gt_atTop B.mass).mono fun w h => by
    change (((v.reduce a b).map ((c.sat B w s).incl ≫ₐ t.ev B w))).Monic
    rw [AF.map_seq]
    exact ((hc.rational B w s).reduce_short v a b).monic.seq
      ((ht.ev_sat h).reduce_monic v a b)

end Color.Valid

instance : LaneTheory where
  good ht := ht.lane_good
  cell_good ht hc := hc.lane_good ht
  cell_rad_incl hc p B s _ _ := hc.rad_incl p B s

end ETape
end OAI.NumberTheory.Langlands.ArithmeticIntersections

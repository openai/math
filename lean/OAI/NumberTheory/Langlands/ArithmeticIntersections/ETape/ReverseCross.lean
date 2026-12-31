module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Reverse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReverseWindow
import OAI.NumberTheory.Langlands.SatMonoReduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp

/-!
## Reversal dictionary for crossings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

variable {S : Arith} {Q : PrimePlaces S} {r : Reversal R S}
  {p : Nat.Primes} {B C : Box L}
variable {j : ℤ} {a b c d : ℝ}

lemma reflect_cross (had : a + d = 0) (hbc : b + c = 0) (hx : Cross p j B C c d) :
    Cross p j B C a b :=
  ⟨hx.band, hx.age, by linarith [hx.le], by linarith [hx.bound]⟩

open RevAux Filter Reversal.Reflects


variable (ht : t.Valid) (hr : r.Reflects (P.place p) (Q.place p))
include ht hr

private lemma goodMap (had : a + d = 0) (hbc : b + c = 0)
    (hx : Cross p j B C c d) :
    Good (t.rev r Q) p B C c d
      (fun w ↦ hr.windowMap had hbc (t.S C w) (t.S B w) (t.cross p B C w a b)) where
  ev hw := by
    rw [rev_ev, rev_ev, ← hr.windowMap_map had hbc, ← hr.windowMap_map had hbc,
      ← windowMap_seq, ht.cross_ev (reflect_cross had hbc hx) hw]
  rad q _ _ hw := by
    rw [rev_radS, rev_radS, ← hr.windowMap_map had hbc, ← hr.windowMap_map had hbc,
      ← windowMap_seq, ← windowMap_seq, ht.cross_radS q (reflect_cross had hbc hx) hw]

lemma Valid.good_cross (hx : Cross p j B C c d) :
    Good (t.rev r Q) p B C c d (fun w ↦ (t.rev r Q).cross p B C w c d) := by
  have g := goodMap ht hr (neg_add_cancel d) (neg_add_cancel c) hx
  have hex : ∃ f, Good (skeleton t r Q) p B C c d f := ⟨_, g.ev, g.rad⟩
  have : Good (skeleton t r Q) p B C c d (RevAux.choose _ p B C c d) := by
    rw [RevAux.choose, dite_eq_left hex]
    exact hex.choose_spec
  exact ⟨this.ev, this.rad⟩

private lemma unique_good {f g}
    (hf : Good (t.rev r Q) p B C c d f) (hg : Good (t.rev r Q) p B C c d g) (w) :
    f w = g w := by
  obtain ⟨v,hb,hv,hw⟩ := ((eventually_gt_atTop B.mass).and
    ((eventually_ge_atTop 0).and (eventually_ge_atTop w))).exists
  have he : ((Q.reduce p c d).map ((t.rev r Q).ev B v)).Epic := by
    rw [rev_ev, ← hr.windowMap_map (neg_add_cancel d) (neg_add_cancel c)]
    exact windowMap_epic _ _ _ _ _ _ ((ht.ev_sat hb).reduce_monic ..)
  have eq : f v = g v := he.cancel.mp ((hf.ev hv).trans (hg.ev hv).symm)
  obtain ⟨q,hq⟩ := exists_ne p
  have hi : ((Q.reduce p c d).map ((t.rev r Q).radS q C w v)).IsIso := by
    rw [rev_radS, ← hr.windowMap_map (neg_add_cancel d) (neg_add_cancel c)]
    exact windowMap_isIso _ _ _ _ _ _
      ((ht.sharp q C hw).away (ht.places.coprime trivial trivial hq) ..)
  apply hi.monic.cancel.mp
  rw [← hf.rad q hw, ← hg.rad q hw, eq]

lemma Valid.reverse_cross (had : a + d = 0) (hbc : b + c = 0) (hx : Cross p j B C c d) (w) :
    (t.rev r Q).cross p B C w c d =
      hr.windowMap had hbc (t.S C w) (t.S B w) (t.cross p B C w a b) :=
  unique_good ht hr (ht.good_cross hr hx) (goodMap ht hr had hbc hx) w

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

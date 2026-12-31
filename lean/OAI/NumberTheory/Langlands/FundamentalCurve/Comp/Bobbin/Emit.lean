module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt.Pump
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Spool
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SharpBudget

/-! Emission to the quotient wire. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} [Full B.R]
variable [Fintype G] {s : Shirt Y G} {ι : Type} [Fintype ι]

namespace Bobbin

variable {b : Bobbin s ι} (d : s.Valid) (h : b.Good)
  {t : Shirt.Spool Y b.base} (tq : s.Spun b.core t)

abbrev shout (t : Shirt.Spool Y b.base) (I w) :=
  (s.active I (b.base+w)).incl ≫ₐ Y.bolt.evG I (b.base+w) ≫ₐ t.Q w

variable [∀ i, (s.ray.v i).canSpec.Good]
include h tq

lemma reward (I) {w} (n : 0 ≤ w)
    (U : B.R.Bundle) (f : Mor U.obj (Y.bolt.S I (b.base+w)).obj)
    {E} (act : (U.map _ f).range ≤ s.active I (b.base+w))
    (c : b.Coupon I (b.base+w) (U.map _ f).range E) :
    U.Budget (t.obj w) (U.map _ f ≫ₐ Y.bolt.evG I (b.base+w) ≫ₐ t.Q w) (-E) := by
  unfold Shirt.Spool.Q ETape.evG
  rw [←Bundle.map_seq, ←Bundle.map_seq]
  rcases c with rfl|⟨k,i,rfl,sel⟩
  · rw [neg_zero,Bundle.budget_zero]
    exact ⟨_,rfl⟩
  let v := s.ray.v i
  by_cases z : b.duration I k i ≤ 0
  · rw [le_antisymm z (le_max_left ..), Place.twist_zero, neg_zero,Bundle.budget_zero]
    exact ⟨_,rfl⟩
  rw [←Place.twist_neg]
  apply (v.vanishesTo_iff_budget _ _ _ (le_max_left ..)).mp
  intro a e l q

  rw [AF.map_seq, AF.map_seq, ← Mor.seq_assoc, ←Mor.range_le_ker_iff,Mor.range_seq]
  have m : ((v.reduce a e).map f).range ≤
      v.canSpec.sp a e _ (U.map _ f).range := by
    rw [←Mor.push_top,←Mor.push_top]
    simpa using v.canSpec.push_sp_le a e U (Y.bolt.S I (b.base+w)) f
      (le_refl ((U.map _ f).push ⊤))
  unfold duration at z
  rw [max_eq_right (by grind)] at q
  have o := h.opens (le_add_of_nonneg_right n) _ _ act sel i l q
  refine ((Mor.push_mono _ m).trans o).trans ?_
  have z := v.canSpec.push_sp_le a e (Y.bolt.T (b.base+w)) (t.obj w) (t.q w)
    (Y := ⊥) (X := b.core (b.base+w)) (by
      rw [Mor.push_le_iff,Mor.pull_bot]
      exact (tq.ker n).ge)
  rwa [Specialization.sp_bot,Mor.push_le_iff,Mor.pull_bot] at z

lemma paid (I) {w} (n : 0 ≤ w) {U : B.R.Bundle}
    {g : Mor U.gen (Y.bolt.S I (b.base+w)).gen} {D E}
    (act : g.range ≤ s.active I (b.base+w))
    (c : b.Coupon I (b.base+w) g.range E)
    (o : U.Budget (Y.bolt.S I (b.base+w)) g (D+E)) :
    U.Budget (t.obj w) (g ≫ₐ Y.bolt.evG I (b.base+w) ≫ₐ t.Q w) D := by
  obtain ⟨f,rfl⟩ := (budget_offset ..).mp o
  have k := reward h tq I n _ f act c
  rwa [Bundle.budget_twist_left, show -E - -(D+E) = D by abel] at k


lemma shouts (I) {w} (n : 0 ≤ w) :
    (b.fabric d I (b.base+w)).Integral (t.obj w) (shout t I w) := by
  rw [←Bundle.budget_zero]
  refine h.test d (fun U f D a => ?_)
  obtain ⟨K,k,g,E,r,e,c,o⟩ := a
  have l := (Y.valid 1).res_ev k (add_nonneg h.nn n)
  have m : Y.bolt.resG I K (b.base+w) ≫ₐ Y.bolt.evG I (b.base+w) =
      Y.bolt.evG K (b.base+w) := by rw [ETape.resG,ETape.evG,←Bundle.map_seq,l]
  rw [add_zero,shout, ←Mor.seq_assoc,e,Mor.seq_assoc, ←Mor.seq_assoc (Y.bolt.resG ..),m]
  exact paid h tq K n r c o

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin

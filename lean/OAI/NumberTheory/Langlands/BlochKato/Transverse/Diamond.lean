module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Shade
public import OAI.NumberTheory.Langlands.BlochKato.StampCost

/-!
# Shade diamond

Join defect finite at charge-flat diamonds. Gives supermodularity
at the second coefficient for each fixed track, then pass via pointwise
lifting to all tracks. Extend over room by continuity.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory _root_.Filter Topology
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {s : ℝ} {L : PointLift (legMeasure G p)}
  {x y : F.Generic}

namespace Day

variable (day : Day R p s L)
include day

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [Scope.RoomAPI] [Scope.SunAPI]

private lemma diamond_track (k : R.JetLaws) (hf : F.free.Admissible)
    (d : F.free.Diamond x y) {A} (ha : F.Track p s A) :
    ∀ᵐ z ∂legMeasure G p,
      R.shade p s z x ((R.ray p s z).pt A) + R.shade p s z y ((R.ray p s z).pt A) ≤
        R.shade p s z (x ⊔ y) ((R.ray p s z).pt A) +
          R.shade p s z (x ⊓ y) ((R.ray p s z).pt A) := by
  filter_upwards [day.shade_trail d.left ha,day.shade_trail d.right ha,
    day.shade_trail d.sup ha,day.shade_trail d.inf ha,
    k.ae_finite ((stamp_diamond hf.finite d).finite_cost k) day.good]
      with z hx hy hs hi fin
  have a := (hs.add hi).cast (rk_sup_add_rk_inf x y) (neg_add _ _).symm
  have b := ((Trail.const fin).add (hx.add hy)).cast (zero_add _)
    ((zero_add _).trans (neg_add _ _).symm)
  refine neg_le_neg_iff.mp (Trail.mono day.pos a b (Eventually.of_forall fun t => ?_))
  have cross := (R.j p z).cross (F.free.tip x) (A t) (F.free.tip y) (A t)
  rw [sup_idem,inf_idem,← tip_inf] at cross
  refine le_trans ?_ (add_le_add le_rfl cross)
  rw [← add_assoc]
  exact add_le_add ((R.j p z).triangle ..) le_rfl

lemma shade_diamond (k : R.JetLaws) (hf : F.free.Admissible) (d : F.free.Diamond x y) :
    ∀ᵐ z ∂legMeasure G p, ∀ q,
      R.shade p s z x q + R.shade p s z y q ≤
        R.shade p s z (x ⊔ y) q + R.shade p s z (x ⊓ y) q := by
  filter_upwards [day.shade_reached d.left,day.shade_reached d.right,
    day.shade_reached d.sup,day.shade_reached d.inf] with z hx hy hs hi q
  have c := day.shade_cont z
  refine closure_minimal ?_ (isClosed_le ((c x).add (c y)) ((c (x ⊔ y)).add (c (x ⊓ y))))
    ((day.valid z).fm.dense_pt q)
  rintro _ ⟨A,ha,rfl⟩
  exact le_of_tendsto_of_tendsto ((hx ha).add (hy ha)) ((hs ha).add (hi ha))
    ((day.diamond_track k hf d ha).filter_mono (L.le_ae z))

end Day
end OAI.NumberTheory.Langlands.BlochKato.Transverse

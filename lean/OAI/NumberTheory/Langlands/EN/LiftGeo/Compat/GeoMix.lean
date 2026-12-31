module

public import OAI.NumberTheory.Langlands.EN.LiftGeo.Geo
public import OAI.NumberTheory.Langlands.EN.MixGeo
import OAI.NumberTheory.Langlands.LMS.DyadicMix.MixTransport
import OAI.NumberTheory.Langlands.LMS.DyadicMix.MixLimit

/-!
# Mixability passes through lift ultralimits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.LiftGeo
open ProbabilityTheory Filter Topology LMS Lab

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K} {s : ULScale I}
    {Gs : (i : I) → Geo (F.K i)} {G : Geo K} (U : GeoUL E s Gs G)
    {C : I → Ac.{0}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
    {D : Ac.{0}} [Tensor D] [Rows D]
    {Ss Ts : ∀ i, LMS (C i)} {T : LMS D}
    {Ps : ∀ i, SGFun (F.K i).groupoid (Row.core (C i))}
    {P : SGFun K.groupoid (Row.core D)}
    {R : Row.Limit F.U.ultra C D} (h : R.RegLimit E.sgMirror Ps P)
    (V : VLimit R Ts T) (Ls : ∀ i, LiftGeo (Gs i) (Ss i) (Ps i))
    (r : ∀ i, Resize (S := Ss i) 0 (s.distFactor i) (Ts i))

variable {U h V Ls r}

lemma Compat.mixes {L} (hc : Compat U h V Ls r L) (hm : ∀ i, (Ls i).Mixes) : L.Mixes := by
  intro A k
  choose z hz using U.exists_repAt (E.base A)
  exact DyadicMix.ultra (V.row (h.rep (E.base A).sg)) (fun i x => z x i)
    (fun i => (s.distFactor i : ℝ) ^ 2 * 1)
    (fun x y => by
      simpa only [mul_pow, mul_one, one_mul] using ((U.space (E.base A)).tendsto_dist (hz x) (hz y)).pow 2)
    (fun i x => r i ((Ls i).map x)) (fun x => hc (hz x))
    (.of_forall fun i => (hm i _ k).resize (r i))

end OAI.NumberTheory.Langlands.EN.LiftGeo

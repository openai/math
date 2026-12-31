module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Vertical
public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Bedding
public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Rows
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSeatedAPI
public import OAI.NumberTheory.Langlands.ED.Mix.FairAPI.FairAPI
import OAI.NumberTheory.Langlands.Profile.MeanOps

/-! # Renewal pairing with references -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac

open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {I : Type} {U : UFrame I} {S : Arith}
variable {p : Passage U (fun _ => R) S} {φ : Map R S}
variable {Q : PrimePlaces S} {t' : Tape Q L}
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {d : Type} [Fintype d]

variable [S.NeutralTensor]
variable [Division.Laws] [PencilExtension.{0}]
variable [Mix.FairAPI] [DeviationAPI]
variable [U.CI] [LiftRules p]

lemma spring
    (h : Provision l m false) (turf : Terrain l' m' s') (rates : SameRates l l')
    (lift : ∀ B : Diagram Unit S.B, ∃ Y, Lands p Y B)
    {X : Raise I m false d} {F : Parade Q L G d}
    (g : Gala l' m' s' realWidths F) (sh : Set.EqOn F.shift X.r realWidths)
    {J : Padding I m false} (j : J.Valid p X.v)
    (e : Seated p m false l l' (bed X J).c (bed X J).X F) :
    Spring p l' m' s' X F := by
  let := turf.floor.ambient
  refine ⟨g,sh,?_⟩
  intro w f A hf hp b x v a ref
  obtain ⟨B,hb,rfl⟩ := ref.family
  obtain ⟨Y,y⟩ := lift B
  obtain ⟨hc,eq⟩ := slot_mark turf g x hf hp b
  have one : GaussRat.toComplex ∘ (1 : Unit → GaussRat) = 1 := by
    funext; simp
  simp_rw [mul_comm (a _) (f _)]
  refine ⟨f.integrable_smul_continuous ref.continuous,?_⟩
  rw [← eq, eq_div_iff hp.ne', mul_comm, ← one]
  have seat := lands_day (show Lands _ _ _ from ⟨e.landing w hf⟩) x
  refine Mix.FairAPI.pairing h turf.valid 2 1 (fun i => path ((bed X J).X i) x)
    (bed X J).v (bed X J).c w (rates.slotOK.symm ▸ hf)
    hc seat hb y ref.continuous ?_
  intro z t hz hz'
  obtain ⟨A',ha,ip⟩ := ref.pair hz hz'
  obtain ⟨C,D,land,_,hd,i,ed⟩ := ha.move hz turf.valid j
  obtain ⟨hc',ec⟩ := day_mark turf.valid x hd i
  exact ⟨_,hc',lands_day land x,by rw [one]; erw [ec,ed,ip]⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden

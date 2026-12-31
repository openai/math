module

public import OAI.NumberTheory.Langlands.MotionContact
public import OAI.NumberTheory.Langlands.OnContact
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Base

/-! Set up the abstract local-law framework for place contacts. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory FundamentalCurve.LocalLaw

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]

/-- Local-law setup on a closed subgroup. -/
@[instance_reducible] def GoodContact.setup {D : ClosedSubgroup (TimeGroup G)} {μ : Measure (TimeGroup G)}
    (h : GoodContact D μ) {p : ℝ} (hp : TimeGroup.HasPeriod D p) : Setup D where
  isTopologicalGroup := inferInstance
  borelSpace := inferInstance
  t2Space := inferInstance
  locallyCompactSpace := inferInstance
  secondCountableTopology := inferInstance
  time := TimeGroup.tau D
  period := p
  vol := TimeGroup.beta D
  lam := TimeGroup.onSubgroup D μ
  time_mul := TimeGroup.tau_mul D
  continuous_time := TimeGroup.continuous_tau D
  isProperMap_time := TimeGroup.proper_tau D
  period_nonneg := hp.nonneg
  isHaar_vol := inferInstance
  locallyFiniteOff_lam _ := fun hK => h.finite_onSubgroup.lt_top hK

namespace PlacePt

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] (x : PlacePt K)

/-- Local-law setup on the stabilizer. -/
@[instance_reducible] def setup : Setup x.D :=
  x.good_contact.setup x.hasPeriod

/-- Local-law setup on the image stabilizer in a compact level. -/
@[instance_reducible] def setupOn (q : K →ₜ* G) : Setup (x.DOn q) :=
  (x.good_contactOn q).setup (x.hasPeriod_DOn q)

lemma setupOn_lam (q : K →ₜ* G) :
    (x.setupOn q).lam = mapOffOne (x.toDOn q) x.setup.lam :=
  (x.good_contact.push_onSubgroup q (x.toDOn q) (fun _ => rfl)).symm

lemma setupOn_vol (q : K →ₜ* G) :
    MeasurePreserving (x.toDOn q) x.setup.vol (x.setupOn q).vol :=
  TimeGroup.beta_preserving _ (x.surjective_toDOn q) (fun _ => rfl) x.hasPeriod

lemma preserving_lam : MeasurePreserving (Subtype.val : x.D → _) x.setup.lam x.contact :=
  x.good_contact.preserving_subtype

lemma preserving_lamOn (q : K →ₜ* G) :
    MeasurePreserving (Subtype.val : x.DOn q → _) (x.setupOn q).lam (x.contactOn q) :=
  (x.good_contactOn q).preserving_subtype

lemma finite_lam : FiniteOffOne x.setup.lam :=
  x.good_contact.finite_onSubgroup

lemma finite_lamOn (q : K →ₜ* G) : FiniteOffOne (x.setupOn q).lam :=
  (x.good_contactOn q).finite_onSubgroup

end PlacePt
end OAI.NumberTheory.Langlands

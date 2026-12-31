module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBoxes.Boxes
public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FromBoxes
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.SlitLaws
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.RealBound
import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Inputs

/-!
# Assembling the local contact laws
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open _root_.MeasureTheory Set _root_.Topology LocalLaw

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

private lemma vol_inv (x : PlacePt K)
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] (q : K →ₜ* G) :
    (x.setupOn q).vol.IsInvInvariant :=
  inferInstanceAs ((TimeGroup.beta (x.DOn q)).IsInvInvariant)

variable [ContactBoxes K] [ContactMarginal K]
  (hb : FromBoxes)

include hb

private lemma finite (hs : FiniteSlitLaw)
    (x : PlacePt K) (hp : 0 < x.rational.period)
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] (q : K →ₜ* G) :
    letI := x.setupOn q
    FiniteLaw (x.DOn q) := by
  let := x.setupOn q
  obtain ⟨F,hF⟩ := ContactBoxes.exists_boxes x q
  have hh := finiteHyp x q hp
  obtain ⟨E,h1,h2,h3⟩ := hb.finite _ F hh (vol_inv x q) (x.finite_lamOn q).zero hF
  exact hs _ E hh h1 h2 h3

variable [ContactPlus K]
  (sm : ∀ U ∈ 𝓝 (1 : K), ∃ q : LieQuotient K, (q.kernel : Set K) ⊆ U)

include sm

private lemma real (hs : RealSlitLaw) (x : PlacePt K) (hp : x.rational.period = 0) :
    letI := x.setup; RealBound x.D := by
  apply realBound_of_small
  intro U hU
  obtain ⟨H,hH⟩ := ContactPlus.plus x hp
  obtain ⟨q,hq⟩ := sm _ (Filter.inter_mem hU (H.isOpen.mem_nhds (one_mem H)))
  refine ⟨q.G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    q.proj, (fun k e => (hq ((q.proj_eq_one _).mp e)).1), ?_⟩
  let := x.setupOn q.proj
  obtain ⟨F,hF⟩ := ContactBoxes.exists_boxes x q.proj
  have hh := realHyp x q.proj hp H hH q.proj_surjective
    (fun k e => (hq ((q.proj_eq_one _).mp e)).2)
  obtain ⟨E,h1,h2,h3⟩ := hb.real _ F hh (vol_inv x q.proj) (x.finite_lamOn q.proj).zero hF
  exact hs _ E hh h1 h2 h3

/-- Local laws from the box-to-arrays and slit-law modules. `sm` is the small
Lie quotient kernel property from Peter–Weyl. -/
public theorem localLaws (hf : FiniteSlitLaw) (hr : RealSlitLaw) : LocalLaws K where
  finite := finite hb hf
  real := real hb sm hr
  realOn := by
    intro x hp _ _ _ _ _ _ _ _ _ q
    exact realBoundOn x q (real hb sm hr x hp)

end OAI.NumberTheory.Langlands.FundamentalCurve.Contact

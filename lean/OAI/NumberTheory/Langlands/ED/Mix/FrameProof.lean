module

public import OAI.NumberTheory.Langlands.ED.Mix.HeightMixFrameAPI
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Mix.HeightCylinderAPI
public import OAI.NumberTheory.Langlands.Provision
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
import OAI.NumberTheory.Langlands.ED.Mix.RenewalRate
import OAI.NumberTheory.Langlands.ED.Mix.Frame.Valid.FrameTotals
import OAI.NumberTheory.Langlands.ED.Mix.Train.TrainSound

/-! # Frame renewal -/

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith FundamentalCurve WireSys Filter Topology

private theorem Train.Hits.lands [Division] {I : Type} {U : UFrame I}
    {G : Type} [Group G] [TopologicalSpace G]
    {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {m : PrimeMotion P G} {c : Bool}
    {S : Arith} {p : Passage U (fun _ => R) S}
    {d e : Type} [Fintype d] [Fintype e] {B : Diagram e S.B} {W : S.Bundle} {κ : Type}
    {T : Train p m c d B W κ} {F : Frame d B W.inB κ}
    {a : I → AddMap (m.horiz c).R R} {M : ∀ i, (a i).Mover (m.horiz c).F R.nInclT}
    (hit : T.Hits M F) :
    Lands p (fun i => (T.X i).post (a i)) F.A :=
  ⟨hit.choose⟩

public theorem FrameAPI.of_cylinder [Division] [Division.Laws] [PencilExtension.{0}]
    [CylinderAPI] [ProvisionAPI] [SetupPricesAPI] [RelAPI] [BasedTestAPI] :
    FrameAPI := by
  constructor
  intro G _ _ _ _ _ L I U _ R _ P t S p s m l h hs cl d e _ _ x y B hb W κ _ T v c w g hg
    F hf slot u fee co moved j
  replace h := h.provision cl
  obtain ⟨A,_,base,_⟩ := moved (r := 1) tendsto_const_nhds Set.finite_range_const.isCompact.closure
  have b := baseline_of_lands h base.lands
  have sl := hf.totals hs hb x y
  obtain ⟨r,deg⟩ := b.slot h hg slot.lands (-twice x)
  rw [r,deg] at sl
  refine sl.settle (u := u) co ?_ ?_ j
  · intro z
    obtain ⟨D,hD,hit,em,eq⟩ := moved (r := z) tendsto_const_nhds
      Set.finite_range_const.isCompact.closure
    obtain ⟨r,deg⟩ := b.moved h tendsto_const_nhds hit.lands (-twice x)
    rw [← r, ← deg, ← funext em, ← funext (fun i => funext (eq i))]
    exact hD.totals hs hb x y
  · intro i neg
    have rd : T.Ready :=
      T.ready_of_hits h.horiz.toValid h.translate base
    obtain ⟨K⟩ := exists_pattern (conjugate x (if neg then -y else y))
    refine renewal_bound h (T.cylinder K i) v c w hg (co i neg)
      (T.sound rd K i (fun _ => (slot_facts h hg).mover.toValid) hs hf slot) ?_
    intro z r hz hc
    obtain ⟨D,hD,hit,em,eq⟩ := moved hz hc
    rw [← em, ← eq]
    exact T.sound rd K i (fun j => (m.coh_movedMover ..).toValid) hs hD hit

end OAI.NumberTheory.Langlands.ED.Mix

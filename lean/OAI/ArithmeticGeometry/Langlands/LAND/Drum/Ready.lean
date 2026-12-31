module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Eligible
public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Air
public import OAI.ArithmeticGeometry.Langlands.LAND.Supply

/-! # One catalog forcing all certificates -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor
open scoped RealInnerProductSpace
namespace Drum

open NumberTheory.Langlands

private structure Line where
  d : ℕ
  r : Ruler (Grid d)
  i : Finset ℕ
  y : i → Grid d
  ε : ℝ
  n : ℕ
  G : Finset (MatIso (Word n i) (Word n i))
  M : ℝ

private def Line.body (l : Line) : Parcel := parcel l.r l.y l.ε l.G l.M

theorem supply [LMS.CompletionTheory.{0}] [PlacementAPI]
    [ScoreAPI] [VolXAPI] [WireAPI] [RawXPG]
    [Coupon.VoucherAPI] [RepDescent.{0}] [BT.AptAPI.{0}]
    [Fork.Kit] [Charts.Volume.SharpAPI.{0}] (conv : LMS.ConvolutionAPI.{0})
    (ad : Adelic Air .all ∅)
    (loan : ∀ {r : Runway Air} {pool g} (c : Catalog), Underwritten r pool g →
      (∀ i, Eligible r pool g (c.parcel i)) → FieldGain c.Open) :
    CertSupply := by
  obtain ⟨g,hg⟩ := @ad (AlgClosure ℚ) _ _ (AlgClosure.instIsAlgClosure ℚ)
  have geo : Geo (Air.e 1) g := ⟨Air.unit _,hg.toMetricLaw⟩
  have under : Underwritten (runway (Air.e 1)) Air.pool g := by
    obtain ⟨z,hz,hf,hv⟩ := plane (Air.unit 1) (Air.unit 0) (by simp [Air.dot])
    refine ⟨hg,⟨z,hz,hf,?_⟩,Air.cover⟩
    rw [hv]
    simpa [Air.vertices] using Air.node (.inl 0)
  let Good := Eligible (runway (Air.e 1)) Air.pool g
  let c : Catalog := ⟨{l : Line // Good l.body}, fun l ↦ l.val.body⟩
  refine ⟨c,loan c under (fun i ↦ i.property),?_⟩

  intro _ _ _ _ S won d
  obtain ⟨r,h⟩ := ready conv geo hg.homogeneous (Air.lift d) Air.perp Air.local_pool
  refine ⟨r,fun i y ε he q ↦ ?_⟩
  filter_upwards [h i y ε he q] with n hn G hG t ht
  obtain ⟨M,hm⟩ := hn G hG
  let l : Line := ⟨d,r,i,y,ε,n,G,M⟩
  obtain ⟨A,dim,w⟩ := won ⟨l,hm⟩ t ht
  change (parcel r y ε G M).Won S A t at w
  obtain ⟨x,hx⟩ := cert_of_won ht w
  exact ⟨A,x,dim,hx⟩

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND

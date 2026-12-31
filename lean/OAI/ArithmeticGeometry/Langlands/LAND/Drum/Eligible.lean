module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Issue
public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Fan
public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Measure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RawXPG.RawPG

/-! # Eligibility at depth -/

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

variable {S E : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def BoardReady (a : S) (g : Price S (AlgClosure ℚ)) (big : Set S) (r : Ruler E) : Prop :=
  ∀ (i : Finset ℕ) (y : i → E) (ε : ℝ), 0 < ε → ∀ q : ℕ,
    ∀ᶠ n in atTop, ∀ G : Finset (MatIso (Word n i) (Word n i)), G.card ≤ q →
      ∃ M, Eligible (runway a) big g (parcel r y ε G M)

variable [ScoreAPI] [VolXAPI] [WireAPI] [RawXPG]
    [Coupon.VoucherAPI] [RepDescent.{0}] [BT.AptAPI.{0}]
    [Fork.Kit] [Charts.Volume.SharpAPI.{0}] (conv : LMS.ConvolutionAPI.{0})
include conv

lemma ready [PlacementAPI] {a : S} {g : Price S (AlgClosure ℚ)}
    (geo : Geo a g) (hom : g.Homogeneous)
    (T : E →ₗᵢ[ℝ] S) (ht : ∀ x, ⟪a,T x⟫ = 0)
    {big : Set S} (loc : ∀ x, ∀ᶠ t in 𝓝 (0:ℝ), t • T x ∈ big) :
    ∃ r : Ruler E, BoardReady a g big r := by
  obtain ⟨r,h⟩ := measure geo hom T ht
  refine ⟨r, fun i y ε he q ↦ ?_⟩
  let z := Double.color y
  let w := T ∘ z

  obtain ⟨H,⟨t⟩,rg,hH⟩ := ((tight_exists ε he).and ((depth_range w).and
    (eventually_ge_atTop 1))).exists
  have small : crumb H ≤ 1 := pow_le_one₀
    (inv_nonneg.mpr t.Hpos.le) (inv_le_one_of_one_le₀ hH)
  filter_upwards [rg,(h z).late t.Hpos t.dpos,(cap_tend w).eventually
    (batch_issue (r := r) (y := y) (S := S) conv q t small)] with n rg late issue G hG
  refine ⟨cap w n,?_⟩
  intro K _ law
  have st : Tendsto (fun s ↦ s / depth n) (𝓝[>] 0) (𝓝 0) :=
    (by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (x := 𝓝 (0:ℝ)))).div_const (depth n))
  have ev : ∀ᶠ s in 𝓝[>] 0, ∀ j, (s / depth n) • w j ∈ big :=
    eventually_all.mpr fun j ↦ st.eventually (loc (z j))
  filter_upwards [ev,self_mem_nhdsWithin] with s hs sp
  let u := s / depth n
  have up : 0 < u := div_pos sp (depth_pos _)
  have gq : Geo a (g.over K.emb) := ⟨geo.unit,law⟩
  have cv := range_cover a (u • w)
  have res := gq.vol.reserve _ _ (cv.2 _ _ law rfl)
  have e : u * depth n = s := div_mul_cancel₀ _ (depth_pos n).ne'

  rw [← e]
  exact issue G hG (batch K.emb geo gq rfl hom up ht late rg) gq.raw res
    (RawXPG.price (isom geo.unit) law) (wires_support _ _) (rg.smul up).reserve
    (by rintro _ ⟨j,rfl⟩; exact hs j)

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND

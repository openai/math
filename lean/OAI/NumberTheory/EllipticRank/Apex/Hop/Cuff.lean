module
public import OAI.NumberTheory.EllipticRank.Apex.Prism.API
public import OAI.NumberTheory.EllipticRank.Apex.Prism.Cuts
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Mass
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace Hop

open MeasureTheory OAI.NumberTheory.RankCircuits.Momentum

variable {K : Sector ι} {v : Mom ι} {q c h : ℝ}

/-- Closed collar on a possibly shifted cone. Inputs will use no shift;
output shift ensures interior coverage. -/
def cuff (K : Sector ι) (v : Mom ι) (c h : ℝ) :=
  {p | p none ∈ Icc (c - c*h/2) (c + c*h/2)} ∩ {p | p-v ∈ K.cone}

lemma cuff_open :
    interior (cuff K v c h) =
      {p | p none ∈ Ioo (c - c*h/2) (c + c*h/2)} ∩ {p | p-v ∈ interior K.cone} := by
  rw [cuff,interior_inter]
  change interior ((fun p : Mom ι => p none) ⁻¹' _) ∩
      interior ((Homeomorph.subRight v) ⁻¹' K.cone) = _
  rw [← (isOpenMap_eval none).preimage_interior_eq_interior_preimage
    (continuous_apply none),interior_Icc,← Homeomorph.preimage_interior]
  rfl

lemma cuff_vert {p} (hp : p ∈ cuff K v c h) : |p none - c| ≤ c*h/2 := by
  cash [hp.1.1,hp.1.2]

lemma cuff_cone (hv : v ∈ K.cone) {p} (hp : p ∈ cuff K v c h) :
    p ∈ K.cone := by simpa using Sector.add hp.2 hv

variable {γ : Type} {a : γ}

def spot (K : Sector ι) (v : Mom ι) (c h : ℝ) (a : γ) : Spot ι γ :=
  ⟨cuff K v c h, a,fun _ => 0,fun _ => 0⟩

lemma spot_good (hc : 0 < c) (hh : h ≤ 1) (hv : v ∈ K.cone) :
    (spot K v c h a).Good := by
  refine ⟨(K.cone_slice_compact (c+c*h/2)).of_isClosed_subset
    ((isClosed_Icc.preimage (continuous_apply _)).inter
      (K.cone_closed.preimage (continuous_id'.sub continuous_const)))
    (fun p hp => ⟨cuff_cone hv hp,hp.1.2⟩),?_,continuous_const,continuous_const⟩
  have lo : 0 < c-c*h/2 := by cash
  change Cell (interior (cuff K v c h))
  rw [cuff_open]
  apply Cell.inside
  · exact (Cell.away lo).cut (coord none) (c+c*h/2)
      (fun (e : c-c*h/2 < 0) => False.elim (lo.asymm e))
  · exact fun hp => False.elim (lo.asymm hp.1)

lemma angular_interior (K : Sector ι) :
    angular ι (interior (K : Set (Slope ι))) = ENNReal.ofReal K.mass := by
  rw [Sector.mass,ofReal_measureReal (measure_ne_top _ _)]
  exact measure_interior_of_null_frontier (angular_frontier K.convex)

/-- Rate available from collar by polar integration. -/
lemma spot_offers {b : ℝ} (hc : 0 < c) (h0 : 0 < h) (hh : h ≤ q)
    (hq : q ≤ 1/10) (hb : b ≤ (1-4*q)*h/c*K.mass) :
    (spot K 0 c h a).Offers b := by
  let L := Ioo (c-c*h/2) (c+c*h/2)
  let D := interior (cuff K 0 c h)
  have mD : MeasurableSet D := isOpen_interior.measurableSet
  have pos {r} (hr : r ∈ L) : 0 < r := by cash [hr.1]
  change _ < Λ (Space ι) (mom ι ⁻¹' D)
  rw [← lintegral_indicator_one (mD.preimage (mom ι).continuous.measurable)]
  change _ < ∫⁻ p, D.indicator (fun _ => 1) (mom ι p) ∂Λ (Space ι)
  rw [lambda_polar (by fun_prop) (by
    intro p hp
    exact indicator_of_notMem (fun hD => hp.not_gt
      (pos (by rw [show D = _ from cuff_open] at hD; exact hD.1))) _)]
  let i := ENNReal.ofReal (((c+c*h/2)^2)⁻¹)
  refine lt_of_lt_of_le (b := ∫⁻ _ in L, ∫⁻ _ in interior
    (K : Set (Slope ι)), i ∂angular ι) ?_ ?_
  · rw [setLIntegral_const,setLIntegral_const,angular_interior,
      Real.volume_Ioo,show c+c*h/2-(c-c*h/2) = c*h by ring]
    unfold i
    have := K.mass_pos
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    apply lt_of_le_of_lt hb
    rw [show c+c*h/2 = c * (1+h/2) by ring]
    field_simp
    cash
  · refine le_trans ?_ (lintegral_mono_set (show L ⊆ Ioi 0 from fun _ => pos))
    refine setLIntegral_mono' measurableSet_Ioo fun r hr =>
      le_trans ?_ (setLIntegral_le_lintegral (interior (K : Set (Slope ι))) _)
    refine setLIntegral_mono' isOpen_interior.measurableSet fun x hx => ?_
    have hx' : r • dir x ∈ D := by
      unfold D
      rw [cuff_open]
      refine ⟨?_,?_⟩
      · simpa [L] using hr
      · simpa using Sector.smul_interior (pos hr) (by simpa using hx :
          dir x ∈ interior K.cone)
    rw [indicator_of_mem hx',mul_one]
    exact ENNReal.ofReal_le_ofReal (by cash [hr.2,pos hr])

end Hop
end OAI.NumberTheory.EllipticRank.Apex

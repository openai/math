module

public import OAI.ArithmeticGeometry.Langlands.MarkerAPI
public import OAI.NumberTheory.Langlands.GrunwaldAPI
import OAI.NumberTheory.Langlands.FRep.Marker

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

/-- Marked induction from the arithmetic marker. -/
public theorem markerAPI [GrunwaldAPI] : MarkerAPI := by
  constructor
  intro k F _ _ _ _ _ e s hs hr
  let T (X : FRep k (AbsGal F)) := {v | X.UnramifiedAt v}ᶜ
  let S := ⋃ X ∈ s, T X
  have hf : S.Finite := hs.biUnion hr
  obtain ⟨χ,ho,h2,_,m,hprim,hm,hg⟩ := GrunwaldAPI.exists_marker e k
    ⟨2,Nat.prime_two⟩ S hf
  have good X (hX : X ∈ s) v (hv : v ∉ S) : X.UnramifiedAt v := by
    by_contra h
    exact hv (Set.mem_biUnion hX (show v ∈ T X from h))
  refine ⟨χ,ho,h2,fun X hX Y hY => FRep.homDim_ind_twist_marker
      (e.injective_galMap e.finite) (hprim.ne_one (by decide)) ?_ ?_⟩
  · obtain ⟨v,hv,n,hn,rfl⟩ := hm
    exact good X hX v hv n hn
  · intro g hg'
    obtain ⟨m',he,h1,v,hv,n,hn,hc⟩ := hg g hg'
    refine ⟨m',he,h1,?_⟩
    have h : Y.ρ (v.loc.galMap n) = 1 := good Y hY v hv n hn
    obtain ⟨d,rfl⟩ := isConj_iff.mp hc
    rw [map_mul, map_mul, h, mul_one, ← map_mul, mul_inv_cancel, map_one]

end OAI.ArithmeticGeometry.Langlands

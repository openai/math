module

public import OAI.NumberTheory.Langlands.Duality.EulerGlobal
import OAI.NumberTheory.Langlands.ClosureHom.Coset
import OAI.NumberTheory.Langlands.Place.Prolongation
import OAI.NumberTheory.Langlands.RingHom.IsGalois.GalRestrict

/-! Closing the decomposition input for global Euler. -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

public theorem decomposition : Decomposition := by
  intro K L _ _ _ _ f hf e he q hq v
  let i := v.loc.bar.comp e
  have hi x : i (f x) = algebraMap v.Comp _ (algebraMap K v.Comp x) := by
    change v.loc.bar _ = _
    rw [he,v.loc.commutes,v.loc_base]
  have hiq a x : i (q (v.loc.galMap a) x) = a (i x) := by
    change v.loc.bar _ = _
    rw [hq,v.loc.bar_galMap]
    rfl
  refine ⟨Place.ofEmb i,Place.ext (fun x => ?_),?_,?_⟩
  · rw [Place.abv_restrict,Place.abv_ofEmb,hi,norm_algebraMap'',v.norm_algebraMap]
  · intro u hu
    let := f.toAlgebra
    obtain ⟨j,hj,h⟩ := ClosureHom.realize_abs (algebraMap K v.Comp) v.denseRange u.abv
      (fun x => by rw [show algebraMap K L = f from rfl, ← Place.abv_restrict,hu,v.norm_algebraMap])
    obtain ⟨g,hg⟩ := hf.exists_pre i j (RingHom.ext (fun x => (hi x).trans (hj x).symm))
    refine ⟨g, Place.ext fun x => ?_⟩
    rw [Place.abv_restrict,Place.abv_ofEmb]
    exact (congrArg _ (hg x)).trans (h x)
  · intro g
    let j := i.comp g.toRingHom
    have hj x : j (f x) = algebraMap v.Comp _ (algebraMap K v.Comp x) :=
      (congrArg i (g.fix x)).trans (hi x)
    have h : (Place.ofEmb i).restrict g.toRingHom = Place.ofEmb j :=
      Place.ext fun x => by rw [Place.abv_restrict,Place.abv_ofEmb,Place.abv_ofEmb]; rfl
    rw [h,eq_comm,ClosureHom.ofEmb_eq_iff f _ v.denseRange hi hj]
    refine exists_congr fun a => ?_
    constructor
    · intro ha
      exact RingHom.Gal.ext (fun x => i.injective ((hiq a x).trans (ha x)))
    · intro ha x
      change _ = i (g x)
      rw [← ha,hiq]

end OAI.NumberTheory.Langlands.Duality

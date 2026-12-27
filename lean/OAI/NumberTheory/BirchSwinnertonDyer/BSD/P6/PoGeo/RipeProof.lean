module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Packet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.RootResult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen.Award
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Reserve.Reserve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky.SkyBadge

/-!
# From root potency and Pollen awards to ripe objects
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Plate

theorem reserve_ripe {V : Type} [AddCommGroup V] [Module ℚ V]
    (h : ToricRule) (X : Rzn V) (hx : X.Eligible) :
    ∃ (b : ℤ) (Y : Rzn.Obj), (X.twist b).Piece Y.X ∧ Ripe Y.X := by
  obtain ⟨n,b,t,hn,hp,hx⟩ := piece_potent X hx
  obtain ⟨u,hu⟩ := Pollen.awards
  refine ⟨t,⟨_,U.center b.g⟩,hx,Reserve.ripe (u := u) h hn hp.rank ?_ ?_⟩
  · intro v hv w hw hne r hr
    obtain ⟨N,p,hb,hf⟩ := (hu n r hn hr b).2 hp v hv w hw
    refine ⟨N,_,b,p,hb,?_⟩
    intro L t a k F hs hk hp
    obtain ⟨S⟩ := nonempty_sky hn F t a
    obtain ⟨jet,j,wish⟩ := hf L t a k F hs hk hp S
    exact j.column S.band (S.fertile jet) hne S.top wish
  · intro m hm r hr
    obtain ⟨b,ho,e,he⟩ := exists_toric m hm
    obtain ⟨N,p,hb,hf⟩ := (hu m r hm hr b).1 ho
    refine ⟨N,_,b,p,hb,?_⟩
    intro L t a k F hs hk hp
    obtain ⟨S⟩ := nonempty_sky hm F t a
    obtain ⟨jet,j,hne⟩ := hf L t a k F hs hk hp S
    exact ⟨_,inferInstance,inferInstance,S.seed,S.fertile jet,
      j.toric S.band S.polar S.top e he.leaf hne⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

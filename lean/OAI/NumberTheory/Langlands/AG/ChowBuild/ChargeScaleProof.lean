module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.ChargeScale
public import OAI.NumberTheory.Langlands.AG.ChowBuild.CapRoot
public import OAI.NumberTheory.Langlands.AG.FrCompare

/-!
# Frobenius push-cap compatibility
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

open WK

variable [ChowField k]
local notation "p" => ringChar k

variable [RootGeoAPI k] [FlatRoot k] [QC.RootEfface k]
variable [HigherAPI] [GBasic k] [GRootAPI k] [GPushAPI k] [GFrAPI k]
variable [CapAPI k] [CapProjectionAPI k]

theorem gChargeScale : GChargeScale k where
  fr {X Y} _ _ {s i} hi x z := by
    apply hi.bijective.1
    rw [← G.fr_push p hi.proper hi.maps,hi.push_capDev,hi.push_capDev,
      G.fr_root p,G.fr_root p,root_cap,WK.root_frobPull]
    have := RootGeoAPI.qp p X
    exact (CapProjectionAPI.cap_proj (RootGeoAPI.proper p X) .rfl (fun _ h => h)
      (fun _ h => h) Set.inter_subset_left Set.inter_subset_left _ _).symm

end ChowBuild
end OAI.NumberTheory.Langlands.AG

module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Bundle

/-! # Kernel of a bundle map -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

namespace Bundle

variable {X Y : Scheme.{0}} {F G H : Bundle X} {R S : Type} [CommRing R] [IsLocalRing R]

def Hom.kernel (u : F.Hom G) : Bundle X where
  fiber x := LinearMap.ker (u.app x)
  map φ e := (F.map φ e).restrict (fun m hm => by
    rw [LinearMap.mem_ker, u.natural, LinearMap.mem_ker.mp hm, map_zero])
  acg _ := inferInstance
  mod _ := inferInstance
  map_id _ := Subtype.ext (F.map_id _)
  map_map φ h ψ g m := Subtype.ext (F.map_map φ h ψ g m.val)

def Hom.incl (u : F.Hom G) : u.kernel.Hom F where
  app _ := Submodule.subtype _
  natural _ _ _ := rfl

def Hom.lift (u : F.Hom G) (v : H.Hom F)
    (zero : ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R) (m : H.fiber x),
      u.app x (v.app x m) = 0) : H.Hom u.kernel where
  app x := (v.app x).codRestrict (LinearMap.ker _) (fun m => zero x m)
  natural φ e m := Subtype.ext (v.natural φ e m)

end Bundle

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

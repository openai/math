import OAI.Geometry.ExoticSphere.Disk.PlanarComposition

/-!
Extension data specify an evaluation on larger disk layouts.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace DiskSubstitution

open Disk.Matching Disk.Barrel Skein.TangleCategory Skein.SignedDisk

def PlanarSubstitution : Prop :=
  ∀ {T : TangleOperations} {Y : Juxtaposition T} {F : Skein.TangleOperad} {P : F.OperadLaws}
    {Q : GradedRealization F},
    Q.CompositionLaws P Y →
    ∀ {J : Type} [Finite J] {p : J → Ends} {q c w} (k : Disk.Barrel.Configuration p q c w),
    k.Planar → Q.Plugs P k

def PlanarSubstitution.planarEvaluation (e : PlanarSubstitution) {T : TangleOperations}
    {Y : Juxtaposition T}
    {F : Skein.TangleOperad} {P : F.OperadLaws} {Q : GradedRealization F}
      (h : Q.CompositionLaws P Y) :
    PlanarRealization F P where
  toGradedRealization := Q
  stitch := h.stitch
  flat := h.flat
  plug := e h

end DiskSubstitution

end

end OAI.Geometry.ExoticSphere

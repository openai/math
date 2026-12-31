module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSym
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsStationAPI

/-!
# Cone multipliers and the free dispersion

Symbolic properties used in the stationary and perturbed constructions
(ADS X local, especially the pole formulas). We can cut off conically in
each sign of the tensor bundle, including with the TT projection.
We also have the free operator, modified off cone near the temporal axis
to have smooth symbol there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open RM Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

def freeDiag (ζ : V 4) : Matrix WaveIx WaveIx ℂ :=
  Matrix.diagonal fun k => freeDisp k.1 (-ζ 0) (rad (space ζ))

def ttConeDiag (a b : ℝ) (ζ : V 4) : Matrix WaveIx WaveIx ℂ :=
  ttMat (space ζ) * coneDiag a b ζ

class ConeAPI : Prop where
  compact_freeDiag : CompactSym 1 (fun _ _ => freeDiag)
  compact_coneDiag {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    CompactSym 0 (fun _ _ => coneDiag a b)
  compact_ttConeDiag {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    CompactSym 0 (fun _ _ => ttConeDiag a b)

  station_opD : Station 1 opD
  station_cone {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Station 0 (coneBump a b)
  station_ttCone {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Station 0 (projectTT ⊚ coneBump a b)

  principal_opD [HPeriod] :
    Principal .base 1 1 opD (fun _ => freeDiag)
  principal_cone [HPeriod] {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Principal .base 1 0 (coneBump a b) (fun _ => coneDiag a b)
  principal_ttCone [HPeriod] {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Principal .base 1 0 (projectTT ⊚ coneBump a b) (fun _ => ttConeDiag a b)

  rough_cone [HPeriod] {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (i j : Lane) :
    Rough .base 1 0 i j (coneBump a b)
  rough_ttCone [HPeriod] {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (i j : Lane) :
    Rough .base 1 0 i j (projectTT ⊚ coneBump a b)

export ConeAPI (compact_freeDiag compact_coneDiag compact_ttConeDiag
  station_opD station_cone station_ttCone
  principal_opD principal_cone principal_ttCone rough_cone rough_ttCone)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

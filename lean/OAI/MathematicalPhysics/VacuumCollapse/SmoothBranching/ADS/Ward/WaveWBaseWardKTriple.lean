module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKNormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyTTATF

/-!
# Cubic Taylor data on the disk

In studying the leading resonance (ADS qres), we repeatedly consider a
metric expansion on the vacuum background through order three. We use
Taylor coefficients `h, j, u` (the factorials are included). Here we
record the formal vacuum equations in this convention, and also the
operator taking the angular trace-free part of the cubic FG coefficient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

def cornerK (h : FG.Disk K K) (x : KCyl) : Collar.M3 K :=
  atf x.2.1 (FG.coef 3 h x.1 x.2.1)

open WAction in
structure Vac3 (h j u : FG.Disk K K) : Prop where
  one (x) (hx : x ∈ kTube) :
    dN kZ kBg h x = 0
  two (x) (hx : x ∈ kTube) :
    dN kZ kBg j x + (1/2 : K) • d2N kZ kBg h h x = 0
  three (x) (hx : x ∈ kTube) :
    dN kZ kBg u x + d2N kZ kBg h j x + (1/6 : K) • d3N kZ kBg h h h x = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

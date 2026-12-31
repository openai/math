module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKNormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Flux
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# From a linearized solution to a Weyl field in the zoom calculus

For instance, any linear vacuum solution with homogeneous wall condition
gives a free Weyl field on the half-cylinder with matching at the equator,
whose angular trace is the angular trace-free part of the cubic FG coefficient.
This works without a temporal ansatz.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open WAction Ext FG

section
variable [Zoom]

structure ReturnsW (h : Disk K KC) (w : KESU → WCart.R4 KC) : Prop where
  weyl (x) (hx : x ∈ kTube) :
    EE.Spot.linWeyl (base KC) h x = kZ x • WCart.disk x (w (KESU.unstereo x))
  trace (x : KCyl) :
    TT.kTrace (WCart.chiral KC.I ∘ w) x = atf x.2.1 (coef 3 h x.1 x.2.1)
  trace_other (x : KCyl) :
    TT.kTrace (WCart.chiral (-KC.I) ∘ w) x = atf x.2.1 (coef 3 h x.1 x.2.1)

structure ReturnsWK (h : Disk K K) (w : KESU → WCart.R4 KC) : Prop where
  weyl (x) (hx : x ∈ kTube) :
    (fun i j k l => KC.ofK (EE.Spot.linWeyl kBg h x i j k l)) =
      kZ x • WCart.disk x (w (KESU.unstereo x))
  trace (x : KCyl) :
    TT.kTrace (WCart.chiral KC.I ∘ w) x = (atf x.2.1 (coef 3 h x.1 x.2.1)).map KC.ofK
  trace_other (x : KCyl) :
    TT.kTrace (WCart.chiral (-KC.I) ∘ w) x = (atf x.2.1 (coef 3 h x.1 x.2.1)).map KC.ofK

structure HalfForcedW (H : Disk K KC) (w : KESU → WCart.R4 KC) : Prop where
  smooth : SmoothZ w KESU.half
  isW : ∀ x ∈ KESU.half, WCart.IsW (w x)
  plus : ∀ x ∈ KESU.half,
    TT.kD KC.I (WCart.chiral KC.I ∘ w) x = WCart.source KC.I H (KESU.stereo x)
  minus : ∀ x ∈ KESU.half,
    TT.kD (-KC.I) (WCart.chiral (-KC.I) ∘ w) x = WCart.source (-KC.I) H (KESU.stereo x)
  matching : ∀ x, KESU.z x = 0 →
    WCart.chiral KC.I (w x) = TT.kFlip (WCart.chiral (-KC.I) ∘ w) x

end

class CurlbackTheory : Prop where
  forced [Zoom] {h H : Disk K KC} :
    SmoothZ H kTube → (∀ x ∈ kTube, (H x).IsSymm) →
    (∀ x ∈ kTube, divC kZ (base KC) H x = 0) →
    SmoothZ h kTube → (∀ x ∈ kTube, (h x).IsSymm) →
    (∀ x ∈ kTube, dB kZ (base KC) h x = kZ x ^ 4 • H x) →
    (∀ t (v : KS2), Quiet h t v.1) →
    (∀ t (v : KS2), CubicTF (base KC) h t v.1) →
    ∃ w, HalfForcedW H w ∧ ReturnsW h w
  free [Zoom] {h : Disk K KC} :
    SmoothZ h kTube → (∀ x ∈ kTube, (h x).IsSymm) →
    (∀ x ∈ kTube, dN kZ (base KC) h x = 0) →
    (∀ t (v : KS2), RadialVar3 h t v.1) →
    (∀ t (v : KS2), wall h t v.1 = 0) →
    ∃ w, TT.KWeakFree w ∧ ReturnsW h w
  free_real [Zoom] {h : Disk K K} :
    SmoothZ h kTube → (∀ x ∈ kTube, (h x).IsSymm) →
    (∀ x ∈ kTube, dN kZ kBg h x = 0) →
    (∀ t (v : KS2), RadialVar3 h t v.1) →
    (∀ t (v : KS2), wall h t v.1 = 0) →
    ∃ w, TT.KWeakFree w ∧ ReturnsWK h w
  forced_real [Zoom] {h H : Disk K K} :
    SmoothZ H kTube → (∀ x ∈ kTube, (H x).IsSymm) →
    (∀ x ∈ kTube, divC kZ kBg H x = 0) → KNormal h →
    (∀ x ∈ kTube, dB kZ kBg h x = kZ x ^ 4 • H x) →
    ∃ w, HalfForcedW (fun x => (H x).map KC.ofK) w ∧ ReturnsWK h w
  fd_unstereo [Zoom] {f : KESU → KC} {x} :
    x ∈ kTube → (∃ p, Hol f (kBall p (KESU.unstereo x))) →
    ∀ i, WCart.fd (f ∘ KESU.unstereo) x i = kEderiv i f (KESU.unstereo x)
  kEderiv_stereo [Zoom] {f : (Fin 4 → K) → KC} {x} :
    x ∈ KESU.half → HolAt f (KESU.stereo x) →
    ∀ i, kEderiv i (f ∘ KESU.stereo) x = WCart.fd f (KESU.stereo x) i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWallDefs

/-!
# Covariance of graviton field and trace

Active actions: `wtime` for time translation, `wspin` for rotations. The remaining
discrete oscillator motion of interest here is `winvert`, implementing inversion
on angular wall fields. Also infinitesimal relations for the trace.
Collected as `WallMotionTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Matrix
open scoped ComplexConjugate

class WallMotionTheory : Prop where
  kGraviton_wtime [Zoom] {x : WallOsc} (hx : SoftZ x) (q t : K) (r : KS3) :
    kGraviton (wtime q x) (t,r) = kGraviton x (t-q,r)

  kGraviton_winvert [Zoom] {x : WallOsc} (hx : SoftZ x) (t : K) (r : KS3) :
    kGraviton (winvert x) (t,r) = kGraviton x (t,-r)

  kGraviton_wspin [Zoom] {x : WallOsc} (hx : SoftZ x) (s : KS3) (t : K) (r : KS3) :
    let R := s.rotate.map KC.ofK
    kGraviton (wspin s x) (t,r) = R * kGraviton x (t,s⁻¹*r*s) * Rᵀ

  kWall_wtime [Zoom] {x : WallOsc} (hx : SoftZ x) (q t : K) (v : KS2) :
    Grav.kWall (wtime q x) (t,v) = Grav.kWall x (t-q,v)

  kWall_winvert [Zoom] {x : WallOsc} (hx : SoftZ x) (t : K) (v : KS2) :
    Grav.kWall (winvert x) (t,v) = Grav.kWall x (t,-v)

  kWall_wspin [Zoom] {x : WallOsc} (hx : SoftZ x) (s : KS3) (t : K) (v : KS2) :
    let R := s.rotate.map KC.ofK
    Grav.kWall (wspin s x) (t,v) = R * Grav.kWall x (t, KS2.rotate s⁻¹ v) * Rᵀ

  kWall_wEnergy [Zoom] {x : WallOsc} (hx : SoftZ x) :
    Grav.kWall (wEnergy x) = KC.I • wdt (Grav.kWall x)

  kWall_wAng [Zoom] {x : WallOsc} (hx : SoftZ x) (b : Fin 3 → K) (p : KCyl) :
    let f := Grav.kWall x
    let A := (Matrix.of fun i j => cross3 b (Pi.single j 1) i).map KC.ofK
    Grav.kWall (wAng b x) p = (-KC.I) •
      (difZ (fun v => f (p.1, KSph.toSph v)) p.2.1 (cross3 b p.2.1) +
       (Aᵀ * f p + f p * A))

  kWallReal_energy [Zoom] {x : WallOsc} (hx : SoftZ x) (p : KCyl) :
    Grav.kWallReal ((-KC.I) • wEnergy x) p =
      difZ (fun t => Grav.kWallReal x (t,p.2)) p.1 1

  kWallReal_ang [Zoom] {x : WallOsc} (hx : SoftZ x) (b : Fin 3 → K) (p : KCyl) :
    let f := Grav.kWallReal x
    let A := Matrix.of fun i j => cross3 b (Pi.single j 1) i
    Grav.kWallReal (KC.I • wAng b x) p =
      difZ (fun v => f (p.1, KSph.toSph v)) p.2.1 (cross3 b p.2.1) +
      (Aᵀ * f p + f p * A)

  /-- Evaluating the field by coherent resolution applied in a packet chart. -/
  kGraviton_winst_stft [Zoom] {x : WallOsc} (hx : SoftZ x) (q : K) {u : K}
      (hu : 0 < u) (p : KESU) :
    kGraviton (winst q u x) p =
      ((2*K.pi)^4)⁻¹ • ∫ᶻ Z, kip2 (coherent Z) x • kGraviton (winst q u (coherent Z)) p

export WallMotionTheory (kGraviton_wtime kGraviton_winvert kGraviton_wspin
  kWall_wtime kWall_winvert kWall_wspin kWall_wEnergy kWall_wAng
  kWallReal_energy kWallReal_ang kGraviton_winst_stft)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

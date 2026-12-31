module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Rays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart

/-!
# Twistor rays over the zoom field

The incidence map to null rays on the empty cylinder, now over K,
especially for applying the optical delay law in zoomed configurations
of packet dynamics. It intertwines chart changes on twistors with those
on the cotangent bundle.

`kRay Z t` maps wall twistor `Z` to ray phase-space point on time section `t`.
`KRaysAPI` collects results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay

set_option autoImplicit false

@[expose] public section
noncomputable section

open WGeo ZoomCalc Ultra Pack KSpin
open scoped Matrix

section
variable [Zoom]

abbrev KPoint := KS3 × (Fin 3 → K)

def KValid (Z : Zond) : Prop := twHorizontal Z ∧ Z ≠ 0

def kWallQuarter : CMat 2 := qmat ((K.sqrt 2)⁻¹ • arr4 0 0 (-1) 1)

def kLeft (Z : Zond) : CVec 2 :=
  kWallQuarter *ᵥ ((2 : KC)⁻¹ • (asSpin Z.1 + KC.I • asSpin Z.2))

def kRight (Z : Zond) : CVec 2 :=
  kWallQuarterᴴ *ᵥ ((2 : KC)⁻¹ • (asSpin Z.1 - KC.I • asSpin Z.2))

def kMomentum (Z : Zond) : Fin 3 → K :=
  (2 : K) • space (nullVec (kLeft Z))

def kColQ (v : CVec 2) : Fin 4 → K :=
  firstColumn (v 0).re (v 1).re (v 0).im (v 1).im

def kPosNum (Z : Zond) (t : K) : Fin 4 → K :=
  kmulQ (kColQ (KC.phase (-t) • kLeft Z)) (kconjQ (kColQ (kRight Z)))

def kRay (Z : Zond) (t : K) : KPoint :=
  (KSph.toSph (kPosNum Z t), kMomentum Z)

def kMirror (p : KPoint) : KPoint :=
  (KS3.mirror p.1, (-KS3.rotate p.1⁻¹) *ᵥ p.2)

def kRound (s : K) (p : KPoint) : KPoint :=
  (KS3.polar s (KSph.toSph p.2) * p.1, p.2)

def kChart (x p : Fin 3 → K) : KPoint :=
  (KSph.unstereo true x,
    imQ (kmulQ (kmulQ (packQ x 1) (packQ p 0)) (packQ (-x) 1)))

end

class KRaysAPI : Prop where
  -- Incidence (nonzero horizontal)
  kRay_ne [Zoom] {Z : Zond} (h : KValid Z) (t : K) : (kRay Z t).2 ≠ 0
  kRay_energy [Zoom] {Z : Zond} (h : KValid Z) (t : K) : krad (kRay Z t).2 = twEnergy Z
  exists_kRay [Zoom] (t : K) {p : KPoint} (hp : p.2 ≠ 0) :
    ∃ Z : Zond, KValid Z ∧ kRay Z t = p
  phase [Zoom] {Z : Zond} (h : KValid Z) (s : K) : KValid (twPhase s Z)
  kRay_phase [Zoom] {Z : Zond} (h : KValid Z) (s t : K) :
    kRay (twPhase s Z) t = kRay Z t
  kRay_unique [Zoom] {Z W : Zond} {t : K} (h : KValid Z) (g : KValid W)
      (eq : kRay Z t = kRay W t) : ∃ s, W = twPhase s Z

  smul [Zoom] {Z : Zond} (h : KValid Z) {c : K} (hc : c ≠ 0) : KValid (c • Z)
  kRay_smul [Zoom] {Z : Zond} (h : KValid Z) {c : K} (hc : c ≠ 0) (t : K) :
    kRay (c • Z) t = ((kRay Z t).1, c ^ 2 • (kRay Z t).2)
  flip [Zoom] {Z : Zond} (h : KValid Z) : KValid (twFlip Z)
  kRay_flip [Zoom] {Z : Zond} (h : KValid Z) (t : K) :
    kRay (twFlip Z) t = kMirror (kRay Z t)
  rot [Zoom] {Z : Zond} (h : KValid Z) (s : K) : KValid (twRot s Z)
  kRay_rot [Zoom] {Z : Zond} (h : KValid Z) (s t : K) :
    kRay (twRot s Z) t = kRay Z (t-s)
  kRay_add [Zoom] {Z : Zond} (h : KValid Z) (t s : K) :
    kRay Z (t+s) = kRound s (kRay Z t)

  kValid_loc [Zoom] (t u : K) {z : Sp} (hz : z ≠ 0) (x : Fin 3 → K) :
    KValid (twLoc t u (z, (2 : K)⁻¹ • spSigma x z))
  kRay_loc [Zoom] (t u : K) {z : Sp} (hz : z ≠ 0) (x : Fin 3 → K) :
    kRay (twLoc t u (z, (2 : K)⁻¹ • spSigma x z)) t =
      kChart ((-u/2) • x) (erg z • (Pack.dir z).1)

  -- Transfer
  reads_kRay [Zoom] {Z : Zond} {t : K} {W : Hy Tw} {a : Hy ℝ}
      (h : KValid Z) (hz : Reads Z W) (ht : Reads t a) :
    Reads (kRay Z t) (ray W a)
  lift [Zoom] {Z : Zond} (h : KValid Z) : ∃ W : Hy Tw, Reads Z W ∧ Ev (Valid W)
  reads_kRound [Zoom] {p : KPoint} {s : K} {q : Hy Ray.Point} {a : Hy ℝ}
      (hs : Reads s a) (hp : Reads p q) (hne : p.2 ≠ 0) : Reads (kRound s p) (rRound a q)
  reads_kMirror [Zoom] {p : KPoint} {q : Hy Ray.Point} (hp : Reads p q) :
    Reads (kMirror p) (rMirror q)
  reads_kChart [Zoom] {x p : Fin 3 → K} {y q : Hy (V 3)} (hx : Reads x y) (hp : Reads p q) :
    Reads (kChart x p) (rChart y q)

  twHorizontal_of_reads [Zoom] {Z : Zond} {U : Hy Tw} (hz : Reads Z U)
      (hh : Ev (horizontal U)) : twHorizontal Z
  reads_twX [Zoom] {Z W : Zond} {U X : Hy Tw} (h : Reads Z U) (g : Reads W X) :
    Reads (twX Z W) (crossX U X)
  reads_twY [Zoom] {Z W : Zond} {U X : Hy Tw} (h : Reads Z U) (g : Reads W X) :
    Reads (twY Z W) (crossY U X)
  reads_twEnergy [Zoom] {Z : Zond} {U : Hy Tw} (h : Reads Z U) :
    Reads (twEnergy Z) (rtEnergy U)

export KRaysAPI (kRay_ne kRay_energy exists_kRay kRay_phase kRay_unique
  kRay_smul kRay_flip kRay_rot kRay_add kValid_loc kRay_loc
  reads_kRay reads_kRound reads_kMirror reads_kChart
  twHorizontal_of_reads reads_twX reads_twY reads_twEnergy)
namespace KValid
export KRaysAPI (phase smul flip rot lift)
end KValid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay

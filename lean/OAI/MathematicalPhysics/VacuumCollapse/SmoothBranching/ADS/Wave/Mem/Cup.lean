module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Menu
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFKinematics

/-!
# Bowl normalization

Reflecting proof, change of variables on a transverse section.
We use width parameters

* r for ℓ,
* e for the inverse square root of physical frequency,
* p for longitude.

Normalized variables have symmetric extent/bandwidth p−e. Going to
physical variables changes the extent and bandwidth oppositely. Sharp
longitude bandwidth is preserved with a condition on oscillation of
frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

section
variable [Zoom]

/-- Put a profile in normal form at one longitude. -/
def qStd (β f : K) (u : Y → KC) : Y → KC :=
  K.sqrt f • qDil (K.sqrt (|β| * f)) u

/-- Inverse of `qStd`. -/
def qPhys (β f : K) (u : Y → KC) : Y → KC :=
  (K.sqrt f)⁻¹ • qDil (K.sqrt (|β| * f))⁻¹ u

/-- The bowl frequencies, at width p. For `osc`, if 2(p−e)≤p, it's
enough to have a Lipschitz bound relative to frequency scale. -/
structure Bowl.Fit (p r e : ℝ) (a : Bowl) : Prop where
  width : e ≤ p
  beta : ExactPrice 0 a.β
  freq (ψ) : 0 < a.f ψ ∧ ExactPrice (2*r-2*e) (a.f ψ)
  ribbon : Ribbon p a.f
  osc {ψ t} : High p (ψ-t) →
    High (2*r-2*e + 2*(p-e)) (a.f ψ - a.f t)

end

open Pack

class BowlTheory : Prop where
  qStd_qPhys : ∀ [Zoom] {β f : K}, β ≠ 0 → 0 < f → ∀ u, qStd β f (qPhys β f u) = u
  qPhys_qStd : ∀ [Zoom] {β f : K}, β ≠ 0 → 0 < f → ∀ u, qPhys β f (qStd β f u) = u
  kip2_qStd : ∀ [Zoom] {β f : K}, β ≠ 0 → 0 < f →
    ∀ {u v}, SoftZ u → SoftZ v → kip2 (qStd β f u) (qStd β f v) = f • kip2 u v
  kip2_qPhys : ∀ [Zoom] {β f : K}, β ≠ 0 → 0 < f →
    ∀ {u v}, SoftZ u → SoftZ v → kip2 (qPhys β f u) (qPhys β f v) = f⁻¹ • kip2 u v
  price_qStd : ∀ [Zoom] {β f : K} {q}, ExactPrice 0 β → 0 < f →
    ∀ {u}, Price q u → Price q (qStd β f u)
  price_qPhys : ∀ [Zoom] {β f : K} {q}, ExactPrice 0 β → 0 < f →
    ∀ {u}, Price q u → Price q (qPhys β f u)
  band_qStd : ∀ [Zoom] {β f : K} {p q d}, ExactPrice 0 β → 0 < f → ExactPrice (-2*d) f →
    ∀ {u}, PhaseBand p q u → PhaseBand (p+d) (q-d) (qStd β f u)
  band_qPhys : ∀ [Zoom] {β f : K} {p q d}, ExactPrice 0 β → 0 < f → ExactPrice (-2*d) f →
    ∀ {u}, PhaseBand p q u → PhaseBand (p-d) (q+d) (qPhys β f u)

  arc_pair : ∀ [Zoom] {β f : K → K} {p q d} {u},
    0 ≤ p+q →
    (∀ t ∈ delta, ExactPrice 0 (β t) ∧ 0 < f t ∧ ExactPrice (-2*d) (f t) ∧ PhaseBand p q (u t)) →
    Arc β → Arc f → Arc u →
    (∀ t ∈ delta, High (p+q) (β t - β 0) ∧ High (-2*d+(p+q)) (f t - f 0)) →
    Arc (fun t => qStd (β t) (f t) (u t)) ∧ Arc (fun t => qPhys (β t) (f t) (u t))

  std_web : ∀ [Zoom] {p r e} {a : Bowl} {u},
    a.Fit p r e → CutWeb p r e u → Web p (p-e) (p-e) (a.std u)
  phys_web : ∀ [Zoom] {p r e} {a : Bowl} {u},
    a.Fit p r e → Web p (p-e) (p-e) u → CutWeb p r e (a.phys u)

export BowlTheory (qStd_qPhys qPhys_qStd kip2_qStd kip2_qPhys price_qStd price_qPhys
  band_qStd band_qPhys)
namespace Bowl.Fit
export BowlTheory (std_web phys_web)
end Bowl.Fit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

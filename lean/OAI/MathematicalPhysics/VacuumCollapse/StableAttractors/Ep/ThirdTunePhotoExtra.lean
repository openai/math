module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePhoto
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast

/-!
# Supplements to probe geometry

Additional conclusions to those of `Photo`, including comparison to
the nominal cast. See `ProbeAPI` (`photoExtra`) for the proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Ray

@[expose] public section

variable [Epoch]

/-- Nominal probe for a given launch epoch. -/
noncomputable def probeCast [Cur] (P : Fifth.Probe) (i : ℤ) : Kit.Cast :=
  .probe (detAddr P) (i + probeLag)

/-- Comparison with the nominal probe cast: positions (also in
comoving scales) and tangents near detection, with power-small
errors. `t` relative to print time. -/
structure ProbeTrace (P : ℋ Fifth.Probe) (i : ℋ ℤ) (t : ℋ ℝ) : Prop where
  here : Kit.Cast.Here (probeCast P i) (t + earlyTime i)
  point : ¬ K.Lo 0
    (fromPrint false i (Ray.event t (probeRay P t)) - (probeCast P i).pt (t + earlyTime i))
  comoving : ¬ K.Lo 0
    (Wedge.dil rates ((probeCast P i).d (t + earlyTime i))⁻¹ (probeRay P t).1 -
      ((probeCast P i).sample (t + earlyTime i)).1)
  tangent : (¬ K.Lo 0 (t - probeEnd)) → ∃ v : ℋ (X 4),
    Ev (HasDerivAt (fun t => fromPrint false i (Ray.event t (probeRay P t))) v t) ∧
    ¬ K.Lo 0 (v - X.cons 1 (Ray.rhs stationI 0 (probeCast P i).u (probeCast P i).z).1)

/-- Supplements to `ProbeGeometry`. `route` is another local-flow
statement, on a larger zone than in `Photo.short`; `axis_rhs` the
axial ray field in print variables to small error. For the probes:
comparison to nominal, radial approximation on bounded launch
windows, and a tighter work level through detection. -/
class PhotoExtra : Prop where
  trace (P : ℋ Fifth.Probe) (i : ℋ ℤ) (t : ℋ ℝ) :
    Ev (t ∈ probeWindow P) → ProbeTrace P i t
  route (late : ℋ Bool) (s t : ℋ ℝ) (Z : ℋ (Phase 3)) :
    K.Bd (-0.8*l) (Ray.event s Z) → K.Mag 0 Z.2 → K.Bd (-0.8*l) t →
    PrintRoute (print0 late) s t Z ∧ PrintRoute (phys0 late) s t Z ∧
    Ev (flow (print0 late) 0 s t Z = flow (phys0 late) 0 s t Z)
  axis_rhs (late : ℋ Bool) (t : ℋ ℝ) :
    K.Bd (-1)
      (Ray.rhs (print0 late) 0 t (0, X.cons (-1) 0) - (0, X.cons κ 0))
  radial (P : ℋ Fifth.Probe) (t : ℋ ℝ) :
    Ev (t ∈ probeWindow P) → ordinary.Dom t 1 →
    K.Bd (-10*l)
      (dil (P.freq K.val)⁻¹ (probeDim P t) - (0, X.cons (-Real.exp (-κ*t)) 0))
  core (P : ℋ Fifth.Probe) (t : ℋ ℝ) :
    Ev (t ∈ probeWindow P) →
    (¬ K.Lo 0 (max 0 (t - probeEnd))) →
    Ev (∀ i, fromPrint false i (Ray.event t (probeRay P t)) ∈ work 19)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

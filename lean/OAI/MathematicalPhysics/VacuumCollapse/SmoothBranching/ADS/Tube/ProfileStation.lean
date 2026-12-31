module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileModes

/-!
# Output of the tube parametrix

We seek an approximate solution, with negligible residual at all
orders, before exact evolution. It must vary continuously and
agree exactly with the given history in a specified sector. This
is `Station`, an intermediate theorem of tube continuation.

Its approximate solution also retains the following profile
information (for the subsequent stability analysis):

* decomposition about the reference, into soft (profile bounds,
  with smooth part) and modulated hard waves with localized
  amplitudes;
* the mixed-sheet charges are lower order in critical slots;
* kinetic polarization and a torsion relation at leading order
  on a single sheet.

Here `polarLeak` measures failure of polarization at a given
point: the kinetic symbol against optical covector on the potential
of a mode. For `torsionLeak`, in the coframe component of the
curvature row of the system the leading terms are the exterior
derivative symbol on the coframe itself and a potential coupling;
we want their sum to be small.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra CEFE
open scoped Matrix ContDiff FastInstances FastInstances.Normed Fleet

section
variable [Setup]

def polarLeak [Load] (s : Bool) (x : V 4) (X : CX Split) : CX (Tri HP) :=
  leftC (w12 (· • ·)) (optic s x) (leftC kinetic (refSol x).e (mapC Split.a X))

def torsionLeak [Load] [UIdx] (k : Charge) (x : V 4) (X : CX Split) : CX (Two (V 4)) :=
  (w^2)⁻¹ • rotC (leftC (w11 (· • ·)) (moment k x) (mapC Split.e X)) +
    (refSol x).I.Ω • mapC (map₂ Prod.fst) (leftC kinetic (refSol x).e (mapC Split.a X))

variable [Pick]

/-- Basic scale table with exponents for profiles (v), smooth
part (c), and hard potential (a). -/
structure Table (v c a : ℝ) (f : HF Split) (h : Hy (Hard Split)) : Prop
    extends Fair h where
  soft : FogVector q v c f
  hardI (s : Bool) (k : Hy Charge) : Ev (k s ≠ 0) →
    Speck q s v (mapC Split.I ∘ h k)
  hardU (s : Bool) (k : Hy Charge) : Ev (k s ≠ 0) →
    Speck q s v (mapC Split.U ∘ h k)
  hardB (s : Bool) (k : Hy Charge) : Ev (k s ≠ 0) →
    Speck q s v (mapC Split.b ∘ h k)
  hardA (s : Bool) (k : Hy Charge) : Ev (k s ≠ 0) →
    Speck q s a (mapC Split.a ∘ h k)

/-- Final profile bounds. -/
structure Layers (f : HF Split) (h : Hy (Hard Split)) : Prop
    extends Table 2 1.95 0 f h where
  mixedE (s : Bool) (k : Hy Charge) : Ev (Mixed k) →
    Speck q s 3 (mapC Split.e ∘ h k)
  mixedA (s : Bool) (k : Hy Charge) : Ev (Mixed k) →
    Speck q s 1 (mapC Split.a ∘ h k)
  polar (s : Bool) (k : Hy Charge) : Ev (Single s k) →
    Speck q s 1 (fun x => polarLeak s x (h k x))
  torsion (s : Bool) (k : Hy Charge) : Ev (Single s k) →
    Speck q s 1 (fun x => torsionLeak k x (h k x))

/-- Approximate solution, including the expansion around the reference. -/
structure Pad (u : HF Split) : Prop where
  matchesHistory : Ev ((sector 4 1.25).EqOn u history)
  residual : Ghost (Spot slab 2) (T u - target)
  bounds : ThroughBounds (u - refSol)
  expansion :
    ∃ (c : Hy Chord) (f : HF Split) (h : Hy (Hard Split)),
      Tune c ∧ Layers f h ∧
      Ghost (Spot slab 2) (u - (refSol + f + perform c h))

end

/-- Approximate solution theorem. -/
class Station : Prop where
  find_pad [Setup] [Ready] :
    ∃ u : Hy (Par → Fld Split), Ev (Family u) ∧ ∀ [Pick], Pad (u param)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

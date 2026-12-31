module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Chamber.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene.Retain

/-!
# Records used for both measurements

Internal interface to the auxiliary spacetime. The eligible observations here
are timelike signals to some endpoint in a target, a subset of the retained
future boundary. A single endpoint suffices for the clock argument, and all
endpoints taken together give the peak.

We record three ingredients of the measurement estimate:

* Signals from chamber E (or deep I) must pass through E at time 0.
* A signal coming from very early E can also be sent from I, up to a bounded
  timing loss (controlled by `B`, a finite signal duration).
* Away from the two-chamber chart the curvature stays bounded.

Here `f` places panel coordinates in the scene, and `v` converts metric units
from the chamber field to the scene field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Set Physical SmoothBranching.World
open SmoothBranching.ADS.Star (Core)

variable (S : Scene)

def Accepted (target : Set S.N) (x : S.N) : Prop :=
  ∃ z ∈ target, S.h.Chron S.D x z

/-- Acceptance in E coordinates. Used on section zero (`p 0 = 0`) as
the chamber exit test. -/
def arrivalSet (f : V 4 → S.N) (target : Set S.N) : Set (V 4) :=
  {p | Accepted S target (f (switch p))}

structure EarlyRecord (c : Core) (f : V 4 → S.N) (B v K : ℝ) : Prop where
  liftE {p z} : p ∈ Chamber.pre c → z ∈ S.D \ S.R →
    S.h.Chron S.D (f (switch p)) z →
    ∃ q, (Lor.ofSlice c.ge).Causal (Chamber.pre c) p q ∧ q 0 = 0 ∧
      S.h.Chron S.D (f (switch q)) z
  liftArrowI {p z} : p ∈ iCoords → z ∈ S.D \ S.R → S.h.Chron S.D (f p) z →
    ∃ q ∈ Chamber.pre c, q 0 ≤ -(p 0) ∧
      (Lor.ofSlice c.gi).Causal iCoords p (switch q) ∧ S.h.Chron S.D (f (switch q)) z
  pushI {p q} : (Lor.ofSlice c.gi).Causal iCoords p q → S.h.Causal S.D (f p) (f q)
  pushE {p q} : (Lor.ofSlice c.ge).Causal (Chamber.pre c) p q →
    S.h.Causal S.D (f (switch p)) (f (switch q))
  lower {p q y z} : (Lor.ofSlice c.ge).Causal (Chamber.pre c) p q → q 0 = 0 →
    z ∈ S.D \ S.R → S.h.Chron S.D (f (switch q)) z →
    y ∈ iCoords → B ≤ y 0 → y 0 ≤ -(p 0) - 2 * B →
    S.h.Chron S.D (f y) z
  rangeI : MapsTo f iCoords S.R
  kretschI (p) : p ∈ iCoords →
    S.g.kretsch (f p) = ((Lor.ofSlice c.gi).scale v).kretsch p
  kretschE (p) : p ∈ Chamber.pre c →
    S.g.kretsch (f (switch p)) = ((Lor.ofSlice c.ge).scale v).kretsch p
  bounded {x} : x ∈ S.E0 ∩ S.W → x ∉ f '' iCoords →
    x ∉ (f ∘ switch) '' Chamber.pre c → |S.g.kretsch x| ≤ K

lemma EarlyRecord.liftI {S : Scene} {c : Core} {f : V 4 → S.N} {B v K : ℝ}
    (r : EarlyRecord S c f B v K) {p z} :
    p ∈ iCoords → 0 < p 0 → z ∈ S.D \ S.R → S.h.Chron S.D (f p) z →
    ∃ q ∈ Chamber.pre c, q 0 ≤ -(p 0) ∧ S.h.Chron S.D (f (switch q)) z := by
  intro hp _ hz h
  obtain ⟨q,hq,ht,_,hc⟩ := r.liftArrowI hp hz h
  exact ⟨q,hq,ht,hc⟩

def LateBound (K : ℝ) : Prop :=
  ∀ x ∈ S.L ∩ S.W, |S.g.kretsch x| ≤ K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

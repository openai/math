module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCarvePayload
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondNear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSoft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood

/-!
# Carving specification

Using packets focused at the site, we can
make controlled changes to the metric jet of a station there. This
permits the installation induction of Foundry.

This file gives the output predicate, for applications; the theorem
producing it also involves geometric inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve

set_option autoImplicit false

variable {c : Source.Config}

def Payload.mix {m N : ℕ} (u : Fin N → Payload m) (z : X N) : Payload m :=
  ∑ i, z i • u i

def localJet (m : ℕ) (S : Station c) (x : X 4) :=
  tape m (S.G .inner) x

def jump (m j : ℕ) (freq : ℝ) (S T : Station c) (x : X 4) :=
  freq ^ (m-j) • (htape j (T.G .inner) x - htape j (S.G .inner) x)

variable (m : ℕ) (S : Station c) (x : X 4) (B : Set (X 3))
  (p : Port) (K : Scale)

local notation "k" => K.val

/-- Carving at a single payload value. `target`: scaled jumps through order `m`
given to leading order by plane synthesis. `high`: when `m` large, also exact jet
agreement with any nearby good station with these new inputs. -/
structure Carved (u : ℋ (Payload m)) (T : ℋ (Station c)) : Prop where
  good : Ev (T.Good ∧ T.Stable)
  same : Ev (T.L = S.L ∧ T.v = S.v ∧ T.par = S.par)
  soft (ε : ℝ) (_ : 0 < ε) : Ev (S.soft ε T)
  support : Ev (tsupport (T.profile - S.profile) ⊆ B)
  cost (y : ℋ (X 3)) :
    K.g.Sym ⊤ (T.profile - S.profile) y (fun _ => k) ((k^m)⁻¹)
  reg : Ev (CAt m (T.G .inner) x)
  target (j : ℕ) (h : j ≤ m) :
    Cv (jump m j k S T x - Gate.Core.floorJet (p.target u) h) 0
  high (V : ℋ (Station c)) (_ : 10*c.r ≤ m) (_ : Station.Cvg V S)
      (_ : Ev (V.Good ∧ V.v = S.v ∧ V.profile = T.profile)) :
    Ev (localJet m V x = localJet m T x)

/-- A port for carving, usable at any large carrier, simultaneously
for linear disks of payloads with continuity through the jet. -/
structure Port.Serves : Prop where
  good : p.Good (S.g .inner x)
  disk (K : Scale) (N : ℕ) (u : ℋ (Fin N → Payload m))
      (_ : ∀ i : Fin N, Payload.OK p K (u i)) :
    ∃ T : ℋ (X N → Station c),
      Ev (ContinuousOn (fun z => localJet m (T z) x) (Metric.closedBall 0 1)) ∧
      ∀ z : ℋ (X N), Ev (‖z‖ ≤ 1) → Carved m S x B p K (Payload.mix u z) (T z)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve

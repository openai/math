module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Chimes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTable

/-!
# Simultaneous chirp choices on tables

Ping forcing simultaneously, in groups. This file defines an
interface employed by the catalogue makers. The theorem is
`ChoirTheory`.

* `I` indexes the events that must be sounded (with a given
  score, hence waiting for principal chirps).
* `G` indexes groups. Events in one group are to be sounded
  together, with some shared chirp values. `key` says which.
* `J` indexes the chirps in each group.
* There is an additional sampler control: each group gets to
  nominate a preferred set of chirps (`nominate`). At fixed cuts,
  **if** all events in that group have large enough ping with
  the nominated chirps, they must be used.
* For reliable sampling of chirps, scores can of course be
  repeated in many groups. The same cuts must be used for repeated
  scores.

Score lengths may vary, so there is a length mask.

Group size must be standard finite. The number of groups can be
large.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Det
open ZoomCalc

variable [Zoom]

structure Choir (I G : Tablet) (J : Type) where
  group : I → G
  length : I → ℕ
  score : ∀ n, I → Score n
  key : I → Fin 5 → J
  nominate : G → J → K

variable [Request] [Design] [Forecast] [Stencil] [Chime]

namespace Choir

variable {I G : Tablet} {J : Type} (t : Choir I G J)

structure Valid (s : Stage) : Prop where
  group : Lifts t.group
  finite (g) : Set.Finite { i | t.group i = g }
  length : Lifts t.length
  score (n) : LiftsOn (t.score n) { i | t.length i = n }
  playable {n i} : t.length i = n → (t.score n i).Playable s
  key (k j) : Lifts fun i => t.key i k = j
  injective (i) : Function.Injective (t.key i)
  nominate (j) : Lifts fun g => t.nominate g j
  step (g j) : Step s (t.nominate g j)

def Favored (s : Stage) (cut : I → K) (g : G) : Prop :=
  ∀ n i, t.group i = g → t.length i = n →
    Low 0 (ping s ((t.score n i).chirp (t.nominate g ∘ t.key i)) (cut i))

/--
One cut per event, one chirp assignment per group.
Ping threshold allows some hysteresis.
-/
structure Performance (s : Stage) (cut : I → K) (u : G → J → K) : Prop where
  lifts (j) : Lifts fun g => u g j
  step (g j) : Step s (u g j)
  prefer (g) : t.Favored s cut g → u g = t.nominate g
  plays {n i} : t.length i = n → (t.score n i).Plays s (cut i)
  same {n i i'} : t.length i = n → t.length i' = n →
    t.score n i = t.score n i' → cut i = cut i'
  ping {n i} : t.length i = n →
    Low (s.ny 0.00001)
      (ping s ((t.score n i).chirp (u (t.group i) ∘ t.key i)) (cut i))

end Choir

class ChoirTheory : Prop where
  perform [Zoom] {s : Stage} {I G : Tablet} {J : Type} [Finite J]
    (t : Choir I G J) : s.Valid → t.Valid s →
      ∃ cut u, t.Performance s cut u
  sounded [Zoom] {s : Stage} {n : ℕ} (a : Score n) (c : K) (v : Fin 5 → K) (b : Score n) :
    s.Valid → a.Plays s c → (∀ i, Step s (v i)) →
    Low (s.ny 0.00001) (ping s (a.chirp v) c) →
    (∀ i, (b i).Valid) → Price (s.ny 2) (a.chirp v - b) →
    b.Sounded s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab

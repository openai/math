module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStock

/-!
# Station streams

Two ways to describe convergence of stations in the calibrated family.
See also `Stock` (factory of stations for requests) and Vp.

By a `Stream` we mean a filter on pairs of station and request.
For instance, we can say that a metric field of the station tends
to a reference field in a suitable topology, along a Stream.
We use two such Streams:

* `current`: standard at level YY. Used to express convergence
  to the generic station. There'll be strong statements of convergence,
  in particular sufficient to exploit properties that were obtained
  by genericity arguments at the reference station.
* `future`: standard at ticket level. Convergence to a certain
  working station chosen at this level. Useful e.g. for the convergence
  of the merger procedure.

On a request `IsTiny`, we're in the `current` halo. That is, for any property
standard at level YY which holds eventually along the Stream, it holds
at (factory output station, request). Similarly on a request `IsLate`, we're
in the `future` halo. There will even be genuine convergence down
the calendar.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
noncomputable section

open Filter Ultra Param

abbrev Stream [Bench] := Filter (Station × Req)

class Channel [Bench] where
  current : Hy Stream
  future : Hy Stream

export Channel (current future)

variable [Cal.Device] [Cal.Program] [Bench] [Stock] [Channel]

class ChannelOK : Prop where
  current_std : Std YY current
  future_std : Std TicketLvl future
  current_cg : Ev current.IsCountablyGenerated
  future_cg : Ev future.IsCountablyGenerated
  current_center : Ev (pure (generic, baseReq) ≤ current)
  future_center : Ev (pure (working, baseReq) ≤ future)
  current_near : ∀ {q : Hy Req}, IsTiny q → NearAt YY current (factory q, q)
  future_near : ∀ {q : Hy Req}, IsLate q → NearAt TicketLvl future (factory q, q)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

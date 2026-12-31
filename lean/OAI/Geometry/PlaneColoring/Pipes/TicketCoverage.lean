module
public import OAI.Geometry.PlaneColoring.Pipes.Ticket.Data
public import OAI.Geometry.PlaneColoring.Book.Place

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Pipes
open Book

/-- Coverage after polishing. -/
class HasTickets {H : Cover} (s : Score H) : Prop where
  coverage : Coverage s fun sq => ∃ r : Ticket.Row, r < Ticket.postN ∧ (Ticket.read r).square = sq

end OAI.Geometry.PlaneColoring.Pipes

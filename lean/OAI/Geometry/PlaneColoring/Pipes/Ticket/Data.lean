module

public import OAI.Geometry.PlaneColoring.Pipes.Ticket
public import OAI.Tactic.SIMD.Packed
meta import OAI.Tactic.SIMD.PackedTable

/-!
# Square tickets

The retained tickets form a prefix of the raw ticket table. `Pipes.CertRaw`
proves coverage by the raw tickets. `Pipes.CertPolish` justifies the exclusions.
-/

set_option simd.tableDir "Book/Frames"

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Pipes.Ticket
open SIMD

noncomputable def data : Table Ticket := packed_table% "square-tickets"

def postN : Row := table_nat% "retained"

noncomputable def rawN : Row := table_count% data

noncomputable def read (r : Row) : Ticket := data.row r.toNat

end OAI.Geometry.PlaneColoring.Pipes.Ticket

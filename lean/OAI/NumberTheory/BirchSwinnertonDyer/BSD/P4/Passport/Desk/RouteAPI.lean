module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk.Tickets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route.Hub

/-!
# Applying the layout and border seals
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport

theorem Desk.ticket_arc (D : Desk) (p : D.Way) : D.Tickets p := by
  exact Route.tickets D p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport

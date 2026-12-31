module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Rain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.TravelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumTuned
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationVenue

/-!
# Marked crossings for live trials

See Ci; `Rain` gives mixed family data on the designated crossings.
`WarpAPI` gives corresponding reel data, used also at intermediate
stages of constructing that family.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Bichar Code Ultra Stab Param

variable [Cal.Device] [Cal.Program] [Built]
  [Bench] [Stock] [Scope] [Colors]

class BowAPI [Rain] : Prop where
  discount [Scale] {τ : Hy Trial} {s t : Hy ℝ} {f : Hy Track} :
    Trial.Live τ → Travels (Ch.metric (linT (factory τ.req))) s t f → Discount s t f
  bright [Scale] {τ : Hy Trial} {p : Hy Span} {i j : Hy ℤ} :
    Trial.Live τ → Ev (p.Ok circuit) →
    Ev ((i : ℝ) + τ.N (p.node circuit).bank = j) →
      Bright (p.node circuit) (Ch.metric (linT (factory τ.req))) 0 (Rain.bow τ p i) ∧
      Ev ((Rain.bow τ p i).src = Colors.face (factory τ.req) p.src i ∧
          (Rain.bow τ p i).dst = Colors.face (factory τ.req) p.dst j)
  echo : Ev (∀ τ p i, (Rain.bow τ p i).start = (Rain.bow τ p 0).start ∧
    (Rain.bow τ p i).u = (Rain.bow τ p 0).u)

class WarpAPI [Venue] : Prop where
  panel [Scale] {τ : Hy Trial} :
    Trial.Live τ →
      ∃ screen : Hy (Hb.Socket → Spin.Pair), Panel τ cal.P (Venue.site (factory τ.req)).i
        (Ch.metric (linT (factory τ.req))) (Colors.face (factory τ.req)) screen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

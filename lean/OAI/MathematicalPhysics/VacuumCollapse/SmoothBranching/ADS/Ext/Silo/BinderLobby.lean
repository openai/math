module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderFront
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterLobby
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Glass.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipBreeze

/-!
# The office of ordinary waves in a compact step

Applies the general optical chamber cutoffs to the geometry from
`Binder.Front`. Together with year parameters (especially `Leaflet`),
this specifies the layout for all the pens in an ordinary survey.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open Ultra ZoomCalc Rotate Pen

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]

/-- Real recipe for pen geometries, for checkpointing. -/
def lobbyRaw (p : Relay.Print) (l : Relay.Ledger ℝ) (q : Survey) : Lobby ℝ where
  stave := staveRaw p l q
  base := l.nom
  glass a := Glass.render (p.year.leaflet.tau a) l.nom (staveRaw p l q a) (bandRaw p l q a)

variable [Zoom]

/-- The lobby at these geometry parameters. -/
def Ticket.lobby (t : Ticket) (l : Relay.Ledger K) (q : Survey) : Lobby K where
  stave := t.stave l q
  base := l.nom
  glass a := Glass.make (t.slip.leaflet.tau a) l.nom (t.stave l q a) (t.band l q a)

abbrev Brochure.lobby (b : Brochure) (q : Survey) (v : K) : Lobby K :=
  b.toTicket.lobby (b.ledger v) q

/-- Change observer for the staves and metric, then compute the
angle cutoffs. -/
def Ticket.lobbyISO (t : Ticket) (l : Relay.Ledger K) (q : Survey) (i : Iso) : Lobby K where
  stave a := Breeze.stave i (t.stave l q a)
  base := Breeze.base i l.nom
  glass a := Glass.make (t.slip.leaflet.tau a) (Breeze.base i l.nom)
      (Breeze.stave i (t.stave l q a)) (fun x => t.band l q a (i.pos x))

abbrev Brochure.lobbyISO (b : Brochure) (q : Survey) (i : Iso) (v : K) : Lobby K :=
  b.toTicket.lobbyISO (b.ledger v) q i

theorem Ticket.lobbyISO_ident (t : Ticket) (l : Relay.Ledger K) (q : Survey) :
    t.lobbyISO l q .ident = t.lobby l q := by
  simp [Ticket.lobbyISO, Ticket.lobby]

theorem Brochure.lobbyISO_ident (b : Brochure) (q : Survey) :
    b.lobbyISO q .ident = b.lobby q :=
  funext fun _ => Ticket.lobbyISO_ident ..

end

/-! ## Rendering criterion

It suffices to guard each packet separately, and do the rendering
for the staves and bands (only the specified cells).
-/

open Ultra ZoomCalc Rotate Pen Silo

/-- The number of spectator variables in a guard family need not be
specified to render at a given parameter: we just need *some*
such family. -/
inductive Guarded [Zoom] (τ : K) :
    Cloth K → Stave K → ((Fin 4 → K) → K) → Prop where
  | atParam {ρ : Type} [Finite ρ] {r : Stave.Gear}
      {g : (ρ → K) → Cloth K} {s : (ρ → K) → Stave K}
      {b : (ρ → K) → (Fin 4 → K) → K}
      (guarded : Glass.Guard r τ g s b) (v : ρ → K) :
      Guarded τ (g v) (s v) (b v)

theorem Guarded.render [Zoom] [Glass.Theory]
    {τ : K} {g : Cloth K} {s : Stave K} {b : (Fin 4 → K) → K}
    {t : Hy ℝ} {g' : Hy (Cloth ℝ)} {s' : Hy (Stave ℝ)} {b' : Hy ((Fin 4 → ℝ) → ℝ)}
    (h : Guarded τ g s b) (ht : Reads τ t) (hg : Models g g') (hs : s.Renders s')
    (hb : Models b b') :
    (Glass.make τ g s b).Renders (Glass.render t g' s' b') := by
  obtain ⟨guarded,v⟩ := h
  exact Glass.Theory.renders (v := v) guarded ht hg hs hb

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Zoom] [Glass.Theory]

/-- Rendering the lobby at a set of cells. Typically `p = t.print` and
we have the **exact** equality `lane : ∀ [UIdx], t.print.hall.lane = t.hall.lane`.
For `each`, specialize to a sector, e.g. if
`h : sector t.hall.lane a = .relay`:
`simp only [Ticket.stave, staveRaw, Ticket.band, bandRaw, lane, h]`
and use that sector's guarantees. For cell membership see
`mem_cells_relay h`. -/
theorem Ticket.lobbyRender (t : Ticket) {l : Relay.Ledger K} {q : Survey}
    {p : Hy Relay.Print} {l' : Hy (Relay.Ledger ℝ)} {s : Finset Year.Cell}
    {y : Year} (h : t.slip.toAlmanac.Link p.year) (good : t.slip.leaflet.Good y)
    (nom : Models l.nom l'.nom)
    (guarded : ∀ a ∈ s, Guarded (t.slip.leaflet.tau a) l.nom (t.stave l q a) (t.band l q a))
    (each : ∀ a ∈ s, (t.stave l q a).Renders (staveRaw p l' q a) ∧
      Models (t.band l q a) (bandRaw p l' q a)) :
    (t.lobby l q).Link s (lobbyRaw p l' q) where
  base := nom
  stave a ha := (each a ha).1
  glass a ha :=
    (guarded a ha).render (h.leaflet.knob good a _) nom (each a ha).1 (each a ha).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

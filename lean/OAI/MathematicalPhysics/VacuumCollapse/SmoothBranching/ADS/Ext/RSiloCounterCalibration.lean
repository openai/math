module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterLobby
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCalibration

/-!
# Setting an annual pen

At knobs from the annual rates, the mill checks out. Also,
on linked leaflets, we can render snapshots using the very same menu
(in particular without varying the types between snapshots).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Pen Ultra ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] [Press]
variable {p : Leaflet K} {r : Hy (Leaflet ℝ)} {y : Year}

theorem Leaflet.Good.fine (h : p.Good y) (m : Menu) (a : Year.Cell) :
    (p.mill m a).Fine (y.key a) :=
  Print.build_fine m fun i => ⟨h.knob a i, h.knob_pos ..⟩

theorem Leaflet.Link.mill (h : p.Link r) (g : p.Good y) (m : Menu) (a : Year.Cell) :
    (p.mill m a).Renders (r.mill m a) :=
  Print.build_renders m (h.knob g a) (fun i => (g.knob_pos a i).ne')

theorem Lobby.Link.snap {b : Lobby K} {s : Hy (Lobby ℝ)} {cells}
    (l : b.Link cells s) (h : p.Link r) (g : p.Good y)
    (m : Menu) (a : Year.Cell) (ha : a ∈ cells) :
    (b.snap p m a).Renders (s.snap r m a) where
  mill := h.mill g m a
  stave := l.stave a ha
  nom := l.base
  glass := l.glass a ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

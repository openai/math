module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Frame

/-!
# The island envelope

A real record is checked for a license. Soundness is needed in any sufficiently fine
zoom with the indicated controls on the record's frame. This decouples encoding and
re-use (stations have to stay good).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open T.Glide Ultra

class Rule where
  lic : ℝ → ℝ → Plate.Stamp → Prop

/-- Re-use guarantee. Only the radial coordinate convention (`a`, `pdag`)
has to agree, not the whole chart. -/
class IslandTheory [Rule] : Prop where
  sound [Zoom] (w : ℝ) (hw : 0 ≤ w)
    (a pdag : Hy ℝ) (ann : Ann K) (ha : Reads ann.a a) (hp : Reads ann.pdag pdag) :
      ∀ r : Hy Plate.Stamp, Ev (r.frame.Sane) → Ev (Rule.lic a pdag r) →
        ∀ p : Plate.Frame K, p.Link r.frame → Price (-w) p.q →
          0 < p.freq → 0 < p.m → IntK p.m →
          ∃ g : Plate.Graft K, g.AnnFit w p ann ∧ Plate.Inscribed r w g

variable [Zoom] [Request] [Design] [Forecast]

def frame (s : Scene) (t : Tempo) : Plate.Frame K where
  lo := s.center * (1 - 0.002)
  hi := s.center * (1 + 0.002)
  q := mon (-s.bill)
  freq := t.freq
  m := t.m

/-- Authorization of an island at the normalized Hamiltonian. -/
def Gift [Rule] (s : Scene) (t : Tempo) (H : Graph) : Prop :=
  ∀ (a pdag : Hy ℝ), Reads s.ann.a a → Reads s.ann.pdag pdag →
    ∀ (r : Hy (Plate.Frame ℝ)), (frame s t).Link r →
      ∃ (stamp : Hy Plate.Stamp) (g : Plate.Graft K),
        Ev (stamp.frame = r) ∧
        Ev (stamp.frame.Sane) ∧
        Ev (Rule.lic a pdag stamp) ∧
        g.AnnFit s.bill (frame s t) s.ann ∧
        Plate.Inscribed stamp s.bill g ∧
        (∀ z, s.On z → z.2 ≠ 0 → g.H z = g.cover z * H z) ∧
        ∀ z, s.On z → z.2 ≠ 0 → Hard H z → g.cover z = 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray

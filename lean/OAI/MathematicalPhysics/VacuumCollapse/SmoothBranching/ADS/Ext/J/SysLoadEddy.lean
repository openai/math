module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadArmor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.SysLoadLoaderTicket

/-!
# Echo stability in a junction wake

In ADS jbelt, dann, dstations, we expect exact support and width
phenomena for a fresh field after any chord move. This is what gives
the mixed band its shape: for instance one must retain angular
width after an actual glider leg. And with short chords, the tail
which can reach back out of wake must either be soft there or be
irrelevant at wake points.

`RindTheory` captures the chord move lemma.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc D

variable [Request] [Design] [Forecast] [Zoom]

namespace Chamber
variable (c : Chamber) (s : Stage) {b : Book} (v : Speed b)

/-- Geometric environment in the new chamber at re-entry. -/
structure Quay (d : Slip) (G : Rest) : Prop
    extends c.Setup s d, c.Currency s.toParams where
  proper : c.Proper s G

abbrev SkyField := Sky × K4 → KC

/-- A fresh field supported in the edited region. -/
def Sprig (r l : ℝ) (m : Ink b.Wave) (f : SkyField) : Prop :=
  c.Rind s v l m f ∧ ∀ a X, f (a, X) ≠ 0 → X ∈ c.forest s r

/-- In case of an extra support restriction for booking a hard chord. -/
def Tasselled (σ : K) (f : SkyField) : Prop :=
  ∀ a X, f (a, X) ≠ 0 → X ∈ c.tussock s σ

/-- Move at given sky, spectator frozen. -/
def bounced (E : Sky → (K4 → KC) → K4 → KC) (f : SkyField) : SkyField :=
  fun z => E (still z.1) (fun X => f (z.1, X)) z.2

end Chamber

open Chamber in
/-- Preservation by chord moves. Before applying linear hulls, etc. -/
class RindTheory : Prop where
  bounce [Zoom] {c : Chamber} {s : Stage} {d : Slip} {G : Rest}
      {b : Book} {m : Ink b.Wave} {v : Speed b} {r l : ℝ} {f : SkyField} {E} :
    c.Quay s d G → b.Valid s → v.Valid s l → s.Tier m.card r l →
    Lifts f → c.Sprig s v r l m f → E ∈ c.full.air.move →
      c.Sprig s v r l m (bounced E f) ∧
      ∀ σ, c.AllowsTassel s σ → (b.charge m.word).2 ≠ 0 → c.Tasselled s σ f →
        c.Tasselled s σ (bounced E f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

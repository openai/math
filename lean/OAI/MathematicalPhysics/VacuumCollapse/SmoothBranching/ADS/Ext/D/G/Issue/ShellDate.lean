module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wax
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GRatesFares
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Rule

/-!
# Stationary multipliers for staging

For all bands we test at the variable motion rates of the activation
probes; we ask for stability without picking a zone.
For just the long band, the waves need to also work in the ordinary
iteration. We test with the probes of `Wax`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Geo T.Glide

open DSL

variable [Request] [Design] [Forecast] [Zoom] (i : Issue)

def Still {X : Type} [Arcs X] (f : K4 → X) : Prop :=
  ∀ ⦃g A p⦄, Wx.Probe i.ann (Wx.scope i.y g Set.univ) A p →
    Set.MapsTo p delta i.ann.pocketBand → Wx.Legit i.y g (p 0 2) →
    Arc (fun t => f (i.ann.pocketChart (p t)))

structure Pattern (f : K4 → KC) : Prop where
  uniform : UniformZ (3 * i.y.nextDialPrices.δ) f
  support {x} : f x ≠ 0 → x ∈ i.area
  arc : i.Still f

def material (wide : Bool) (f : K4 → KC) : Prop :=
  if wide then i.Pattern f else Wax i f

/-- Eligibility criterion: multipliers enter as grounds independent
of the background label and spectator. -/
def Buys (wide : Bool) {β ρ : Type} (A : Ground β ρ → Prop) : Prop :=
  ∀ f, i.material wide f → A (fun _ z => f z.2)

theorem Still.trip {i : Issue} {X : Type} [Arcs X] {f : K4 → X} (hf : i.Still f)
    {s A x} (ws : Wx.Plan i.y i.ann s) (hx : Wx.Trip i.ann s A x) :
    Arc (f ∘ x) := by
  obtain ⟨p, h, e⟩ := hx
  have band : Set.MapsTo p delta i.ann.pocketBand :=
    fun _ ht => ws.band (ws.stay h.zone (h.move ht))
  have q : Wx.Probe i.ann (Wx.scope i.y s.toGauge Set.univ) A p :=
    h.mono ⟨le_rfl, le_rfl, le_rfl, id⟩ ws.radial.symm trivial
  exact (hf q band (ws.legit h.zone)).congr fun _ ht => congrArg f (e ht).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue

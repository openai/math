module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Leaf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Bat

/-!
# Exit of the axial acquisition

The output needed for preparing emission (`dann` and F.D) after the E
schedule has run. `Harbor` asserts:

* we are at a legal configuration on the final day,
* the earlier effective vacuum is solved in a chamber,
* we match the optical angular jet in the parts requiring matching,
  and instead obtain axial symmetry in the axialization region,
* the waveform is *already polarized by axial charge up to the desired
  emission price* in the shallow corridor (`Porch`).

The last is needed since the track test for incident slots going into the
next layer is exact: axial projection enforcing polarization will be
affordable there. Its reach deeper into the chamber must be controlled
separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Campaign Engine Place Band T.Glide

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]

open Classical in
def deckFee (y z : Slip) (x : K) : ℝ :=
  if Fuzzy x (0.42 * y.nextDial.Odiam) then 9.55 * z.year.P 1 else 9.55 * z.year.P 2

def corridor (b : Book) : Set K4 :=
  {X | Fuzzy (0.5e-16 * b.dial.Ldiam) (b.ann.level X) ∧
    Fuzzy (b.ann.level X) (11 * b.dial.Ldiam)}

/-- Approximate axial polarization here. The definition doesn't test whether
a label is admitted: inadmissible seats should already vanish. -/
def Porch {b : Book} (z : Slip) (o : Office b) (k : Air → MP (Knobs b)) : Prop :=
  ∀ d : PixelSite, d.2.2 ∈ corridor b → b.dial.Admit b.ann 610 d.2.2 →
    ∀ l : Label b.page, CartInt l → ∀ θ,
      Price (9.55 * z.year.P 1)
        (seat (Function.uncurry k) (d.shift θ) l -
          KC.phase (o.vignette.coin d.2.2 l.1 * θ) • seat (Function.uncurry k) d l)

abbrev sunset (b : Book) := Age.dawn (Rung.steps b.page + 1)

abbrev port (i : G.Issue) := Book.openSet i.y i.h

def deck (i : G.Issue) : Set K4 :=
  {X | X ∈ Bat.belt i (1e-16 * i.d.Ldiam) ∧ i.d.Admit i.ann 550 X}

def inlet (i : G.Issue) : Set K4 :=
  {X | Fuzzy (-(2 * i.d.Hdiam)) (i.h.level X) ∧ Fuzzy (i.h.level X) (9 * i.d.W) ∧
    i.d.Admit i.ann 620 X}

structure Harbor {i : G.Issue} (b : Bat i) (z : Slip) (o : Office (port i))
    (Y : Page (port i)) : Prop where
  legal : Legal o (sunset (port i)) Y
  moving : OnBeat (port i) Y
  real : Whole (port i) Y
  price : Price (i.y.f * i.y.page.v 233.38) (Y.1 - b.g)
  support : Within (inlet i) (Y - (b.g, 0))
  porch : Porch z o (total Y)
  earns (a) {X} : X ∈ deck i → ∀ θ,
    Price (deckFee i.y z (i.h.level X)) ((out o .full Y).F a (θ,X))
  aim {p} : p ∈ i.ann.pocketBand → i.ann.pocketChart p ∈ deck i →
    (Fuzzy (2e-6 * i.d.W) (p 2) ∨ ¬ i.d.Admit i.ann 610 (i.ann.pocketChart p)) →
    ∀ j, Price (deckFee i.y z (p 2)) (axis o .full Y 0 p j - b.j 0 p j)
  axial {p} : p ∈ i.ann.pocketBand → i.ann.pocketChart p ∈ deck i →
    Fuzzy (p 2) (3e-6 * i.d.W) → ∀ θ j,
    Price (deckFee i.y z (p 2)) (axis o .full Y 0 p j - axis o .full Y 0 (slide 0 θ p) j)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark

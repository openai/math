module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud.PbCloud
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs.BinderPassportTabs

/-!
# Tape width rule

Weather (family of probes) certifying a width envelope.
We can check this weather just on the court where needed; in particular,
unlike global isotropic widths, we must take care on wake inheritance
that any legs of movements used stay on court.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Silo T.Glide

namespace Cloud

variable [Zoom] (c : Cloud)

/-- Weather for a width envelope. Use arcs in pocket chart boxes,
with arbitrary skies. Thus it detects exact independence too. -/
def rays : Tabs.Weather (Fin 3) :=
  {r | ∃ (a : K → Sky) (q : K → K4) (d : ℝ),
    Arc q ∧ c.sees (q 0) d ∧ Set.MapsTo q delta (box (c.stool (q 0) d).fee (q 0)) ∧
    r = Tabs.ray (fun t => (a t, c.b.pocketChart (q t)))}

theorem rays_valid : Tabs.Weather.Valid c.rays := by
  rintro _ ⟨_,_,_,_,_,_,rfl⟩
  exact Tabs.arc_legal

end Cloud

class Press : Prop where
  /-- The tape clears the track. -/
  bank [Zoom] {c : Cloud} {w} :
    c.Valid w → ∀ {r : Track Sky}, r.Clear (fun b : Unit × Sky => b.2) →
    (∀ f ∈ r.cue, c.Cool (Function.uncurry f)) →
    (∀ E ∈ r.move, c.Wish E) → ∀ n, r.Bank Prod.snd n c.tape
  cool [Zoom] {c : Cloud} {w} :
    c.Valid w → ∀ {f}, Tabs.Cue c.rays f → c.Cool f
  /-- Take real part in the rotated tape condition. -/
  real [Zoom] {c : Cloud} {w} :
    c.Valid w → ∀ {g : K → MF},
    (∀ i j, c.Cool (fun z => z.1.turn.pull (g (z.1 2)) z.2 i j)) →
    c.Clad (fun v x => (g v x).map KC.re)
  pull [Zoom] {c : Cloud} {w} :
    c.Valid w → ∀ {g}, c.Clad g ↔
      ∀ i j, c.Cool (fun z => z.1.turn.pull (fun x => (g (z.1 2) x).map KC.ofK) z.2 i j)

namespace Cloud.Valid
export Press (bank cool real pull)
end Cloud.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

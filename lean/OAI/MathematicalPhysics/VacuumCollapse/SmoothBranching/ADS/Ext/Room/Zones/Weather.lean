module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.CrownAgency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Choosing a terminal grammar with weather

Use a travel aperture together with the width aperture. First
choose a grammar for the width aperture. Then refine with the
travel tests (these could depend on mileage). This supplies terminal
grammars for probes e.g. of the upper sweep, or through the opening lane.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section

open Ultra ZoomCalc

open Crown DSL

section
variable [Request] [Design] [Forecast] [Zoom] {p : Plan} {σ β : Type}

/-- Weather condition on top of the width aperture. -/
structure Skylit (a : Agency p σ β Unit) (G : a.Root) (w : Weather) (r u : ℝ) : Prop
    extends a.Porch G u where
  mem (t n) {f} : (∀ b, UniformZ r (f b)) → feeds (w.probes 0) f → G t n f
  output {t n f} : G t n f → feeds (w.probes (t.mass + 1)) f

namespace Skylit
variable {a : Agency p σ β Unit} {G : a.Root} {w : Weather} {r u : ℝ}

theorem last_mem (s : Skylit a G w r u) (t n) {f : Ground β Unit}
    (h : ∀ b, UniformZ r (f b)) (hf : feeds (w.probes 0) f) :
    a.last G t n f.inert :=
  ⟨_, s.mem _ _ h hf, rfl⟩

theorem booked (s : Skylit a G w r u)
    (h : ∀ f, a.air f → ∀ b, UniformZ r (f b))
    (hf : ∀ f, a.air f → feeds (w.probes 0) f) :
    a.Booked (a.last G 0) where
  air f e := s.last_mem _ _ (h f e) (hf f e)
  wave _ _ _ _ := s.last_mem (f := 1) _ _ (fun _ => .const 1) (fun _ _ _ => .const 1)

theorem header [ArcTheory] [ElemTheory] {g}
    (s : Skylit a G w r u)
    (h : ClearBed g r)
    (harc : ∀ b, On (w.probes 0) (fun x => g (b, fun _ => x.1) x.2))
    (hw : 0 ≤ a.meter.w) (how : 0 ≤ a.meter.ow) : a.Header G g where
  ok i j := s.mem _ _ (fun b => (h.wide b).entry i j)
    (fun b x hx => (harc b x hx).entry i j)
  det := s.mem _ _ h.det fun b x hx =>
    (harc b x hx).detZ.inv (fun _ _ => (background_det (h.good ..)).price)
      (background_det (h.good ..)).low
  vol := s.mem _ _ h.vol fun b x hx =>
    (harc b x hx).detZ.neg.csqrt (background_det (h.good ..)).neg.low
      (fun _ _ => (background_det (h.good ..)).neg.price.sub
        (background_det (h.good ..)).neg.price)
      (fun _ _ => by rw [KC.neg_re]; exact neg_pos.mpr (h.good ..).negative)
  vac b x := background_mono (h.good b x) hw
  opt b x _ := background_mono (h.good b x) (by positivity)

end Skylit

end

/-- Placing the terminal aperture. -/
class WeatherTheory : Prop where
  skylit [Request] [Design] [Forecast] [Zoom] {p : Plan} {σ β : Type}
    [Finite σ] {a : Agency p σ β Unit} (basic : a.Basic)
    (aura : a.terrain.Aura a.t) {r u : ℝ} (lo : 16 * a.t.charge ≤ r)
    (hi : r + sip a.m.y ≤ u)
    {w : Weather} (hw : w.OK) (pass : ∀ c, passes w (a.palette c)) :
    ∃ G, Skylit a G w r u

theorem weatherTheory [CupTheory] [MotionTheory] : WeatherTheory where
  skylit basic aura _ _ lo hi _ hw pass := by
    obtain ⟨G, h⟩ := CupTheory.cup basic aura lo hi
    obtain ⟨H, ground, h₁, h₂⟩ := MotionTheory.upgrade h.ground hw pass
      (fun _ _ hd _ hf b => ⟨_, h.width hd (h.ground.mono le_top hd hf) b⟩)
    exact ⟨H, {
      ground := ground
      width := fun hd hf => h.width hd (h₂ _ _ _ hf).1
      mem := fun t n _ hf => h₁ t n _ (h.mem t n hf)
      output := fun hf => (h₂ _ _ _ hf).2
    }⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Zones.weatherTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

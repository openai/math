module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OTuningFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory

/-!
# Conditions for using a tone packet

Low vocabulary; the main compiler is `Tuning.Theory`.

* `Suit`, `Film.Licensed`: geometry and charge data
* `See`, `KeyLight`: requirements on the optical side
* `Smooth`: requirements on a faster movement color (palette)
* `Film.Hall`, `Foundation`: setup for one packet
* `Film.Machine`: setup with tickets and colors for an insertion
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc DSL
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]
variable {σ β ρ ι : Type} {t : Tune}

/-- Geometry bounds in a single scene. -/
structure Proper (d : Page) (s : Scene) : Prop where
  scale : s.scale.Good d.y d.j
  healthy (x) : Healthy (s.nom x)
  nom : UniformZ (d.s 20) s.nom
  map : UniformZ (d.s 20) s.map
  fee (x v) : Price 0 v → Price (-d.s 20) (difZ s.map x v)

/-- Geometry bounds, jointly with spectators. -/
structure Suit (d : Page) (m : (ρ → K) → Scene) : Prop where
  fixed (u v) : (m u).scale = (m v).scale
  scale (u) : (m u).scale.Good d.y d.j
  healthy (u x) : Healthy ((m u).nom x)
  nom : UniformZ (d.s 20) (fun z : Stage ρ => (m z.1).nom z.2)
  map : UniformZ (d.s 20) (fun z : Stage ρ => (m z.1).map z.2)
  fee (z v) : Price 0 v →
    Price (-d.s 20) (difZ (fun z : Stage ρ => (m z.1).map z.2) z v)

/-- Basic film conditions. -/
structure Film.Licensed (c : Film t σ β ρ ι) (D : Set (MI σ)) : Prop where
  slow : c.seat.Slowest
  suit : Suit c.page c.scene
  badge : c.badge.Good c.page.y c.page.j
  add {d e} : d + e ∈ D → c.charge (d + e) = c.charge d + c.charge e
  air (b x) : x ∉ c.air b → NearZ x (c.air b)ᶜ

/-- Optical port conditions. -/
structure See (d : Page) (Ω : Avg.Port) : Prop where
  wide : Avg.Wide (d.s 130000) Ω
  momentum (z) : z ∈ Ω → ExactPrice 0 z.2

/-- Test class of angular factors.

Besides a crude global width, we ask for arc quality close to
the nominal cone, up to angular cost `a` (exceeding the aperture
exponents of active stamps). The ether for a stack should include
this class **at some such cost**.
-/
structure KeyLight (d : Page) (m : (ρ → K) → Scene) (a : ℝ)
    (f : Lucid.Screen ρ → KC) : Prop where
  global_width : UniformZ (d.s 130000) f
  along (γ : K → Lucid.Screen ρ) : Arc γ →
    (∀ t ∈ delta, (γ t).1 ∈ disc (d.s 130000) (γ 0).1) →
    (∀ t ∈ delta, (γ t).2.1 ∈ disc (d.s 130000) (γ 0).2.1) →
    (∀ t ∈ delta, (γ t).2.2 ∈ disc a (γ 0).2.2) →
    (∀ t ∈ delta, ExactPrice 0 (γ t).2.2) →
    (∀ t ∈ delta, Price (d.s 18000) ((m (γ t).1).quad (γ t).2.1 (γ t).2.2)) →
    Arc (fun t => f (γ t))

/-- Score setup with a film. -/
structure Film.Hall (c : Film t σ β ρ ι) (H : Score.Hall σ β ρ) : Prop where
  licensed : c.Licensed H.D
  ok : H.OK
  see (b) : See c.page (H.Ω b)
  covers : H.ether.Covers H.Ω (c.page.s 130000)
  factors : ∃ a, c.page.s 10000 ≤ a ∧ (∀ i ∈ c.keys, c.badge.aperture i < a) ∧
    ∀ f, KeyLight c.page c.scene a f → H.ether (fun _ => f)
  w : c.page.s 800000 ≤ H.w
  ow : c.page.s 800000 ≤ H.ow
  gain : H.gain ≤ c.page.s 1000
  lambda (b) : Price 0 (H.Λ b)

/-- Ground grammar suitable for tone compilation on this page. -/
structure Foundation (d : Page) (D : Set (MI σ)) (G : GroundGrammar σ β ρ) : Prop where
  alg : Alg D G
  dx {n f} : n ∈ D → G n f → ∀ i, G n (Ground.dx i f)
  uniform {n f} : n ∈ D → G n f → ∀ b, UniformZ (d.s 160000) (f b)
  admit (f : Stage ρ → KC) : UniformZ (d.s 130000) f → G 0 (fun _ => f)

/-- Rulings are nearly null in the nominal metric.
This yields carrier non-stationarity through earlier moves. -/
def Glide (d : Page) (s : Scene) (c : Chart K) : Prop :=
  ∀ a, Visible (c.light a) →
    let v := difZ c.pos a (0, 1)
    Price (d.s 18000) (v ⬝ᵥ (s.nom (c.pos a) *ᵥ v))

/-- Conditions on a faster color. -/
structure Smooth (d : Page) (m : (ρ → K) → Scene) (p : Palette β ρ) : Prop where
  quality : ∃ w η cost, w ≤ d.s 100 ∧ η ≤ d.s 100 ∧ cost ≤ d.s 100 ∧ p.Quality w η cost
  band : p.band ≤ d.s 100
  common (b b') : p.rule b = p.rule b'
  glide (b u) : Glide d (m u) (p.chart b u)

/-- Setup with colors and tickets. -/
structure Film.Machine (c : Film t σ β ρ ι) (B : Score.Board t σ β ρ)
    (p : t.Color → Palette β ρ) (G : Ticket t.Color B.cap → GroundGrammar σ β ρ) : Prop where
  hall : c.Hall B.toHall
  theory : GroundTheory B.D p G
  foundation (i) : Foundation c.page B.D (G i)
  edges (a) : B.edges a = (p a).edges
  smooth (a) : Smooth c.page c.scene (p a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning

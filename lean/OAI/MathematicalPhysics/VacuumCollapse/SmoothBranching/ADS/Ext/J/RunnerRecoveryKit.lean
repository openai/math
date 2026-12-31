module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.RunnerTicket

/-!
# Recovery estimates for the junction

Tools for recovering vacuum from
* tangential equations (soft part),
* light-slot equations (hard part),
* approximate divergence, and edge data.

ADS `jbelt`, recovery step and rescue. These are local propagation estimates,
usable also on halves of the station, or restricted by aperture.

Hard recovery uses the gap in axial frequency. We encode the needed
consequence of the gap directly by an averaging identity at slightly
longer scale (`Recoil.Null`). This way no loss based on the number of
different excitations is needed, even in using hard recovery on a region
cut out in position space.

`RecoveryKit` collects the estimates and some tools for the recovery
zones.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Filter
open Raw (PriceOn)
open T.Glide (Adapted)
open scoped Matrix

namespace Recoil

variable [Zoom]

/-- Weight for averaging on the unit interval. -/
def weight (t : K) : K := difZ K.smoothTransition t 1

/-- Vanishing average. -/
def Null (w : ℝ) (f : K → KM) : Prop :=
  (∫ᶻ t, weight t • f (mon (-w) * t) ∂unitZ) = 0

variable [Request] [Design] [Forecast]

abbrev width (s : Stage) : ℝ := s.fy 0.001
abbrev radius (s : Stage) : ℝ := s.fy 0.00001

def up (u : K4) (a : K) : K4 := u + shift4 0 a 0

structure Span (s : Stage) (Ω : Set K4) : Prop where
  thick : ∀ u ∈ Ω, disc (width s) u ⊆ Ω
  axial : ∀ u ∈ Ω, ∀ a, up u a ∈ Ω
  short : ∀ u ∈ Ω, Price (s.fy (-2)) (u 2)

def Reaches (Ω : Set K4) (e : K) : Prop :=
  ∀ u ∈ Ω, ∀ x ∈ Set.uIcc e (u 2), Function.update u 2 x ∈ Ω

/-- `H` picks up the hard part of `T`. -/
structure Split (s : Stage) (Ω : Set K4) (T H : MF) : Prop where
  stable : ∀ u ∈ Ω, ∀ a, (T - H) (up u a) = (T - H) u
  adapted : Adapted (width s) Ω H
  belt : ∀ u ∈ Ω, H u ≠ 0 → Price (-radius s) (u 2)
  null : ∀ u ∈ Ω, Null (width s) (fun a => H (up u a))

/-- Properties of the recovery zone, with both testing edges. -/
structure Inside (s : Stage) (c : Chamber) (φ : K) : Prop where
  onto : Set.SurjOn (c.pen s) (c.Cradle s φ) (c.Trail s φ)
  thick : ∀ X ∈ c.Trail s φ, disc (width s) X ⊆ c.Trail s φ
  shift : ∀ u ∈ c.Cradle s φ, ∀ a b k, IntK k →
    u + shift4 a b k ∈ c.Cradle s φ ∧ c.depth s (u + shift4 a b k) = c.depth s u
  span : Span s (c.Cradle s φ)
  active : Reaches (c.Cradle s φ) (s.other / s.α)
  quiet : Reaches (c.Cradle s φ) (s.edge / s.α)
  narrow : ∀ u ∈ c.Cradle s φ, Price (s.fy (0.332 * s.w)) (s.α * u 2)
  inner (u : X4) (lo : s.other / s.α ≤ u 2) (hi : u 2 ≤ s.edge / s.α) :
    u ∈ c.Cradle s φ ∧ 0.99 * c.xJ ≤ c.depth s u
  outer (u : X4) (h : u 2 = s.other / s.α) :
    Low (s.fy (0.336 * s.w)) (c.depth s u)
  middle (x : K) (h : Price (-radius s) x) :
    s.other / s.α ≤ x ∧ x ≤ s.edge / s.α

/-- Some cost and comparison rules around the pilot. -/
structure Near (Ω : Set K4) (g h : MF) (w b : ℝ) : Prop where
  patch : ∀ u ∈ Ω, Raw.Patch w h u
  metric : ∀ u ∈ Ω, EE.Spot.IsMetricAt h u
  price : PriceOn Ω (-100 * w) h
  inv : PriceOn Ω (-100 * w) (fun u => (h u)⁻¹)
  det : ∀ u ∈ Ω, ExactPrice 0 (h u).det
  christ : PriceOn Ω (-100 * w) (EE.Spot.christ h)
  christ_diff : PriceOn Ω (b - 1000 * w) (EE.Spot.christ h - EE.Spot.christ g)
  div_diff {T : MF} {q : ℝ} : PriceOn Ω q T →
    PriceOn Ω (b - 1000 * w + q) (Raw.div h T - Raw.div g T)

end Recoil

open Recoil

/-- Through-price and recovery tools. -/
class RecoveryKit : Prop where
  /-- Testing formula for a translation. -/
  flux [Zoom] {g T : MF} {u : K4} (hg : EE.Spot.IsMetricAt g u)
      (hT : Cal.niceM T u) (sym : ∀ᶠ x in Cal.hood u, (T x).IsSymm) (j : Fin 4) :
    (∑ i, EE.Spot.dm (fun x => T x * g x) u i i j) =
      EE.pair (T u) (EE.Spot.dm g u j) / 2 + ∑ k, Raw.div g T u k * g u k j

  /-- Axial waves have the required cancellation. -/
  null_phase [Zoom] {w : ℝ} (hw : 0 < w) {q : K} (hq : Low 0 q) (A : KM) :
    Null w (fun a => KC.phase (q * a) • A)
  null_integral [Zoom] {w : ℝ} {α R : Type} [Reps α R] (μ : MeasureZ α) [μ.Finite]
      {f : α → K → KM} (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ))
      (hf : ∀ i ∈ μ.set, Null w (f i)) :
    Null w (fun a => ∫ᶻ i, f i a ∂μ)

  /-- Recovery from soft and hard tests. -/
  recover [Request] [Design] [Forecast] [Zoom] {s : Stage} {G : Rest}
      (hs : s.Valid) (hg : s.Timber G)
      {Ω : Set K4} (zone : Span s Ω) {e : K} (reaches : Reaches Ω e)
      {w : ℝ} (hw : s.fy 10 ≤ w)
      {T H : MF} (reg : Adapted w Ω T) (sym : ∀ u ∈ Ω, (T u).IsSymm)
      (moderate : ∃ b, PriceOn Ω b T) (split : Split s Ω T H)
      {p : ℝ} (soft : PriceOn Ω p (keepOff 2 (T - H))) (hard : PriceOn Ω p (keepOff 1 H))
      (edge : ∀ u ∈ Ω, u 2 = e → ∀ j, Price p (T u 2 j))
      (div : PriceOn Ω p (Raw.div (G.pen s.α).gc T)) :
    PriceOn Ω (p - 10000 * w) T

  volume [Zoom] {G : Rest} (hg : G.Valid) :
    Raw.vol G.gc = G.mu

  uniform [Request] [Design] [Forecast] [Zoom] {s : Stage} {G : Rest}
      (hs : s.Valid) (hg : s.Timber G) :
    UniformZ (s.fy 10) (G.pen s.α).gc ∧ ∀ u, Raw.Patch (s.fy 10) (G.pen s.α).gc u

  near [Request] [Design] [Forecast] [Zoom] {s : Stage} {G : Rest}
      (hs : s.Valid) (hg : s.Timber G)
      {Ω : Set K4} {w b : ℝ} (hw : s.fy 10 ≤ w) (hb : 1000 * w ≤ b)
      (thick : ∀ u ∈ Ω, disc w u ⊆ Ω)
      {h : MF} (reg : Adapted w Ω h) (sym : ∀ u ∈ Ω, (h u).IsSymm)
      (close : PriceOn Ω b (h - (G.pen s.α).gc)) :
    Near Ω (G.pen s.α).gc h w b

  light [Request] [Design] [Forecast] [Zoom] {s : Stage} {G : Rest}
      (hs : s.Valid) (hg : s.Timber G)
      {u : K4} (hu : Price (-radius s) (u 2)) :
    let Γ := Raw.gamma (G.pen s.α).gc u
    Price (s.fy (-0.001)) Γ ∧
      ∀ i j, Price (s.fy 0.40) (Γ i 1 j) ∧ Price (s.fy 0.40) (Γ i j 1)

  inside [Request] [Design] [Forecast] [Zoom] {s : Stage} {c : Chamber} {G : Rest}
      (proper : c.Proper s G) {φ : K} (range : φ ∈ Set.Icc (s.front / 10) (2 * s.front)) :
    Inside s c φ

  /-- Divergence pulls along with the density. -/
  carry_div [Request] [Design] [Forecast] [Zoom] {s : Stage} {c : Chamber} {G : Rest}
      (proper : c.Proper s G)
      {u} (hu : u ∈ s.U)
      {g T : MF} (hg : EE.Spot.IsMetricAt g (c.pen s u)) (hT : Cal.niceM T (c.pen s u)) :
    Raw.div (c.pullG s g) (c.carry s T) u =
      (c.tick s u) • ((c.lower s u).map (algebraMap K KC) *ᵥ Raw.div g T (c.pen s u))

  /-- Linearized operator and coordinate change. -/
  carry_lin [Request] [Design] [Forecast] [Zoom] {s : Stage} {c : Chamber} {G : Rest}
      (proper : c.Proper s G)
      {u} (hu : u ∈ s.U)
      {g h : MF} (hg : EE.Spot.IsMetricAt g (c.pen s u)) (hh : Cal.niceM h (c.pen s u))
      (sym : ∀ᶠ x in Cal.hood (c.pen s u), (h x).IsSymm)
      (Λ : KC) :
    Raw.L ((c.norm s : KC)⁻¹ * Λ) (c.pullG s g) (c.pullG s h) u =
      c.carry s (Raw.L Λ g h) u

/-! ## Divergence earnings for the effective density -/

namespace Chamber

variable [Request] [Design] [Forecast] [Zoom]

abbrev toolWidth (c : Chamber) := c.z.x * SmoothBranching.ADS.c 196

/-- Low zone. Ahead of the target front by a fixed factor. -/
abbrev lowΩ (c : Chamber) (s : Stage) := c.Cradle s (0.70 * s.front)
abbrev lowTrail (c : Chamber) (s : Stage) := c.Trail s (0.70 * s.front)

/-- Width and earnings on the low zone. `g` is the metric and `F` the
effective density, both on Cartesian space. -/
structure Earns (c : Chamber) (s : Stage) (G : Rest) (g F : MF) : Prop where
  wide : s.fy 10 ≤ c.toolWidth
  near : Near (c.lowΩ s) (G.pen s.α).gc (c.pullG s g) c.toolWidth (s.fy (s.v 221))
  g_adapted : Adapted c.toolWidth (c.lowΩ s) (c.pullG s g)
  adapted : Adapted c.toolWidth (c.lowΩ s) (c.carry s F)
  sym : SymF (c.carry s F)
  moderate : ∃ b, PriceOn (c.lowΩ s) b (c.carry s F)
  cash {p} : PriceOn (c.lowΩ s) p (c.carry s F) → PriceOn (c.lowTrail s) (p - s.fy 10) F
  carry {p} : PriceOn (c.lowTrail s) p F → PriceOn (c.lowΩ s) (p - s.fy 10) (c.carry s F)
  div {p} : p ≤ 40.6 * c.p → PriceOn (c.lowΩ s) p (c.carry s F) →
    PriceOn (c.lowΩ s) (p + s.fy (s.v 231.45)) (Raw.div (c.pullG s g) (c.carry s F))
  div_pilot {p} : p ≤ 40.6 * c.p → PriceOn (c.lowΩ s) p (c.carry s F) →
    PriceOn (c.lowΩ s) (p + s.fy (s.v 220)) (Raw.div (G.pen s.α).gc (c.carry s F))

end Chamber

/-- On the low trail, improved divergence prices in Penrose coordinates. -/
class ChargeTheory : Prop where
  earns [Request] [Design] [Forecast] [Zoom]
      {c : Chamber} {s : Stage} {G : Rest} {w : ℝ} {j : Metric}
      (ticket : c.Ticket s G w j) {σ : Type} [Finite σ] (t : c.silent.Take σ) :
    c.Dry t → c.Wears s t.g0 → c.Earns s G t.g0 t.F

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

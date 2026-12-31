module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Campaign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Perch

/-!
# Shutter crossing

Additional guarantees through lit points in the shutter of a wave
skin. "Lit" here refers to the chart aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc DSL Head

variable [Zoom]

private theorem shines {v : K} (h : ∀ t : ℝ, t < 0.75 → K.real t ≤ v) : 0 < v := by
  have z := K.real_strictMono (show (0 : ℝ) < 0.5 from by norm_num)
  rw [map_zero] at z
  exact z.trans_le (h 0.5 (by norm_num))

theorem Attached.shine_pos {w : Wing K} {a} (h : Attached w a) : 0 < w.shine a.1 :=
  shines h.1

namespace Perch

variable (p : Perch)

/-- Lit in shutter (also contains the tent). -/
def sill : Set (Coord K) :=
  {a | Stave.Bright (p.wing.chart.light a) ∧ p.pos a ∈ p.shutter}

/-- Bridge intervals for ruling operations. -/
def bridge (t : K) : Set K := Set.uIcc (-p.edge) t ∪ Set.uIcc p.edge t

structure Beam (l : Launch K) : Prop where
  channel : p.wing.Channel l
  left : p.wing.latch l (-p.edge) = 0
  right : p.wing.latch l p.edge = 1
  pass {s t} : p.wing.Pass l s t → t ∈ p.bridge s
  canvas {t} : (l, t) ∈ p.sill → p.wing.canvas (l, t) = 1
  spans {t u} : (l, t) ∈ p.sill → u ∈ p.bridge t → (l, u) ∈ p.sill

end Perch

variable [Request] [Design] [Forecast] {m : Menu}

namespace Skin

variable (s : Skin m)

/-- Widths through site, in cart and in wing charts; full canvas
and bridge propagation when there's positive shine. -/
structure Propels (h : Hue m) (w : ℝ) : Prop where
  lit {a} : Attached (s.b.wing h) a → s.b.Lit h a
  beam {l} : 0 < (s.b.wing h).shine l → (s.perch h).Beam l
  sill {a} : a ∈ (s.perch h).sill → disc w a ⊆ (s.perch h).sill
  tent {a} : a ∈ (s.perch h).tent → disc w a ⊆ (s.perch h).tent
  cart {x} : x ∈ s.shutter ∩ s.footprint h → disc w x ⊆ s.shutter ∩ s.footprint h

variable {s} {h} {w}

theorem Propels.on_sill (p : s.Propels h w) {a} (ha : a ∈ (s.perch h).tent) :
    a ∈ (s.perch h).sill :=
  ⟨p.lit ha.1, ha.2⟩

theorem Propels.attach (p : s.Propels h w) {a} (ha : a ∈ (s.perch h).sill)
    (hs : ∀ t : ℝ, t < 0.75 → K.real t ≤ (s.b.wing h).shine a.1) :
    a ∈ (s.perch h).tent := by
  refine ⟨⟨hs, fun t ht => ?_⟩, ha.2⟩
  rw [(p.beam (shines hs)).canvas ha]
  exact (K.real_strictMono.monotone (ht.le.trans (by norm_num : (0.9 : ℝ) ≤ 1))).trans
    (map_one _).le

theorem Propels.span (p : s.Propels h w) {l t u} (ht : (l, t) ∈ (s.perch h).tent)
    (hu : u ∈ (s.perch h).bridge t) : (l, u) ∈ (s.perch h).tent :=
  p.attach ((p.beam ht.1.shine_pos).spans (p.on_sill ht) hu) ht.1.1

end Skin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

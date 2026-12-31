module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Gauge
public import Mathlib.Topology.UnitInterval

/-!
# AV Peel: linear Pack API

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped NNReal
open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Shore

open scoped unitInterval

variable (s : Shore K) (p : Port K)

def nib (a : I) : ℝ≥0 := ⟨a, a.2.1⟩

/-- Rectangle of relative widths a,b (in unit interval). -/
def slip (a b : I) :=
  p.t - Finsupp.single s.x (coin K p.q ((1-a) * p.ℓ))
      - Finsupp.single s.y (coin K p.q ((1-b) * p.F.moment))

/-- The packing relation. Both cuts include the diagonal. -/
structure Packet (u v : s.A) : Prop where
  output : v ∈ s.X p.t
  corner (a : I) : v ∈ (s.X (s.slip p a 1) ⊔ s.X (s.slip p 1 (σ a)) :
    Submodule s.D.E.R s.A)
  spot (a : I) : u - v ∈ s.J p.f (a * p.ℓ - p.f) (nib (σ a) • p.F)

structure Interpolates : Prop where
  fill {u} : u ∈ s.W p.f 0 → ∃ v, s.Packet p u v
  unique {u v w} : s.Packet p u v → s.Packet p u w → v = w
  track {u v} (pack : s.Packet p u v) (a b : ℝ≥0) (h : a+b < 1) :
    u - v ∈ s.J p.f (a * p.ℓ - p.f) (b • p.F)
  read {u v} (pack : s.Packet p u v) (ρ : ℝ) (h : 0 ≤ ρ) (k : ρ ≤ 1) (w : s.A)
    (hw : w ∈ s.X (s.bay p ρ))
    (agree : u - w ∈ s.J p.f (ρ * p.ℓ - p.f) p.F) :
    v - w ∈ s.W (p.f - ρ * p.ℓ) 0

variable {s p} {u v u' v' : s.A}
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

lemma packet_zero : s.Packet p 0 0 :=
  ⟨Submodule.zero_mem _, fun _ => Submodule.zero_mem _, by simp⟩

lemma Packet.add (h : s.Packet p u v) (k : s.Packet p u' v') :
    s.Packet p (u+u') (v+v') :=
  ⟨Submodule.add_mem _ h.output k.output,
    fun a => Submodule.add_mem _ (h.corner a) (k.corner a),
    fun a => by rw [add_sub_add_comm]; exact Submodule.add_mem _ (h.spot a) (k.spot a)⟩

lemma Packet.smul (h : s.Packet p u v) (r : s.D.E.R) :
    s.Packet p (r • u) (r • v) :=
  ⟨Submodule.smul_mem _ r h.output,
    fun a => Submodule.smul_mem _ r (h.corner a),
    fun a => by rw [← smul_sub]; exact Submodule.smul_mem _ r (h.spot a)⟩

end Shore

/-- Linear part of packing, from film assumptions only. -/
def LinearAPI (R : Rates K) : Prop :=
  ∀ {s : Shore K}, s.Warm → s.film.Lit R → ∀ {p}, s.Fit p → s.Interpolates p

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel

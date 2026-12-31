module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Drum
public import OAI.NumberTheory.Langlands.BlochKato.SR.Vigil
public import OAI.NumberTheory.Langlands.BlochKato.SR.Tally
import OAI.NumberTheory.Langlands.EN.GeoBasic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Vigil readings on an assay render

Spotwise reaction and integration.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

variable {Ω : T.I → Type} [∀ i, MeasurableSpace (Ω i)]

namespace Render

variable (r : Render a)

abbrev F (i) := (r.full i).lab
abbrev Probe (Ω : T.I → Type) := Vigil.Banners r.F Ω
abbrev Spot (v : Vigil r.A Ω) := v.Spot

variable (v : Vigil r.A Ω)

abbrev spotTrace (w : r.Spot v) (u : T.Rep a) :
    (v.lamp w).Trace (fun i => r.F i.1) r.kit.ι :=
  fun i Q => (u i.1) ⊗ₑ T.chart i.1 r.kit Q

def targetJ (t : r.Probe Ω) (w : r.Spot v) (u : T.Rep a) :=
  (v.lamp w).snap (r.spotTrace v w u) (fun i => t i.1 i.2)

abbrev heights : r.Tag × Entries n → ℝ := fun i => (r.meter i.1).r

def strike (t : r.Probe Ω) (w : r.Spot v) (u : T.Rep a) (j : r.Tag) :=
  tally (speed n) (r.targetJ v t w u) r.heights (Prod.mk j)

abbrev meterPort (i) : Port (r.F i) r.kit.ι (B.D.W (T.k i)) := Port.right

structure Flew (v : Vigil r.A Ω) (t : r.Probe Ω) (d : ℝ) : Prop extends v.Flies t d where
  temper i : ∀ᵐ z ∂v.μ i, Tempered (r.meterPort i) d (t i z)

lemma ins_dist (h : T.Running) (u : T.Rep a) (x : r.V) :
    ∃ d, ∀ᶠ i in T.U.f, dist (r.ins i (u i) 0) (r.ins i (u i) x.ofLp) ≤ d := by
  have a := h.pat.weighs.metric r.kit.stack (r.cov 0) (r.cov x.ofLp)
  refine ⟨√(speed n) * dist (r.cov 0) (r.cov x.ofLp)+1,
    (a.eventually_le_const (lt_add_one _)).mono fun i e => ?_⟩
  rw [ins,ins,dist_tens_tens_left]
  exact e

abbrev pins (w : r.Spot v) : Cal.Ports (fun i => r.F i.1) r.kit.ι (v.lamp w).Letter :=
  fun i => r.meterPort i.1

namespace Flew

open Probability.Langlands

variable {r v} {t : r.Probe Ω} {d : ℝ} (h : r.Flew v t d)
include h

lemma fits (w : r.Spot v) :
    Fits w.f (v.lamp w).X (W := (v.lamp w).Letter) (L := fun i => r.F i.1)
      (r.pins v w) (fun i => t i.1 i.2) d := by
  refine ⟨h.toFlies.moderate w,fun b hb => w.of_ae (Eventually.of_forall fun i =>
    (h.temper i).mono fun z e => ?_)⟩
  exact ⟨fun x y => ⟨(e.bounds x y).1,(e.bounds ..).2.trans hb.le⟩,e.shift⟩

variable [Hearing] [Compression]

lemma reaction (w : r.Spot v) (u : T.Rep a) :
    Reaction (v.lamp w).circuit r.kit.stack (W := (v.lamp w).Letter) (L := fun i => r.F i.1)
      (r.pins v w) (fun i => t i.1 i.2) d (r.targetJ v t w u) :=
  ((h.spot w).right r.kit.stack (fun i => u i.1)).response (h.fits w)

omit [Compression] in
lemma phase (w : r.Spot v) (u : T.Rep a) (x y : r.Tag → ℝ) :
    Tendsto (fun i => v.stroke t i.1 (r.ins i.1 (u i.1) y) i.2 -
                       v.stroke t i.1 (r.ins i.1 (u i.1) x) i.2) w.f
      (𝓝 (r.targetJ v t w u (r.cov y) * speed n - r.targetJ v t w u (r.cov x) * speed n)) :=
  ((h.spot w).right r.kit.stack (fun i => u i.1)).sees (h.toFlies.moderate w) _ _

lemma read (w : r.Spot v) (u : T.Rep a) : Readout (speed n) (r.targetJ v t w u) d :=
  readout (h.reaction w u) (h.spot w).rate.pos

lemma play {μ : ∀ i, Measure (Ω i)} {c : Mic r μ}
    {p : ∀ i, Ω i → ℝ} (dr : c.Drum v.μ v.mass p (v.stroke t))
    (u : T.Rep a) :
    c.Audible u ∧ ∀ j, Pic (fun w : r.Spot v => w.eval p * r.strike v t w u j) (c.grad u j) := by
  refine dr.play (r.ins_dist h.venue.toRunning _)
    (g := fun w => WithLp.toLp 2 (r.strike v t w u)) ?_
  intro w x
  let F Q := r.targetJ v t w u Q * speed n
  let δ : r.Tag × Entries n → ℝ := fun i => x i.1
  have e (s : ℝ) : w.eval (Mic.hit (v.stroke t) u (s • x)) =
      F (Cov.diag (r.heights - s • δ)) - F (r.cov 0) :=
    w.eval_eq (h.phase w u 0 (s • x).ofLp)
  simp_rw [e]
  exact ⟨((h.read w u).concave r.heights δ).sub (convexOn_const _ convex_univ),
    ((h.read w u).squad r.heights x).sub_const _⟩

end Flew

/-- Matching microscope to microphone. -/
structure Match (t : r.Probe Ω) {μ : ∀ i, Measure (Ω i)} (c : Mic r μ) (p : ∀ i, Ω i → ℝ) : Prop where
  meas i : Measurable (p i)
  bdd : ∃ C, 0 ≤ C ∧ ∀ i, ∀ᵐ z ∂v.μ i, |p i z| ≤ C
  eqn i x : Integrable (fun z => p i z * v.stroke t i x z) (v.μ i) →
    Integrable (c.read i x) (μ i) ∧ c.total i x = ∫ z, p i z * v.stroke t i x z ∂v.μ i

variable {r v} {t : r.Probe Ω} {p : ∀ i, Ω i → ℝ}

lemma Match.drum {d : ℝ} {μ : ∀ i, Measure (Ω i)} {c : Mic r μ}
    (m : r.Match v t c p) (h : v.Flies t d) :
    c.Drum v.μ v.mass p (v.stroke t) where
  fin := h.fin
  mass := h.full
  weight := m.meas
  bdd := m.bdd
  eqn := m.eqn
  meas := h.stroke
  zero := h.zero
  lip := h.lip

lemma Match.unweighted {c : Mic r v.μ}
    (eq : ∀ i x z, c.read i x z = v.stroke t i x z) :
    r.Match v t c (fun _ _ => 1) :=
  ⟨fun _ => measurable_const,⟨1,by simp⟩,
    fun i x => by simp [Mic.total,funext (eq i x)]⟩

end Render
end OAI.NumberTheory.Langlands.BlochKato.SR

module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Fine
public import OAI.NumberTheory.Langlands.Reel.Surface
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Turn

/-!
# Hearing through calibration

At every hit, in either orientation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology

variable {I H : Type} {U : UFrame I} {V : UFrame H}

private theorem hit_map {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)}
    {g : H → I} {w : ∀ s, Ω (g s)}
    (h : Hits U μ V g w) (f : ∀ i, Ω i → Ω i)
    (hf : ∀ i, MeasurePreserving (f i) (μ i) (μ i)) :
    Hits U μ V g (fun s => f (g s) (w s)) := by
  suffices Tendsto (fun x : Sigma Ω => (⟨x.1,f x.1 x.2⟩ : Sigma Ω)) (U.tail μ) (U.tail μ) from
    this.comp h
  intro s hs
  change Tendsto (fun i => μ i {x | (⟨i,x⟩ : Sigma Ω) ∉ s}) U.f (𝓝 0) at hs
  change Tendsto (fun i => μ i ((f i) ⁻¹' {x | (⟨i,x⟩ : Sigma Ω) ∉ s})) U.f (𝓝 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => zero_le) (fun i => (hf i).measure_preimage_le _)

namespace Calibrated

open Analysis.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {S : Roll K} {D : Hub} {P : Pattern C D}
  {k : I → ℕ} {r : ℝ}
  {E : ∀ i, Engine (C.surface S (k i))}
  {pick : Crayon D k}
  {c : Loom P k (fun i => (E i).X)}
  (hc : Calibrated P U k r E pick c) (h : ∀ i, (E i).Fine)
  {g : H → I}

include hc h

theorem hears_rel {w}
    (hw : Hits U (fun i => kappa (C.G (k i))) V g w)
    (hb : ∃ L : ℝ, ∀ᶠ s in V.f, |(w s).1.toAdd| ≤ L) :
    Hears P V (k ∘ g) r (fun s => pick (g s)) (fun s => c (g s))
      (fun s => (E (g s)).rel) w (LegList.atPos V (k ∘ g) w) where
  resolves := .of_forall fun s => by
    have hi := h (g s)
    have := hi.cone
    exact Resolves.of hi.law_rel hi.prism_rel
  weighs := hc.weighs.comp hw.tendsto
  base := hc.base V g hw.tendsto
  atSite := (hc.rel V g w hw hb).1
  leg := by
    rintro _ z ⟨rfl,hz,ht⟩
    exact (hc.rel V g w hw hb).2 (Set.mem_univ _) hz ht

theorem hears_axis {p : Nat.Primes} (b : Bool) (hp : p ∈ C.good)
    {w} (hw : Hits U (fun i => phaseMeasure (C.G (k i)) p) V g w) :
    Hears P V (k ∘ g) r (fun s => pick (g s)) (fun s => c (g s))
      (fun s => (E (g s)).axis b p) w LegList.empty where
  resolves := .of_forall fun s => by
    have hi := h (g s)
    have := hi.cone
    exact Resolves.of (hi.law_axis _ hp) (hi.prism_axis _ hp)
  weighs := hc.weighs.comp hw.tendsto
  base := hc.base V g hw.tendsto
  atSite := hc.axis b p hp V g w hw
  leg hm := hm.elim

theorem hears_ray {p : Nat.Primes} (hp : p ∈ C.good) {t} (ht : 0 < t)
    {w} (hw : Hits U (fun i => legMeasure (C.G (k i)) p) V g w) :
    Hears P V (k ∘ g) r (fun s => pick (g s)) (fun s => c (g s))
      (fun s => (E (g s)).ray p t) w (LegList.around V (k ∘ g) w) where
  resolves := .of_forall fun s => by
    have hi := h (g s)
    have := hi.cone
    exact Resolves.of (hi.law_ray hp ht) (hi.prism_ray hp ht)
  weighs := hc.weighs.comp hw.tendsto
  base := hc.base V g hw.tendsto
  atSite := (hc.ray p hp t ht V g w hw).1
  leg := by
    rintro _ z ⟨n,rfl,hz,ht'⟩
    exact (hc.ray p hp t ht V g w hw).2 n (Set.mem_univ _) hz ht'

theorem hears_flip_rel {w}
    (hw : Hits U (fun i => kappa (C.G (k i))) V g w)
    (hb : ∃ L : ℝ, ∀ᶠ s in V.f, |(w s).1.toAdd| ≤ L) :
    Hears P V (k ∘ g) r (fun s => pick (g s)) (fun s => c (g s))
      (fun s => (E (g s)).flip.rel) w (LegList.atPos V (k ∘ g) w).check := by
  have hw' := hit_map hw (fun _ => (·⁻¹)) (fun _ => Measure.measurePreserving_inv _)
  obtain ⟨L,hL⟩ := hb
  have h' := hc.hears_rel h hw' ⟨L, by simpa⟩
  obtain ⟨a,-,ha⟩ := isCompact_Icc.ultrafilter_le_nhds
    (V.ultra.map (fun s => (w s).1.toAdd)) (le_principal_iff.mpr (show
      ∀ᶠ s in V.f, (w s).1.toAdd ∈ Set.Icc (-L) L from hL.mono fun _ hs => abs_le.mp hs))
  change Tendsto _ V.f (𝓝 a) at ha
  rw [LegList.check_atPos]
  refine Hears.change (f := fun _ => (·⁻¹)) (b := fun _ z => Age.u z⁻¹)
    h' (Real.exp_pos _) ha.neg.rexp ?_
  exact .of_forall fun s => by
    have hi := h (g s)
    have := hi.cone
    exact Resolves.of hi.toClear.flip.law_rel hi.toClear.flip.prism_rel

theorem hears_flip_axis {p : Nat.Primes} (b : Bool) (hp : p ∈ C.good)
    {w} (hw : Hits U (fun i => phaseMeasure (C.G (k i)) p) V g w) :
    Hears P V (k ∘ g) r (fun s => pick (g s)) (fun s => c (g s))
      (fun s => (E (g s)).flip.axis b p) w LegList.empty :=
  hc.hears_axis h (!b) hp hw

theorem hears_flip_ray {p : Nat.Primes} (hp : p ∈ C.good) {t} (ht : 0 < t)
    {w} (hw : Hits U (fun i => legMeasure (C.G (k i)) p) V g w) :
    Hears P V (k ∘ g) r (fun s => pick (g s)) (fun s => c (g s))
      (fun s => (E (g s)).flip.ray p t) w (LegList.around V (k ∘ g) w).check := by
  have hw' := hit_map hw (fun _ => Prod.swap) (fun _ => Measure.measurePreserving_swap)
  have h' := hc.hears_ray h hp (inv_pos.mpr ht) hw'
  rw [LegList.check_around]
  refine Hears.change (f := fun _ => Prod.swap) (b := fun _ _ => t) h' ht tendsto_const_nhds ?_
  exact .of_forall fun s => by
    have hi := h (g s)
    have := hi.cone
    exact Resolves.of (hi.toClear.flip.law_ray hp ht) (hi.toClear.flip.prism_ray hp ht)

end Calibrated

end OAI.NumberTheory.Langlands.BlochKato.Cal

module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.FamilyDefs


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Topology Filter Set _root_.MeasureTheory
open scoped ContDiff

namespace Vorticity

open scoped FastNormed FastVector FastVorticity

section
variable {E : Type*} [NormedAddCommGroup E]

lemma MeasHist.histOn (f : MeasHist E) {I : Set ℝ} :
    HistOn (⇑f) I :=
  ⟨f.meas.restrict, ‖f‖, fun t _ => f.bound t⟩

lemma HistOn.history {I : Set ℝ} {f : ℝ → E} (h : HistOn f I) (hI : MeasurableSet I) :
    ∃ g : MeasHist E, EqOn g f I ∧ ∀ t ∉ I, g t = 0 := by
  obtain ⟨C, b⟩ := h.bdd
  have b' t : ‖I.indicator f t‖ ≤ max C 0 := by
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht]
      exact (b t ht).trans (le_max_left _ _)
    · rw [indicator_of_notMem ht, norm_zero]
      exact le_max_right ..
  exact ⟨MeasHist.ofBound ((aestronglyMeasurable_indicator_iff hI).mpr h.meas) b',
    fun _ ht => indicator_of_mem ht _, fun _ ht => indicator_of_notMem ht _⟩
end

namespace Chamber

namespace Knobs

variable {𝕜 : Type} [RCLike 𝕜] {k : ℕ} {L : ℝ}

/-! ## Importing and exporting ambient histories -/

lemma meas_ambient (g : MeasHist (InitField 𝕜 k L)) {I : Set ℝ} :
    MeasPer k L (fun t => ⇑(g t).val) I :=
  MeasPer.of_buc (MeasHist.map (perBUC 𝕜 k L 3 (V 3 𝕜)).subtypeL g).histOn
    fun t _ => (g t).property

lemma exists_ambient {I : Set ℝ} {f : ℝ → R3 → V 3 𝕜} (h : MeasPer k L f I)
    (hL : 0 < L) (hI : MeasurableSet I) :
    ∃ g : MeasHist (InitField 𝕜 k L),
      EqOn (fun t => ⇑(g t).val) f I ∧ ∀ t ∉ I, g t = 0 := by
  obtain ⟨u, hu, z⟩ := HistOn.history (h.histOn_toBUC hL hI) hI
  have e {t} (ht : t ∈ I) : ⇑(u t) = f t := by
    rw [hu ht]
    exact h.coe_toBUC hL t ht
  have per t : IsPer L ⇑(u t) := by
    by_cases ht : t ∈ I
    · rw [e ht]
      exact h.per t ht
    · rw [z _ ht]
      exact IsPer.zero
  let v : ℝ → InitField 𝕜 k L := fun t => ⟨u t, per t⟩
  have m : AEStronglyMeasurable v volume :=
    IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp u.meas
  exact ⟨MeasHist.ofBound m (fun t => u.bound t), fun _ ht => e ht,
    fun t ht => Subtype.ext (z t ht)⟩

/-! ## The solution map -/

variable {a b : ℝ} {q : Knobs 𝕜 k L}

lemma Works.motion_eq (w : Works a b q) (hL : 0 < L) (t : Icc a b) :
    motion a b q t = toBUC k (run a q t) := by
  rw [motion]
  unfold run
  rw [dite_eq_left (w.regular.cx.continuousOn_toBUC hL)]
  rfl

lemma Works.raw (w : Works a b q) (hL : 0 < L) (t : Icc a b) :
    ⇑(motion a b q t) = run a q t := by
  rw [w.motion_eq hL]
  exact w.regular.cx.coe_toBUC hL t t.property

/-! ## Representing raw data -/

variable {v s : ℝ → 𝕜} {H : ℝ → R3 → V 3 𝕜} {f : R3 → V 3 𝕜}

lemma exists_knobs (hL : 0 < L)
    (hv : HistOn v (Icc a b)) (hs : HistOn s (Icc a b))
    (hH : MeasPer k L H (Icc a b)) (hf : SpatiallyPeriodic k L f) :
    ∃ q : Knobs 𝕜 k L, Represents a b q v s H f := by
  obtain ⟨v', hv', -⟩ := HistOn.history hv measurableSet_Icc
  obtain ⟨s', hs', -⟩ := HistOn.history hs measurableSet_Icc
  obtain ⟨H', hH', -⟩ := exists_ambient hH hL measurableSet_Icc
  exact ⟨(⟨hf.buc hL, hf.per⟩, v', s', H'), rfl, hv', hs', hH'⟩

namespace Represents
variable (r : Represents a b q v s H f)
include r

lemma add {p v' s' H' f'} (r' : Represents (L := L) (k := k) a b p v' s' H' f') :
    Represents a b (q + p) (v + v') (s + s') (H + H') (f + f') :=
  ⟨congrArg₂ (· + ·) r.initial r'.initial,
    fun _ ht => congrArg₂ (· + ·) (r.diffusivity ht) (r'.diffusivity ht),
    fun _ ht => congrArg₂ (· + ·) (r.speed ht) (r'.speed ht),
    fun _ ht => congrArg₂ (· + ·) (r.field ht) (r'.field ht)⟩

lemma smul (c : 𝕜) :
    Represents a b (c • q) (c • v) (c • s) (c • H) (c • f) :=
  ⟨congrArg (c • ·) r.initial, fun _ ht => congrArg (c • ·) (r.diffusivity ht),
    fun _ ht => congrArg (c • ·) (r.speed ht), fun _ ht => congrArg (c • ·) (r.field ht)⟩

lemma works_iff :
    Works a b q ↔ MildSpeedRegular k L v s H 0 a f b ∧
      ∃ c > 0, ∀ t ∈ Icc a b, c ≤ RCLike.re (v t) := by
  rw [← r.initial]
  constructor
  · rintro ⟨g, c, hc, h⟩
    exact ⟨g.congr r.diffusivity.symm r.speed.symm r.field.symm (eqOn_refl ..),
      c, hc, fun t ht => r.diffusivity ht ▸ h t ht⟩
  · rintro ⟨g, c, hc, h⟩
    exact ⟨g.congr r.diffusivity r.speed r.field (eqOn_refl ..),
      c, hc, fun t ht => (r.diffusivity ht).symm ▸ h t ht⟩

lemma run_eq : EqOn (run a q) (chamberSpeed L v s H 0 a f) (Icc a b) := by
  rw [← r.initial]
  exact chamberSpeed_congr r.diffusivity r.speed r.field (eqOn_refl ..)

lemma raw (w : Works a b q) (hL : 0 < L) (t : Icc a b) :
    ⇑(motion a b q t) = chamberSpeed L v s H 0 a f t :=
  (w.raw hL t).trans (r.run_eq t.property)

end Represents
end Knobs

/-! ## Holomorphic chamber solutions

Here holomorphy is at fixed spatial points (also fixed times); uniform
bounds are required on the inputs only. Use `.passenger` with
`IncompressibleFlow.Vorticity.IsTransport.lieTwo`, `.lieOne` or `.adv`. Domains are open: to get
results even on the boundary of a target disk, work on a larger one.
-/

structure HolVisc (D : Set ℂ) (I : Set ℝ) (ν : ℂ → ℝ → ℂ) : Prop where
  visc : ∀ z ∈ D, Visc (ν z) I
  lower : ∃ m > 0, ∀ z ∈ D, ∀ t ∈ I, m ≤ (ν z t).re
  bdd : ∃ M, ∀ z ∈ D, ∀ t ∈ I, ‖ν z t‖ ≤ M
  hol : ∀ t ∈ I, DifferentiableOn ℂ (ν · t) D

structure HolField (D : Set ℂ) (L : ℝ) (I : Set ℝ) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (f : ℂ → ℝ → R3 → E) : Prop where
  reg : ∀ z ∈ D, CxRPer 2 L (f z) I
  bdd : ∃ M, ∀ z ∈ D, ∀ t ∈ I, bcNorm 2 (f z t) ≤ M
  hol : ∀ t ∈ I, ∀ x, DifferentiableOn ℂ (f · t x) D

/-- Complexification, scalar slice. -/
def complexifyScalar (f : R3 → ℝ) : R3 → ℂ := Complex.ofReal ∘ f

/-- Complexification compatibility for the active problem in `ExistCore`.
Here we also provide it for passengers `impulse` and `passive`. -/
class HolTheory : Prop where
  hol_toBUC {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [CompleteSpace E] [SecondCountableTopology E]
    {D : Set ℂ} {k : ℕ} {L M : ℝ} {f : ℂ → R3 → E}
    (hD : IsOpen D) (hL : 0 < L) (hf : ∀ z ∈ D, SpatiallyPeriodic k L (f z))
    (hb : ∀ z ∈ D, bcNorm k (f z) ≤ M)
    (hh : ∀ x, DifferentiableOn ℂ (f · x) D) :
    DifferentiableOn ℂ (fun z => toBUC k (f z)) D

  active {a b L : ℝ} {D : Set ℂ} {ν : ℂ → ℝ → ℂ} {H F w : ℂ → ℝ → R3 → C3}
    (hD : IsOpen D) (hL : 0 < L) (hab : a ≤ b)
    (hn : HolVisc D (Icc a b) ν)
    (hH : HolField D L (Icc a b) H) (hF : HolField D L (Icc a b) F)
    (hw : ∀ z ∈ D, CxPer 2 L (w z) (Icc a b))
    (he : ∀ z ∈ D, VorticityEquation (ν z) (induced L (H z) (w z)) (F z) (w z) (Icc a b))
    (hb : ∃ M, ∀ z ∈ D, bcNorm 2 (w z a) ≤ M)
    (hi : ∀ x, DifferentiableOn ℂ (w · a x) D) :
    (∀ t ∈ Icc a b, ∀ x, DifferentiableOn ℂ (w · t x) D) ∧
    (∀ t ∈ Icc a b, ∀ x, DifferentiableOn ℂ (fun z => induced L (H z) (w z) t x) D)

  passenger {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [CompleteSpace E] [SecondCountableTopology E]
    {B : (R3 → C3) → (R3 → E) → R3 → E} (hB : IsTransport B)
    {a b L : ℝ} {D : Set ℂ} {ν : ℂ → ℝ → ℂ} {v : ℂ → ℝ → R3 → C3} {F u : ℂ → ℝ → R3 → E}
    (hD : IsOpen D) (hL : 0 < L) (hab : a ≤ b)
    (hn : HolVisc D (Icc a b) ν)
    (hv : HolField D L (Icc a b) v) (hF : HolField D L (Icc a b) F)
    (hu : ∀ z ∈ D, CxPer 2 L (u z) (Icc a b))
    (he : ∀ z ∈ D, TransportEquation B (ν z) (v z) (F z) (u z) (Icc a b))
    (hb : ∃ M, ∀ z ∈ D, bcNorm 2 (u z a) ≤ M)
    (hi : ∀ x, DifferentiableOn ℂ (u · a x) D) :
    ∀ t ∈ Icc a b, ∀ x, DifferentiableOn ℂ (u · t x) D

  impulse_complex {a b L : ℝ} {ν : ℝ → ℝ} {v : ℝ → R3 → R3}
    {F : ℝ → R3 → R3} {f : R3 → R3}
    (hL : 0 < L) (hab : a ≤ b) (hn : Visc ν (Icc a b))
    (hv : CxRPer 2 L v (Icc a b)) (hF : CxRPer 2 L F (Icc a b)) (hf : SpatiallyPeriodic 2 L f) :
    EqOn (complexify ∘ impulse L ν v F a f)
      (impulse L (Complex.ofReal ∘ ν) (complexify ∘ v) (complexify ∘ F) a (complexify f))
      (Icc a b)

  passive_complex {a b L : ℝ} {ν : ℝ → ℝ} {v : ℝ → R3 → R3}
    {F : ℝ → R3 → ℝ} {f : R3 → ℝ}
    (hL : 0 < L) (hab : a ≤ b) (hn : Visc ν (Icc a b))
    (hv : CxRPer 2 L v (Icc a b)) (hF : CxRPer 2 L F (Icc a b)) (hf : SpatiallyPeriodic 2 L f) :
    EqOn (complexifyScalar ∘ passive L ν v F a f)
      (passive L (Complex.ofReal ∘ ν) (complexify ∘ v) (complexifyScalar ∘ F) a
        (complexifyScalar f)) (Icc a b)

end Chamber
end Vorticity

end

end OAI.Analysis.IncompressibleFlow

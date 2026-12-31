module

public import OAI.NumberTheory.Langlands.AF.SubVia
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Report
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Split
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.KernelPersistence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Focus

/-!
# Kernel results for phase systems

Signatures.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open Arith
open scoped Ac

namespace Tape.Label

open MeasureTheory.Langlands

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

/-- Strong-map persistence of families, codes and sections, with target kernel
`ker` on mapped source. -/
structure Persists (k : KernelSource R G) (s : Sample P G)
    {S : Arith} {Q : PrimePlaces S} (m : Map R S)
    (ker : ∀ w : ℝ, Profile G → (m.bundle (k.T w)).Cut) (s' : Sample Q G) : Prop where
  family {A : R.Bundle} {X} (h : s.IsCoreFamily A X) :
    s'.IsCoreFamily (m.bundle A) (fun z => m.g.sub (X z))
  code {A : R.Bundle} {X} (h : s.Code A X) :
    s'.Code (m.bundle A) (m.g.sub X)
  sections {A : R.Bundle} {X} (h : s.Core A X) {w : ℝ} (hw : 0 ≤ w) :
    m.g.subVia (m.tg.mul A.gen (k.T w).gen).symm (k.sections s w A X) =
      (KernelSource.mk (k.toTapeSource.map m) ker).sections s' w (m.bundle A) (m.g.sub X)

variable {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [Group C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C] [SecondCountableTopology C]

structure SplitResults (l : t.Label G) (d : PrimeMotion P G)
    (H : OpenSubgroup G) (φ : H →ₜ* C) : Prop where
  results : (l.source.split H φ).Results (d.sample.split H φ) H.index
  preserves {S : Arith} [Ambient S] {Q : PrimePlaces S} {m : Map R S}
      (hm : m.Matches P Q t.uses) :
    Persists (l.source.split H φ) (d.sample.split H φ) m
      ((l.map m Q).source.split H φ).ker ((d.extend m Q).sample.split H φ)

/-- Kernel theorem and associated results, including its persistence under
strong extension. Splitting: identity of an open subgroup; or finite
quotient of an open subgroup. -/
structure KernelTheorem (l : t.Label G) (d : PrimeMotion P G) : Prop where
  phase : l.Phase d
  results : l.source.Results d.sample 1
  regular {f : Profile G} {w} (hw : f.mass < w) :
    l.source.height w f ≠ ⊤ ↔ l.Regular f
  preserves {S : Arith} [Ambient S] {Q : PrimePlaces S} {m : Map R S}
      (hm : m.Matches P Q t.uses) :
    (l.map m Q).Phase (d.extend m Q) ∧
    Persists l.source d.sample m (l.map m Q).kernel (d.extend m Q).sample
  split_id (H : OpenSubgroup G) : l.SplitResults d H (ContinuousMonoidHom.id _)
  split (H : OpenSubgroup G)
      {C : Type} [TopologicalSpace C] [DiscreteTopology C] [Group C] [IsTopologicalGroup C]
      [MeasurableSpace C] [BorelSpace C] [CompactSpace C]
      [T2Space C] [SecondCountableTopology C]
      {φ : H →ₜ* C} (hφ : Function.Surjective φ) :
    l.SplitResults d H φ

variable {l : t.Label G} {d : PrimeMotion P G} [HaveTapeSource]

open TapeMap

omit [HaveTapeSource] in
private lemma persists [KernelAPI] [CoreMapAPI]
    (k : KernelSource R G) {s : Sample P G} {a : ℝ} (hk : k.Good s a)
    {S : Arith} [Ambient S] {Q : PrimePlaces S} {m : Map R S} (hm : m.Matches P Q s.uses)
    (ker : ∀ w : ℝ, Profile G → (m.bundle (k.T w)).Cut) {s' : Sample Q G}
    (hk' : (KernelSource.mk (k.toTapeSource.map m) ker).Good s' a)
    (hs : s' = s.extend m Q) (he : ∀ w f, ker w f = m.g.sub (k.ker w f)) :
    Persists k s m ker s' := by
  subst s'
  exact ⟨CoreMapAPI.family hm, hm.code,
    fun hx _ hw => hm.sections hk ker hk' hw (he _) hx⟩

omit [HaveTapeSource] [Ambient R] [T2Space G] [SecondCountableTopology G] in
private lemma uses_tape (h : l.Phase d) : d.sample.uses ⊆ t.uses := by
  rintro p ⟨e, he⟩
  rw [PrimeMotion.mem_sample_sel] at he
  exact h.subset he

private lemma interp (h : l.Phase d) : l.Interpolates :=
  fun {_} hw => h.source_good.rk_ker hw

theorem Phase.focusClopen (h : l.Phase d) : l.source.CanFocusClopen := by
  rintro w _ I hI ⟨x, hx⟩ U hU hne c hc
  have hp : 0 < (haarProb G).real U :=
    ENNReal.toReal_pos (hU.isOpen.measure_pos _ hne).ne' (measure_ne_top _ _)
  obtain ⟨f, hf, B, r, hs⟩ := h.separation.exists_focus_rect h.label h.tape (interp h)
    (hI.mem_nhds hx) hU.isClosed.isCompact hp hU.isOpen .rfl hc
  refine ⟨f, hf w, fun t x hx y hy => ?_⟩
  rw [le_antisymm hs.upper hs.le]
  simp [Box.interiorBar, Set.indicator]
  split_ifs with ha hb hb
  · rfl
  · exact False.elim (hb ⟨ha.1, hy⟩)
  · exact False.elim (ha ⟨hb.1, hx⟩)
  · rfl

variable [KernelAPI] [OptimizationAPI] [FiniteTestAPI]
  [FocusSlopeAPI] [JetDegreeAPI] [SuccessiveAPI] [DeviationAPI]
  [CoreMapAPI] [PhaseAPI]

omit [HaveTapeSource] in
private lemma splitResults (h : l.Phase d) (H : OpenSubgroup G) (φ : H →ₜ* C)
    (split : ∀ {S : Arith} [Ambient S] {Q : PrimePlaces S} {u : Tape Q L} {l : u.Label G}
      {d : PrimeMotion Q G}, l.Phase d →
        (l.source.split H φ).Good (d.sample.split H φ) (1 * H.index)) :
    l.SplitResults d H φ where
  results := by simpa only [one_mul] using (split h).results_of
  preserves {S} _ {Q} {m} hm :=
    persists _ (split h) (hm.mono ((Sample.split_uses H φ).trans (uses_tape h))) _
      (split (PhaseAPI.phase_map hm h)) (by rw [d.sample_extend]; rfl)
      (fun w _ => (LabelAPI.map hm h.tape h.label).kernel w _)

theorem Phase.kernelTheorem_of (h : l.Phase d) : l.KernelTheorem d where
  phase := h
  results := h.source_good.results_of
  regular {f} _ hw :=
    ((h.source_good.toRankLaws.rational_iff (f.mass_nonneg.trans hw.le)).symm).trans
      ((interp h).kernel_rat_iff h.label h.tape hw)
  preserves hm := by
    have h' := PhaseAPI.phase_map hm h
    exact ⟨h', persists _ h.source_good (hm.mono (uses_tape h)) _ h'.source_good
      (d.sample_extend ..) (LabelAPI.map hm h.tape h.label).kernel⟩
  split_id H := splitResults h H _ (fun h => h.source_good.split_id H)
  split H := by
    intros
    rename_i φ hφ
    exact splitResults h H φ fun h => h.source_good.split_discrete H φ h.focusClopen hφ

theorem scalarKernel_of [PNT.PrimeTheorem] [Subsingleton G] (h : t.Valid) :
    (t.trivialLabel G).KernelTheorem (PrimeMotion.trivial P G t.uses) :=
  (h.trivial_phase G).kernelTheorem_of

end Tape.Label
end OAI.NumberTheory.Langlands.ArithmeticIntersections

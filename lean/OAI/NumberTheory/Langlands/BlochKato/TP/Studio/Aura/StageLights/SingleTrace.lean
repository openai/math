module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Tracing
public import OAI.NumberTheory.Langlands.BlochKato.TP.SpinRaw

/-!
# Single-lane criterion for a section
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Aura.StageLights

variable {A : Aura K} {R : Rates K} (h : A.StageLights R)
include h


variable (I : Batch) {d : HD I K} {f : ∀ n, I n → Paint K} (q : QBatch I)

lemma glyph_zero {U} : A.glyph U 0 = 0 :=
  congrArg Subtype.val (map_zero ((h.glyph U).equiv 0))

lemma glyph_zero_iff {U d} (x : A.D.X U d) : A.glyph U x.val = 0 ↔ x.val = 0 := by
  rw [← h.glyph_zero (U := U)]
  exact ⟨(h.glyph _).inj _ x.property (Submodule.zero_mem _), congrArg _⟩

lemma single (t : A.Tableau d f) (x : (A.ink.F I).W d) :
    ((A.ink.spin I h.ink_ok).mix I.e).f x.val = x.val ↔
      ∀ᶠ ω in A.T.env, ∀ i ≠ I.first _, (A.T.rep (h.readEtch q t x) ω i).val = 0 := by
  rw [← (A.ink.migrate_injective I).eq_iff, A.ink.migrate_spin]
  refine (A.T.fixed_mix I A.ink.base _).trans ?_
  apply eventually_congr
  filter_upwards [h.readEtch_ambient q t x] with ω k
  apply forall₂_congr; intro i _
  rw [← k]
  exact h.glyph_zero_iff _


variable {h q}

lemma Traces.single (t : A.Tableau d f)
    {x : (A.ink.F I).W d} {r : A.Tracing I} (g : h.Traces q t x r)
    (e : ∀ᶠ ω in A.T.env, ∀ i ≠ I.first _, r ω i = 0) :
    ((A.ink.spin I h.ink_ok).mix I.e).f x.val = x.val := by
  apply (h.single I q t x).mpr
  filter_upwards [g,e] with _ g e i hi using (g i).trans (e i hi)

end Aura.StageLights

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

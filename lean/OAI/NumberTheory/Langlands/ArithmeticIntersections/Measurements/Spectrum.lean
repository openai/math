module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ring
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SpectrumAPI

/-!
# Digit spectra

P1 measurements:W. Cell cuts on the digit algebra are uniquely characterized
by the twisted ghost identities, here defined with a trivial-cut fallback.
Digit profiles use the supremum including at zero (the augmented d* convention).
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory DigitRing
open scoped ENNReal

public section

/-- Input data for a single apartment's digit algebra. -/
structure DigitCutData (p : ℕ) [Fact p.Prime]
    (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (A : Type 1) [NormedCommRing A] [NormedAlgebra (Cp p) A] where
  cuts : CellCuts E A
  proj_smul (c) (r : Cp p) (x : A) : cuts.proj c (r • x) = r • cuts.proj c x
  norm_proj_le (c) (x : A) : ‖cuts.proj c x‖ ≤ ‖x‖
  glue {x : A} {r} {c : Cell E} (hc : ¬c.IsCentral)
    (h : ∀ᵐ z : E ∂volume, z ∈ c → ∃ d : Cell E, z ∈ d ∧ Grade (cuts.proj d x) r) :
    Grade (cuts.proj c x) r

end

namespace DigitCutData

variable {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

-- Existence of a trivial fallback
private lemma exists_central {ι : Type} {s : Finset ι} {f : ι → Cell E} {c : Cell E}
    (h : Cell.Subdivision s f c) (hc : (0 : E) ∈ c) :
    ∃ i ∈ s, (0 : E) ∈ f i := by
  let U : Set E := (c : Set E) ∩ ⋂ i ∈ s, (closure (f i : Set E))ᶜ
  by_contra! hno
  have z : (0 : E) ∈ U :=
    ⟨hc, Set.mem_iInter₂.mpr fun i hi => Cell.not_mem_closure (hno i hi)⟩
  have op : IsOpen U := c.isOpen.inter (isOpen_biInter_finset fun _ _ => isClosed_closure.isOpen_compl)
  have pos : volume U ≠ 0 := (op.measure_pos volume ⟨_,z⟩).ne'
  refine pos ?_
  suffices ∀ᵐ x : E ∂volume, x ∉ U by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using this
  filter_upwards [h.cover] with x hx hxU
  obtain ⟨i, hi, hxi⟩ := hx hxU.1
  exact Set.mem_iInter₂.mp hxU.2 i hi (subset_closure hxi)

open Classical in
private def trivialCuts (R : Type*) [CommRing R] : CellCuts E R where
  proj c := if (0 : E) ∈ c then .id _ else 0
  proj_top _ := by simp
  proj_bot _ := by simp
  proj_proj c d x := by
    by_cases hc : (0 : E) ∈ c <;> by_cases hd : (0 : E) ∈ d <;> simp [hc,hd]
  sum_proj {ι s f c} h x := by
    by_cases hc : (0 : E) ∈ c
    · obtain ⟨i, hi, hi0⟩ := exists_central h hc
      rw [Finset.sum_eq_single_of_mem i hi]
      · simp [hc,hi0]
      · intro j hj hne
        have hj0 : (0 : E) ∉ f j := by
          intro contra
          have bot : f j ⊓ f i = ⊥ := disjoint_iff.mp (h.disjoint hj hi hne)
          exact Cell.not_mem_bot 0 (bot ▸ show (0 : E) ∈ f j ⊓ f i from ⟨contra,hi0⟩)
        simp [hj0]
    · simp only [hc, ↓reduceIte, AddMonoidHom.zero_apply]
      refine Finset.sum_eq_zero fun i hi => ?_
      have : (0 : E) ∉ f i := fun h0 => hc (h.le i hi h0)
      simp [this]
  prod_disjoint {ι} s {c d x} hx hd := by
    by_cases all : ∀ i ∈ s, (0 : E) ∈ c i
    · have : (0 : E) ∉ d := by simpa using hd (fun _ => 0) all
      simp [this]
    · push Not at all
      obtain ⟨i, hi, h0⟩ := all
      have : x i = 0 := by simpa [h0] using (hx i hi).symm
      rw [Finset.prod_eq_zero hi this, map_zero]

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
variable (S : DigitCutData p E A)

public section

/-- Lifted cell cuts on digits, characterized by ghost identities. -/
def digitCuts : CellCuts E (DigitRing p A) := by
  classical
  exact if h : ∃ cuts : CellCuts E (DigitRing p A),
    ∀ w c i, ghost i (cuts.proj c w) =
      (S.cuts).proj (Cell.dilate ((p : ℝ)^i) c) (ghost i w)
    then h.choose else trivialCuts _

/-- Augmented digit profile (including the center). -/
def digitProfile (k : ℕ)
    (w : DigitRing p A) (q : E) : ℝ≥0∞ :=
  ⨆ (c : Cell E) (_ : q ∈ c), depth k ((S.digitCuts).proj c w)

lemma digitProfile_def (k : ℕ)
    (w : DigitRing p A) (q : E) :
    S.digitProfile k w q =
      ⨆ (c : Cell E) (_ : q ∈ c), depth k ((S.digitCuts).proj c w) := by rfl

end
end DigitCutData

namespace Spectrum

public section

variable {p : ℕ} [Fact p.Prime] {N L : Type} {holds : Book N → Set L → Prop}
  (S : Spectrum p holds)

abbrev cutData (t : ℝ) (a : Apt N) : DigitCutData p Plane (S.A t) where
  cuts := S.cuts t a
  proj_smul := S.proj_smul a
  norm_proj_le := S.norm_proj_le a
  glue := S.glue

abbrev digitCuts (t : ℝ) (a : Apt N) :=
  (S.cutData t a).digitCuts

abbrev digitProfile {t : ℝ} (a : Apt N) :=
  (S.cutData t a).digitProfile

/-- Weak compatibility across times: every compact-vertical projection of
every ghost transports. This additive relation is enough in place of localizing
the Witt algebra to transport compact elements. -/
@[expose] def digitRel {s t : ℝ} (a : Apt N)
    (x : DigitRing p (S.A s)) (y : DigitRing p (S.A t)) : Prop :=
  ∀ i (c : Cell Plane), c.CompactVert →
    S.rel ((S.cuts s a).proj c (ghost i x)) ((S.cuts t a).proj c (ghost i y))

end
end Spectrum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

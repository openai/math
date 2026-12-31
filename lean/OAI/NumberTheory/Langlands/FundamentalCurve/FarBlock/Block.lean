module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Far
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic
public import OAI.NumberTheory.Langlands.PNT.Primes
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows

import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSparse

/-!
# Ultrafilters for binary operators

Here we formalize the germ choice in `fc:binary:horizon` and the
one for `fc:topos:primetest`. In both cases one can take all
indices, not just those with prime in block, provided the latter
set is required to be in the ultrafilter. Our condition on triples
exactly discards sets as specified, via
`OAI.MeasureTheory.Langlands.inMeasureFilter.le_iff`: the condition below tests the
unrestricted prime-evaluation pair measure, which is equivalent
since for each block n we can intersect the slice with
`{q | q.1 ∈ block n}` (measurable by
`ArithmeticIntersections.measurableSet_over_prime`); on such slices `pBeta_apply`
gives precisely the block mass of the slice, using outer measure.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FarBlock

open MeasureTheory.Langlands

open Filter Topology ArithmeticIntersections Set _root_.MeasureTheory

def block (n : ℝ) : Set Nat.Primes := {p | Real.log p.val - n ∈ Icc 0 1}

def total (n : ℝ) (s : Set Nat.Primes) : ℝ :=
  ∑' p, (block n ∩ s).indicator farWeight p

/-- On pairs: discards sets whose block masses tend to zero along
the projection. (For pairs not in block, this requires membership
of the block condition.) -/
structure GoodPair (β : Ultrafilter (ℕ × Nat.Primes)) : Prop where
  escapes : Tendsto Prod.fst β.toFilter atTop
  discards (s : Set (ℕ × Nat.Primes)) :
    Tendsto (fun n : ℕ => total n (Prod.mk n ⁻¹' s)) (β.map Prod.fst) (𝓝 0) →
    sᶜ ∈ β

variable {α : Type*} [HasPrimeEvals α] {P : α}

/-- On triples. -/
structure GoodTriple (γ : Ultrafilter (ℕ × PPoint P)) : Prop where
  escapes : Tendsto Prod.fst γ.toFilter atTop
  inBlock : ∀ᶠ i in γ.toFilter, i.2.1 ∈ block i.1
  discards : γ.toFilter ≤ inMeasureFilter (γ.map Prod.fst) (fun _ => pBeta P)

/-- Each gives a return germ in the sense of Paper 1. -/
theorem GoodTriple.returnGerm {γ : Ultrafilter (ℕ × PPoint P)} (h : GoodTriple γ) :
    ∃ g : ReturnGerm P, g.ultra = γ.map fun i => (↑i.1, i.2) := by
  let γ' := γ.map (fun i => ((i.1 : ℝ), i.2))
  have k : ∀ᶠ i in γ'.toFilter, pTime i ∈ Icc 0 1 := h.inBlock
  obtain ⟨t, _, ht⟩ := isCompact_Icc.ultrafilter_le_nhds
    (γ'.map pTime) (le_principal_iff.mpr k)
  refine ⟨⟨γ', ?_, t, ht, ?_⟩, rfl⟩
  · exact tendsto_map'_iff.mpr (tendsto_natCast_atTop_atTop.comp h.escapes)
  · intro s hs
    let f (x : ℝ) := pBeta P (Prod.mk x ⁻¹' sᶜ)
    have L : Tendsto f ((γ'.map Prod.fst).toFilter) (𝓝 0) := hs
    change _ ⁻¹' s ∈ γ
    apply h.discards
    change Tendsto (fun n : ℕ => f n) _ _
    exact L

private def win (n : ℝ) : Set ℝ := {x | x - n ∈ Icc 0 1}
private theorem isWin (n : ℝ) : PNT.Window (n + 0) (n + 1) (win n) :=
  (PNT.Window.Icc zero_le_one).translate n

theorem finite_block (n : ℝ) : (block n).Finite :=
  PNT.primes.finite_window (isWin n).bddAbove

theorem tendsto_total [PNT.PrimeTheorem] :
    Tendsto (fun n => total n univ) atTop (𝓝 1) := by
  have L := PNT.PrimeTheorem.asymptotic.mass_window 0 1 win isWin
  rw [sub_zero, one_smul] at L
  refine L.congr (fun n => ?_)
  classical
  rw [PNT.Size.mass, total, inter_univ]
  rw [tsum_eq_sum (s := PNT.primes.window (win n))]
  · apply Finset.sum_congr rfl
    intro p hp
    have k : p ∈ block n := (PNT.primes.mem_window (isWin n).bddAbove).mp hp
    rw [indicator_of_mem k, smul_eq_mul, mul_one]
    rfl
  · intro p hp
    rw [indicator_of_notMem]
    exact mt (PNT.primes.mem_window (isWin n).bddAbove).mpr hp

variable [ProbEvals P]

theorem pBeta_in_block (P : α) [ProbEvals P] (n : ℝ) (s) :
    pBeta P {q | q.1 ∈ block n ∩ s} = ENNReal.ofReal (total n s) := by
  rw [pBeta_apply, total, ENNReal.ofReal_tsum_of_nonneg]
  · apply tsum_congr
    intro p
    change _ * pLaw P p { _e | p ∈ block n ∩ s} = _
    by_cases h : p ∈ block n ∩ s
    · rw [indicator_of_mem h]
      simp only [h, ofPred_true, measure_univ, mul_one]
      rfl
    · rw [indicator_of_notMem h]
      simp only [h, ofPred_false, measure_empty, mul_zero, ENNReal.ofReal_zero]
  · exact indicator_nonneg (fun _ _ => (farWeight_pos _).le)
  · exact summable_of_hasFiniteSupport ((finite_block n).subset
      ((support_indicator_subset ..).trans inter_subset_left))

private def blockFilter (P : α) (b : Ultrafilter ℕ) : Filter (ℕ × PPoint P) :=
  inMeasureFilter b (fun _ => pBeta P) ⊓ principal {i | i.2.1 ∈ block i.1}

omit [ProbEvals P] in
private theorem triple_iff (γ : Ultrafilter (ℕ × PPoint P))
    {b : Ultrafilter ℕ} (hb : b.toFilter ≤ atTop) :
    γ.toFilter ≤ blockFilter P b ↔ GoodTriple γ ∧ γ.map Prod.fst = b := by
  constructor
  · intro h
    obtain ⟨d, i⟩ := le_inf_iff.mp h
    have e : γ.map Prod.fst = b := Ultrafilter.coe_le_coe.mp (inMeasureFilter.tendsto_fst.mono_left d)
    subst b
    exact ⟨⟨hb, le_principal_iff.mp i, d⟩, rfl⟩
  · rintro ⟨h, rfl⟩
    exact le_inf h.discards (le_principal_iff.mpr h.inBlock)

private theorem blockFilter_avoids (P : α) [ProbEvals P] (b : Ultrafilter ℕ)
    (s : ℕ → Set Nat.Primes) :
    (∀ᶠ i in blockFilter P b, i.2.1 ∉ s i.1) ↔
      Tendsto (fun n : ℕ => total n (s n)) b (𝓝 0) := by
  rw [blockFilter, eventually_inf_principal, inMeasureFilter.eventually_iff]
  simp only [mem_ofPred_eq, Classical.not_imp, not_not]
  change Tendsto (fun n : ℕ => pBeta P {q | q.1 ∈ block n ∩ s n}) _ _ ↔ _
  simp_rw [pBeta_in_block]
  have nn (n : ℕ) : 0 ≤ total n (s n) :=
    tsum_nonneg (indicator_nonneg (fun _ _ => (farWeight_pos _).le))
  constructor
  · intro h
    simpa only [Function.comp_def, ENNReal.toReal_zero, ENNReal.toReal_ofReal (nn _)] using
      (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp h
  · intro h
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp h

private theorem ulift {X Y : Type*} {F : Filter X} (f : X → Y) (v : Ultrafilter Y)
    (h : v.toFilter ≤ map f F) :
    ∃ u : Ultrafilter X, u.toFilter ≤ F ∧ u.map f = v := by
  have : (F ⊓ comap f v).NeBot := by
    rw [neBot_inf_comap_iff_map, inf_eq_right.mpr h]
    infer_instance
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (F ⊓ comap f v)
  obtain ⟨a, b⟩ := le_inf_iff.mp hu
  exact ⟨u, a, Ultrafilter.coe_le_coe.mp (map_le_iff_le_comap.mpr b)⟩

theorem goodPair_iff (P : α) [ProbEvals P] (β : Ultrafilter (ℕ × Nat.Primes)) :
    GoodPair β ↔ ∃ γ : Ultrafilter (ℕ × PPoint P), GoodTriple γ ∧
      γ.map (fun i => (i.1, i.2.1)) = β := by
  constructor
  · intro h
    obtain ⟨γ, hγ, hβ⟩ := ulift (F := blockFilter P (β.map Prod.fst))
      (fun i => (i.1, i.2.1)) β (by
        intro s hs
        rw [← compl_compl s]
        apply h.discards
        rw [← blockFilter_avoids P]
        simp
        exact hs)
    exact ⟨γ, ((triple_iff γ (b := β.map Prod.fst) h.escapes).mp hγ).1, hβ⟩
  · rintro ⟨γ, h, rfl⟩
    have k := (triple_iff γ (b := γ.map Prod.fst) h.escapes).mpr ⟨h, rfl⟩
    exact ⟨h.escapes, fun s hs => k ((blockFilter_avoids P _ (fun n => Prod.mk n ⁻¹' s)).mpr hs)⟩

theorem goodBeta_iff (P : α) [ProbEvals P] (β : Ultrafilter Nat.Primes) :
    GoodBeta β ↔ ∃ γ : Ultrafilter (ℕ × PPoint P), GoodTriple γ ∧
      γ.map (fun i => i.2.1) = β := by
  constructor
  · rintro ⟨-, b, hb, h⟩
    obtain ⟨γ, hγ, hβ⟩ := ulift (F := blockFilter P b) (fun i => i.2.1) β (by
      intro s hs
      rw [← compl_compl s]
      apply h
      apply (blockFilter_avoids P b (fun _ => sᶜ)).mp
      simp
      exact hs)
    exact ⟨γ, ((triple_iff γ hb).mp hγ).1, hβ⟩
  · rintro ⟨γ, h, rfl⟩
    obtain ⟨g, e⟩ := h.returnGerm
    have hg := g.tendsto_prime
    rw [ReturnGerm.filter, e] at hg
    have k := (triple_iff γ (b := γ.map Prod.fst) h.escapes).mpr ⟨h, rfl⟩
    exact ⟨hg, γ.map Prod.fst, h.escapes,
      fun s hs => k ((blockFilter_avoids P _ (fun _ => s)).mpr hs)⟩

theorem exists_goodTriple [PNT.PrimeTheorem] (P : α) [ProbEvals P]
    {b : Ultrafilter ℕ} (hb : b.toFilter ≤ atTop) :
    ∃ γ : Ultrafilter (ℕ × PPoint P), GoodTriple γ ∧ γ.map Prod.fst = b := by
  have : (blockFilter P b).NeBot := by
    constructor
    intro h
    have L := (blockFilter_avoids P b (fun _ => univ)).mp (by rw [h]; simp)
    exact zero_ne_one (tendsto_nhds_unique L
      (tendsto_total.comp (tendsto_natCast_atTop_atTop.mono_left hb)))
  obtain ⟨γ, hγ⟩ := Ultrafilter.exists_le (blockFilter P b)
  exact ⟨γ, (triple_iff γ hb).mp hγ⟩

private theorem with_evals (goal : Prop)
    (h : ∀ {α : Type} [HasPrimeEvals α] (P : α) [ProbEvals P], goal) :
    goal := by
  let : HasPrimeEvals Unit :=
    ⟨fun _ _ => Unit, fun _ _ => inferInstanceAs (MeasurableSpace Unit), fun _ _ => Measure.dirac ()⟩
  have : ProbEvals () := ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))⟩
  exact h ()

theorem exists_goodBeta [PNT.PrimeTheorem] : ∃ β, GoodBeta β := by
  apply with_evals
  intro _ _ P _
  obtain ⟨b, hb⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨γ, h, _⟩ := exists_goodTriple P hb
  exact ⟨_, (goodBeta_iff P _).mpr ⟨γ, h, rfl⟩⟩

theorem goodBeta_iff_pair (β : Ultrafilter Nat.Primes) :
    GoodBeta β ↔ ∃ p, GoodPair p ∧ p.map Prod.snd = β := by
  apply with_evals
  intro _ _ P _
  simp_rw [goodBeta_iff P, goodPair_iff P]
  constructor
  · rintro ⟨γ, h, rfl⟩
    exact ⟨_, ⟨γ, h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨γ, h, rfl⟩, rfl⟩
    exact ⟨γ, h, rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.FarBlock

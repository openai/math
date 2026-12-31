module

public import OAI.NumberTheory.Langlands.PaletteGood
public import OAI.NumberTheory.Langlands.ArtinLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Criteria
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf.PartOutEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-!
# Budgets in a masked bin

Group a palette at rational primes; testing normalized gaps on each selected sector
suffices to bound gap on a mask.
-/

@[expose] public section

open Set MeasureTheory

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

variable {R : Arith} [R.GroupingEval] {u v : R.Place}

/-- Integrate on one sector. -/
theorem SectorOf.integral_picks (h : v.SectorOf u) {f : u.Eval → ℝ} (hf : Continuous f) :
    ∫ e in {e | e.Picks v}, f e ∂u.law =
      (v.weight / u.weight) * ∫ e, f (e.expand u) ∂v.law := by
  rw [h.eval.restrict_law, integral_smul_measure, ENNReal.toReal_ofReal
      (div_nonneg v.weight_pos.le u.weight_pos.le), smul_eq_mul,
    integral_map h.eval.continuous_expand.measurable.aemeasurable hf.aestronglyMeasurable]


/-- Integrate on a union of sectors; bound using sector averages on selected sectors. -/
theorem Groups.integral_mask_le {ι : Type} {vs : ι → R.Place} (h : u.Groups vs)
    {f : u.Eval → ℝ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    {s : Set u.Eval} (I : ι → Prop)
    (hm : ∀ i e, e.Picks (vs i) → (e ∈ s ↔ I i))
    (hv : ∀ i, I i → (∫ e, f (e.expand u) ∂(vs i).law) ≤ C) :
    (∫ e in s, f e ∂u.law) ≤ C := by
  classical
  let t (i) := if I i then {e : u.Eval | e.Picks (vs i)} else ∅
  have mem i e : e ∈ t i ↔ I i ∧ e.Picks (vs i) := by by_cases hi : I i <;> simp [t,hi]
  have hmeas i : MeasurableSet (t i) := by
    unfold t
    split
    · exact (h.sector i).eval.clopen.isOpen.measurableSet
    · exact .empty
  have hd : Pairwise (Function.onFun Disjoint t) :=
    fun _ _ hn => disjoint_left.mpr fun e hi hj =>
      hn ((h.unique_pick e).unique ((mem _ _).mp hi).2 ((mem _ _).mp hj).2)
  have hu : s = ⋃ i, t i := by
    ext e
    simp only [mem_iUnion,mem]
    constructor
    · intro he
      obtain ⟨i,hi⟩ := (h.unique_pick e).exists
      exact ⟨i,(hm i e hi).mp he,hi⟩
    · rintro ⟨i,hI,hi⟩
      exact (hm i e hi).mpr hI

  have := h.finite
  let := Fintype.ofFinite ι
  have hfi : Integrable f u.law :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hu, integral_iUnion_fintype hmeas hd (fun _ => hfi.integrableOn)]
  trans ∑ i, (vs i).weight / u.weight * C
  · refine Finset.sum_le_sum fun i _ => ?_
    have hp := div_nonneg (vs i).weight_pos.le u.weight_pos.le
    by_cases hi : I i
    · unfold t
      rw [ite_eq_left hi, (h.sector i).integral_picks hf]
      exact mul_le_mul_of_nonneg_left (hv i hi) hp
    · unfold t
      rw [ite_eq_right hi, setIntegral_empty]
      exact mul_nonneg hp hC
  · rw [← Finset.sum_mul, ← Finset.sum_div, h.sum_weight, div_self u.weight_pos.ne', one_mul]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Palette

variable {R : Arith} {F : GField}

/-- Grouping compatibility of palette and prime places, including validity. -/
structure PrimeGrouping (A : Palette R F) (P : PrimePlaces R) : Prop where
  good : A.Good
  valid : P.Valid
  groups (p) : (P.spec p).Groups (fun v : AbovePrime F p => A.spec v)

variable {A : Palette R F} {P : PrimePlaces R}

lemma PrimeGrouping.artinColors (h : A.PrimeGrouping P) : A.ArtinColors P :=
  ⟨h.good.weight,h.good.coprime,fun p => (h.groups p).1⟩


theorem Good.exists_primeGrouping [R.Grouping] [R.GroupingSpec] (h : A.Good) :
    ∃ P, A.PrimeGrouping P := by
  have hu (p) : ∃ (u : R.Place) (s : Arith.Specialization u),
      s.Good ∧ s.Groups (fun v : AbovePrime F p => A.spec v) := by
    have : Nonempty (AbovePrime F p) := by
      by_contra! hem; simpa using FinPlace.sum_weight_abovePrime F p
    obtain ⟨u,hu⟩ := Arith.Grouping.exists_groups (fun v : AbovePrime F p => A.place v)
      (fun _ _ hn => h.coprime (Subtype.val_injective.ne hn))
    exact ⟨u, hu.exists_spec _ (fun _ => h.spec _)⟩
  choose u s hs hg using hu
  let P : PrimePlaces R := ⟨u,s⟩
  have hc : A.ArtinColors P := ⟨h.weight,h.coprime,fun p => (hg p).1⟩
  refine ⟨P,h,⟨fun _ => hc.weight_prime _, ?_,fun _ => hs _⟩,hg⟩
  intro p q _ _ hn
  apply ((hc.groups p).api.coprime_iff _).mpr
  intro v
  apply Arith.Place.Coprime.symm
  apply ((hc.groups q).api.coprime_iff _).mpr
  intro w
  exact h.coprime (fun e => hn (v.2.symm.trans ((congrArg FinPlace.p e.symm).trans w.2)))


lemma PrimeGrouping.gap_mask_le [R.Grouping] [R.GroupingEval] (h : A.PrimeGrouping P)
    (b : Packet.Cell F.G) (n : ℝ) (p : Nat.Primes)
    (d : ℝ) (X : R.Bundle) (x y : X.Cut)
    {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ v : FinPlace F, v.p = p →
      (Multiplicative.ofAdd (logPrime p - n), v.arFrob ℚ)⁻¹ ∈ b.set →
      gap (A.sp v 0 d X x) (A.sp v 0 d X y) ≤ (A.place v).weight * C) :
    EpochWire.gap P p (EpochWire.mask (A.artin P) b n p) d X x y ≤ C := by
  let a := (P.spec p).sp 0 d X x
  let c := (P.spec p).sp 0 d X y
  let f (e : (P.place p).Eval) := e.len (a ⊔ c).obj - e.len c.obj
  have hf : Continuous f := (Arith.Place.Eval.continuous_len ..).sub (Arith.Place.Eval.continuous_len ..)
  refine (h.groups p).1.integral_mask_le hf hC
    (fun v => (Multiplicative.ofAdd (logPrime p - n), v.val.arFrob ℚ)⁻¹ ∈ b.set) ?_ ?_
  · intro v e he
    change ((Multiplicative.ofAdd (logPrime p - n), (A.pick P p e).arFrob ℚ)⁻¹ ∈ b.set ↔ _)
    rw [(h.artinColors.pick_eq_iff ..).mpr he]
  intro v hmem
  have hs := (h.groups p).1.sector v
  have he := (h.groups p).2 v 0 d X

  let av := A.sp v 0 d X x
  let cv := A.sp v 0 d X y
  have eq (e : (A.place v).Eval) :
      f (e.expand _) = e.len (av ⊔ cv).obj - e.len cv.obj := by
    unfold f a c
    rw [← hs.len_expand_partOut, ← hs.len_expand_partOut, Mor.push_sup, he, he]
  have loc (z : Sb ((A.place v).reduce 0 d X.obj)) : (A.place v).IsLocal z.obj :=
    ((A.place v).isLocal_reduce ..).of_monic z.incl_monic
  simp_rw [eq]
  rw [integral_sub ((A.place v).integrable_len _) ((A.place v).integrable_len _),
    (A.place v).integral_len (loc _), (A.place v).integral_len (loc _),
    Arith.Place.len, Arith.Place.len, ← sub_div, div_le_iff₀ (A.place v).weight_pos, mul_comm]
  change rk (av ⊔ cv) - rk cv ≤ _
  rw [← gap_eq]
  exact hv v v.2 hmem

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Palette


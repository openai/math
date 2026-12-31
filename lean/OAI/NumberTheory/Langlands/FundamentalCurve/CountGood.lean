module

public import OAI.NumberTheory.Langlands.WaveCount
public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
public import OAI.NumberTheory.Langlands.StageFrob
public import OAI.NumberTheory.Langlands.UDual.DualDescent
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.PrimeSummable
import OAI.NumberTheory.Langlands.URep.CylChar

/-!
# Finiteness with a good-primes threshold

The statement in the manuscript. At this point we have the exact displacement
on every good prime.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.MeasureTheory TimeGroup
open scoped ComplexConjugate

namespace Wave.Probe

lemma cost_formula {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [Wave K] [IsTopologicalGroup K] [CompactSpace K] [Laws K]
    (b : Probe) (ρ : UDual K) :
    b.cost ρ = (L K fun z => b.φ z.1.toAdd * (1 - (ρ.char z.2).re / ρ.dim)).re := by
  let a (z : TimeGroup K) := b.φ z.1.toAdd
  let f (z) := a z * ρ.char z.2
  have ha : CylTest a := cylTest_of_time b.smooth b.compact
  have hf : CylTest f := ha.mul_right ρ.urep.cylSmooth_char_snd
  let c : ℝ := -1/2/ρ.dim
  have e : (fun z : TimeGroup K => b.φ z.1.toAdd * (1 - (ρ.char z.2).re / ρ.dim)) =
      a + (c : ℂ) • (f + fun z => conj (f z)) := by
    funext z
    have hz : conj (a z) = a z := Complex.conj_eq_iff_im.mpr (b.real _)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f, map_mul, hz, ← mul_add,
      Complex.add_conj, a, c]
    push_cast
    ring
  rw [e, Laws.basic.add ha ((hf.add hf.conj).const_smul _),
    Laws.basic.smul _ (hf.add hf.conj), Laws.basic.add hf hf.conj, Laws.basic.real hf,
    smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re]
  unfold c cost scalar f a
  ring

end Wave.Probe

namespace Tower

variable [HaveWave] [HaveRestoration]
    {B : Base} [B.Valid] (T : Tower B) [T.Valid]

lemma fixedAt_good {p : Nat.Primes} (ρ : UDual T.K)
    (hp : ρ.urep.lieQuotient.Good p) :
    Wave.FixedAt ρ p := by
  let q := ρ.urep.lieQuotient
  change q.Good p at hp
  obtain ⟨σ, e⟩ := ρ.exists_comp_proj (q := q) le_rfl
  let := (T.restored q).toWave
  have hw : Wave.Push q.proj := HaveWave.proj (T.restored_isLevel q) (T.proj_restored q)
  rw [e]
  refine hw.fixedAt q.proj_surjective (Wave.fixedAt_level (T.restored_isLevel q) _ hp ?_)
  refine ⟨q.stageFrob p, ?_⟩
  have hc := T.restored_continuous_h q p
  have hm : ∀ᵐ g ∂(T.restored q).law p, g ∈ Set.range ((T.restored q).h p) := by
    rw [(T.restored q).law_eq_map p hc.aemeasurable]
    exact (ae_map_iff hc.aemeasurable (isCompact_range hc).measurableSet).mpr
      (.of_forall fun _ => Set.mem_range_self _)
  filter_upwards [hm]
  rintro _ ⟨x, rfl⟩
  rw [T.restored_h q hp]
  exact (hp.isConj_stageFrob (T.rational_primePt p x)).symm

/-- `fc:orb:countable`, finiteness assertion. -/
theorem finite_cost_good (b : Wave.Probe) (C : ℝ) :
    {ρ : UDual T.K | (ρ.dim : ℝ) ≤ C ∧ b.cost ρ ≤ C ∧
      ∀ p : Nat.Primes, C < p.val → ρ.urep.lieQuotient.Good p}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_ge C
  have hs : {p : Nat.Primes | p.val ≤ n}.Finite :=
    (Set.finite_Iic n).preimage Subtype.val_injective.injOn
  refine (T.gramLaws.finite_cost b (isSparse_of_finite hs) n C).subset ?_
  rintro ρ ⟨hd, hc, hg⟩
  refine ⟨by exact_mod_cast hd.trans hn, hc, fun p hp => T.fixedAt_good ρ (hg p (hn.trans_lt ?_))⟩
  exact_mod_cast (show n < p.val from not_le.mp hp)

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve

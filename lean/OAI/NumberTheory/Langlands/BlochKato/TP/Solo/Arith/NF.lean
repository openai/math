module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import OAI.NumberTheory.Langlands.QpBar
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Enlarging the global coefficient field

For Paper 9 via the Solo method. An ingredient of this variant:
enlarge the global coefficient field, getting enough distinct extensions of the old
embedding to make the distinguished real subspace of dimension the local degree.

We first adjoin `√(-p)`, to make the local degree even and get an
imaginary embedding. Then enlarge further *inside* that local field,
raising the global degree as far as necessary so that enough distinct
global embeddings are available without changing the local degree.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith

open NumberField IntermediateField
open scoped ComplexConjugate

/-- Enlarge the number field so one local degree is even and half that many distinct
complex places can be chosen over the old embedding. -/
@[expose] public def NFGoal : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E]
    (σ₀ : E →ₐ[ℚ] QpBar p) (ι : QpBar p ≃+* ℂ),
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : E →ₐ[ℚ] L) (s : L →ₐ[ℚ] QpBar p)
    (K : IntermediateField ℚ_[p] (QpBar p)) (_ : FiniteDimensional ℚ_[p] K)
    (n : ℕ) (_ : NeZero n) (c : Fin n → L →ₐ[ℚ] QpBar p),
  s.comp i = σ₀ ∧
  K.toSubmodule = Submodule.span ℚ_[p] (Set.range fun z : 𝓞 L => s z) ∧
  Module.finrank ℚ_[p] K = 2 * n ∧
  (∀ j, (c j).comp i = σ₀) ∧ Function.Injective c ∧
  ∀ j k, ∃ z, ι (c j z) ≠ conj (ι (c k z))

variable {p : ℕ} [Fact p.Prime]

private theorem degree_even (K : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (z : K) (hz : z ^ 2 = -(p : K)) :
    2 ∣ Module.finrank ℚ_[p] K := by
  have hz' : z ^ 4 = (p : K) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hz, neg_sq]
  have hv := congrArg Padic.valuation (congrArg (Algebra.norm ℚ_[p]) hz')
  rw [map_pow, map_pow, Algebra.norm_natCast, Padic.valuation_pow, Padic.valuation_pow,
    Padic.valuation_pow, Padic.valuation_p, mul_one] at hv
  omega

private theorem nonreal (ι : QpBar p ≃+* ℂ) (z : QpBar p) (hz : z ^ 2 = -(p : QpBar p)) :
    ι z ≠ conj (ι z) := by
  intro h
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp h.symm
  have hr' : (r : ℂ) ^ 2 = -(p : ℂ) := by rw [← hr, ← map_pow, hz, map_neg, map_natCast]
  have hr'' : r ^ 2 = -(p : ℝ) := by exact_mod_cast hr'
  have := (sq_nonneg r).trans_eq hr''
  exact (neg_neg_of_pos (Nat.cast_pos.mpr (Fact.out (p := p.Prime)).pos)).not_ge this

private theorem span_monoid (S : Submonoid (QpBar p)) :
    (adjoin ℚ_[p] (S : Set (QpBar p))).toSubmodule = Submodule.span ℚ_[p] (S : Set (QpBar p)) := by
  rw [adjoin_toSubalgebra, Algebra.adjoin_eq_span, S.closure_eq]

private theorem finite_local (F : IntermediateField ℚ (QpBar p)) [FiniteDimensional ℚ F] :
    FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (F : Set (QpBar p))) := by
  have : F.toSubmodule.FG := Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℚ F)
  suffices (adjoin ℚ_[p] (F.toSubmonoid : Set (QpBar p))).toSubmodule.FG from
    Module.Finite.iff_fg.mpr this
  rw [span_monoid]
  exact this.span

private theorem span_integers (L : IntermediateField ℚ (QpBar p)) [NumberField L] :
    (adjoin ℚ_[p] (L : Set (QpBar p))).toSubmodule =
    Submodule.span ℚ_[p] (Set.range fun z : 𝓞 L => L.val z) := by
  let S := (L.val.toRingHom.comp (algebraMap (𝓞 L) L)).range.toSubmonoid
  suffices adjoin ℚ_[p] (L : Set (QpBar p)) = adjoin ℚ_[p] (S : Set (QpBar p)) by
    rw [this]; exact span_monoid S
  apply le_antisymm
  · rw [adjoin_le_iff]
    suffices ∀ z, L.val z ∈ adjoin ℚ_[p] (S : Set (QpBar p)) from fun z hz => this ⟨z, hz⟩
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (𝓞 L) z
    rw [map_div₀]
    exact div_mem (subset_adjoin _ _ ⟨a, rfl⟩) (subset_adjoin _ _ ⟨b, rfl⟩)
  · refine adjoin.mono _ _ _ ?_
    rintro _ ⟨a, rfl⟩
    exact (a : L).property

-- Find a prime with prescribed root in the p-adics.
-- Compare the local squares argument in ImaginaryQuadratic.
open Filter Topology in
private theorem exists_root (d : ℕ) (hd : 0 < d) :
    ∃ q : ℕ, q.Prime ∧ ∃ x : ℚ_[p], x ^ d = q := by
  have hopen : Set.range (fun x : ℚ_[p] => x ^ d) ∈ 𝓝 1 := by
    have hm := (hasStrictDerivAt_pow d (1 : ℚ_[p])).map_nhds_eq (by
      rw [one_pow, mul_one]
      exact Nat.cast_ne_zero.mpr hd.ne')
    rw [one_pow] at hm
    rw [← hm]
    exact range_mem_map
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hopen
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
  obtain ⟨q, hq, _, congr⟩ := Nat.exists_prime_gt_modEq_one 0
    (pow_ne_zero k (Fact.out (p := p.Prime)).ne_zero)
  obtain ⟨m, hm⟩ := congr.symm.dvd
  have eq : (q : ℚ_[p]) - 1 = (p : ℚ_[p]) ^ k * m := by exact_mod_cast hm
  refine ⟨q, hq, hb ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, eq, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)).trans_lt hk

private theorem root_degree {q d : ℕ} (hq : q.Prime)
    {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (z : L) (hz : z ^ d = q) :
    d ≤ Module.finrank ℚ L := by
  let : Fact q.Prime := ⟨hq⟩
  have h := congrArg (padicValRat q) (congrArg (Algebra.norm ℚ) hz)
  rw [map_pow, Algebra.norm_natCast, padicValRat.pow, padicValRat.pow,
    padicValRat.self hq.one_lt, mul_one] at h
  have : (d : ℤ) ∣ (Module.finrank ℚ L : ℤ) := ⟨_, h.symm⟩
  exact Nat.le_of_dvd Module.finrank_pos (by exact_mod_cast this)

/-- Arbitrarily large global degree available even by composition with
number fields in the p-adics themselves. -/
private theorem enlarge (K : IntermediateField ℚ_[p] (QpBar p))
    (F : IntermediateField ℚ (QpBar p)) [FiniteDimensional ℚ F]
    (hF : F ≤ K.restrictScalars ℚ) (d : ℕ) :
    ∃ (L : IntermediateField ℚ (QpBar p)) (_ : FiniteDimensional ℚ L),
      F ≤ L ∧ L ≤ K.restrictScalars ℚ ∧ d ≤ Module.finrank ℚ L := by
  obtain ⟨q, hq, x, hx⟩ := exists_root (p := p) (d + 1) d.succ_pos
  let z := algebraMap ℚ_[p] (QpBar p) x
  have hz : z ^ (d + 1) = q := by unfold z; rw [← map_pow, hx, map_natCast]
  have iz : IsIntegral ℚ z := IsIntegral.of_pow d.succ_pos (by
    rw [hz]; exact isIntegral_natCast q)
  let := adjoin.finiteDimensional iz
  let L := F ⊔ ℚ⟮z⟯
  refine ⟨L, inferInstance, le_sup_left, sup_le hF ?_, le_of_lt ?_⟩
  · exact adjoin_simple_le_iff.mpr (K.algebraMap_mem x)
  · have hzL : z ∈ L := adjoin_simple_le_iff.mp le_sup_right
    let : Algebra ℚ L := L.algebra'
    refine root_degree hq (⟨z, hzL⟩ : L) ?_
    apply L.val.injective; rw [map_pow, map_natCast]; exact hz

private theorem embeddings (n : ℕ)
    {F L Ω : Type}
    [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω]
    (i : F →ₐ[ℚ] L) (j : F →ₐ[ℚ] Ω) (hn : Module.finrank ℚ F * n ≤ Module.finrank ℚ L) :
    ∃ c : Fin n ↪ (L →ₐ[ℚ] Ω), ∀ k x, c k (i x) = j x := by
  let : Algebra F L := i.toAlgebra
  let : Algebra F Ω := j.toAlgebra
  let := IsScalarTower.of_algHom i
  let := IsScalarTower.of_algHom j
  let := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have hn' : n ≤ Module.finrank F L := by
    rw [← Module.finrank_mul_finrank ℚ F L] at hn
    exact Nat.le_of_mul_le_mul_left hn Module.finrank_pos
  let := Module.Finite.of_restrictScalars_finite ℚ F L
  obtain ⟨e⟩ : Nonempty (Fin n ↪ (L →ₐ[F] Ω)) :=
    Function.Embedding.nonempty_of_card_le (by rwa [AlgHom.card, Fintype.card_fin])
  exact ⟨e.trans ⟨_, AlgHom.restrictScalars_injective ℚ⟩, fun j x => (e j).commutes x⟩

private theorem initial {E : Type} [Field E] [NumberField E]
    (σ : E →ₐ[ℚ] QpBar p) (z : QpBar p) (hz : z ^ 2 = -(p : QpBar p)) :
    ∃ (F : IntermediateField ℚ (QpBar p)) (_ : FiniteDimensional ℚ F),
      σ.fieldRange ≤ F ∧ z ∈ F := by
  let := σ.equivFieldRange.toLinearEquiv.finiteDimensional
  have iz : IsIntegral ℚ z := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [hz]
    exact (isIntegral_natCast p).neg
  let := adjoin.finiteDimensional iz
  exact ⟨σ.fieldRange ⊔ ℚ⟮z⟯, inferInstance, le_sup_left,
    adjoin_simple_le_iff.mp le_sup_right⟩

public theorem nf_exists : NFGoal := by
  intro p _ E _ _ σ ι
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-(p : QpBar p)) (by decide : 0 < 2)
  obtain ⟨F, _, hσ, hzF⟩ := initial σ z hz
  let K := adjoin ℚ_[p] (F : Set (QpBar p))
  have hFK : F ≤ K.restrictScalars ℚ := subset_adjoin _ _
  let := finite_local F
  have hzK : z ∈ K := hFK hzF
  obtain ⟨n, hn⟩ := degree_even (p := p) K ⟨z, hzK⟩ (by
    apply K.val.injective; rw [map_pow, map_neg, map_natCast]; exact hz)
  have : NeZero n := ⟨by have : 0 < Module.finrank ℚ_[p] K := Module.finrank_pos; omega⟩
  obtain ⟨L, fL, hFL, hLK, hd⟩ := enlarge K F hFK (Module.finrank ℚ F * n)
  have hK : K = adjoin ℚ_[p] (L : Set (QpBar p)) :=
    le_antisymm (adjoin.mono _ _ _ hFL) (adjoin_le_iff.mpr hLK)
  obtain ⟨c, hc⟩ := embeddings n (inclusion hFL) F.val hd
  let : NumberField L := { to_finiteDimensional := fL }
  let s : E →ₐ[ℚ] F := σ.codRestrict _ fun x => hσ ⟨x, rfl⟩
  have hnc (j k) : ∃ x, ι (c j x) ≠ conj (ι (c k x)) := by
    refine ⟨inclusion hFL ⟨z, hzF⟩, ?_⟩
    rw [hc, hc]
    exact nonreal ι z hz
  have hs (j) : (c j).comp ((inclusion hFL).comp s) = σ :=
    AlgHom.ext fun x => hc j (s x)
  have hspan : K.toSubmodule = Submodule.span ℚ_[p] (Set.range fun z : 𝓞 L => L.val z) := by
    rw [hK]
    exact span_integers L
  -- Switching between inherited and canonical ℚ-algebra instances on L
  -- here is harmless (definitional).
  exact ⟨L, inferInstance, inferInstance, (inclusion hFL).comp s, L.val,
    K, inferInstance, n, inferInstance, c, rfl, hspan, hn, hs, c.injective, hnc⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith

module

public import OAI.NumberTheory.EffectiveVojta.Transfer.DensityBound
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Positivity

/-!
# Abstract cost system; a density controlling countably many costs

We isolate what is needed for Loeb measure and integration:
a module of internal finitely supported functions (costs),
an internal positive linear functional (mean),
ability to clip on internal sets, and countable saturation on
costs and places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

structure Costs (R A P : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A] where
  mean : A →ₗ[R] R
  mean_mono : Monotone mean
  eval : P → A →ₗ[R] R
  le : ∀ {x y}, x ≤ y ↔ ∀ v, eval v x ≤ eval v y
  clip : ∀ x b, ∃ y, ∀ v, eval v y = if 0 < eval v b then eval v x else 0
  satCost : ∀ (a : ℕ → A) (r : R),
    (∀ n : ℕ, ∃ d, ∀ i < n, a i ≤ d ∧ mean d ≤ r) →
    ∃ d, ∀ i, a i ≤ d ∧ mean d ≤ r
  satPlace : ∀ (b : ℕ → A), (∀ n : ℕ, ∃ v, ∀ i < n, 0 < eval v (b i)) →
    ∃ v, ∀ i, 0 < eval v (b i)

variable {R A P : Type*}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A]
variable (L : Costs R A P)

/-- Nonnegative cost of limited mass. -/
structure Density where
  d : A
  nonneg : 0 ≤ d
  finite : Limited (L.mean d)

namespace Costs

lemma eval_mono (v : P) : Monotone (L.eval v) :=
  fun _ _ h => L.le.mp h v

lemma eval_nonneg {x : A} (hx : 0 ≤ x) (v : P) : 0 ≤ L.eval v x := by
  simpa only [map_zero] using L.eval_mono v hx

lemma mean_nonneg {x : A} (hx : 0 ≤ x) : 0 ≤ L.mean x := by
  simpa only [map_zero] using L.mean_mono hx

lemma abs_le_iff {x y : A} :
    |x| ≤ y ↔ ∀ v, |L.eval v x| ≤ L.eval v y := by
  rw [abs_le', L.le, L.le, ← forall_and]
  simp only [map_neg, abs_le']

/-- A common density controlling countably many costs of limited L¹ norm.
We can even arrange that costs among these of infinitesimal norm have
infinitesimal scaled value at **every** spot. -/
theorem exists_density {ι : Type*} [Countable ι] [Nonempty ι] (x : ι → A)
    (hx : ∀ i, Limited (L.mean |x i|)) {δ : R} (hδ : 0 < δ) (ht : Tiny δ) :
    ∃ D : Density L, ∀ i, Controlled D.d (x i) ∧
      (Tiny (L.mean |x i|) → ∀ v, 0 < L.eval v D.d → Tiny (L.eval v (x i) / L.eval v D.d)) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  let m (i : ℕ) := (L.mean |x (f i)| + δ) * 2 ^ i
  have hm (i : ℕ) : 0 < m i :=
    mul_pos (add_pos_of_nonneg_of_pos (L.mean_nonneg (abs_nonneg _)) hδ) (by positivity)
  let a (i : ℕ) := (m i)⁻¹ • |x (f i)|
  have ha (i) : 0 ≤ a i := by
    refine L.le.mpr fun v => ?_
    rw [map_zero, map_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (hm i).le) (L.eval_nonneg (abs_nonneg _) _)
  have hb (i) : L.mean (a i) ≤ 2⁻¹ ^ i := by
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ (hm i)]
    dsimp only [m]
    rw [mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
    exact le_add_of_nonneg_right hδ.le
  obtain ⟨d, hd⟩ := L.satCost a 2 fun n => by
    refine ⟨∑ i ∈ Finset.range n, a i, fun i hi => ⟨?_, ?_⟩⟩
    · exact Finset.single_le_sum (fun j _ => ha j) (Finset.mem_range.mpr hi)
    · rw [map_sum]
      refine (Finset.sum_le_sum (fun j _ => hb j)).trans ?_
      rw [Finset.range_eq_Ico]
      exact (geom_sum_Ico_le_of_lt_one (by positivity) (by norm_num)).trans (by norm_num)
  have hd₀ : 0 ≤ d := (ha 0).trans (hd 0).1
  refine ⟨⟨d, hd₀, (Limited.ofNat 2).of_le (L.mean_nonneg hd₀) (hd 0).2⟩, ?_⟩
  intro j
  obtain ⟨i, rfl⟩ := hf j
  dsimp only
  have he (v : P) : |L.eval v (x (f i))| ≤ m i * L.eval v d := by
    refine (L.abs_le_iff.mp le_rfl v).trans ?_
    have hv := L.eval_mono v (hd i).1
    rwa [map_smul, smul_eq_mul, inv_mul_le_iff₀ (hm i)] at hv
  have h2 : Limited ((2 : R) ^ i) := (Limited.ofNat 2).pow i
  constructor
  · have : Limited (m i) := ((hx _).add ht.limited).mul h2
    obtain ⟨n, hn⟩ := this
    refine ⟨n, L.abs_le_iff.mpr fun v => (he v).trans ?_⟩
    rw [map_nsmul, nsmul_eq_mul]
    gcongr
    · exact L.eval_nonneg hd₀ _
    · exact (le_abs_self _).trans hn
  · intro hl v hv
    have : Tiny (m i) := (hl.add ht).mul_limited h2
    apply this.of_abs_le
    rw [abs_div, abs_of_pos hv, abs_of_pos (hm i), div_le_iff₀ hv]
    exact he v

end Costs

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

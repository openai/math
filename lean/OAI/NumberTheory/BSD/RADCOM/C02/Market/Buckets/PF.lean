module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets.Recipe

/-!
# Scalarization: product formula and upper comparison
-/

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.TPM.Bucketing

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits ScoreSector Filter
open scoped Classical

open Config

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Deck E} {K : Type} [Field K] {t : ℕ+}
  {J X : Type} [Finite X] {N : Layout J X} {w : X → ℝ}

variable {P : Primer D K}
  (l : J → D.S.Site) {T : X → K} (pc : Panel P .cold t)

omit [Finite X] in
lemma int_read (ht : ∀ x, IsIntegral ℤ (T x)) (d : Trial N) (a : d.A) :
    IsIntegral ℤ (d.read T a) :=
  IsIntegral.prod _ (fun _ _ => ht _)

lemma fin (hT : T ≠ 0) (hw : N.IsScore w) (ht : ∀ x, IsIntegral ℤ (T x))
    (v : FinPlace K) (p : Panel P (.fin v) t) :
    p.net (N.map l) w T ≤ pc.net (N.map l) w T := by
  rw [← add_zero (pc.net ..)]
  refine compare p l pc hT hw fun d _ hd => ?_
  rw [mul_zero]
  obtain ⟨a, -⟩ := Function.ne_iff.mp hd
  have : Nonempty d.A := ⟨a⟩
  change 1 / (t : ℝ) * Real.log (⨆ a, ‖v.2 (d.read T a)‖) ≤ 0
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos ?_ ?_)
  · exact (norm_nonneg _).trans (le_ciSup (Finite.bddAbove_range (fun x => ‖v.2 (d.read T x)‖)) a)
  · exact ciSup_le (fun x => finEmb_norm_le_one v.2 ⟨_, int_read ht d x⟩)

/-- Log ℓ¹ fee suffices, because we use injective trials. -/
lemma arch (hT : T ≠ 0) (hw : N.IsScore w)
    (σ : Arch K) (p : Panel P (.arch σ) t) :
    p.net (N.map l) w T ≤
      pc.net (N.map l) w T + (Flavor.arch σ).mass (σ ∘ T) / t := by
  refine compare p l pc hT hw fun d hi hd => ?_
  let := Fintype.ofFinite X
  let := Fintype.ofFinite d.A
  change 1 / (t : ℝ) * Real.log (∑ᶠ a, ‖σ (d.read T a)‖) ≤
    d.len * (Real.log (∑ᶠ x, ‖σ (T x)‖) / t)
  rw [div_mul_eq_mul_div, one_mul, ← mul_div_assoc, ← Real.log_pow,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.log_le_log
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hd
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨a, Finset.mem_univ _, by simpa using ha⟩
  calc
    _ = ∑ f ∈ Finset.univ.image d.word, ∏ i, ‖σ (T (f i))‖ := by
      rw [Finset.sum_image hi.injOn]
      simp [Trial.read, norm_prod]
    _ ≤ ∑ f : d.I → X, ∏ i, ‖σ (T (f i))‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : d.I) x => ‖σ (T x)‖)]
      simp [Trial.len]

private lemma arrange {Y Z : Type} [Fintype Z]
    {s : Finset Y} {C : ℝ} {F : Y → ℝ} {G : Z → ℝ} :
    ∑ y ∈ s, (C - F y) ≤ ∑ z, (G z - C) ↔
      (s.card + (Fintype.card Z : ℝ)) * C ≤ ∑ y ∈ s, F y + ∑ z, G z := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, add_mul]
  constructor <;> intro h <;> linarith

private lemma aggregate {Y Z : Type} [Fintype Z]
    {s : Finset Y} {C r L : ℝ} {F F' : Y → ℝ} {G G' : Z → ℝ}
    (hp : ∑ y ∈ s, (C - F y) ≤ ∑ z, (G z - C))
    (hy : ∀ y, F y + r ≤ L * F' y)
    (hz : ∀ z, G z + r ≤ L * G' z) :
    (s.card + (Fintype.card Z : ℝ)) * (C + r) ≤ L * (∑ y ∈ s, F' y + ∑ z, G' z) := by
  rw [arrange] at hp
  have H := add_le_add
    (Finset.sum_le_sum (s := s) fun y _ => hy y)
    (Finset.sum_le_sum (s := Finset.univ) fun z _ => hz z)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Finset.mul_sum] at H
  linarith only [hp, H]

variable [NumberField K] {B : Board D K}

/-- Trial scalarization gives ordinary PF on every trial. Since this is the
same trial at all places, we can use it in bounding net values by taking
upper bounds of net values in the PF sum and concluding an upper bound on
the cold trial payoff (then on cold net value). -/
lemma netPF (pc : B.Panel .cold t)
    (hT : T ≠ 0) (hw : N.IsScore w) (ht : ∀ x, IsIntegral ℤ (T x)) :
    NetPF pc N l w T where
  cold q _ hs := cold l pc hT hw q hs
  fin := fin l pc hT hw ht
  arch := arch l pc hT hw
  pf s g h hb := by
    have : Nonempty (Arch K) := ⟨B.σ₀⟩
    have hpos : 0 < s.card + (Fintype.card (Arch K) : ℝ) := by positivity
    rw [arrange, ← le_div_iff₀' hpos, bound pc l hT hw]
    intro d hi hh hd a
    have sub (v : Flavor K) :
        (B.μ v t).avg (fun p => p.cost (d.M.map l) (d.read T)) + d.score w a ≤
          d.len * (B.μ v t).avg (g v) := by
      rw [← Mean.const_mul, ← (B.μ v t).const (d.score w a), ← Mean.add]
      exact Mean.mono _
        ((B.bounded _ _ _ _).add (.const _)) ((hb v).const_mul _)
        fun p => (bound p l hT hw).mp (h v p) d hi hh hd a
    rw [cold_cost, ← mul_div_assoc, le_div_iff₀' hpos]
    exact aggregate (B.pf t s _ _ (int_read ht d))
      (fun v => sub (.fin v)) (fun σ => sub (.arch σ))

end OAI.NumberTheory.BSD.RADCOM.TPM.Bucketing

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Tile

/-!
# Summing tile bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

def strip (a b : ℝ) : Measure ℝ := volume.restrict (Set.Ioc a b)

variable {E : Type} [NormedAddCommGroup E]
variable {a b c d C D : ℝ} {f : ℝ → E} {p : ℕ}

lemma strip_mem (a b : ℝ) : ∀ᵐ t ∂strip a b, t ∈ Set.Ioc a b := ae_restrict_mem measurableSet_Ioc

lemma strip_integrable (hab : a ≤ b) :
    IntervalIntegrable f volume a b ↔ Integrable f (strip a b) :=
  intervalIntegrable_iff_integrableOn_Ioc_of_le hab

lemma strip_integral [NormedSpace ℝ E] (hab : a ≤ b) :
    ∫ t in a..b, f t = ∫ t, f t ∂strip a b :=
  intervalIntegral.integral_of_le hab

lemma Pays.substrip (h : Pays (strip a b) p f C) (hac : a ≤ c) (hdb : d ≤ b) :
    Pays (strip c d) p f C :=
  h.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc hac hdb) le_rfl)

lemma Pays.join (h : Pays (strip a b) 1 f C) (k : Pays (strip b c) 1 f D)
    (hab : a ≤ b) (hbc : b ≤ c) : Pays (strip a c) 1 f (C+D) := by
  have m := (strip_integrable hab).mpr h.int
  have n := (strip_integrable hbc).mpr k.int
  refine pays_of_int ((strip_integrable (hab.trans hbc)).mp (m.trans n)) ?_
  rw [← strip_integral (hab.trans hbc),
    ← intervalIntegral.integral_add_adjacent_intervals m.norm n.norm, strip_integral hab, strip_integral hbc]
  exact add_le_add h.cost k.cost

lemma pays_tiles (hab : a ≤ b) (h : ∀ c : ℝ, a ≤ c → Pays (tile c) 1 f C) :
    Pays (strip a b) 1 f ((b-a+1)*C) := by
  have aux (n : ℕ) : Pays (strip a (a+n+1)) 1 f (((n:ℝ)+1)*C) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, add_zero, zero_add, one_mul]
      exact h a le_rfl
    | succ n ih =>
      have hn : a ≤ a+n+1 := by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
      rw [Nat.cast_succ, ← add_assoc a, add_mul (_ + 1), one_mul]
      exact ih.join (h _ hn) hn (by linarith)
  let r := b - a
  apply ((aux ⌊r⌋₊).substrip le_rfl (by linarith [Nat.lt_floor_add_one r])).weaken
  exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le (by dsimp [r]; linarith)) 1)
    (h a le_rfl).nonneg

lemma pays_late (hi : ∀ b : ℝ, 1 ≤ b → Integrable f (strip 1 b))
    (h : ∀ᶠ a in atTop, Pays (tile a) 1 f C) (hC : 0 < C) :
    ∀ᶠ L in atTop, ∀ a : ℝ, 1 ≤ a → Pays (strip a (a+L)) 1 f (2*C*L) := by
  obtain ⟨b,hb,h⟩ := (eventually_ge_atTop 1 |>.and (eventually_forall_ge_atTop.mpr h)).exists
  let D := ∫ t, ‖f t‖ ∂strip 1 b
  have he : Pays (strip 1 b) 1 f D := pays_of_int (hi b hb) le_rfl
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop ((D+C)/C)] with L hl hd a ha
  rcases le_total b a with ba | ab
  · apply (pays_tiles (by linarith) (fun c hac => h c (ba.trans hac))).weaken
    nlinarith
  have hb' : b ≤ a+L := by linarith
  apply ((he.substrip ha le_rfl).join (pays_tiles hb' h) ab hb').weaken
  nlinarith [(div_le_iff₀ hC).mp hd]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

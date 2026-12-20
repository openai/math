module
public import OAI.NumberTheory.HeckeWeil.T.Parity.Test
public import OAI.NumberTheory.HeckeWeil.T.Cloud.System

/-!
# Thermal upper bound with potential diagonal rate deficit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open MeasureTheory
open scoped Classical

namespace Parity

variable {I : Type} [Fintype I] {n : ℕ}

section
variable {E K : Type} [NormedAddCommGroup E] [Field K]
variable {p : Book E K} {C : Tariff K}

lemma delta_ne : (delta : (I → Bit) → K) ≠ 0 := by
  intro h; simpa [delta] using congrFun h 0

lemma one_real [Nonempty I] [DecidableEq E] (x : I → E) (h : Rules C p) :
    p.real (oneRow x) delta = p.rate (Finset.univ.image x) * Real.log 2 := by
  rw [← WithBot.coe_eq_coe, h.coe_real _ delta_ne]
  convert h.ghz_eq (Finset.univ_nonempty.image x) Bit using 1
  · rw [← h.vval_view]
    symm
    obtain ⟨i⟩ := ‹Nonempty I›
    refine h.vval_embed (fun b _ => b) (fun _ _ h => congrFun h i) ?_ ?_ ?_
    · simp [oneRow, ghzView]
      simp [eq_comm]
    · simp [delta]
    · intro g hg
      have h : ∀ a b, g a = g b := by simpa [delta] using hg
      exact ⟨g i, funext (h i)⟩
  · simp [Bit, Nat.card_eq_fintype_card, ZMod.card]

lemma raw_real (x : I → E) (h : Rules C p) :
    p.real (raw x n) sync =
      ∑ o : Cell I (n + 1), p.real ((oneRow x).map (· + loc x o)) delta := by
  rw [raw, sync_as]
  exact h.real_tpi _ (fun _ => delta_ne)

end

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {H : ExactPrice E K} {k : ∀ v : Place K, Coeff v}
variable {t : ℝ} {ht : 0 < t}
variable [MeasurableSpace (Cloud H k ht)] [BorelSpace (Cloud H k ht)]
variable {μ : Measure (Cloud H k ht)}

open Cloud

variable (h : Climate μ) (x : I → E) (v : Place K)
local notation "c" => Tariff.c (Coeff.tariff (k v) ht)

omit [MeasurableSpace (Cloud H k ht)] [BorelSpace (Cloud H k ht)] in
lemma probe_upper [Nonempty I] (q : Cloud H k ht) :
    (q v).val.real (test x n) ((k v).emb ∘ probe) ≤
      (q v).val.real (raw x n) sync - c * (Nat.card (Cell I n) * Real.log 2) := by
  have hn : (sync : Grid I n → (k v).F) ≠ 0 := by
    intro e
    simpa [sync] using congrFun e 0
  rw [le_sub_iff_add_le, ← WithBot.coe_le_coe, WithBot.coe_add,
    (q v).property.rules.coe_real _ ((k v).emb_ne probe_ne),
    (q v).property.rules.coe_real _ hn]
  convert! (q v).property.fair.burst mask (mask_local x) mask_inj
      (T := sync) (U := (k v).emb ∘ probe) (fun s : Syndrome I n => by
        ext g
        simp only [Function.comp_apply, mask_sync]
        unfold probe sync
        split <;> simp) using 1
  simp [Syndrome, Bit, ZMod.card, Nat.card_eq_fintype_card, Real.log_pow]

include h

lemma shift_expect {X : Type} [Finite X] (L : Layout E X) (T) (e : E) :
    (∫ q, (q v).val.real (L.map (· + e)) T ∂μ) = ∫ q, (q v).val.real L T ∂μ := by
  conv_rhs => rw [← h.stationary e]
  rw [integral_map (Continuous.aemeasurable (ContinuousMap.continuous _))
    (real_continuous v L T).aestronglyMeasurable]
  rfl

/-- Expected quote of one binary GHZ. -/
def expected (μ : Measure (Cloud H k ht)) (x : I → E) (v : Place K) :=
  ∫ q, (q v).val.real (oneRow x) delta ∂μ

lemma raw_expect :
    (∫ q, (q v).val.real (raw x n) sync ∂μ) =
      Nat.card (Cell I (n + 1)) * expected μ x v := by
  have := h.prob
  simp_rw [fun q : Cloud H k ht => raw_real (n := n) x (q v).property.rules]
  rw [integral_finsetSum _ (fun _ _ => integrable_real ..)]
  simp [shift_expect h, Nat.card_eq_fintype_card, expected]

/-- Checks to origins ratio. -/
def ratio (I : Type) [Fintype I] (n : ℕ) : ℝ :=
  Nat.card (Cell I n) / (Nat.card (Cell I (n + 1)) : ℝ)

lemma probe_gain [Nonempty I] [DecidableEq E] (ha : Anchor H) :
    gain μ (test x n) probe v / Nat.card (Cell I (n + 1)) ≤
      expected μ x v - (width (Finset.univ.image x) + c * ratio I n) * Real.log 2 := by
  have := h.prob
  have hm : (0 : ℝ) < Nat.card (Cell I (n + 1)) := by exact_mod_cast Nat.card_pos
  have he := integral_mono (integrable_real μ v (test x n) ((k v).emb ∘ probe))
    ((integrable_real ..).sub (integrable_const _)) (probe_upper x v)
  rw [integral_sub' (integrable_real ..) (integrable_const _),
    integral_const, probReal_univ, one_smul, raw_expect h] at he
  rw [div_le_iff₀ hm, gain, ratio]
  refine (sub_le_sub he (exact_probe ha x n)).trans (le_of_eq ?_)
  field_simp
  ring

end Parity

end OAI.NumberTheory.HeckeWeil.T

module

public import OAI.NumberTheory.HeckeWeil.T.Compare
import OAI.NumberTheory.HeckeWeil.T.Score.Product
import Mathlib.RingTheory.Localization.Integer

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal

open HeckeWeil.T Filter Topology Transcendence.Tensor
open ExtendedRiemannHypothesis (View)
open scoped Classical

@[expose] public def asInt (K : Type) [IntCast K] {X : Type} (T : X → ℤ) : X → K :=
  fun x => ↑(T x)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Type} [Field K] [CharZero K]
variable {X : Type}

public theorem asInt_ne (T : X → ℤ) (h : T ≠ 0) : asInt K T ≠ 0 :=
  fun e => h (funext fun x => Int.cast_eq_zero (α := K) |>.mp (congrFun e x))

public theorem real_coe {K : Type} [Field K] {D : Tariff K} (P : Price E D)
    [Finite X] (L : Layout E X) {T} (h : T ≠ 0) : ↑(P.real L T) = P.val L T := by
  unfold Price.real
  rcases e : P.val L T with _ | r
  · exact (h (P.val_eq_bot.mp e)).elim
  · rfl


public structure Frost {I : Type*} (u : Filter I) (C : I → Tariff K)
    (p : ∀ i, Price E (C i)) (q : Price E (.cold ℚ)) : Prop where
  scalar (b : ℤ) (hb : b ≠ 0) :
    Tendsto (fun i => (C i).lam * Real.log ((C i).abv (b : K))) u (𝓝 0)
  tends {X : Type} [Finite X] (L : Layout E X) (T : X → ℤ) :
    Tendsto (fun i => (p i).real L (asInt K T)) u (𝓝 (q.real L (asInt ℚ T)))
  le : ∀ᶠ i in u, ∀ {X : Type} [Finite X] (L : Layout E X) (T : X → ℤ),
    (p i).val L (asInt K T) ≤ q.val L (asInt ℚ T)

namespace Frost

private theorem asInt_expand (K : Type) [Field K] {S : Type} [Finite X]
    (V : View S X) (T : X → ℤ) :
    V.expand (asInt K T) = asInt K (V.expand T) := by
  let := Fintype.ofFinite X
  ext y
  simp [View.expand, View.push, asInt, finsum_eq_sum_of_fintype]

private theorem asInt_part (K : Type) [Field K] (T : X → ℤ) (n : ℕ)
    (B : Set (Fin n → X)) :
    B.indicator (tpow (asInt K T) n) = asInt K (B.indicator (tpow T n)) := by
  ext x
  by_cases h : x ∈ B <;> simp [asInt, h]

private theorem asInt_mono (s : X → ℝ) (T : X → ℤ) (b : ℝ) :
    Mono s (asInt K T) b ↔ Mono s T b := by simp [Mono, asInt]


variable [Finite X]

private theorem score_iff {D : Tariff K} (p : Price E D) (V : View E X)
    (s : X → ℝ) (T : X → ℤ) (r : WithBot ℝ) :
    p.score V s (asInt K T) ≤ r ↔
      ∀ n : ℕ, 0 < n → ∀ B, Box (V.pow n) B → ∀ b,
        Mono (tsumScore s n) (B.indicator (tpow T n)) b →
        p.val (V.pow n).layout
          (asInt K ((V.pow n).expand (B.indicator (tpow T n)))) + ↑b ≤ n • r := by
  constructor
  · intro h n hn B hB b hb
    rw [← asInt_expand, ← asInt_part]
    have hm : Mono (tsumScore s n) (B.indicator (tpow (asInt K T) n)) b := by
      rwa [asInt_part, asInt_mono]
    exact (p.sector hn hB hm).trans ((HeckeWeil.T.nsmul_le hn).mpr h)
  · intro h
    apply p.sc_le
    intro n hn B hB b hb
    rw [asInt_part, asInt_mono] at hb
    have k := h n hn B hB b hb
    rw [← asInt_expand, ← asInt_part] at k
    exact k

variable {I : Type*} {u : Filter I} {C : I → Tariff K}
  {p : ∀ i, Price E (C i)} {q : Price E (.cold ℚ)}
  (H : Frost u C p q) {V : View E X}
include H

private theorem below (L : Layout E X) (T : X → ℤ) (a b : ℝ)
    (h : ↑a < q.val L (asInt ℚ T) + ↑b) :
    ∀ᶠ i in u, ↑a < (p i).val L (asInt K T) + ↑b := by
  have hn : T ≠ 0 := by
    rintro rfl
    rw [q.val_eq_bot.mpr (by ext; simp [asInt]), WithBot.bot_add] at h
    exact not_lt_bot h
  rw [← real_coe q L (asInt_ne T hn), ← WithBot.coe_add, WithBot.coe_lt_coe] at h
  filter_upwards [((H.tends L T).add_const b).eventually_const_lt h] with i hi
  rwa [← real_coe (p i) L (asInt_ne T hn), ← WithBot.coe_add, WithBot.coe_lt_coe]

private theorem integral (hv : V.Separates) (s : X → ℝ) (T : X → ℤ) (hT : T ≠ 0) :
    Tendsto (fun i => (p i).scoreReal V s (asInt K T)) u
      (𝓝 (q.scoreReal V s (asInt ℚ T))) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rw [← WithBot.coe_lt_coe, q.coe_sc hv s (asInt_ne T hT), ← not_le, score_iff] at ha
    push Not at ha
    obtain ⟨n,hn,B,hB,b,hb,k⟩ := ha
    rw [← WithBot.coe_nsmul] at k
    filter_upwards [H.below _ _ _ _ k] with i hi
    rw [WithBot.coe_nsmul] at hi
    rw [← WithBot.coe_lt_coe, (p i).coe_sc hv s (asInt_ne T hT), ← not_le, score_iff]
    exact fun e => hi.not_ge (e n hn B hB b hb)
  · filter_upwards [H.le] with i hi
    refine lt_of_le_of_lt ?_ hb
    rw [← WithBot.coe_le_coe, (p i).coe_sc hv s (asInt_ne T hT),
      q.coe_sc hv s (asInt_ne T hT), score_iff]
    intro n hn B hB b hb'
    exact (add_le_add (hi _ _) le_rfl).trans
      ((score_iff q V s T _).mp le_rfl n hn B hB b hb')

omit H

private theorem clear_rat (T : X → ℚ) (hT : T ≠ 0) :
    ∃ b : ℤ, b ≠ 0 ∧ ∃ M : X → ℤ, M ≠ 0 ∧ asInt ℚ M = (b : ℚ) • T := by
  obtain ⟨b,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) T
  choose M hM using h
  have hb := nonZeroDivisors.ne_zero b.2
  have e : asInt ℚ M = (b.val : ℚ) • T := funext fun x => by
    simpa [asInt] using hM x
  refine ⟨b.val,hb,M,fun he => ?_,e⟩
  exact smul_ne_zero (Int.cast_ne_zero (α := ℚ) |>.mpr hb) hT
    (e.symm.trans (by ext; simp [he, asInt]))

omit [CharZero K] in
private theorem shift_score {D : Tariff K} (P : Price E D) (hv : V.Separates)
    {s : X → ℝ} (hs : V.Score s) {b : K} (hb : b ≠ 0)
    (T : X → K) (hT : T ≠ 0) :
    P.scoreReal V s T =
      P.scoreReal V s (b • T) - D.lam * Real.log (D.abv b) := by
  rw [eq_sub_iff_add_eq', ← WithBot.coe_eq_coe, WithBot.coe_add, P.coe_sc hv s hT,
    P.coe_sc hv s (smul_ne_zero hb hT), P.sc_smul hs, D.scalar_of_ne hb]

include H

public theorem scored (hv : V.Separates) {s : X → ℝ} (hs : V.Score s)
    (T : X → ℚ) (hT : T ≠ 0) :
    Tendsto (fun i => (p i).scoreReal V s (fun x => ↑(T x))) u
      (𝓝 (q.scoreReal V s T)) := by
  obtain ⟨b,hb,M,hM,e⟩ := clear_rat T hT
  have hk : (fun x => (T x : K)) ≠ 0 := by
    intro h
    exact hT (funext fun x => Rat.cast_eq_zero (α := K) |>.mp (congrFun h x))
  have ek : asInt K M = (b : K) • (fun x => (T x : K)) := funext fun x => by
    simpa [asInt] using congrArg (fun t : ℚ => (t : K)) (congrFun e x)
  have hn : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have habv : (Tariff.cold ℚ).abv (b : ℚ) = 1 := by
    simp [Tariff.cold, ExtendedRiemannHypothesis.trivAV, hb]
  rw [shift_score q hv hs hn T hT, ← e, habv, Real.log_one, mul_zero]
  refine ((H.integral hv s M hM).sub (H.scalar b hb)).congr ?_
  intro i
  rw [shift_score (p i) hv hs (Int.cast_ne_zero.mpr hb) _ hk, ← ek]

end Frost
end OAI.NumberTheory.BSD.C02.Rehearsal

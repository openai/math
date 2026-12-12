module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Packet
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitCircuit

import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra

/-!
# Merging the corrected packets

Given corrections for every lane of every packet, we form the output signal. We need
to scramble (label-dependent lane permutation) just as for the original packets.

* Widths don't depend on the number of lanes. There is enough slack for summing over packets.
* The knowledge assertion at profile positive-part-of-horizontal is preserved
  under scrambling because the controlling permutation is held far away.
* For tags, the corrected packets pass tag m around horizontal frequency 1 (the
  `ClockHoriz` band). This allows for a small shift induced by the control signal,
  so we still get tag m at horizontal frequency 1.

Thus these outputs work in a full digit (assuming remaining inputs like price controls).
-/

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} {V : View Plane E}

/-! ### Scrambling -/

section

variable {π : E → Equiv.Perm (Fin n)}
local notation "far" => (1000 : ℝ) • axis
local notation "far'" => (-1000 : ℝ) • axis

/-- If X + Y = Z on momenta and the output horizontal is near 1, either
X pairs high with one of our two distant sites, or Y is in the clock band.
First pass a closed condition to the limit. -/
private lemma trichotomy_aux {X Y Z : Momentum} (h : X.SumsTo Y Z) :
    (↑(1 : ℝ) ≤ X.coord far ∨ ↑(1 : ℝ) ≤ X.coord far') ∨ Y.ClockHoriz ∨
      (Z.s ≤ ↑(0.99 : ℝ) ∨ ↑(1.01 : ℝ) ≤ Z.s) := by
  unfold Momentum.ClockHoriz
  refine h.induction ?_ ?_
  · simp only [Set.ofPred_or, Set.ofPred_and]
    repeat' first
      | apply IsClosed.union
      | apply IsClosed.inter
      | apply isClosed_le <;> fun_prop
  · intro x y
    rw [Momentum.of_s, Momentum.of_s]
    simp only [Momentum.of_coord, real_inner_smul_left, axis_inner,
      PiLp.add_apply, EReal.coe_le_coe_iff]
    refine or_iff_not_imp_left.mpr fun hX => or_iff_not_imp_right.mpr fun hZ => ?_
    push Not at hX hZ
    constructor <;> linarith

private lemma pass_scramble {m : ℕ} {k : Type} [Field k] {A : SpectralAlgebra k m}
    {t : CoreTest K A E} (ht : t.Available V)
    (hpos : V.center.Holds far π) (hneg : V.center.Holds far' π)
    (x : Sig n E (𝓞 K))
    (hx : ∀ j (P : Momentum), P.ClockHoriz → A.Pass m (t.eval (x j)) P)
    (i : Fin n) {Z : Momentum} (hz : Z.s = 1) :
    A.Pass m (t.eval (scramble π x i)) Z := by
  rw [scramble_apply_eq_sum, map_sum]
  refine A.pass_sum fun j _ => ?_
  rw [map_mul]
  intro hfail
  obtain ⟨X, hX, Y, hY, h, _⟩ := A.spec_mul hfail
  have not_high (u : Plane) (hπ : V.center.Holds u π) (hu : ↑(1 : ℝ) ≤ X.coord u) :
      False :=
    have he : V.center.Holds u (permEntry (𝓞 K) π i j) :=
      hπ.map (fun σ => if j = σ.symm i then 1 else 0)
    ht.pass he (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hu) hX
  rcases trichotomy_aux h with (high | high) | hY' | bad
  · exact not_high _ hpos high
  · exact not_high _ hneg high
  · exact hx _ _ hY' hY
  · rw [hz, ← EReal.coe_one] at bad
    simp only [EReal.coe_le_coe_iff] at bad
    norm_num at bad

private lemma knows_scramble {q : ℕ} {R : Type} [CommRing R] [Finite R]
    (hpos : V.center.Holds far π) {x : Sig n E R}
    (hx : ∀ j, V.Knows q (x j) (fun P => max (P 0) 0)) (i : Fin n) :
    V.Knows q (scramble π x i) (fun P => max (P 0) 0) := by
  rw [scramble_apply_eq_sum]
  refine View.Knows.sum (fun j _ => ?_)
  have he : V.center.Holds far (permEntry R π i j) :=
    hpos.map (fun σ => if j = σ.symm i then 1 else 0)
  refine (View.Knows.of_holds_single he).mul (hx j) ?_
  intro P Q
  rw [real_inner_smul_left, axis_inner, PiLp.add_apply]
  grind

end

/-! ### Merge -/

variable {sa : ScaleParams} {Q : DigitPrime K} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {s : Scale Q.q sa} {C : ℕ} {F : Profile}

/-- Merge the corrected packets to make a full digit. This is applied in the final
state, so all the data (including seed bank) should already be pulled to that state.
Price controls (birth and standalone saturation) and properties of the lows are
checked separately. -/
theorem merge [Finite E] {ι : Type} [Fintype ι] {lows : ι → Low Q E}
    {o : Sig n E (𝓞 K)}
    (sz : Size Q s C)
    (d : Digit s) (hd : ¬ d.low)
    (hF : ApertureProfile F)
    (height : ∀ i e, WidthLE (o i e) ((Real.log d.R) ^ C))
    (bank : SeedBank K n E)
    (valid : bank.Valid Q.q s.m C V o)
    (corr : bank.W → Sig n E (𝓞 K))
    (hc : ∀ a j, Correct Q d sz.B V lows (bank.w a j) (corr a j))
    (low : LowOK V n lows ((s.m : ℝ) * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ (D C)))
    (birth : H.center V + charge lows ≤
      J.center (V.withLows lows) + n * ((D C : ℝ) / d.R))
    (sat : Saturation Q J (D C) d F (V.withLows lows) o) :
    ∃ z, FullDigit Q H J (D C) d F V lows o z := by
  let total (i : Fin n) := ∑ a, scramble (bank.perm a) (corr a) i
  let z (i : Fin n) := Q.β d.j • o i - total i
  refine ⟨z, low, ?_, ?_, birth, ?_, sat⟩
  · intro i e
    rw [ite_eq_right hd, one_mul]
    have wt : WidthLE (total i e) (d.j * Q.c) := by
      rw [← sub_add_cancel (d.j * Q.c) (sz.B : ℝ)]
      simp only [total, Finset.sum_apply]
      refine WidthLE.sum_of_card (fun a _ => (hc a _).width _) ?_
      rw [Finset.card_univ]
      refine le_trans ?_ sz.poly_le
      exact_mod_cast valid.card_W
    refine (((Q.width_β d.j).mul (height i e)).sub wt).mono ?_
    have nonneg := pow_nonneg (zero_le_one.trans d.one_le_log_R) C
    rw [max_eq_left (by linarith only [nonneg, Q.C_pos])]
    linarith only [sz.margin d]
  · intro k _ A t ht i P _ hs
    have hz : z i = ∑ a, scramble (bank.perm a) (Q.β d.j • bank.w a - corr a) i := by
      dsimp only [z, total]
      rw [valid.eq, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
      rfl
    rw [hz, map_sum]
    exact A.pass_sum fun a _ =>
      pass_scramble ht.available (valid.perm_pos a) (valid.perm_neg a) _
        (fun j => (hc a j).tag t ht) i (by rw [Momentum.of_s, hs, EReal.coe_one])
  · intro i
    have perm (a : bank.W) :
        (V.withLows lows).Knows Q.q (Q.red s.N ∘ scramble (bank.perm a) (corr a) i)
          (fun P => max (P 0) 0) :=
      knows_scramble
        ((valid.perm_pos a).mono (View.center_mono (V.le_withLows lows)))
        (fun j => (hc a j).peel) i
    have known := View.Knows.sum (s := Finset.univ) (fun a _ => perm a)
    refine (known.neg.weaken hF.le).congr fun e => ?_
    simp only [z, total, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel_left,
      Pi.neg_apply, Finset.sum_apply, Function.comp_apply, map_neg, map_sum]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

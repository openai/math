module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Invariant
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.FrameExistence
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.ApertureMass
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Box
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Residue
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-!
# The carry at full precision

We convert progress all the way to depth `N` into a winning admissible
instance. This is where we actually share the accumulator, thus collecting
the read cost that has been counted hypothetically in the ledger. To also
verify the tag condition, we need to encode the full accumulator, not just
its reduction. So a carry gets sent too. It's cheap to send — this is what
the tight accumulator width schedule was for.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {D n : ℕ} {r : ReadFrame}
variable {E ι : Type}

noncomputable section

private def carryOverhead (Q : DigitPrime K) : ℝ :=
  2 + 2 * Q.C + log 3 + log 2

/-- Log width budget for one carry. -/
private def carryWidth (Q : DigitPrime K) (m : ℕ) : ℝ :=
  slack m + carryOverhead Q

private lemma carryWidth_nonneg (Q : DigitPrime K) (m : ℕ) :
    0 ≤ carryWidth Q m := by
  apply add_nonneg (slack_nonneg m)
  unfold carryOverhead
  have := Q.C_pos
  positivity

/-- Labels of the extended tensor. -/
private abbrev Extended (Q : DigitPrime K) (s : Scale Q.q sa) (w : Fin n → E → 𝓞 K) :=
  Shares (Fin 3) (residue Q s.N w)

/-- Alphabet for a carry (one lane). -/
private abbrev Box (Q : DigitPrime K) (s : Scale Q.q sa) :=
  WidthBox K (carryWidth Q s.m)

variable {y w : Fin n → E → 𝓞 K}

/-- Lift of a share into the number ring, in a given lane. -/
private def liftPart (i : Fin n) (j : Fin 3) (z : Extended Q s w) : 𝓞 K :=
  Q.rep s.N (z.part j i)

private def Decomposition (c : Extended Q s w → Fin n → Box Q s) : Prop :=
  ∀ i, w i ∘ Shares.base =
    (∑ j : Fin 3, liftPart i j) + fun z => Q.β s.N * (c z i).val

/-- Actual closing tensor. -/
private def close (V : View Plane E) (r : ReadFrame) (c : Extended Q s w → Fin n → Box Q s) :
    View Plane (Extended Q s w) :=
  V.read (residue Q s.N w) r.shares ⊔ View.copy axis c

/-- A carry fits in the box and completes the residue read
into an integer decomposition. -/
private lemma exists_carry (hw : ∀ i t, WidthLE (w i t) (accWidth Q s s.N)) :
    ∃ c : Extended Q s w → Fin n → Box Q s, Decomposition c := by
  suffices hc : ∀ (z : Extended Q s w) (i), ∃ b : Box Q s,
      w i z.base = (∑ j, liftPart i j z) + Q.β s.N * b.val by
    choose c hc using hc
    refine ⟨c, fun i => funext fun z => ?_⟩
    rw [Pi.add_apply, Finset.sum_apply]
    exact hc z i
  intro z i
  let x := w i z.base - ∑ j, liftPart i j z
  have hd : Q.β s.N ∣ x := by
    rw [← Q.red_eq_zero]
    unfold x
    rw [map_sub, map_sum]
    simp_rw [liftPart, Q.red_rep]
    rw [← Finset.sum_apply, ← finsum_eq_sum_of_fintype, z.sum_part, residue, sub_self]
  have hu : WidthLE (∑ j, liftPart i j z) (s.N * Q.c + Q.C + log 3) := by
    simpa using WidthLE.sum (f := fun j => liftPart i j z) (s := Finset.univ)
      (fun _ _ => Q.width_rep _ _)
  have ht : WidthLE (Q.div s.N x) (carryWidth Q s.m) := by
    apply (Q.width_div s.N ((hw i z.base).sub hu)).mono
    rw [accWidth, credit_end, carryWidth, carryOverhead]
    rcases max_choice (s.N * Q.c + slack s.m + 2)
      (s.N * Q.c + Q.C + log 3) with h | h <;>
      rw [h] <;> linarith [Q.C_pos, slack_nonneg s.m,
        log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
  refine ⟨⟨Q.div s.N x, ht⟩, ?_⟩
  change _ = _ + Q.β s.N * Q.div s.N x
  rw [Q.mul_div hd]
  exact (add_sub_cancel ..).symm

section
variable [Finite E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}
variable {c : Extended Q s w → Fin n → Box Q s}

private lemma admissible (prog : Progress s H J D r s.N V a y w)
    (hr : r.Good) (hc : Decomposition c)
    (C : ℕ) (hC : D + 3 ≤ C)
    (hy : outputWidth Q s.m ≤ s.m * Q.c + C * √(log s.m)) :
    Admissible Q s C (close V r c) (fun i => (a i).comap Shares.base)
      (fun i => y i ∘ Shares.base) := by
  have hclose : V.comap Shares.base ≤ (close V r c).center :=
    (V.comap_le_read _ _).trans (le_sup_left.trans le_sup_left)
  refine ⟨(prog.low.pull hclose).mono ?_ ?_, fun i z => (prog.output i z.base).mono hy, ?_⟩
  · rw [Scale.N, Nat.cast_mul, Nat.cast_pow, mul_mul_mul_comm, ← pow_two, ← pow_add]
    have : (1 : ℝ) ≤ s.b := by exact_mod_cast s.b_pos
    gcongr
    norm_num
  · calc
      _ ≤ (s.m : ℝ) ^ 3 * (s.m : ℝ) ^ D := by gcongr; exact s.N_le
      _ ≤ _ := by
        rw [mul_comm, ← pow_add]
        exact pow_le_pow_right₀ (by exact_mod_cast s.m_pos) hC
  intro k _ A t ht i P hP
  rcases hr.placement P hP with ⟨u, hu, hg⟩ | ⟨x, hx, rfl, hs, hj⟩
  · -- An anchor suffices.
    exact ht.available.pass (View.Has.holds fun _ _ h => prog.has i u hu (hclose h)) hg
  -- Otherwise, combine tag on `w−y` from ledger with availability
  -- of every term in the decomposition of `w`.
  have hdiff : A.Pass s.m (t.eval ((w i - y i) ∘ Shares.base)) (.of x) :=
    prog.tag (t.project _) (ht.project hclose) i x hx hs
  suffices hw : A.Pass s.m (t.eval (w i ∘ Shares.base)) (.of x) by
    have h := hw.sub hdiff
    rw [← map_sub] at h
    convert h using 2
    exact funext fun _ => (sub_sub_cancel ..).symm
  rw [hc i, map_add, map_sum]
  apply SpectralAlgebra.Pass.add
  · refine A.pass_sum fun j _ => ?_
    obtain ⟨u, hu, hg⟩ := hj j
    refine ht.available.pass (View.Has.holds fun z z' h => ?_) hg
    have ez : z.part j = z'.part j := V.has_read_part _ _ j u hu h.1.1
    rw [liftPart, liftPart, ez]
  · have haxis : ((3 / 4 : ℝ) : EReal) < (Momentum.of x).coord axis := by
      rw [Momentum.of_coord, axis_inner, hs, EReal.coe_lt_coe_iff]
      norm_num
    refine ht.available.pass (View.Has.holds fun z z' h => ?_) haxis
    rw [h.1.2 rfl]

private lemma gain_bound [Nonempty E] [NeZero n] [FiniteRead]
    (prog : Progress s H J D r s.N V a y w) (c : Extended Q s w → Fin n → Box Q s) :
    quota Q s D s.N - s.N * log Q.q * r.F.mass - log (Nat.card (Box Q s)) ≤
      gain H J (close V r c) (fun i => (a i).comap Shares.base) (fun i => y i ∘ Shares.base) := by
  -- Bound H, paying to send the carry.
  have hH := (H.center_sup_le (V.read (residue Q s.N w) r.shares) _).trans
    (add_le_add le_rfl (H.center_copy_le axis c))
  rw [OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.width_pair, dist_zero_left, norm_axis, one_mul,
    log_card_fin_fun] at hH
  have hread := H.readCost_le V (residue Q s.N w) r.F
  rw [log_card_vec] at hread
  -- Bound J from below by discarding the carry.
  have hJ :
      J.center ((V.withFinal a y).read (residue Q s.N w) r.shares) ≤
        J.center ((close V r c).withFinal (fun i => (a i).comap Shares.base)
          (fun i => y i ∘ Shares.base)) := by
    apply J.center_mono
    rintro _ _ _ ⟨⟨⟨⟨hV, hshare⟩, _⟩, hl⟩, hy⟩
    exact ⟨⟨⟨hV, hl⟩, hy⟩, hshare⟩
  -- Both bounds include a read; as planned, their baselines cancel.
  have base : ∀ G : Type, [AddCommGroup G] → [Finite G] →
      H.baseline G r.shares = J.baseline G r.shares := by
    intro G _ _
    rw [H.baseline_eq, J.baseline_eq]
  have hp := prog.price
  rw [ReadFrame.F, H.readCost_mask, Price.maskCost, base] at hread
  rw [ReadFrame.F, J.readCost_mask, Price.maskCost] at hp
  rw [gain, le_div_iff₀ (by exact_mod_cast NeZero.pos n), charge_comap, ReadFrame.F]
  unfold close at hJ ⊢
  linear_combination hH + hread + hJ + hp

end

/-- Choose geometry so that the quota pays both for the full read
(normalized `H` cost upper bound) and for the carry alphabet,
with an arbitrarily large margin. -/
private lemma eventually_margin (Q : DigitPrime K) (D : ℕ) (R : ℝ) :
    ∀ᶠ s in Scale.large Q.q sa, ∃ r : ReadFrame, r.Good ∧
      R ≤ quota Q s D s.N - s.N * log Q.q * r.F.mass - log (Nat.card (Box Q s)) := by
  have hq := log_q_pos Q
  have hv : 0 < apertureMass * log Q.q / 100 := by
    have := apertureMass_pos
    positivity
  filter_upwards [Scale.tendsto_m.eventually (eventually_extra_dominates
    (R + 2 * penalty Q D + log Q.q + Module.finrank ℚ K * (carryOverhead Q + log 3))
    (Module.finrank ℚ K) hv)] with s hs
  have hN : (0 : ℝ) < s.N := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  -- The mass outside the aperture can be made negligible.
  obtain ⟨r, hr, h⟩ := ReadFrame.exists_good (one_div_pos.mpr hN)
  refine ⟨r, hr, ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ hN] at h
  have hcard : log (Nat.card (Box Q s)) ≤
      Module.finrank ℚ K * (slack s.m + carryOverhead Q + log 3) :=
    log_card_widthBox_le K (carryWidth_nonneg _ _)
  rw [quota, credit_end]
  linear_combination hs + log Q.q * h + hcard

/-- Convert a ledger that reached depth `N` into a winning construction. -/
public lemma unboundedGain_of_full_precision [FiniteRead] (D : ℕ)
    (h : ∀ᶠ s in Scale.large Q.q sa, ∀ r : ReadFrame, r.Good →
      ∃ (n : ℕ) (_ : NeZero n), Attainable Q s H J D r n s.N) :
    UnboundedGain Q sa H J := by
  obtain ⟨C, hC⟩ := exists_nat_gt (max Q.c (D + 3 : ℝ))
  rw [max_lt_iff] at hC
  refine ⟨C, fun R => ?_⟩
  filter_upwards [h, eventually_margin Q D R,
    Scale.tendsto_m.eventually (eventually_outputWidth_le Q hC.1)]
    with s hs ⟨r, hr, hm⟩ hy
  obtain ⟨n, _, E, _, _, ι, _, V, a, y, w, prog⟩ := hs r hr
  obtain ⟨c, hc⟩ := exists_carry prog.width
  exact ⟨_, inferInstance, inferInstance, ι, inferInstance, n, inferInstance,
    close V r c, _, _, admissible prog hr hc C (by exact_mod_cast hC.2.le) hy,
    hm.trans (gain_bound prog c)⟩

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

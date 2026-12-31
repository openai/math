module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.CrossTests
public import OAI.NumberTheory.Langlands.QR

import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationBasic
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.PrismStrip

/-!
# Distant transfer

Fee controls colength in the common crossing, through ramp gap
comparison. Uniform in finite places; earlier bin's fee ~ exponential.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open First Real

section
variable {X Y L M : Type}
  [Lattice X] [Ranked X] [BT X] {o : X}
  [Lattice Y] [Ranked Y] [BT Y] {e : Y}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {F : GField} {R : Prism L o} {S : Prism M e}
  {D : Reed F L} {E : Reed F M}
  {P : ScorePair L M} {r r' w : ℝ}

private lemma stroke_bar (h : D.Valid r w) (b : Bin F) {k : ℝ} (hk : 0 < k) :
    ((D.ramp b.profile).scale k).Bar 1 k (fun u => D.slot (b.stroke u)) := by
  have := h.bar_ramp zero_lt_one hk b.stroke (b.stroke_step _)
    (fun s _ => b.smul_stroke s)
  rwa [one_mul, b.stroke_one] at this

variable [RankCC X] [RankCC Y]

lemma Transmits.stroke (h : Transmits R S D E P r r' w)
    (b c : Bin F) {k H : ℝ} (hk : 0 < k) (hH : 0 ≤ H) (hle : H ≤ k)
    {f : Profile F.G} (hf : f.Step) (hm : f.mass ≤ w)
    (hf' : f ≤ b.stroke (1 - H/k)) :
    H * (r' * f.mass) - P.ratio * gap
        (R.send ((D.ramp b.profile).scale k)) (R.send ((D.ramp c.profile).scale k))
      ≤ prismCross S E H f c.profile := by
  have hb := stroke_bar h.source b hk
  have hc := stroke_bar h.source c hk
  have h0 := hc.gt 0 le_rfl (by positivity)
  rw [zero_div, sub_zero, c.stroke_one] at h0
  have hgap := h.bills.gap_strip_le ((h.sync.ramp b.step).scale k) hb.band.1
    hc.band.bounded hc.band.1 (h.cut c.step) h0.le H hH
  have hsub : S.strip 0 H (E.slot f) ≤
      S.strip 0 H (((E.ramp b.profile).scale k).ge H) := by
    rcases hH.eq_or_lt with he|hp
    · rw [← he, S.strip_self, S.strip_self]
    rw [(stroke_bar h.target b hk).ge H hp (by simpa using hle)]
    exact S.strip_mono _ _ (h.target.mono hf (b.stroke_step _) hf')
  have hnew := (gap_mono_left hsub _).trans hgap
  rw [gap, S.rk_strip hH, shift_zero, sub_zero, h.target.slot_rank_step hf,
    min_eq_right hm] at hnew
  rw [prismCross, le_sub_iff_add_le', ← add_sub_assoc]
  exact sub_le_comm.mpr hnew

/-- Uniform fee error (already scaled by pairing ratio). -/
@[expose] def distantError (ℓ b r' C w : ℝ) : ℝ :=
  r' * (b * (exp ℓ - 1)) * (w + C * b / ℓ^2)

private lemma arm (h : Transmits R S D E P r r' w)
    (b c : Bin F) {k H : ℝ} (hk : 0 < k) (hH : 0 ≤ H) (hle : H ≤ k)
    {ℓ a B : ℝ} (ha : 0 ≤ a) (he : b.ℓ = ℓ) (hm : a * ℓ ≤ w)
    (hs : a ≤ b.h * (1 - H/k))
    (hg : P.ratio * gap (R.send ((D.ramp b.profile).scale k))
      (R.send ((D.ramp c.profile).scale k)) ≤ B) :
    H * (r' * (a * (ℓ / Nat.card F.G))) - B ≤
      prismCross S E H (leg b.x ℓ b.g a) c.profile := by
  rw [← he] at hm ⊢
  have := h.stroke b c hk hH hle (step_leg ..)
    ((mass_leg_le _ _ b.ℓ_pos.le ha).trans hm) (leg_mono _ _ _ hs)
  rw [mass_leg _ _ b.ℓ_pos.le ha] at this
  exact (sub_le_sub_left hg _).trans this

end

lemma Transmits.distant
    {Y L : Type} [Lattice Y] [Ranked Y] [BT Y] [RankCC Y] {e : Y}
    [CompleteLattice L] [Ranked L] [CutOK L] {S : Prism L e}
    {o : OrdFrame} {T : PlaceTower} {M : Machine o T} (hM : M.DistantGap)
    {n : ℕ} {v : FinPlace (T.K n)} (hv : v.ramIdx ℚ = 1)
    {m : o.Axes} {W : o.Width} (hm : 0 < m.ρ)
    {Q : (M.ar n).Room (M.shift n) v (tape (T.K n) m W)}
    {E : Reed (T.K n) L} {P : ScorePair (M.Slab (T.K n) m W) L} {r' : ℝ}
    (h : Transmits Q.prism S (M.reed (T.K n) m W) E P (m.r (T.K n)) r' W.w)
    {ℓ a b : ℝ} (hl : 0 < ℓ) (hs : ℓ ≤ 0.54) (ha : 0 < a) (hb : a < b)
    (hw : b * ℓ ≤ W.w) :
    DistantTest r' (logPrime v.p) (v.arFrob ℚ) ℓ a b
      (distantError ℓ b r' (M.C (T.K n)) W.w) (prismCross S E) := by
  intro x g H hH hH'
  let J (y : ℝ) (g : (T.K n).G) : Bin (T.K n) :=
    ⟨y,y+ℓ,g,b,by simpa using hl, by simpa using hs, ha.trans hb⟩
  let A := J x g
  let B := J (x + logPrime v.p) (g * v.arFrob ℚ)
  let k := b * (exp x * logPrime v.p)
  have hL : 0 < exp x * logPrime v.p := mul_pos (exp_pos x) (logPrime_pos _)
  have hk := mul_pos (ha.trans hb) hL
  have hℓ (y g) : (J y g).ℓ = ℓ := add_sub_cancel_left ..
  have hμ : A.μ ≤ W.w := by rw [Bin.μ, hℓ]; exact hw
  have hcoeff : coeff v 1 A.g B.g = logPrime v.p := by
    rw [Matched.coeff_pos_shift, hv, Nat.cast_one, div_one]
    · apply (matched_unram hv).mpr; rw [zpow_one]
    · norm_num
  obtain ⟨he, hfee⟩ := hM n m W v Q A B 1 k hm hμ (by decide)
    (by rw [Int.cast_one, one_mul]) ((hℓ ..).trans (hℓ ..).symm) rfl hk
    (by rw [hcoeff, mul_assoc])
  let d := (Module.finrank ℚ (T.K n) : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hdw : 1 ≤ v.toPlace.weight * d := by
    rw [Place.weight, div_mul_cancel₀ _ hd.ne']
    exact_mod_cast absDegree_pos _
  let pt := fun Z : Bin (T.K n) => Q.prism.send (M.pulse m k W Z)
  have hgap : P.ratio * gap (pt A) (pt B) ≤
      distantError ℓ b r' (M.C (T.K n)) W.w * exp x :=
    calc
      _ ≤ P.ratio * ((v.toPlace.weight * gap (pt A) (pt B)) * d) := by
        rw [mul_right_comm v.toPlace.weight]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (gap_nonneg ..) hdw) P.pos.le
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfee hd.le) P.pos.le).trans ?_
        rw [distantError, h.ratio, Bin.ω, Bin.ν, Bin.fee, hℓ]
        apply le_of_eq
        simp only [A, J, exp_add, d, OrdFrame.Axes.r]
        ring
  have hle := hH'.trans (mul_le_mul_of_nonneg_right (sub_le_self b ha.le) hL.le)
  have hfrac : a ≤ b * (1 - H/k) := by
    rw [mul_sub, mul_one, le_sub_comm, ← mul_div_assoc]
    apply (div_le_iff₀ hk).mpr
    rw [mul_left_comm (b-a)]
    exact mul_le_mul_of_nonneg_left hH' (ha.trans hb).le
  have hm' := (mul_le_mul_of_nonneg_right hb.le hl.le).trans hw
  dsimp only
  refine ⟨arm h A B hk hH hle ha.le (hℓ ..) hm' hfrac hgap, ?_⟩
  rw [prismCross, inf_comm]
  exact arm h B A hk hH hle ha.le (hℓ ..) hm' hfrac (by rw [← he]; exact hgap)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.AsymptoticEstimates
public import OAI.NumberTheory.ABC.Cost.MarkedSpec
import OAI.NumberTheory.EffectiveVojta.Obstruction.IntegralStackSizes
import OAI.NumberTheory.EffectiveVojta.Obstruction.CongruenceCost
import OAI.NumberTheory.ABC.ScaleBounds

/-!
# Upper bound for the price of a marked tensor

We bound the price of `m - 1` copies of the helper stack `U` with the target
stack `C` inserted in a marked position, for every `m` up to `mstar`.

First, a local pullback puts one helper block at the target index. Transfer
along the simulation congruences replaces this block by the target difference
`B`. A second transfer, using the gain modulus, replaces `B` by `C`.
Together the transfers add at most `markingCost` to the price of `m` copies
of `U`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

open OAI.NumberTheory.ABC Cost OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

variable {P : ProbeParameters} {T : ℕ} (d : Stage P T)
variable {K : Type} [Field K]

local notation "up" => Int.castRingHom K

/-- Substitute helper label `i` at target tag; read target label
(a zero block of the helper stack) everywhere else. Controlled by `bit`:
the identity instead if it is false. -/
private def shift (i : Helper P) (bit : Bool) : d.Index → d.Index :=
  fun ((a, x, (j, u, y, c), b), r) =>
    ((a, x, ((if bit then (if j = P.star then i.val else P.star) else j), u, y, c), b), r)

private lemma cheap (H : ColdPrice K) (m : ℕ) (i : Helper P) :
    H.val (wave d.layout P.σ.scene.M m)
        (markedTensor m (up ∘ d.U) (up ∘ (d.U ∘ d.shift i true))) ≤
      m • H.val d.layout (up ∘ d.U) := by
  refine markedTensor_pull H m _ _ (fun (bit, z) => d.shift i bit z)
    ?_ (fun _ => rfl) (fun _ => rfl)
  -- only the M-leg changes, according to the bit at M
  rintro s ⟨b, ⟨a, x, m₁, t⟩, r⟩ ⟨b', ⟨a', x', m₂, t'⟩, r'⟩
    ⟨hb, ⟨ha, hx, hm, ht⟩, hr⟩
  refine ⟨⟨ha, hx, fun e => ?_, ht⟩, hr⟩
  obtain rfl : b = b' := hb e
  obtain rfl : m₁ = m₂ := hm e
  rfl

/-- Retagged helper block reproduces the target difference modulo
the simulation modulus. -/
private lemma congruent (i : Helper P) :
    ∀ z, modulus P T i ∣ d.B z - d.U (d.shift i true z) := by
  rintro ⟨⟨a, x, ⟨j, u, y, c⟩, b⟩, r⟩
  simp only [shift, ↓reduceIte, B, U, stack_apply]
  split
  · rw [spike, helpers]
    split
    · subst j
      rw [ite_eq_right i.2, modulus, ← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
        Int.cast_sub, sub_eq_zero, Int.cast_mul, Int.cast_mul]
      congr 1
      · rw [coeff, coeff, Int.cast_prod, Int.cast_prod]
        exact Finset.prod_congr rfl fun j _ =>
          Matrix.ext_iff.mpr (d.sim_R _ i.2 j).symm (y j) (x j)
      · symm
        rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
        exact d.sim _ i.2 r c
    · simp
  · simp

variable {d} [NumberField K]

/-- Price bound with a marked target position. -/
public theorem markedTensor_bound (ht : d.SizeEstimates) {H : ColdPrice K} (menu : HeightPrice.Menu H)
    (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ P.σ.mstar) :
    H.val (wave d.layout P.σ.scene.M m) (markedTensor m (up ∘ d.U) (up ∘ d.C)) ≤
      m • H.val d.layout (up ∘ d.U) + ↑(markingCost P.σ) := by
  let fee := (Flat.width P.σ.scene.sites + 1) * 300 / (2 * P.σ.zeta)
  have hh : 0 ≤ T * P.H := le_trans (by norm_num) ht.height
  have he : 0 ≤ 3 * helperHeight P T := by linarith only [ht.floor]
  have step {I : Type} [Fintype I] [Nonempty I] (ds : I → ℤ) :=
    transfer_markedTensor menu d.layout_supp P.σ.scene.M_mem
      P.σ.zeta_pos (zeta_small P) hh (ht.size m hm hm')
      d.U he (U_size ht) (helperHeight_small P T hm') ds

  -- Helper blocks → B, using the simulation primes.
  have first : H.val (wave d.layout P.σ.scene.M m) (markedTensor m (up ∘ d.U) (up ∘ d.B)) ≤
      m • H.val d.layout (up ∘ d.U) + ↑fee := by
    have := helper_nonempty P
    refine step (modulus P T) (pairwise_modulus P T) d.B
      (fun i => d.U ∘ d.shift i true) (B_size ht) ?_ d.congruent (d.cheap H m)
    intro x
    refine (B_size ht x).trans (Real.exp_le_exp.mpr ?_)
    linarith only [ht.supply, mul_le_mul_of_nonneg_right P.σ.zeta_le_one hh, hh]

  -- B → C, using the gain modulus.
  obtain ⟨g, hgain, hcongr⟩ := d.C_gain
  refine (step (fun _ : Unit => g)
    (fun _ _ h => (h (Subsingleton.elim ..)).elim)
    d.C (fun _ => d.B) (C_size ht)
    (by rw [Fintype.prod_unique]; exact hgain)
    (fun _ => hcongr) (fun _ => first)).trans ?_
  -- Budget fits both fees.
  rw [add_assoc, ← WithBot.coe_add]
  refine add_le_add_right (WithBot.coe_le_coe.mpr ?_) _
  unfold markingCost fee
  rw [mul_comm 2 P.σ.zeta, ← div_div, add_halves]
  exact le_add_of_nonneg_left zero_le_one

/-- In particular, if C has price bounded below then U does not vanish. -/
public theorem U_val_ne_bot (ht : d.SizeEstimates) {H : ColdPrice K} (menu : HeightPrice.Menu H)
    {c : ℝ} (hc : ↑c ≤ H.val d.layout (up ∘ d.C)) :
    H.val d.layout (up ∘ d.U) ≠ ⊥ := by
  intro hu
  have low := markedTensor_bound ht menu 1 le_rfl P.σ.mstar_pos
  rw [one_smul, hu, WithBot.bot_add, le_bot_iff, H.val_eq_bot] at low
  have : up ∘ d.C = 0 := by
    funext x
    simpa [markedTensor] using congrFun low (0, fun _ => x)
  rw [H.val_eq_bot.mpr this, le_bot_iff] at hc
  exact WithBot.coe_ne_bot hc

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

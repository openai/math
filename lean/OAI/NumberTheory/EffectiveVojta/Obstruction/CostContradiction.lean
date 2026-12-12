module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportCosts
import OAI.NumberTheory.EffectiveVojta.Obstruction.CongruenceCostBound
import OAI.NumberTheory.EffectiveVojta.Obstruction.StackBounds
import OAI.NumberTheory.EffectiveVojta.Obstruction.DecoderTest
import OAI.NumberTheory.ABC.Cost.FocusResult
import OAI.NumberTheory.ABC.Cost.Copy
import OAI.NumberTheory.ABC.Cost.FinalNumbers
import OAI.NumberTheory.ABC.Cost.UpperRecovery
import OAI.NumberTheory.ABC.HeightPrice.Close
import OAI.NumberTheory.ABC.ScaleBounds

/-!
# Incompatibility of decoding and height saving

Choose a prime that admits both residue data for the stage and price recovery
on the focus tensor. Activation of the decoder test gives an inequality that
contradicts the bounds on the prices of the stacks and the marked tensor.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Cost OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor NumberField Filter

namespace Stage

variable {P : ProbeParameters} {T : ℕ} {d : Stage P T}

/-- Choose a residue suitable for activation at a prescribed focus tensor. -/
private theorem select_residue (hd : d.Decodable)
    {H : ColdPrice ℚ} (hH : Recovery H) (w : ℝ)
    {X : Type} [Finite X] (L : Layout Plane X) (F : X → 𝓞 ℚ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (r : d.Residue p)
      (red : 𝓞 ℚ →+* ZMod p) (R : UpperPrice (ZMod p)) (b : ℕ),
      R.Recovers w b H red L F ∧
      Nat.card X * Nat.card (Fin P.σ.n → r.B) ^ 2 ≤ b ∧
      Nat.card (TailIdx P.σ.n (Fin P.σ.N) d.D r.B r.V) ≤ b := by
  obtain ⟨e, he⟩ := hd
  let c := P.σ.N * (Nat.card d.D ^ P.σ.n)^2
  obtain ⟨p, ⟨hp, r, hr⟩, recov, hx, hc⟩ :=
    (he.and_eventually ((hH L F w (1 + e * P.σ.n * 2)).and
      ((eventually_ge_atTop (Nat.card X)).and (eventually_ge_atTop c)))).exists
  let red : 𝓞 ℚ →+* ZMod p := (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  obtain ⟨R, hR⟩ := recov red
  have hv : Nat.card r.V ≤ p ^ e := by rwa [Nat.card_eq_fintype_card]
  have hb : Nat.card r.B ≤ p ^ e := by
    rw [Nat.card_eq_fintype_card]
    refine le_trans ?_ hr
    obtain ⟨a⟩ := (inferInstance : Nonempty d.Minus)
    rw [← Matrix.rank_one (R := ZMod p), ← r.proj_minus a]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  refine ⟨p, hp, r, red, R, _, hR, ?_, ?_⟩
  · simpa only [Nat.card_fun, Nat.card_fin, pow_add, pow_one, pow_mul] using
      Nat.mul_le_mul hx (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb P.σ.n) 2)
  · calc
      _ = c * (Nat.card r.B ^ P.σ.n * Nat.card r.V ^ P.σ.n) := by
        simp only [TailIdx, Nat.card_prod, Nat.card_fun, Nat.card_fin, c, pow_two]
        ac_rfl
      _ ≤ p * ((p ^ e)^P.σ.n * (p ^ e)^P.σ.n) :=
        Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left hv _))
      _ = _ := by simp only [pow_add, pow_one, pow_mul, pow_two]

local notation "incl" => Int.castRingHom (𝓞 ℚ)

private lemma cast_comm {X k : Type} [CommRing k] (f : 𝓞 ℚ →+* k) (z : X → ℤ) :
    f ∘ (incl ∘ z) = Int.castRingHom k ∘ z :=
  funext fun x => map_intCast f (z x)

private theorem impossible (ht : d.SizeEstimates) (hd : d.Decodable) : False := by
  obtain ⟨H, menu, pf⟩ := HeightPrice.exists_price ℚ
  have recovery : Recovery H := recovery_of_productFormulaAt H pf

  -- Stack bounds (in particular these prices are finite).
  have lower := d.C_lower H hd
  obtain ⟨u, hu⟩ := WithBot.ne_bot_iff_exists.mp (U_val_ne_bot ht menu lower)
  have upper := d.U_upper H
  rw [← hu, WithBot.coe_le_coe] at upper

  -- Select and prepare to test.
  obtain ⟨p, hp, r, red, R, b, back, focalSize, tailSize⟩ :=
    select_residue hd recovery (max 2 (Flat.width P.σ.scene.sites))
      (focal d.layout P.σ.scene.M P.σ.scene.A P.σ.scene.T P.σ.mstar)
      (focus P.σ.mstar (incl ∘ d.U) (incl ∘ d.C))
  have aspect := r.aspect_multi
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at aspect

  -- Activation would give an inequality at odds with our numbers.
  refine (Final.mismatch P.σ upper aspect).not_ge ?_
  refine activation (L := d.layout) P.σ.mstar_gt_one
    P.σ.scene.A_mem P.σ.scene.M_mem P.σ.scene.T_mem P.σ.scene.bonus
    ⟨_, rfl⟩ d.layout_supp ?_ ?_ ?_ ?_
    back (le_max_right ..) focalSize ?_
  · rw [cast_comm, hu]
  · rw [cast_comm]
    exact lower
  · have := H.width_nonneg _ P.σ.scene.sites_nonempty
    have := P.σ.zeta_pos
    unfold markingCost
    positivity
  · intro m hm hm'
    rw [cast_comm, cast_comm, WithBot.coe_add, ← nsmul_eq_mul, WithBot.coe_nsmul, hu]
    exact markedTensor_bound ht menu m hm hm'
  · rw [cast_comm, cast_comm]
    exact r.test R back.mid (le_max_left ..) tailSize

end Stage

/-- Incompatibility of transport and saving. -/
public theorem eventually_undecodable : EventuallyUndecodable := by
  intro P u v
  filter_upwards [eventually_sizeEstimates P u v] with T ht d hr hc hD
  exact Stage.impossible (ht d hr hc hD)

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

module

public import OAI.NumberTheory.ABC.Cost.StackBoundInterface
public import OAI.NumberTheory.ABC.Cost.MarkedSpec
public import OAI.NumberTheory.ABC.Cost.RestoreSpec
import OAI.NumberTheory.ABC.Cost.FinalSelect
import OAI.NumberTheory.ABC.Cost.FinalNumbers
import OAI.NumberTheory.ABC.Cost.Copy
import OAI.NumberTheory.ABC.Cost.LogCard
import OAI.NumberTheory.ABC.ScaleBounds
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-!
# Assembly of the price argument

Combine the pieces by their interfaces. `ABC.Cost.Main` supplies
the inputs.

A target label satisfying `LooseProbeData.Wins` forces a price jump.
Indeed, for a smaller increment we can apply `MarkedBound`, choose a
residue that permits both decoding and recovery for the matching tensor,
and derive a numerical contradiction from the activation inequality.

Effective abc uses the jump at one target. For classical abc all labels
satisfy the winning conditions, and a pigeonhole estimate gives a label
with a small increment.
-/

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (log)

private lemma aspect {σ : Scale} {K : Type} [Field K] [NumberField K] {d : Data K σ}
    {p : ℕ} [Fact p.Prime] (r : d.Residue p) :
    log (Nat.card (Fin σ.n → r.V)) ≤
      σ.n * σ.S ^ 5 + log (Nat.card (Fin σ.n → r.B)) := by
  rw [log_nat_card_fun, log_nat_card_fun, Nat.card_fin, ← mul_add,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact mul_le_mul_of_nonneg_left r.aspect (by positivity)

/-- Price jump at one target, after a nonempty list of cheap labels
(the cheapness needed here is just the separation condition in `Wins`,
relative to the target's height). We ask for decoding at all labels, as
will hold in the d=2 application. -/
@[expose] public def PriceJump : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale}
    (d : Data K σ) (H : ColdPrice K) (_menu : HeightPrice.Menu H) (_recover : Recovery H)
    (i : Fin σ.N) (_ipos : 1 ≤ i.val) (_wins : d.Wins i)
    (_tall : d.Tall (threshold σ)) (_dec : d.Decodable),
    H.real d.layout (algebraMap _ K ∘ d.U i.val) + 1 / σ.mstar <
      H.real d.layout (algebraMap _ K ∘ d.U (i.val + 1))

public theorem price_jump_of (stack : BoundSpec) (marked : MarkedBound)
    (test : TestSpec) (activate : Activation) :
    PriceJump := by
  intro K _ _ σ d H menu recover i ipos wins tall decodes
  by_contra! low
  have fee := marked d H i tall menu wins low
  obtain ⟨hU, hC⟩ := stack d H decodes
  specialize hU i.val ipos
  specialize hC i

  -- Choose a good residue and test there.
  obtain ⟨p, hp, r, R, b, back, focalSize, tailSize⟩ :=
    d.select_residue decodes recover (max 2 (Flat.width σ.scene.sites))
      (focal d.layout σ.scene.M σ.scene.A σ.scene.T σ.mstar)
      (focus σ.mstar (d.U i.val) (d.C i))
  have testOK := test d r R back.mid (le_max_left ..) tailSize i

  -- Apply activation. Its inequality contradicts the numbers.
  refine (Final.mismatch σ hU.upper (aspect r)).not_ge ?_
  refine activate σ.mstar_gt_one σ.scene.A_mem σ.scene.M_mem σ.scene.T_mem σ.scene.bonus
    ⟨d.baseLayout, rfl⟩ d.layout_supp (H.val_eq_real _ hU.ne) ?_ ?_ fee
    back (le_max_right ..) focalSize testOK
  · rw [H.val_eq_real _ hC.ne]
    exact WithBot.coe_le_coe.mpr hC.lower
  · have := H.width_nonneg _ σ.scene.sites_nonempty
    have := σ.zeta_pos
    unfold markingCost
    positivity

public theorem noTransport_of
    (prices : ∀ K : Type, ∀ [Field K] [NumberField K],
      ∃ H : ColdPrice K, HeightPrice.Menu H ∧ Recovery H)
    (stack : BoundSpec) (jump : PriceJump) :
    NoTransport := by
  intro σ
  refine ⟨threshold σ, ?_⟩
  intro K _ _ d wins tall decodes
  obtain ⟨H, menu, recover⟩ := prices K
  obtain ⟨hU, _⟩ := stack d H decodes
  obtain ⟨i, ipos, step⟩ := small_step (σ := σ)
    (fun j => H.real d.layout (algebraMap _ K ∘ d.U j)) (by
      linear_combination (hU _ σ.N_pos).upper + (hU 1 zero_lt_one).lower)
  refine (jump d H menu recover i ipos (wins i) tall decodes).not_ge (step.trans ?_)
  have hm : (0 : ℝ) < σ.mstar := Nat.cast_pos.mpr σ.mstar_pos
  gcongr
  exact le_mul_of_one_le_left hm.le (by norm_num)

end OAI.NumberTheory.ABC.Cost

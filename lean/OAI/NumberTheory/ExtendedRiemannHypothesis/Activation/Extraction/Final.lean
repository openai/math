module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Statement
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Law
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Amplify
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Residue
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Join
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-!
# Extraction

* Residue pressure decreases; the lows are recovered there.
* Catalyst price lower bound via coverage after a *different*
  reduction to a large auxiliary characteristic.
* Cancel the catalyst price and take limits. This recovers one exact
  copy, still in characteristic zero.
* Large-scale box choice gives the final error uniformly.
* Accumulate copies.
-/

open OAI.NumberTheory.Transcendence.Tensor NumberField Filter Real
open scoped Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

private lemma bar_error {f g : ℝ → ℝ} {a b c : ℝ}
    (hf : Tendsto f barFilter (𝓝 a))
    (hg : Tendsto g barFilter (𝓝 b))
    (h : ∀ t : ℝ, 0 < t → f t ≤ g t + c / t) : a ≤ b := by
  have h0 : Tendsto (fun t => c / t) barFilter (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.mono_left barFilter_le)
  simpa using le_of_tendsto_of_tendsto hf (hg.add h0)
    (barFilter_pos.mono h)

variable {A L : Type} [Field A]
variable [Mask.Law]

private lemma lows_le [Sensors.Law] [Finite L] [Nonempty L]
    {K : Type} [Field K] [NumberField K]
    {Q : DigitPrime K} {P : Pricing (𝓞 K) A} {J : ColdPrice (ZMod Q.q)}
    (h : IsReduction P Q.res J) (V : View Plane L)
    {ι : Type} [Fintype ι] (lows : ι → Low Q L) (S : Sensors (𝓞 K) L)
    (hc : ∀ i, S.Covers (lows i).x Q.q (lows i).v) :
    J.center (V.withLows lows) ≤ S.bar V P := by
  let P' := J.pricing.comp Q.res
  calc
    _ ≤ S.bar (V.withLows lows) P' := by
      refine ge_of_tendsto (Sensors.Law.tendsto ..) ?_
      exact barFilter_pos.mono fun _ ht => P'.center_le_maskPrice ht _ S.neg _
    _ ≤ S.bar V P' + ∑ _i : ι, 0 := by
      apply View.price_join_le_add (fun W => S.bar W P')
      intro W _ i
      have hr : Reach Q.q (lows i).v S.masks S.z (lows i).x := by
        filter_upwards [hc i] with s hs
        obtain ⟨n, t, ⟨k, hk, rfl⟩, ht⟩ := hs
        refine ⟨n, k, hk, fun p hp => ?_⟩
        simpa [Sensors.masks, hp] using ht
      obtain ⟨c, hc⟩ := Reach.copy hr (lows i).v_pos Q.res J S.neg W
      rw [add_zero]
      exact bar_error (Sensors.Law.tendsto ..) (Sensors.Law.tendsto ..) hc
    _ ≤ S.bar V P := by
      rw [Finset.sum_const_zero, add_zero]
      exact le_of_tendsto_of_tendsto (Sensors.Law.tendsto ..) (Sensors.Law.tendsto ..)
        (barFilter_pos.mono fun _ ht => h.maskPrice ht V S.neg _)

namespace Lane

variable {R : Type} [CommRing R] {P : Pricing R A} (r : Lane R L)
    {q : ℕ} [Fact q.Prime] {ρ : R →+* ZMod q} {J : ColdPrice (ZMod q)}
    (h : IsReduction P ρ J) (hz : Function.Injective (fun z : r.b.Z => ρ z))
    (hs : r.s = finalSite)
    (hc : r.S.CoversSmall (fun l => (r.w l : R)) q (1 / 100) r.d)

include h hz hs hc

private lemma catalyst_lower :
    ∃ c : ℝ, ∀ t : ℝ, 0 < t →
      ‖r.s‖ * log r.b.Z.card ≤ r.catalystPrice P t + c / t := by
  let z : r.b.Z → R := Subtype.val
  have hr : Reach q (1 / 100) r.catalyst (fun _ => z) z := by
    filter_upwards [hc] with s hc
    obtain ⟨n, u, ⟨k, hk, rfl⟩, hm, hw⟩ := hc
    refine ⟨n, ⟨k, hk, hm⟩, rfl, fun p hp => ?_⟩
    rw [catalyst, Tent.catalyst, Mask.profile_cap]
    simpa [hs, finalSite, real_inner_smul_left, hp] using hw
  obtain ⟨c, he⟩ := Reach.copy hr (by norm_num) ρ J r.catalyst_neg ⊥
  refine ⟨c, fun t ht => ?_⟩
  let P' := J.pricing.comp ρ
  calc
    _ = P'.price.center (⊥ ⊔ View.copy finalSite (ρ ∘ z)) := by
      rw [hs, bot_sup_eq, View.copy_injective _ (ρ ∘ z) hz, Price.center_atom]
      simp
    _ ≤ _ := ((P'.center_le_maskPrice ht _ r.catalyst_neg _).trans (he t ht)).trans
      (add_le_add_left (h.maskPrice ht _ r.catalyst_neg _) _)

private lemma copy_le [Sensors.Law] [Finite L] [Nonempty L]
    (hp : ∀ x, P.v x ≤ 1) (hi : Function.Injective P.map)
    (V : View Plane L) (δ : ℝ)
    (hC : log r.b.C.card ≤ r.b.B * δ)
    (hZ : log r.b.Z'.card ≤ log r.b.Z.card + δ) :
    r.S.bar (V ⊔ View.copy r.s r.w) P ≤
      r.S.bar V P + (2 * |r.d| + 2 * ‖r.s‖) * δ := by
  obtain ⟨c, he⟩ := r.catalyst_lower h hz hs hc
  refine bar_error (c := c) (Sensors.Law.tendsto ..)
    ((Sensors.Law.tendsto ..).add_const _) ?_
  intro t ht
  -- Cancel the per-copy catalyst cost.
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < r.b.B by exact_mod_cast r.b.pos)
  linear_combination
    amplify r P V hp hi ht +
    (2 * |r.d| + ‖r.s‖) * hC +
    (r.b.B : ℝ) * ‖r.s‖ * hZ +
    (r.b.B : ℝ) * he t ht

end Lane

/-- Extraction theorem. -/
public theorem law [Sensors.Law] : Law := by
  constructor
  intro K _ _ w d ε hw _ hε
  let C := 2 * |d| + 2 * ‖finalSite‖
  have hs : 0 < ‖finalSite‖ := by norm_num [finalSite, norm_smul]
  have hC : 0 < C := by dsimp [C]; positivity
  filter_upwards [exists_box K w hw (ε / C) (by positivity)] with m hm
  obtain ⟨b, hb, hz, hlogC, hlogZ⟩ := hm
  intro A' _ H i Q J hQ p hp ρ J' hρ hm E ι _ _ _ n V lows z S hlows hc hw
  have hz' := hz p hp.out.pos hm ρ
  let r (j : Fin n) : Lane (𝓞 K) E :=
    ⟨S, b, (fun e => ⟨z j e, hb _ (hw j e)⟩), finalSite, d⟩
  let u (j : Fin n) := View.copy finalSite (r j).w

  have hj : View.copy finalSite (fun e j => z j e) = View.join u := by
    ext
    simp [u, r, funext_iff]
    exact forall_comm
  rw [View.withFinal, View.withLows_sup, hj]
  refine (lows_le hQ (V ⊔ View.join u) lows S hlows).trans ?_
  rw [show (n : ℝ) * ε = ∑ _ : Fin n, ε from by simp]
  apply View.price_join_le_add (fun W => S.bar W (H.global i))
  intro W _ j
  rw [← mul_div_cancel₀ ε hC.ne']
  exact (r j).copy_le hρ hz' rfl (hc j) trivAV_le_one
    (i.injective.comp (IsFractionRing.injective (𝓞 K) K)) W _ hlogC hlogZ

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

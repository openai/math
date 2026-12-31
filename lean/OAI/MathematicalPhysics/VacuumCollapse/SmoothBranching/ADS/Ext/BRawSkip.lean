module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory

/-!
# Skipping a WKB step

For comparing results of assemblies where a packet is added, say where
its seed vanishes or is very expensive. We say a step *admits skipping*
if we can use it in the propagation of the effective correction estimates,
comparing against just leaving the step out on one side. Thus in particular
we can re-use layer witnesses without knowing anything about the algorithm
that obtained them.

This uses the same reasoning as propagation through a step (see
`RawTheory`), where on one side the step is trivial; importantly no
regularity is required of its operands.

API contract: `SkipTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Raw

namespace Raw.Step

variable [Zoom] {i : Type}

/-- Step inversion hypothesis for comparing against no step.
Only one vacuum hypothesis, not two as in `Inverts`. -/
def InvertsSkip (s : Step i) (Λ : KC) (U : Set K4) (e cost : ℝ) : Prop :=
  ∀ ⦃g Y B t⦄, s.vac g Y B → t ≤ e → (∃ b, Above U b Y) →
    Above U t (B - lin Λ g Y) → Above U (t - cost) Y

/-- Hypotheses for propagating `Lip` when skipping a step. -/
structure LipSkip (s : Step i) (Λ : KC) (U : Set K4) (e gain cost : ℝ) : Prop where
  lt : cost < gain
  inverts : s.InvertsSkip Λ U e cost
  bound : ∀ ⦃g Y B⦄, s.vac g Y B → ∃ b, Above U b Y
  taylor : ∀ ⦃g Y B p⦄, s.vac g Y B → Above U p Y → ∀ t,
    PriceOn U (min e (p + gain)) ((E Λ (g + freeze Y t) - E Λ g) - L Λ g (freeze Y t))

/-- Propagation hypothesis for optics when skipping. -/
def LightSkip (s : Step i) (U : Set K4) (Ω : Set (K4 × K4)) (Q : MF → OH)
    (e gain : ℝ) : Prop :=
  ∀ ⦃g Y B J H p⦄, s.vac g Y B → s.opt g Y J H → p + gain ≤ e → Above U p Y →
    ∀ Z : OH, (∀ t, PriceOn Ω (p + gain) ((freeze J t - Q (g + freeze Y t)) - Z)) →
      PriceOn Ω (p + gain) ((H - Q g) - Z)

end Raw.Step

class SkipTheory : Prop where
  lip_more_skip : ∀ [Zoom] {i} [Finite i] {s : Step i} {prev r Λ U e gain cost},
    s.LipSkip Λ U e gain cost →
    (∀ t, Layer.Lip (prev t) r Λ U e gain) →
    Layer.Lip (more s prev) r Λ U e gain
  light_more_skip : ∀ [Zoom] {i} [Finite i] {s : Step i} {prev r Λ U Ω Q e gain cost},
    s.LightSkip U Ω Q e gain →
    (∀ t, Layer.Light (prev t) r U Ω Q e gain) →
    s.LipSkip Λ U e gain cost →
    (∀ t, Layer.Lip (prev t) r Λ U e gain) →
    Layer.Light (more s prev) r U Ω Q e gain
  price_Y_skip : ∀ [Zoom] {i} [Finite i] {s : Step i} {prev} {r : Layer}
    {Λ U e gain cost} {g F H Y A J g' F' H' p},
    Pass s prev g F H Y A J → r g' F' H' →
    s.LipSkip Λ U e gain cost →
    (∀ t, Layer.Lip (prev t) r Λ U e gain) →
    PriceOn U p (g - g') →
    Above U (min e (p + gain) - cost) Y

namespace Raw

export SkipTheory (lip_more_skip light_more_skip)

namespace Pass
export SkipTheory (price_Y_skip)
end Pass

variable [Zoom] {i : Type} {s : Step i} {Λ : KC} {U : Set K4}
  {Ω : Set (K4 × K4)} {Q : MF → OH} {e d e' d' c : ℝ}

theorem Layer.Lip.symm {r r' : Layer} (h : Lip r r' Λ U e d) : Lip r' r Λ U e d :=
  fun _ _ _ _ _ _ _ h₁ h₂ hg => (h h₂ h₁ hg.sub_symm).sub_symm

theorem Layer.Light.symm {r r' : Layer} (h : Light r r' U Ω Q e d) : Light r' r U Ω Q e d :=
  fun _ _ _ _ _ _ _ h₁ h₂ hg => (h h₂ h₁ hg.sub_symm).sub_symm

theorem Step.LipSkip.weaken (h : LipSkip s Λ U e d c)
    (he : e' ≤ e) (hd : d' ≤ d) (hc : c < d') : LipSkip s Λ U e' d' c where
  lt := hc
  inverts _ _ _ _ hv ht := h.inverts hv (ht.trans he)
  bound := h.bound
  taylor _ _ _ _ hv hy t := (h.taylor hv hy t).mono (by gcongr)

theorem Step.LightSkip.weaken (h : LightSkip s U Ω Q e d)
    (he : e' ≤ e) (hd : d' ≤ d) : LightSkip s U Ω Q e' d' := by
  intro g Y B J H p hv ho hp hy Z hZ
  have hl : p + d' - d ≤ p := by linarith only [hd]
  have hle : p + d' - d + d ≤ e := (sub_add_cancel ..).trans_le (hp.trans he)
  have h₁ := h hv ho hle (hy.mono hl) Z
  rw [sub_add_cancel] at h₁
  exact h₁ hZ

theorem Ops.invertsSkip_of_claim {u : Ops (Clock i)} {z : Zone (Clock i)}
    {w : ℝ → MP i → Prop} {seed : MP i}
    (h : u.ContractsOn z Λ U c d w)
    (hs : Above U e seed)
    (hc : ∀ ⦃g Y F⦄, s.vac g Y F → u.Claim z e seed g Y F) :
    s.InvertsSkip Λ U e c := by
  intro g Y F t hv ht hb hl
  have v := hc hv
  apply h.estimate v.gw v.saneY v.saneF hb _ hl
  rw [← show Y - (seed + u.C Y - u.T F) + seed = Y - (u.C Y - u.T F) by abel]
  exact ((priceOn_of_price v.price).add hs).mono ht

theorem Step.lipSkip_of_small [RawTheory] {width : K4 → ℝ} (hpos : 0 < d) (hc : c < d)
    (hd : ∀ x ∈ U, disc (width x) x ⊆ U ∧ Price (-width x) Λ)
    (h : s.Small U width d) (hi : s.InvertsSkip Λ U e c) :
    s.LipSkip Λ U e d c where
  lt := hc
  inverts := hi
  bound _ _ _ hv := ⟨d, h.price hv⟩
  taylor g Y _ p hv hp t x hx := by
    obtain ⟨hg, hy⟩ := h hv x hx
    obtain ⟨hU, hΛ⟩ := hd x hx
    have hh := RawTheory.E_sub_sub (p := p) (Y' := 0) hg hg hΛ
      (hy t).1 ((RawTheory.of_const (w := width x) (A := K4) (0 : KM)).hol x)
      (hy t).2.2 PriceOn.zero (by linarith only [hg.nonneg, hpos])
      (by rw [sub_self]; exact .zero)
      (by rw [sub_zero]; exact (hp.freeze t).subset hU)
    rw [add_zero, sub_self, sub_zero, sub_zero] at hh
    exact hh.mono ((min_le_right ..).trans (by linarith only []))

end Raw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

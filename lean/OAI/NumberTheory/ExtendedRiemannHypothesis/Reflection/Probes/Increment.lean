module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Implementation
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Forced
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Integrable
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Read
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.PathPressure
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Envelope
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Radial

/-!
# Cost increment for one probe

Consider any implementation `M` after adding a probe. On a world
realizing the old probes to sufficient precision, we can pass to a
future already reaching (some forced bound on) the signal of the new
probe. So adding `M` there costs at most the integral of the deficit
between that bound and the probe. The margin of `M` takes care of all
precision errors.

Hence the rate for `M` is bounded by that integral plus the rate for
some implementation of (just) the old probes.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory

variable {q : ℕ} {E : Type}

/-- Any finite batch has arbitrarily good implementations. -/
private theorem exists_based {X : Batch q E} (hX : X.Finite)
    (T : View Plane E) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : Type, ∃ _ : Finite α, ∃ m : α → Mask, ∃ y : α → E → ZMod q,
      Implements X m y ∧ Based T X (T.maskBose m y) ε := by
  have : Finite X := hX
  choose m lo hi using fun i : X ↦ exists_mask i.1.2 hε
  let y := fun i : X ↦ i.1.1
  refine ⟨_, inferInstance, m, y, fun i ↦ ⟨_, i.2, hi i⟩, le_rfl, fun z hz ↦
    Reach.genuine (T.read_maskBose m y ⟨z, hz⟩) hε.le ?_⟩
  exact fun P ↦ sub_le_iff_le_add.mp (lo ⟨z, hz⟩ P)

variable [Fact q.Prime] [Finite E] [Mask.Law]
variable {T : View Plane E} {X : Batch q E} {x : E → ZMod q} {f : PL} {g : Plane → ℝ}

/-- Estimate within a world reaching the old probes, as well as depth
`g` for the signal of the new probe, to within less than the margin
`δ` of this mask implementation. -/
private theorem normPress_bound (J : ColdPrice (ZMod q)) {t : ℝ} (ht : 0 < t)
    {I α : Type} [Finite I] [Finite α]
    {V : Bose (ZMod q) E I} {m : α → Mask} {y : α → E → ZMod q}
    {δ ε : ℝ} (h : ε < δ)
    (hf : IsProbe f) (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hV : Based T X V ε)
    (hx : Reach V (Signal.C x) g ε)
    (hm : ∀ i, ∃ v : PL, (y i, v) ∈ insert (x, f) X ∧ ∀ P, (m i).profile P ≤ v P - δ) :
    V.normPress J.pricing t m (fun i ↦ Signal.C (y i)) ≤
      V.press J.pricing t + (↑(∫ P, max (f P - g P) 0 ∂radial) : EReal) := by
  let b (P : Plane) := max (f P - g P) 0
  have hb : Integrable b radial := hf.integrable_deficit hg hg0
  have hb0 (P) : 0 ≤ b P := le_max_right ..
  have hb' : Integrable b (bose t) := hb.mono_measure (bose_le_radial t)
  have hi : ∑ _ : Unit, ∫ P, b P ∂bose t ≤ ∫ P, b P ∂radial := by
    simpa using integral_mono_measure (bose_le_radial t) (.of_forall hb0) hb
  apply le_trans _ (add_le_add_right (EReal.coe_le_coe hi) _)
  -- Charge all masks for free or against the same signal `x` and
  -- same budget `b`, to avoid paying separately for repeated probes.
  refine V.normPress_le_base_budget J.pricing ht _ m _ (fun _ : Unit ↦ Signal.C x)
    (fun _ ↦ hb') (fun _ ↦ hb0) ?_
  intro i
  obtain ⟨v, hv, hlow⟩ := hm i
  rcases Set.mem_insert_iff.mp hv with heq | hvX
  · obtain ⟨hy, hvf⟩ := Prod.mk.inj heq
    subst f
    obtain ⟨u, hr, hu⟩ := hx.read v
    have hpay (P) : (m i).profile P < u P + b P := by
      have hbP : v P - b P ≤ min (g P) (v P) :=
        le_min (sub_le_comm.mpr (le_max_left ..)) (sub_le_self _ (hb0 P))
      linarith only [hbP, hlow P, hu P, h]
    rw [hy]
    refine ⟨u, hr, ?_, Or.inr ⟨(), rfl, fun P ↦ (hpay P).le⟩⟩
    simpa [b, hf.zero, hg0] using hpay 0
  · obtain ⟨u, hr, hu⟩ := (hV.reach _ hvX).read v
    change ∀ P, min (v P) (v P) ≤ _ at hu
    simp only [min_self] at hu
    have hfree (P) : (m i).profile P < u P := by linarith only [hu P, hlow P, h]
    exact ⟨u, hr, hfree 0, .inl fun P ↦ (hfree P).le⟩

/-- Upper bounds on rates propagate upon inserting a probe. -/
public theorem insert_bound [Nonempty E] {J : ColdPrice (ZMod q)} (hX : Good X)
    (hf : IsProbe f) (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P)
    (hx : Forced T X x g)
    {c : ℝ} (hc : c ∈ upperBounds (rates J T X)) :
    c + ∫ P, max (f P - g P) 0 ∂radial ∈ upperBounds (rates J T (insert (x, f) X)) := by
  let d := ∫ P, max (f P - g P) 0 ∂radial
  rintro _ ⟨t, ht, α, _, m, y, hm, rfl⟩
  obtain ⟨δ, hδ, hmargin⟩ := hm.margin
  obtain ⟨ε, hε, hforce⟩ := hx _ (half_pos hδ)
  -- Realize old probes at sufficient precision.
  obtain ⟨β, _, n, z, hn, hW⟩ := exists_based hX.finite T (lt_min hε (half_pos hδ))
  let W := T.maskBose n z
  obtain ⟨I, V, e, he, hr⟩ := hforce W (hW.relax (min_le_left ..))
  have hV := (hW.future he).relax (min_le_right ..)
  have : Finite I := he.finite
  -- Estimate in V, hence in W (free extension).
  have hw : W.normPress J.pricing t m (fun i ↦ Signal.C (y i)) ≤ W.press J.pricing t + ↑d := by
    rw [← zero_add (d : EReal), ← EReal.coe_zero]
    apply he.normPress_le ht
    simp only [Signal.rename_C]
    exact normPress_bound J ht (half_lt_self hδ) hf hg hg0 hV hr hmargin
  -- Canceling dummy terms gives the price bound.
  have hp : J.pricing.maskPrice t T m y ≤ J.pricing.maskPrice t T n z + d := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add,
      Pricing.coe_maskPrice _ ht T (hm.neg (hX.insert _ hf)),
      Pricing.coe_maskPrice _ ht T (hn.neg hX)]
    apply Bose.normPress_compare _ _ ht
    simpa only [Signal.rename_C, map_one] using hw
  change _ ≤ c + d
  linarith only [hp, hc (rate_mem J T ht hn)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

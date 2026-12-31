module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalSignal
public import OAI.MathematicalPhysics.VacuumCollapse.VIPhysicalArrivals
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalEmission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath

/-!
# Cofinality of signals from emitters

No compact cut can receive signals arbitrarily late on the emitter:
diamond compactness would give an endpoint. As in `Tip.Ends`, use the
finite affine lifetime and the curvature blowup to exclude boundary
and interior endpoints respectively.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Attachment.Signal

set_option autoImplicit false
public section

open SmoothBranching

open Set Filter Topology SmoothBranching.Lor

variable {M N : Mfd 4} {g : Lor M} {R : Set M} {a : Attachment M N}
variable [PathTheory]

lemma hidden [PushAPI] (s : a.Signal g R)
    {t : Bool → ℝ} {γ : Bool → ℝ → Tangent M}
    (h : Emission g R t γ) (hb : ∃ K : ℝ, ∀ x ∈ a.visible, |g.kretsch x| ≤ K)
    (d : Bool) :
    ∀ᶠ u in 𝓝[<] (0 : ℝ), (γ d u).base ∈ a.black R := by
  obtain ⟨K, hK⟩ := hb
  have he := h.emits d
  have tail : ∀ᶠ u in 𝓝[<] (0 : ℝ), u ∈ Ioo (t d) 0 := Ioo_mem_nhdsLT he.neg
  obtain ⟨v, hv, hv'⟩ := ((he.k K).and_eventually tail).exists
  filter_upwards [tail, Ioo_mem_nhdsLT hv'.2] with _ hu huv
  exact ⟨he.mem _ hu, fun vis => hv.not_ge (hK _ (s.past_visible
    ((he.geo.causalOn he.causal).causal_of_le he.mem huv.1.le (ordConnected_Ioo.out hv' hu)) vis))⟩

variable [LimitAPI] [GeoAPI] [KAPI] [ArrivalsAPI]

private lemma escape (s : a.Signal g R) (hs : a.Sound)
    {massive t γ} (he : a.g.IsEmitter a.P false massive t γ)
    {K : Set N} (hk : IsCompact K) (hd : K ⊆ a.D) :
    ∀ᶠ u in 𝓝[<] (0 : ℝ), (γ u).base ∉ K := by
  have miss {x} (hx : x ∈ a.P) (ht : Tendsto (fun u => (γ u).base) (𝓝[<] 0) (𝓝 x)) : False := by
    obtain ⟨b, hb⟩ := exists_gt |a.g.kretsch x|
    obtain ⟨_, hb', hb''⟩ := ((he.k b).and_eventually
      (((s.regular.kretsch_continuousAt hx).abs.tendsto.comp ht).eventually (gt_mem_nhds hb))).exists
    exact lt_asymm hb' hb''
  obtain ⟨v, hv⟩ : (Ioo t 0).Nonempty := nonempty_Ioo.mpr he.neg
  have tail : ∀ᶠ u in 𝓝[<] (0 : ℝ), u ∈ Ioo t 0 := Ioo_mem_nhdsLT he.neg
  have lives := s.regular.lives_zero (he.mem _ hv)
  have oc := a.g.life_ordConnected a.P (γ v)
  have ne : (a.g.life a.P (γ v)).Nonempty := ⟨0, lives⟩
  have shift : Tendsto (· - v) (𝓝[<] (0 : ℝ)) (𝓝 (0 - v)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const v)
  have eq : a.g.pos a.P (γ v) ∘ (· - v) =ᶠ[𝓝[<] (0 : ℝ)] fun u => (γ u).base :=
    tail.mono fun _ hu => congrArg Tangent.base (he.geo.flow_sub s.regular he.mem
      (ordConnected_Ioo.uIcc_subset hv hu))
  have hb : 0 ≤ 0 - v := sub_nonneg.mpr hv.2.le
  have not_lives (h : a.g.Lives a.P (γ v) (0 - v)) : False :=
    miss h.pos_mem (((h.continuousAt_path s.regular).tendsto.comp shift).congr' eq)
  have shift' : Tendsto (· - v) (𝓝[<] (0 : ℝ)) (upperEnd (a.g.life a.P (γ v))) := by
    intro U hU
    obtain ⟨r, hr, hU⟩ := (eventually_upperEnd ne (P := fun r => r ∈ U)).mp hU
    have hr' : r < 0 - v := lt_of_not_ge fun h => not_lives (oc.out lives hr ⟨hb, h⟩)
    exact (tail.and (shift.eventually (lt_mem_nhds hr'))).mono fun _ h =>
      hU _ (he.geo.lives he.mem (ordConnected_Ioo.uIcc_subset hv h.1)) (le_of_lt h.2)
  suffices h : ∀ᶠ u in upperEnd (a.g.life a.P (γ v)), a.g.pos a.P (γ v) u ∉ K from
    ((shift'.eventually h).and eq).mono fun _ hz => (congrArg (· ∉ K) hz.2).mp hz.1
  have ca := s.regular.causalOn_pos (he.causal _ hv)
  rw [s.same.causalOn] at ca
  by_contra! hf
  obtain ⟨x, hx, ht⟩ := s.gh.strong.tendsto_upper ca oc (mapsTo_pos.mono_right s.subset) hk hd hf
  exact not_lives ((ArrivalsAPI.arrivals hs _ (he.mem _ hv) (he.causal _ hv) _
    ⟨hd hx, fun hx => miss hx ((ht.comp shift').congr' eq)⟩ ht).2.1 hb)

lemma approach (s : a.Signal g R) (hs : a.Sound)
    {massive t γ} (he : a.g.IsEmitter a.P false massive t γ) (K) (hd : K ⊆ a.dom)
    (hk : IsCompact K) :
    ∀ᶠ u in 𝓝[<] (0 : ℝ), ∀ p ∈ K, ∀ r, a.first (a.map (γ u).base) p.2 r → p.1 < r := by
  obtain ⟨v, hv⟩ : (Ioo t 0).Nonempty := nonempty_Ioo.mpr he.neg
  have ca := he.geo.causalOn he.causal
  rw [s.same.causalOn] at ca
  have hdia := s.gh.diamond isCompact_singleton
    (singleton_subset_iff.mpr (s.subset (he.mem _ hv)))
    (hk.image_of_continuousOn (fun _ hp => (s.frame.continuousAt (hd hp)).continuousWithinAt))
    (image_subset_iff.mpr fun _ hp => (s.frame.mem (hd hp)).1)
  filter_upwards [s.escape hs he hdia (inter_subset_left.trans future_subset),
    Ioo_mem_nhdsLT hv.2] with _ miss hu p hp r hf
  have hu' := Ioo_subset_Ioo_left hv.1.le hu
  refine lt_of_not_ge fun le => miss ⟨⟨_, rfl,
    (ca.causal_of_le he.mem hu.1.le (ordConnected_Ioo.out hv hu')).mono s.subset⟩,
    _, mem_image_of_mem _ hp,
    ((s.map_sends (he.mem _ hu') hf.1.1).mp hf.1).trans ?_⟩
  exact s.frame.causal s.collar le (hd hp)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Attachment.Signal

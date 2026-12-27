module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ChargeBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.RSMirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.LipMix

/-!
# Transplanting nice fields across patch identifications

For the surface locality proofs we often alter a field on a compact
subpatch, and match the alteration to that on another surface.
Here: germ correspondence (`Rel`), local cutoffs, transplantation of
supported fields and extension of germs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate


namespace W

section
variable {S : Type} [TopologicalSpace S] [Surface S]
variable {T : Type} [TopologicalSpace T] [Surface T]

/-- Germ correspondence of two fields on a set. -/
structure Rel (p : Patch S T) (K : Set S) {X : Type*} (f : S → X) (g : T → X) : Prop where
  source : K ⊆ p.source
  germ : ∀ x ∈ K, f =ᶠ[𝓝 x] g ∘ p

namespace Rel
variable {X Y Z : Type*} {p : Patch S T} {K : Set S} {f : S → X} {g : T → X}

lemma refl (K : Set S) (f : S → X) : Rel (Patch.refl S) K f f :=
  ⟨subset_univ _,fun _ _ => .rfl⟩

lemma symm (h : Rel p K f g) : Rel p.symm (p '' K) g f := by
  refine ⟨image_subset_iff.mpr (fun _ hx => p.map_source (h.source hx)), ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [← p.map_nhds_eq (h.source hx), Filter.EventuallyEq, Filter.eventually_map]
  filter_upwards [p.source_mem_nhds (h.source hx), h.germ x hx] with z hz e
  rw [Function.comp_apply,p.left_inv hz,e]
  rfl

lemma mono (h : Rel p K f g) {J} (hJ : J ⊆ K) : Rel p J f g :=
  ⟨hJ.trans h.source, fun _ hx => h.germ _ (hJ hx)⟩

lemma trans {U : Type} [TopologicalSpace U] [Surface U]
    {q : Patch T U} {F : U → X}
    (h : Rel p K f g) (h' : Rel q (p '' K) g F) :
    Rel (p.trans q) K f F :=
  ⟨fun _ hx => ⟨h.source hx,h'.source (mem_image_of_mem _ hx)⟩,
    fun _ hx => (h.germ _ hx).trans ((p.continuousAt (h.source hx)).eventually
      (h'.germ _ (mem_image_of_mem _ hx)))⟩

lemma post (h : Rel p K f g) (m : X → Y) : Rel p K (m ∘ f) (m ∘ g) :=
  ⟨h.source,fun _ hx => (h.germ _ hx).mono fun _ e => congrArg m e⟩

lemma post₂ {f' : S → Y} {g' : T → Y} (h : Rel p K f g) (h' : Rel p K f' g')
    (m : X → Y → Z) :
    Rel p K (fun z => m (f z) (f' z)) (fun z => m (g z) (g' z)) :=
  ⟨h.source, fun _ hx => ((h.germ _ hx).and (h'.germ _ hx)).mono fun _ e =>
    congrArg₂ m e.1 e.2⟩

lemma mirror (h : Rel p K f g) :
    Rel p.bothMirror (ofMirror ⁻¹' K) (f ∘ ofMirror) (g ∘ ofMirror) :=
  ⟨h.source,h.germ⟩

lemma compact (h : Rel p K f g) (hK : IsCompact K) : IsCompact (p '' K) :=
  hK.image_of_continuousOn (p.continuousOn.mono h.source)

lemma nice [PseudoMetricSpace X] (h : Rel p K f g) {z} (hz : z ∈ K) :
    NiceAt f z ↔ NiceAt g (p z) :=
  (Iff.intro (fun hn => hn.congr (h.germ z hz)) (fun hn => hn.congr (h.germ z hz).symm)).trans
    (p.étAt (h.source hz)).niceAt_comp_iff

variable [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
variable [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
variable [PseudoMetricSpace X]

lemma mass (h : Rel p K f g) (e : Charge X) (hK : MeasurableSet K) :
    e.mass f K = e.mass g (p '' K) :=
  (e.compat p hK h.source h.germ).symm

lemma real (h : Rel p K f g) (e : Charge X) (hK : MeasurableSet K) :
    (e.mass f).real K = (e.mass g).real (p '' K) :=
  congrArg _ (h.mass e hK)

end Rel

variable {X : Type*}
open Classical in
/-- Extend from a patch with a constant background. -/
def send (p : Patch S T) (o : X) (f : S → X) (y : T) : X :=
  if y ∈ p.target then f (p.symm y) else o

lemma send_on (p : Patch S T) (o : X) (f : S → X) {x} (hx : x ∈ p.source) :
    send p o f (p x) = f x := by
  simp [send,p.map_source hx,hx]

lemma rel_send (p : Patch S T) (o : X) (f : S → X) {K} (hK : K ⊆ p.source) :
    Rel p K f (send p o f) :=
  ⟨hK, fun _ hx => (p.open_source.eventually_mem (hK hx)).mono
    fun _ hz => (send_on p o f hz).symm⟩

lemma send_off (p : Patch S T) {K : Set S} {o : X} {f : S → X} (h : ∀ x ∉ K, f x = o)
    (y) (hy : y ∉ p '' K) : send p o f y = o := by
  unfold send
  split_ifs with h'
  · exact h _ (fun he => hy ⟨_,he,p.right_inv h'⟩)
  · rfl

lemma nice_send [PseudoMetricSpace X] [T2Space T]
    (p : Patch S T) {K} (hK : IsCompact K) (hp : K ⊆ p.source)
    {f : S → X} (hf : ∀ x ∈ K, NiceAt f x) {o} (h : ∀ x ∉ K, f x = o) (y) :
    NiceAt (send p o f) y := by
  have he := rel_send p o f hp
  by_cases hy : y ∈ p '' K
  · obtain ⟨x,hx,rfl⟩ := hy
    exact (he.nice hx).mp (hf x hx)
  · exact niceAt_const.congr (((he.compact hK).isClosed.isOpen_compl.eventually_mem hy).mono
      fun _ hz => (send_off p h _ hz).symm)

lemma patch_exists [Nonempty T] (x : S) : ∃ p : Patch S T, x ∈ p.source := by
  obtain ⟨p,hp,rfl⟩ := exists_chart_zero x
  obtain ⟨q,hq,-⟩ := exists_chart_zero (Classical.ofNonempty (α:=T))
  exact ⟨p.symm.trans q,p.map_source hp, by simpa [p.left_inv hp]⟩

lemma patch_exists_compact [Nonempty T] {K : Set ℂ} (hK : IsCompact K) :
    ∃ p : Patch ℂ T, K ⊆ p.source := by
  obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨p,hp,-⟩ := exists_chart_ball (Classical.ofNonempty (α:=T)) r univ_mem
  exact ⟨p,hr.trans hp⟩

end

/-! ## Cutoffs and extensions -/

structure Shade {S : Type} [TopologicalSpace S] [Surface S] (K : Set S) (φ : S → ℝ) : Prop where
  nice : ∀ x, NiceAt φ x
  mem : ∀ x, φ x ∈ Icc (0:ℝ) 1
  one : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, φ y = 1

section
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S]

lemma shade_exists {K u : Set S} (hK : IsCompact K)
    (hu : ∀ x ∈ K, u ∈ 𝓝 x) :
    ∃ φ, Shade K φ ∧ ∀ x ∉ u, φ x = 0 := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · exact ⟨_,⟨fun _ => niceAt_const, fun _ => left_mem_Icc.mpr zero_le_one,
      by simp⟩, fun _ _ => rfl⟩
  obtain ⟨δ,hd,hd'⟩ := hK.exists_cthickening_subset_open isOpen_interior
    (fun _ hx => mem_interior_iff_mem_nhds.mpr (hu _ hx))
  let g x := 2 - 2/δ*infDist x K
  have hg x : NiceAt g x := niceAt_const.sub (niceAt_const.mul
    ((lipschitz_infDist_pt K).lipAt.niceAt))
  refine ⟨_, ⟨fun x => lipschitz_clip.lipAt.comp_nice (hg x),
    fun _ => clip_mem _, ?_⟩, ?_⟩
  · intro x hx
    have hx' : 1 < g x := by simp [g,infDist_zero_of_mem hx]
    filter_upwards [(hg x).continuousAt.eventually (le_mem_nhds hx')] with y hy
    rw [Function.comp_apply,clip,min_eq_left hy,max_eq_right zero_le_one]
  · intro x hx
    have hl : δ ≤ infDist x K := le_of_not_gt fun h =>
      hx (interior_subset (hd' (thickening_subset_cthickening _ _
        ((mem_thickening_iff_infDist_lt hne).mpr h))))
    have h' : g x ≤ 0 := sub_nonpos.mpr
      ((div_mul_cancel₀ 2 hd.ne').symm.le.trans (mul_le_mul_of_nonneg_left hl (by positivity)))
    rw [Function.comp_apply,clip,max_eq_left ((min_le_right ..).trans h')]

end

lemma Shade.const {S : Type} [TopologicalSpace S] [Surface S] (K : Set S) :
    Shade K (fun _ => 1) :=
  ⟨fun _ => niceAt_const, fun _ => right_mem_Icc.mpr zero_le_one,
    fun _ _ => Eventually.of_forall fun _ => rfl⟩

section
variable {S : Type} [TopologicalSpace S] [Surface S]
variable {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T]
variable {X : Type*} [MetricSpace X] [Busemann X]
    (p : Patch S T) {K : Set S}

lemma extend_pair {f f' : S → X} (hK : IsCompact K) (hp : K ⊆ p.source)
    (hf : ∀ x ∈ K, NiceAt f x) (hf' : ∀ x ∈ K, NiceAt f' x)
    (e : EqOn f f' Kᶜ) (o : X) :
    ∃ g g', (∀ y, NiceAt g y) ∧ (∀ y, NiceAt g' y) ∧
      Rel p K f g ∧ Rel p K f' g' ∧ EqOn g g' (p '' K)ᶜ := by
  have hc := hK.image_of_continuousOn (p.continuousOn.mono hp)
  let pull (F : S → X) := F ∘ p.symm
  have rel (F : S → X) : Rel p K F (pull F) :=
    ⟨hp, fun _ hx => (p.open_source.eventually_mem (hp hx)).mono fun _ hz =>
      (congrArg F (p.left_inv hz)).symm⟩
  obtain ⟨L,hL,hk,hl⟩ := exists_compact_between hc
    (p.open_target.inter (isOpen_niceAt.inter isOpen_niceAt))
    (image_subset_iff.mpr fun _ hx => ⟨p.map_source (hp hx),
      ((rel f).nice hx).mp (hf _ hx),
      ((rel f').nice hx).mp (hf' _ hx)⟩)
  obtain ⟨φ,hφ,hoff⟩ := shade_exists hc fun _ hy => mem_interior_iff_mem_nhds.mp (hk hy)
  let G F y := mix (φ y) o (pull F y)
  have off F y (hy : y ∉ L) : G F y = o := by simp [G,hoff _ hy]
  have hg F (hF : ∀ y ∈ L, NiceAt (pull F) y) y : NiceAt (G F) y := by
    by_cases hy : y ∈ L
    · exact (hφ.nice y).mix niceAt_const (hF _ hy)
    · exact niceAt_const.congr ((hL.isClosed.isOpen_compl.eventually_mem hy).mono
        fun _ hz => (off F _ hz).symm)
  have hr F : Rel p K F (G F) := by
    refine ⟨hp,fun x hx => ?_⟩
    filter_upwards [(p.continuousAt (hp hx)).eventually (hφ.one _ (mem_image_of_mem _ hx)),
      (rel F).germ _ hx] with z hz he
    simpa only [Function.comp_apply,G,hz,mix_one] using he
  refine ⟨_,_,hg f (fun _ hy => (hl hy).2.1), hg f' (fun _ hy => (hl hy).2.2),
    hr _,hr _,fun y hy => ?_⟩
  by_cases h : y ∈ L
  · exact congrArg (mix (φ y) o) (e (fun hf => hy ⟨_,hf,p.right_inv (hl h).1⟩))
  · rw [off _ _ h,off _ _ h]

lemma extend_one {f : S → X} (hK : IsCompact K) (hp : K ⊆ p.source)
    (hf : ∀ x ∈ K, NiceAt f x) (o : X) :
    ∃ g, (∀ y, NiceAt g y) ∧ Rel p K f g := by
  obtain ⟨_,_,hg,-,hr,-⟩ := extend_pair p hK hp hf hf (fun _ _ => rfl) o
  exact ⟨_,hg,hr⟩

end

variable {S : Type} [TopologicalSpace S] [Surface S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
variable {X : Type*} [PseudoMetricSpace X]

lemma charge_delta (e : Charge X) {f f' : S → X} {K} (hK : IsClosed K)
    (he : EqOn f f' Kᶜ)
    (hf : e.mass f univ < ∞) (hf' : e.mass f' univ < ∞) :
    (e.mass f').real univ - (e.mass f).real univ =
      (e.mass f').real K - (e.mass f).real K := by
  have h : (e.mass f).real Kᶜ = (e.mass f').real Kᶜ :=
    congrArg _ (e.congr hK.measurableSet.compl fun _ hx =>
      (hK.isOpen_compl.eventually_mem hx).mono fun _ hz => he hz)
  have : IsFiniteMeasure (e.mass f) := ⟨hf⟩
  have : IsFiniteMeasure (e.mass f') := ⟨hf'⟩
  rw [← measureReal_add_measureReal_compl hK.measurableSet,
    ← measureReal_add_measureReal_compl hK.measurableSet,h,add_sub_add_right_eq_sub]

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

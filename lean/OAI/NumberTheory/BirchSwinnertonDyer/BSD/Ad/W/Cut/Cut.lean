module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.ClosedProof
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Seed

/-!
# Cutting radial surplus

Localize the radial surplus on a compact set by infimum over cutoffs.
This file proves monotonicity and superadditivity, and compatibility
on patch overlaps via locality of energy differences.
-/


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate

namespace W.Cut
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
    [MeasurableSpace S] [BorelSpace S]
variable (o : X) {f : S → X} {K L : Set S}


def field (f : S → X) (φ : S → ℝ) (z : S) := mix (φ z) o (f z)

omit [CompleteSpace X] [WSpace X] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  [MeasurableSpace S] [BorelSpace S] in
lemma nice (hf : ∀ z, NiceAt f z) {φ} (hφ : Shade K φ) (z) :
    NiceAt (field o f φ) z :=
  (hφ.nice z).mix niceAt_const (hf z)

def price (f : S → X) (K : Set S) :=
  ⨅ φ : {φ // Shade K φ}, surplus o (field o f φ)

lemma le_price {a} (h : ∀ φ, Shade K φ → a ≤ surplus o (field o f φ)) :
    a ≤ price o f K :=
  have : Nonempty {φ // Shade K φ} := ⟨⟨_,Shade.const K⟩⟩
  le_ciInf fun φ => h φ φ.property

lemma surplus_nonneg (hf : ∀ z, NiceAt f z) : 0 ≤ surplus o f :=
  sub_nonneg.mpr (Impl.dir_dist_le_energy hf o)

lemma nonneg (hf : ∀ z, NiceAt f z) : 0 ≤ price o f K :=
  le_price o fun _ h => surplus_nonneg o (nice o hf h)

lemma price_le (hf : ∀ z, NiceAt f z) {φ} (hφ : Shade K φ) :
    price o f K ≤ surplus o (field o f φ) :=
  ciInf_le (by
    refine ⟨0,?_⟩
    rintro _ ⟨ψ,rfl⟩
    exact surplus_nonneg o (nice o hf ψ.property))
    (⟨_,hφ⟩ : {φ // Shade K φ})

lemma mono (hf : ∀ z, NiceAt f z) (h : K ⊆ L) :
    price o f K ≤ price o f L :=
  le_price o fun _ hφ => price_le o hf ⟨hφ.nice,hφ.mem,fun _ hz => hφ.one _ (h hz)⟩

lemma price_univ (hf : ∀ z, NiceAt f z) :
    price o f univ = surplus o f := by
  have he φ (hφ : Shade univ φ) : field o f φ = f :=
    funext fun z => by simp [field, (hφ.one z trivial).self_of_nhds]
  exact le_antisymm ((price_le o hf (Shade.const _)).trans (by rw [he _ (Shade.const _) ]))
    (le_price _ fun _ hφ => by rw [he _ hφ])

lemma shave (hf : ∀ z, NiceAt f z) {φ} (hφ : Shade K φ) {ψ : S → ℝ}
    (hn : ∀ z, NiceAt ψ z) (hm : ∀ z, ψ z ∈ dom) (hoff : ∀ z, φ z ≠ 1 → ψ z = 0) :
    surplus o (field o f ψ) ≤ surplus o (field o f φ) := by
  have he : field o f ψ = fun z => mix (1-ψ z) (field o f φ z) o := by
    funext z
    rw [mix_flip]
    by_cases h : φ z = 1
    · simp [field,h]
    · simp [field,hoff z h]
  rw [he]
  exact surplus_mix (nice o hf hφ) o (fun z => niceAt_const.sub (hn z)) fun z =>
    ⟨sub_nonneg.mpr (hm z).2,sub_le_self _ (hm z).1⟩

variable {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]
    [MeasurableSpace T] [BorelSpace T]

lemma alter {p : Patch S T} (hK : IsCompact K) {f' : S → X} {g g' : T → X}
    (hf : ∀ z, NiceAt f z) (hf' : ∀ z, NiceAt f' z) (hg : ∀ z, NiceAt g z) (hg' : ∀ z, NiceAt g' z)
    (r : Rel p K f g) (r' : Rel p K f' g') (e : EqOn f f' Kᶜ) (e' : EqOn g g' (p '' K)ᶜ) :
    surplus o f' - surplus o f = surplus o g' - surplus o g := by
  have h := alter_id hK hf hf' hg hg' r r' e e'
  let d x := dist x o
  unfold surplus
  rw [sub_sub_sub_comm,sub_sub_sub_comm (energy g'),h.energy hf hf' hg hg']
  congr 1
  exact (charge_delta _ hK.isClosed (e.comp_left (g:=d))
    (dir_finite fun z => (hf z).dist niceAt_const)
    (dir_finite fun z => (hf' z).dist niceAt_const)).trans
    ((congrArg₂ (· - ·) ((r'.post d).real _ hK.measurableSet)
        ((r.post d).real _ hK.measurableSet)).trans
      (charge_delta _ (r.compact hK).isClosed e'.comp_left
        (dir_finite fun z => (hg z).dist niceAt_const)
        (dir_finite fun z => (hg' z).dist niceAt_const)).symm)

lemma union (hf : ∀ z, NiceAt f z) (hK : IsCompact K) (hL : IsCompact L) (hd : Disjoint K L) :
    price o f K + price o f L ≤ price o f (K ∪ L) := by
  refine le_price _ fun φ hφ => ?_
  obtain ⟨A,hA,hKA,ha⟩ := exists_compact_between hK
    (isOpen_interior.inter hL.isClosed.isOpen_compl) fun z hz =>
      ⟨(mem_interior_iff_mem_nhds (s:={z | φ z = 1})).mpr (hφ.one z (.inl hz)),
        disjoint_left.mp hd hz⟩
  obtain ⟨B,hB,hLB,hb⟩ := exists_compact_between hL
    (isOpen_interior.inter hA.isClosed.isOpen_compl) fun z hz =>
      ⟨(mem_interior_iff_mem_nhds (s:={z | φ z = 1})).mpr (hφ.one z (.inr hz)),
        fun h => (ha h).2 hz⟩
  obtain ⟨k,hk,hk'⟩ := shade_exists hK fun _ hz => mem_interior_iff_mem_nhds.mp (hKA hz)
  obtain ⟨l,hl,hl'⟩ := shade_exists hL fun _ hz => mem_interior_iff_mem_nhds.mp (hLB hz)
  apply (add_le_add (price_le o hf hk) (price_le o hf hl)).trans
  let ψ z := k z + l z
  have hn z : NiceAt ψ z := (hk.nice z).add (hl.nice z)
  have hs : surplus o (field o f ψ) ≤ surplus o (field o f φ) := by
    refine shave o hf hφ hn ?_ ?_
    · intro z
      by_cases hz : z ∈ B
      · simpa [ψ,hk' z (hb hz).2] using hl.mem z
      · simpa [ψ,hl' _ hz] using hk.mem z
    · intro z hz
      simp [ψ,hk' z (fun h => hz (show z ∈ {z | φ z = 1} from interior_subset (ha h).1)),
        hl' z (fun h => hz (show z ∈ {z | φ z = 1} from interior_subset (hb h).1))]
  refine le_trans ?_ hs
  rw [add_comm,← le_sub_iff_add_le]
  conv_lhs => rw [← sub_zero (surplus o (field o f l)),← surplus_const (S:=S) o o]
  refine (alter o (p:=Patch.refl S) hB (fun _ => niceAt_const) (nice o hf hl)
    (nice o hf hk) (fun z => (hn z).mix niceAt_const (hf z)) ?_ ?_ ?_ ?_).le
  · exact ⟨subset_univ _,fun _ hz => (hA.isClosed.isOpen_compl.eventually_mem (hb hz).2).mono
      fun _ hw => by simp [field,hk' _ hw]⟩
  · exact ⟨subset_univ _,fun _ hz => (hA.isClosed.isOpen_compl.eventually_mem (hb hz).2).mono
      fun _ hw => by simp [field,ψ,hk' _ hw]⟩
  · exact fun _ hz => by simp [field,hl' _ hz]
  · rw [show Patch.refl S '' B = B from image_id _]
    exact fun _ hz => by simp [field,ψ,hl' _ hz]

variable {p : Patch S T} {g : T → X}

lemma rel_le (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z)
    (r : Rel p K f g) (hK : IsCompact K) :
    price o g (p '' K) ≤ price o f K := by
  refine le_price o fun φ hφ => ?_
  let u := {z | f =ᶠ[𝓝 z] g ∘ p} ∩ {z | φ z = 1}
  obtain ⟨A,hA,hKA,ha⟩ := exists_compact_between hK (p.open_source.inter isOpen_interior)
    fun z hz => ⟨r.source hz, (mem_interior_iff_mem_nhds (s:=u)).mpr
      (inter_mem (r.germ z hz).eventually_nhds (hφ.one z hz))⟩
  have ra : Rel p A f g :=
    ⟨fun _ hz => (ha hz).1, fun _ hz => (interior_subset (ha hz).2).1⟩
  obtain ⟨k,hk,hk'⟩ := shade_exists hK fun _ hz => mem_interior_iff_mem_nhds.mp (hKA hz)
  refine le_trans ?_ (shave o hf hφ hk.nice hk.mem fun z hz =>
    hk' z fun h => hz (interior_subset (ha h).2).2)
  have rs := rel_send p 0 k ra.source
  have hs : Shade (p '' K) (send p 0 k) := by
    refine ⟨nice_send p hA ra.source (fun z _ => hk.nice z) hk', ?_, ?_⟩
    · intro y
      unfold send
      split
      · exact hk.mem _
      exact ⟨le_rfl,zero_le_one⟩
    · rintro _ ⟨z,hz,rfl⟩
      rw [← p.map_nhds_eq (r.source hz),eventually_map]
      exact ((rs.germ z (interior_subset (hKA hz))).and (hk.one z hz)).mono
        fun _ h => h.1.symm.trans h.2
  have he := alter o hA (fun _ => niceAt_const (y:=o)) (nice o hf hk)
    (fun _ => niceAt_const (y:=o)) (nice o hg hs)
    ⟨ra.source,fun _ _ => .rfl⟩ (rs.post₂ ra (fun t x => mix t o x))
    (fun _ hz => by simp [field,hk' _ hz])
    (fun _ hy => by simp [field,send_off p hk' _ hy])
  rw [surplus_const,surplus_const,sub_zero,sub_zero] at he
  exact he.ge.trans' (price_le o hg hs)

omit [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
  [GoodMetric S] [CompactSpace S] [ConnectedSpace S] [MeasurableSpace S] [BorelSpace S]
  [GoodMetric T] [CompactSpace T] [ConnectedSpace T] [MeasurableSpace T] [BorelSpace T] in
lemma symm_image (r : Rel p K f g) : p.symm '' (p '' K) = K := by
  rw [image_image,image_congr (f:=fun x => p.symm (p x)) (g:=id) (fun _ hz => p.left_inv (r.source hz)),image_id]

lemma rel_price (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z)
    (r : Rel p K f g) (hK : IsCompact K) :
    price o f K = price o g (p '' K) :=
  (rel_le o hf hg r hK).antisymm' (by
    simpa [symm_image r] using rel_le o hg hf r.symm (r.compact hK))

end W.Cut
namespace W.Cut

variable {ι : Type*}

structure Cuts {S : Type} [TopologicalSpace S] [Surface S] (l : Filter ι) (K : Set S) (φ : ι → S → ℝ) : Prop where
  shade : ∀ i, Shade K (φ i)
  narrow : ∀ U ∈ 𝓝ˢ K, ∀ᶠ i in l, ∀ z ∉ U, φ i z = 0

lemma Cuts.mirror {S : Type} [MetricSpace S] [Surface S] {l : Filter ι} {K : Set S} {φ} (h : Cuts l K φ) :
    Cuts l (ofMirror ⁻¹' K) (fun i => φ i ∘ ofMirror) where
  shade i := ⟨mirror_nice (h.shade i).nice, (h.shade i).mem, (h.shade i).one⟩
  narrow := h.narrow

lemma exists_cuts {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] {K : Set S} (hK : IsCompact K) :
    ∃ (ι : Type) (l : Filter ι), l.NeBot ∧ ∃ φ, Cuts l K φ := by
  let ι := {U // U ∈ 𝓝ˢ K}
  have : Nonempty ι := ⟨⟨_,univ_mem⟩⟩
  have : IsCodirectedOrder ι := ⟨fun i j => ⟨⟨_,inter_mem i.property j.property⟩,
    inter_subset_left,inter_subset_right⟩⟩
  choose φ hφ hoff using fun i : ι => shade_exists hK (mem_nhdsSet_iff_forall.mp i.property)
  exact ⟨ι,atBot,inferInstance,φ,hφ,fun _ hU =>
    (eventually_le_atBot (⟨_,hU⟩ : ι)).mono fun i hi z hz => hoff i z (fun h => hz (hi h))⟩

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
    [MeasurableSpace S] [BorelSpace S]
variable (o : X) {f : S → X} {K : Set S} {l : Filter ι} {φ : ι → S → ℝ}

lemma Cuts.limit (h : Cuts l K φ) (hf : ∀ z, NiceAt f z) :
    Tendsto (fun i => surplus o (field o f (φ i))) l (𝓝 (price o f K)) := by
  have : Nonempty {ψ // Shade K ψ} := ⟨⟨_,Shade.const K⟩⟩
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i =>
    ha.trans_le (price_le o hf (h.shade i)), ?_⟩
  intro b hb
  obtain ⟨⟨ψ,hψ⟩,h'⟩ := exists_lt_of_ciInf_lt hb
  exact (h.narrow {z | ψ z = 1} (mem_nhdsSet_iff_forall.mpr hψ.one)).mono fun i hi =>
    lt_of_le_of_lt (shave o hf hψ (h.shade i).nice (h.shade i).mem hi) h'

/-! ## Radial payment and saturation -/

def spoke (f : S → X) := (dir ℝ).mass (fun z => dist (f z) o)
def pay (f : S → X) (K : Set S) := price o f K + (spoke o f).real K
def epay (f : S → X) (K : Set S) := ENNReal.ofReal (pay o f K)

omit [CAT0 X] [CompleteSpace X] [WSpace X] [GoodMetric S] [ConnectedSpace S] in
lemma spoke_fin (hf : ∀ z, NiceAt f z) : IsFiniteMeasure (spoke o f) :=
  ⟨dir_finite fun z => (hf z).dist niceAt_const⟩

omit [CAT0 X] [CompleteSpace X] [WSpace X] [GoodMetric S] [ConnectedSpace S] in
lemma spoke_mirror (f : S → X) (K : Set S) :
    (spoke o (f ∘ ofMirror)).real (ofMirror ⁻¹' K) = (spoke o f).real K :=
  congrArg ENNReal.toReal (dir_mass_mirror (fun z => dist (f z) o) K)

lemma pay_nonneg (hf : ∀ z, NiceAt f z) : 0 ≤ pay o f K :=
  add_nonneg (nonneg o hf) measureReal_nonneg

lemma pay_univ (hf : ∀ z, NiceAt f z) : pay o f univ = energy f := by
  rw [pay,price_univ o hf,surplus,spoke,sub_add_cancel]

lemma compactBudget (hf : ∀ z, NiceAt f z) : CompactBudget (epay o f) := by
  have := spoke_fin o hf
  refine ⟨fun {_ _} _ _ h => ENNReal.ofReal_le_ofReal
    (add_le_add (mono o hf h) (measureReal_mono h)), ?_⟩
  intro K L hK hL hd
  unfold epay
  rw [← ENNReal.ofReal_add (pay_nonneg o hf) (pay_nonneg o hf)]
  apply ENNReal.ofReal_le_ofReal
  rw [pay,pay,pay,measureReal_union hd hL.measurableSet,add_add_add_comm]
  exact add_le_add (union o hf hK hL hd) le_rfl

lemma ge_local (hf : ∀ z, NiceAt f z) (hK : MeasurableSet K) :
    2 * (((dir X).mass f).real K - (spoke o f).real K) ≤
      surplus o f + surplus o (f ∘ ofMirror) := by
  have := spoke_fin o hf
  have : IsFiniteMeasure ((dir X).mass f) := ⟨dir_finite hf⟩
  have le : (spoke o f).real Kᶜ ≤ ((dir X).mass f).real Kᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      (dir_le' hK.compl (fun z _ => hf z) fun _ _ _ _ => by
        rw [Real.dist_eq]
        exact abs_dist_sub_le ..)
  unfold surplus
  rw [sub_add_sub_comm,(resolved hf).reflection]
  change _ ≤ _ - ((spoke o f).real univ + (spoke o (f ∘ ofMirror)).real (ofMirror ⁻¹' univ))
  rw [spoke_mirror,← measureReal_add_measureReal_compl hK,← measureReal_add_measureReal_compl hK]
  linarith

lemma ge_compact (hf : ∀ z, NiceAt f z) (hK : IsCompact K) :
    2 * ((dir X).mass f).real K ≤ pay o f K + pay o (f ∘ ofMirror) (ofMirror ⁻¹' K) := by
  rw [pay,pay,spoke_mirror,add_add_add_comm,← sub_le_iff_le_add,← two_mul,← mul_sub]
  obtain ⟨ι,l,_,φ,h⟩ := exists_cuts hK
  refine ge_of_tendsto' ((h.limit o hf).add (h.mirror.limit o (mirror_nice hf))) (fun i => ?_)
  have he z (hz : z ∈ K) : f =ᶠ[𝓝 z] field o f (φ i) :=
    ((h.shade i).one z hz).mono fun _ h => by simp [field,h]
  simp only [spoke,measureReal_def]
  rw [(dir X).congr hK.measurableSet he,
    (dir ℝ).congr hK.measurableSet (fun z hz =>
      (he z hz).mono fun _ h => congrArg (fun x => dist x o) h)]
  exact ge_local o (nice o hf (h.shade i)) hK.measurableSet

lemma saturated (hf : ∀ z, NiceAt f z) :
    ∀ K, MeasurableSet K →
      envelope (epay o f) K + envelope (epay o (f ∘ ofMirror)) (ofMirror ⁻¹' K) =
        ((dir X).mass f + (dir X).mass f) K := by
  have : IsFiniteMeasure ((dir X).mass f) := ⟨dir_finite hf⟩
  have he K : ((dir X).mass f + (dir X).mass f) K = ENNReal.ofReal (2 * ((dir X).mass f).real K) := by
    rw [Measure.add_apply,two_mul,ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
      ofReal_measureReal]
  let m : Set S → _ := fun K => epay o (f ∘ ofMirror) (ofMirror ⁻¹' K)
  have hm : CompactBudget m := compactBudget (S:=Mirror S) o (mirror_nice hf)
  refine (compactBudget o hf).saturated hm ((dir X).mass f + (dir X).mass f) ?_ ?_
  · intro K hK
    unfold m epay
    rw [he, ← ENNReal.ofReal_add (pay_nonneg o hf) (pay_nonneg o (mirror_nice hf))]
    exact ENNReal.ofReal_le_ofReal (ge_compact o hf hK)
  · unfold m epay
    rw [he, ← ENNReal.ofReal_add (pay_nonneg o hf) (pay_nonneg o (mirror_nice hf)),
      preimage_univ,pay_univ o hf,pay_univ o (mirror_nice hf),(resolved hf).reflection]

lemma realizes (hf : ∀ z, NiceAt f z) :
    ∃ μ : Measure S, ∀ K, MeasurableSet K → μ K = envelope (epay o f) K := by
  have : IsFiniteMeasure ((dir X).mass f) := ⟨dir_finite hf⟩
  exact (compactBudget o hf).budget.realizes
    (compactBudget (S:=Mirror S) o (mirror_nice hf)).budget
    _ (saturated o hf)

lemma envelope_le {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]
    [MeasurableSpace T] [BorelSpace T] {p : Patch S T} {g : T → X}
    (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z) (r : Rel p K f g) :
    envelope (epay o f) K ≤ envelope (epay o g) (p '' K) := by
  refine iSup_le ?_
  rintro ⟨L,hLK,hL⟩
  have h := r.mono hLK
  refine le_trans ?_ (le_envelope _ (image_mono hLK) (h.compact hL))
  change epay o f L ≤ _
  unfold epay pay
  have e : (spoke o f).real L = (spoke o g).real (p '' L) :=
    (h.post (fun x => dist x o)).real _ hL.measurableSet
  rw [rel_price o hf hg h hL,e]

def seed : Seed X where
  pay _ hf := (realizes o hf).choose
  rule hf hg _ _ hK r := by
    rw [(realizes o hf).choose_spec _ hK,(realizes o hg).choose_spec _
      (Patch.measurable_image _ hK r.source)]
    exact (envelope_le o hf hg r).antisymm (by
      simpa [symm_image r] using envelope_le o hg hf r.symm)

lemma mass_eq (hf : ∀ z, NiceAt f z) (hK : MeasurableSet K) :
    (seed o).charge.mass f K = envelope (epay o f) K := by
  rw [(seed o).charge_pay hf]
  exact (realizes o hf).choose_spec _ hK

lemma mass_compact (hf : ∀ z, NiceAt f z) (hK : IsCompact K) :
    ((seed o).charge.mass f).real K = pay o f K := by
  rw [measureReal_def,mass_eq o hf hK.measurableSet,(compactBudget o hf).envelope_compact hK,
    epay,ENNReal.toReal_ofReal (pay_nonneg o hf)]

lemma balance : Balance (seed o).charge (dir X) := by
  refine Balance.of_torus fun f hf K hK => ?_
  rw [mass_eq o hf hK,mass_eq o (mirror_nice hf) (show MeasurableSet (ofMirror ⁻¹' K) from hK),
    saturated o hf _ hK,Measure.add_apply,two_mul]

def radial : Primitive X where
  toCharge := (seed o).charge
  mirror := (balance o).plane
  total hf := (mass_compact o hf isCompact_univ).trans (pay_univ o hf)

lemma finite (hf : ∀ z, NiceAt f z) : IsFiniteMeasure ((radial o).mass f) := by
  constructor
  change (seed o).charge.mass f univ < ∞
  rw [mass_eq o hf .univ,(compactBudget o hf).envelope_compact isCompact_univ,epay]
  exact ENNReal.ofReal_lt_top

lemma real_balance (hf : ∀ z, NiceAt f z) (K : Set S) :
    ((radial o).mass f).real K +
      ((radial o).mass (f ∘ ofMirror)).real (ofMirror ⁻¹' K) =
      2 * ((dir X).mass f).real K := by
  have := finite o hf
  have := finite o (mirror_nice hf)
  unfold Measure.real
  rw [← ENNReal.toReal_add (by finiteness) (by finiteness)]
  exact (congrArg ENNReal.toReal ((balance o).eq f K)).trans (by simp)

/-- Cut recovery of the radial primitive. -/
lemma Cuts.recover (h : Cuts l K φ) (hK : IsCompact K) (hf : ∀ z, NiceAt f z) :
    Tendsto (fun i => ((dir X).mass f).real K +
      (energy (field o f (φ i)) - energy (field o f (φ i) ∘ ofMirror))/2)
      l (𝓝 (((radial o).mass f).real K)) := by
  have hKm : IsCompact (ofMirror ⁻¹' K) := hK
  have e : ((radial o).mass f).real K =
      ((dir X).mass f).real K + (price o f K - price o (f ∘ ofMirror) (ofMirror ⁻¹' K))/2 := by
    have a := real_balance o hf K
    simp only [radial,mass_compact o hf hK,mass_compact o (mirror_nice hf) hKm,pay,
      spoke_mirror] at a ⊢
    linarith
  rw [e]
  apply tendsto_const_nhds.add
  apply Tendsto.div_const
  refine ((h.limit o hf).sub (h.mirror.limit o (mirror_nice hf))).congr fun i => ?_
  let g := field o f (φ i)
  change (energy g - (spoke o g).real univ) -
    (energy (g ∘ ofMirror) - (spoke o (g ∘ ofMirror)).real (ofMirror ⁻¹' univ)) = _
  rw [spoke_mirror,sub_sub_sub_cancel_right]

end W.Cut
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Overlap
public import OAI.NumberTheory.Langlands.Profile.StrictCover
public import OAI.NumberTheory.Langlands.FiniteOffOne
import OAI.NumberTheory.Langlands.Profile.CoverLimits
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

/-!
# Extending local overlap formulas from regular profiles to the full overlap law
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open _root_.MeasureTheory TopologicalSpace Topology TimeGroup Profile Function Filter Set
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]

abbrev Overlaps (G : Type*) [TopologicalSpace G] [MeasurableSpace G] :=
  ℝ → ℝ → Profile G → Profile G → ℝ

structure OverlapBase (m : ℝ) (O : Overlaps G) : Prop where
  nonneg {w t} (hw : 0 ≤ w) (ht : 0 ≤ t) (A B) : 0 ≤ O w t A B
  bound {w t} (hw : 0 ≤ w) (ht : 0 ≤ t) (A B : Profile G) :
    O w t A B ≤ t * (m * A.mass)
  mono {w t} (hw : 0 ≤ w) (ht : 0 ≤ t) {A B C D} :
    A ≤ C → B ≤ D → O w t A B ≤ O w t C D
  mono_time {w} (hw : 0 ≤ w) (A B) : MonotoneOn (fun t => O w t A B) (Ici 0)
  continuous {w t} (hw : 0 ≤ w) (ht : 0 ≤ t) :
    Continuous (fun p : Profile G × Profile G => O w t p.1 p.2)
  continuous_time {w} (hw : 0 ≤ w) (A B) : ContinuousOn (fun t => O w t A B) (Ici 0)

structure UpperCore (P : Profile G → Prop) (μ : Measure (TimeGroup G))
    (m : ℝ) (O : Overlaps G) : Prop where
  upper {A B U} (pa : P A) (pb : P B) (pu : P U)
    (hu : 1 ∉ tsupport U) (h : U.Covers (A.upper B)) {w t}
    (hw : A.mass + B.mass < w) (ht : 0 ≤ t) (ht' : U.fee μ ≤ ENNReal.ofReal t) :
    ENNReal.ofReal (O w t A B) = ENNReal.ofReal m * (A.crossing B).fee μ

structure OverlapCore (P : Profile G → Prop) (μ : Measure (TimeGroup G))
    (m : ℝ) (O : Overlaps G) : Prop extends UpperCore P μ m O where
  lower {A U E} (pa : P A) (pu : P U) (pe : P E)
    (hu : 1 ∉ tsupport U) (h : E.Covers (grow A.shadow U.shadow)) {w t}
    (hA : A.mass < w) (hE : E.mass < w) (ht : 0 ≤ t) (ht' : ENNReal.ofReal t ≤ U.fee μ) :
    O w t A E = t * (m * A.mass)

variable [T2Space G] {m : ℝ} {O : Overlaps G} {P} {μ : Measure (TimeGroup G)}
    (hb : OverlapBase m O)

namespace Dense

variable {A B U E : Profile G} {w t : ℝ}

omit [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]
  [T2Space G] in
private lemma shadow_away (h : 1 ∉ tsupport U) :
    Prod.fst '' U.shadow ⊆ {1}ᶜ :=
  subset_compl_singleton_iff.mpr (by
    rintro ⟨p,hp,he⟩
    exact h (he ▸ U.fst_shadow hp))

section
variable (hc : OverlapCore P μ m O) (hd : FillsRoofs P) (hf : FiniteOffOne μ)
include hb hc hd

private lemma lower_tight (ha : Tight A) (hu : Tight U) (hu' : 1 ∉ tsupport U)
    (her : Erodes A U E) (hA : A.mass < w) (hE : E.mass < w)
    (ht : 0 ≤ t) (ht' : ENNReal.ofReal t ≤ U.fee μ) :
    O w t A E = t * (m * A.mass) := by
  have hw := (A.mass_nonneg.trans hA.le)
  have hs := A.isRoof_shadow.grow U.isRoof_shadow
  have hle : hs.profile ≤ E := by
    rw [hs.profile_le]
    rintro _ ⟨x,hx,z,hz,rfl⟩
    rw [ha.shadow_eq] at hx
    rw [hu.shadow_eq] at hz
    exact (add_le_add hx.2.2 (div_le_div_of_nonneg_right hz.2.2 (scale_pos _).le)).trans
      (her _ _ hx.1 hz.1)
  obtain ⟨C,hC⟩ := hd A.isRoof_shadow
  obtain ⟨V,hV⟩ := hd U.isRoof_shadow
  obtain ⟨F,hF⟩ := hd hs
  have hct := hC.tendsto
  have hcm := hC.tendsto_mass
  rw [ha.profile] at hct hcm
  have cts := hb.continuous hw ht
  refine le_antisymm (hb.bound hw ht A E)
    (le_trans ?_ (hb.mono hw ht le_rfl hle))
  apply le_of_eq
  refine tendsto_nhds_unique (l := (atTop : Filter ℕ)) tendsto_const_nhds ?_
  refine ((cts.tendsto (A,hs.profile)).comp
    ((tendsto_const_nhds (x := A)).prodMk_nhds hF.tendsto)).congr' ?_
  filter_upwards [hF.tendsto_mass.eventually (gt_mem_nhds ((mass_le_mass hle).trans_lt hE))]
    with i hi
  change O w t A (F i) = _
  refine tendsto_nhds_unique_of_eventuallyEq
    ((cts.tendsto _).comp (hct.prodMk_nhds tendsto_const_nhds))
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul hcm)) ?_
  have shr := hC.shrinks.grow hV.shrinks hC.roof.compact hV.roof.compact
  filter_upwards [shr.covers (hF.lsc i) (hF.covers i), hcm.eventually (gt_mem_nhds hA),
    hV.eventually_tsupport isOpen_compl_singleton (shadow_away hu')] with n hn hmass haw
  refine hc.lower (hC.good n) (hV.good n) (hF.good i)
    (subset_compl_singleton_iff.mp haw) hn hmass hi ht (ht'.trans ?_)
  exact fee_mono _ (by rw [← hu.profile]; exact hV.le n)

include hf

private lemma lower (her : Erodes A U E) (hA : A.mass ≤ w) (hE : E.mass ≤ w)
    (ht : 0 ≤ t) (ht' : ENNReal.ofReal t ≤ U.fee μ) :
    O w t A E = t * (m * A.mass) := by
  have hw := A.mass_nonneg.trans hA
  refine le_antisymm (hb.bound hw ht A E) ?_
  rcases hw.eq_or_lt with h | hw
  · rw [show A.mass = 0 by exact le_antisymm (hA.trans h.ge) A.mass_nonneg, mul_zero,mul_zero]
    exact hb.nonneg hw ht _ _
  rcases ht.eq_or_lt with rfl | ht0
  · rw [zero_mul]
    exact hb.nonneg hw.le le_rfl _ _
  obtain ⟨u,hu,hs,hl⟩ := exists_seq_strictMono_tendsto' (zero_lt_one (α := ℝ≥0))
  let := hf.sigmaFinite
  obtain ⟨F,hF⟩ := A.exists_tightening' (kappa G) hu.monotone hs hl
  obtain ⟨V,hV,haw⟩ := U.exists_tightening μ hu.monotone hs hl
    (measurableSet_singleton 1).compl (by simpa [ae_iff] using hf.zero)
  obtain ⟨v,_,hv,hlim⟩ := exists_seq_strictMono_tendsto' ht0
  refine le_of_tendsto (hlim.mul_const _) (.of_forall fun i => ?_)
  have hl' : ENNReal.ofReal (v i) < U.fee μ :=
    ((ENNReal.ofReal_lt_ofReal_iff ht0).mpr (hv i).2).trans_le ht'
  refine le_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.mul
    ((continuous_mass.tendsto A).comp hF.tendsto))) ?_
  filter_upwards [hV.tendsto_fee.eventually (lt_mem_nhds hl')] with n hn
  have hc0 : 0 < (u n : ℝ) := (hs n).1
  have hc1 : (u n : ℝ) < 1 := by exact_mod_cast (hs n).2
  have hm {A : Profile G} (h : A.mass ≤ w) : (u n • A).mass < w := by
    rw [mass_smul]
    nlinarith
  have her' : Erodes (F n) (V n) (u n • E) := by
    intro a z hx hz
    apply le_trans (add_le_add (hF.bound n a) (div_le_div_of_nonneg_right
      (hV.bound n z) (scale_pos _).le))
    simp only [Profile.smul_apply, mul_div_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hc0.le
    exact her a z (hx.trans_le (hF.le n a)) (hz.trans_le (hV.le n z))
  change v i * (m * (F n).mass) ≤ O w t A E
  rw [← lower_tight hb hc hd (hF.tight n) (hV.tight n)
    (by rw [(hV.tight n).tsupport]; exact subset_compl_singleton_iff.mp (haw n)) her'
    ((mass_le_mass (hF.bound n)).trans_lt (hm hA)) (hm hE) (hv i).1.le hn.le]
  exact (hb.mono hw.le (hv i).1.le (hF.le n)
        (show u n • E ≤ E from fun x => mul_le_of_le_one_left (E.nonneg x) hc1.le)).trans
    (hb.mono_time hw.le A E (hv i).1.le ht (hv i).2.le)

end

variable (hc : UpperCore P μ m O) (hd : FillsRoofs P) (hf : FiniteOffOne μ)
include hb hc hd hf

omit hb hc hd hf [CompactSpace G] [SecondCountableTopology G] in
lemma away_of_upper (h : U.Covers (A.upper B)) (hu : 1 ∉ tsupport U) :
    Disjoint (tsupport A) (tsupport B) := by
  have sur (F : Profile G) : tsupport F ⊆ Prod.fst '' F.shadow :=
    closure_minimal (fun x hx => ⟨_, F.shadow_mem ((F.nonneg x).lt_of_ne hx.symm),rfl⟩)
      (F.isRoof_shadow.compact.image continuous_fst).isClosed
  refine disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨a,ha,rfl⟩ := sur A hx
  obtain ⟨b,hb,he⟩ := sur B hx'
  let c := scale a.1 * (a.2 + b.2)
  have hm : (1,c) ∈ A.upper B := by
    rw [mem_upper]; exact ⟨_,ha,_,hb, by rw [he, inv_mul_cancel]⟩
  have hh := ((A.isRoof_upper B).nonneg hm).trans_lt (h _ hm)
  exact hu (subset_closure hh.ne')

private lemma upper_tight' (ha : Tight A) (hB : Tight B)
    (hw : A.mass + B.mass < w) (pu : P U)
    (hl : LowerSemicontinuous U) (hu : 1 ∉ tsupport U)
    (hcap : U.Covers (A.upper B))
    (ht : 0 ≤ t) (ht' : U.fee μ ≤ ENNReal.ofReal t) :
    ENNReal.ofReal (O w t A B) = ENNReal.ofReal m * (A.crossing B).fee μ := by
  obtain ⟨F,hF⟩ := hd A.isRoof_shadow
  obtain ⟨V,hV⟩ := hd B.isRoof_shadow
  have hf' := hF.tendsto
  have hv' := hV.tendsto
  rw [ha.profile] at hf'
  rw [hB.profile] at hv'
  have shr : ShrinksTo (fun n => (F n).upper (V n)) atTop (A.upper B) := by
    simp only [upper, shadow_adjoint]
    exact (hF.shrinks.image continuous_reflect).grow hV.shrinks
      (A.isRoof_shadow.compact.image continuous_reflect) B.isRoof_shadow.compact
  have hc' := shr.covers hl hcap
  obtain ⟨n,hn⟩ := hc'.exists
  have hfee := hF.tendsto_crossing hV hf (away_of_upper hn hu)
  rw [ha.profile,hB.profile] at hfee
  have hw0 := (add_nonneg A.mass_nonneg B.mass_nonneg).trans hw.le
  refine tendsto_nhds_unique_of_eventuallyEq
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hb.continuous hw0 ht).tendsto _).comp (hf'.prodMk_nhds hv')))
    (ENNReal.Tendsto.const_mul hfee (.inr ENNReal.ofReal_ne_top)) ?_
  have ha' := ((continuous_mass.tendsto A).comp hf').add ((continuous_mass.tendsto B).comp hv')
  filter_upwards [hc', ha'.eventually (gt_mem_nhds hw)] with k hk hmw
  exact hc.upper (hF.good k) (hV.good k) pu hu hk hmw ht ht'

omit hb hc hd hf in
structure Ultimate (μ : Measure (TimeGroup G)) (m : ℝ) (O : Overlaps G)
    (w : ℝ) (A B : Profile G) : Prop where
  length : (⨆ t ≥ 0, ENNReal.ofReal (O w t A B)) =
    ENNReal.ofReal m * (A.crossing B).fee μ
  at_cap {U : Profile G} (hc : Caps A B U) {t}
    (ht : 0 ≤ t) (ht' : U.fee μ ≤ ENNReal.ofReal t) :
    ENNReal.ofReal (O w t A B) = ENNReal.ofReal m * (A.crossing B).fee μ

private lemma upper_tight (ha : Tight A) (hB : Tight B)
    (hdis : Disjoint (support A) (support B))
    (hw : A.mass + B.mass < w) :
    Ultimate μ m O w A B := by
  have hw0 := (add_nonneg A.mass_nonneg B.mass_nonneg).trans hw.le
  let hs := A.isRoof_upper B
  have hne : Prod.fst '' (A.upper B) ⊆ {1}ᶜ := by
    apply subset_compl_singleton_iff.mpr
    rintro ⟨p,hp,he⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := (mem_upper ..).mp hp
    have he' : x.1 = y.1 := inv_mul_eq_one.mp he
    rw [ha.shadow_eq] at hx
    rw [hB.shadow_eq] at hy
    exact disjoint_left.mp hdis hx.1.ne' (he'.symm ▸ hy.1.ne')
  obtain ⟨V,hV⟩ := hd hs
  have hfM := fee_lt_top hf (subset_compl_singleton_iff.mp (hs.tsupport_profile.trans hne))
  have eq (t) (ht : 0 ≤ t) (ht' : hs.profile.fee μ ≤ ENNReal.ofReal t) :
      ENNReal.ofReal (O w t A B) = ENNReal.ofReal m * (A.crossing B).fee μ := by
    obtain ⟨s,_,hp,hl⟩ := exists_seq_strictAnti_tendsto t
    have hlim := ((hb.continuous_time hw0 A B).continuousWithinAt ht).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hl,.of_forall fun i => ht.trans (hp i).le⟩)
    refine tendsto_nhds_unique_of_eventuallyEq
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim)
      tendsto_const_nhds (.of_forall fun i => ?_)
    have hei := ht'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt (hp i))).mpr (hp i))
    have hawe := hV.eventually_tsupport isOpen_compl_singleton hne
    obtain ⟨k,hk⟩ := hawe.exists
    obtain ⟨n,haw,hfee⟩ := (hawe.and ((hV.tendsto_fee k (fee_lt_top hf
      (subset_compl_singleton_iff.mp hk))).eventually (gt_mem_nhds hei))).exists
    exact upper_tight' hb hc hd hf ha hB hw (hV.good n) (hV.lsc n)
      (subset_compl_singleton_iff.mp haw) (hV.covers n) (ht.trans (hp i).le) hfee.le
  constructor
  · have ht' := (ENNReal.ofReal_toReal hfM.ne).ge
    refine le_antisymm (iSup_le fun t => iSup_le fun ht => ?_)
      (le_iSup₂_of_le _ ENNReal.toReal_nonneg (eq _ ENNReal.toReal_nonneg ht').ge)
    let s := max t (hs.profile.fee μ).toReal
    have hs := ht.trans (le_max_left t (hs.profile.fee μ).toReal)
    rw [← eq s hs (ht'.trans (ENNReal.ofReal_le_ofReal (le_max_right ..)))]
    exact ENNReal.ofReal_le_ofReal (hb.mono_time hw0 A B ht hs (le_max_left ..))
  · intro U hcap t ht ht'
    refine eq t ht ((fee_mono _ ((hs.profile_le U).mpr ?_)).trans ht')
    intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := (mem_upper ..).mp hp
    rw [ha.shadow_eq] at hx
    rw [hB.shadow_eq] at hy
    have hu := hcap x.1 (x.1⁻¹ * y.1) hx.1
    rw [mul_inv_cancel_left] at hu
    exact (mul_le_mul_of_nonneg_left (add_le_add hx.2.2 hy.2.2) (scale_pos _).le).trans (hu hy.1)

lemma upper (hdis : Disjoint (support A) (support B))
    (hw : A.mass + B.mass ≤ w) :
    Ultimate μ m O w A B := by
  have hw0 := (add_nonneg A.mass_nonneg B.mass_nonneg).trans hw
  rcases hw0.eq_or_lt with he|hw'
  · have ha : A.mass = 0 := by linarith [A.mass_nonneg,B.mass_nonneg]
    have heq t (ht : 0 ≤ t) : ENNReal.ofReal (O w t A B) = 0 := by
      have := hb.bound hw0 ht A B
      apply ENNReal.ofReal_eq_zero.mpr
      simpa [ha] using this
    have hz : A.crossing B = 0 := by
      ext z
      exact interaction_eq_zero _ _ (((mass_eq_zero_iff _).mp ha).mono fun _ h => .inl h)
    constructor
    · rw [hz,fee_zero,mul_zero]
      exact le_zero_iff.mp (iSup_le fun t => iSup_le fun ht => (heq t ht).le)
    · intro U _ t ht _
      rw [heq _ ht,hz,fee_zero,mul_zero]
  obtain ⟨u,hu,hs,hl⟩ := exists_seq_strictMono_tendsto' (zero_lt_one (α := ℝ≥0))
  obtain ⟨F,hF⟩ := A.exists_tightening' (kappa G) hu.monotone hs hl
  obtain ⟨V,hV⟩ := B.exists_tightening' (kappa G) hu.monotone hs hl
  have ult n : Ultimate μ m O w (F n) (V n) := by
    apply upper_tight hb hc hd hf (hF.tight n) (hV.tight n)
    · have hsup {X Y : Profile G} (hle : X ≤ Y) : support X ⊆ support Y :=
        fun x hx => (((X.nonneg x).lt_of_ne hx.symm).trans_le (hle x)).ne'
      exact hdis.mono (hsup (hF.le n)) (hsup (hV.le n))
    · refine (add_le_add (mass_le_mass (hF.bound n)) (mass_le_mass (hV.bound n))).trans_lt ?_
      rw [mass_smul,mass_smul,← mul_add]
      have h0 : 0 < (u n : ℝ) := (hs n).1
      have h1 : (u n : ℝ) < 1 := by exact_mod_cast (hs n).2
      nlinarith
  have fee := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal m)
    (hF.tendsto_crossing hV μ) (.inr ENNReal.ofReal_ne_top)
  have olim t (ht : 0 ≤ t) : Tendsto (fun n => ENNReal.ofReal (O w t (F n) (V n))) atTop
      (𝓝 (ENNReal.ofReal (O w t A B))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hb.continuous hw0 ht).tendsto _).comp (hF.tendsto.prodMk_nhds hV.tendsto))
  constructor
  · refine le_antisymm (iSup_le fun t => iSup_le fun ht => ?_) ?_
    · refine le_of_tendsto_of_tendsto' (olim t ht) fee fun n => ?_
      rw [← (ult n).length]
      exact le_iSup₂_of_le t ht le_rfl
    · refine le_of_tendsto fee (.of_forall fun n => ?_)
      rw [← (ult n).length]
      exact iSup_mono fun t => iSup_mono fun ht => ENNReal.ofReal_le_ofReal
        (hb.mono hw0 ht (hF.le n) (hV.le n))
  · intro U hcap t ht ht'
    refine tendsto_nhds_unique_of_eventuallyEq (olim t ht) fee
      (.of_forall fun n => (ult n).at_cap ?_ ht ht')
    intro a z hx hz
    exact (mul_le_mul_of_nonneg_left (add_le_add (hF.le n a) (hV.le n _))
      (scale_pos _).le).trans (hcap _ _ (hx.trans_le (hF.le n _)) (hz.trans_le (hV.le n _)))

end Dense

variable (hc : OverlapCore P μ m O) (hd : FillsRoofs P) (hf : FiniteOffOne μ)
include hb hc hd hf in
theorem overlapLaw_of_core : OverlapLaw μ m O where
  erode h := Dense.lower hb hc hd hf h
  length h _ hw := (Dense.upper hb hc.toUpperCore hd hf h hw).length
  at_cap h _ hu _ _ hw := (Dense.upper hb hc.toUpperCore hd hf h hw).at_cap hu

end OAI.NumberTheory.Langlands.FundamentalCurve.Contact

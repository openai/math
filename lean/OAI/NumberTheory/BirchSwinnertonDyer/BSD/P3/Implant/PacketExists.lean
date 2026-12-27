module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Implant.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Implant

/-!
# Packet existence, mismatch guards and disjoint packets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BSD.P3
open P2 WeilGroup

variable {p : Nat.Primes}
open Phase

namespace Implant

variable {f g : Duration p} {ε : ℝ} {F K U : Set (Phase p)}

/-- Construct a lift, with support. -/
lemma lift_supported (hn : 0 ≤ f) (hF : MeasurableSet F) (hs : f.Supported F) :
    ∃ a b, Lift f a b ∧ Function.support a ⊆ of p ⁻¹' F := by
  obtain ⟨β,hβ,hc,hnβ,eq⟩ := exists_spike p
  let r := F.indicator (fun q => min ‖f‖ (max 0 (f q)))
  have hr (q) : r q ∈ Icc 0 ‖f‖ := by
    unfold r; by_cases h : q ∈ F
    · rw [indicator_of_mem h]; exact ⟨le_min (norm_nonneg _) (le_max_left ..), min_le_left ..⟩
    · rw [indicator_of_notMem h]; exact ⟨le_rfl,norm_nonneg _⟩
  have hm : Measurable r :=
    (measurable_const.min (measurable_const.max f.measurable)).indicator hF
  have hrf : r =ᵐ[volume] f := by
    filter_upwards [Duration.nonneg_iff.mp hn,
      Duration.le_iff.mp ((le_abs_self f).trans f.abs_le_const_norm), hs] with q hq kq sq
    rw [Duration.const_apply] at kq
    by_cases h : q ∈ F
    · rw [show r q = _ from indicator_of_mem h _, max_eq_right hq, min_eq_right kq]
    · exact (indicator_of_notMem h _).trans (sq h).symm
  obtain ⟨b,hb⟩ := (hc.image (TimeType.continuous_R.mul
    (hβ.mul (continuous_const (y := ‖f‖))))).bddAbove
  refine ⟨fun x => β x * r (of p x), max b 0, {
    nonneg := fun x => mul_nonneg (hnβ x) (hr _).1
    measurable := hβ.measurable.mul (hm.comp measurable_of)
    compact := hc.mul_right (f' := r ∘ of p)
    strength := ?_
    eq := ?_ }, ?_⟩
  · intro x
    beta_reduce
    by_cases hx : β x = 0
    · rw [hx, zero_mul, mul_zero]; exact le_max_right ..
    · exact le_max_of_le_left ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hr _).2 (hnβ x)) x.R_pos.le).trans
        (hb ⟨x, subset_tsupport β hx,rfl⟩))
  · filter_upwards [hrf] with q e
    rw [fold_mul_pull, eq, one_mul, e]
  · intro x hx; by_contra h
    have e : r (of p x) = 0 := indicator_of_notMem (show of p x ∉ F from h) _
    exact hx (by simp [e])

lemma stamp_supported (D : Density) (hn : 0 ≤ f) (hU : IsOpen U) (hs : f.Supported U)
    (b : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ B : PhaseBlock p n, ∃ s : Seam, Tracks b B f 0 s ε ∧
      ∀ x ∈ tsupport s, ∀ r ∈ B.phases, x • r ∈ U := by
  obtain ⟨_,_,h,k⟩ := lift_supported hn hU.measurableSet hs
  obtain ⟨s,hp,hu,-⟩ := h.packet_in D hε (hU.preimage continuous_of) k
  filter_upwards [((stamp hp b).and (footprint hp.compact hU (fun _ h => hu h))).small] with n hn
  intro B; obtain ⟨_,hy⟩ := hn B; exact ⟨_,hy⟩

lemma disjoint_stamps (D : Density) (hf : 0 ≤ f) (hg : 0 ≤ g) (h : apart f g)
    (b : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ B : PhaseBlock p n, ∃ s t : Seam,
      Tracks b B f 0 s ε ∧ Tracks b B g 0 t ε ∧
      ∀ x ∈ tsupport s, ∀ y ∈ tsupport t, ∀ r ∈ B.phases, x • r ≠ y • r := by
  let F := Function.support (f : Phase p → ℝ)
  have hm : MeasurableSet F := measurableSet_support f.measurable
  have sf : f.Supported F := Eventually.of_forall fun _ hx => by_contra hx
  have sg : g.Supported Fᶜ := by
    filter_upwards [Duration.apart_iff.mp h] with q hq hx
    exact hq.resolve_left (not_not.mp hx)
  obtain ⟨_,_,lf,kf⟩ := lift_supported hf hm sf
  obtain ⟨_,_,lg,kg⟩ := lift_supported hg hm.compl sg
  obtain ⟨K,sk,hk,hK⟩ := lf.packet_core D hε
  obtain ⟨L,sl,hl,hL⟩ := lg.packet_core D hε
  have d : Disjoint (of p '' K) (of p '' L) :=
    disjoint_compl_right.mono (image_subset_iff.mpr (sk.trans kf))
      (image_subset_iff.mpr (sl.trans kg))
  obtain ⟨u,v,ou,ov,su,sv,hd⟩ := normal_separation (hk.image continuous_of).isClosed
    (hl.image continuous_of).isClosed d
  obtain ⟨s,hs,hu,-⟩ := hK _ (ou.preimage continuous_of) (image_subset_iff.mp su)
  obtain ⟨t,ht,hv,-⟩ := hL _ (ov.preimage continuous_of) (image_subset_iff.mp sv)
  filter_upwards [(((stamp hs b).and (stamp ht b)).and
    ((footprint hs.compact ou fun _ h => hu h).and
      (footprint ht.compact ov fun _ h => hv h))).small] with n hn
  intro B; obtain ⟨_,⟨hy,hz⟩,hp,hq⟩ := hn B
  refine ⟨_,_,hy,hz,fun x hx y hy r hr hxy => ?_⟩
  exact Set.disjoint_left.mp hd (hp _ hx _ hr) (hxy.symm ▸ hq _ hy _ hr)

lemma fixed_packet {t : Seam} (tc : t.Compact) (tn : 0 ≤ t)
    (ts : tsupport t ⊆ of p ⁻¹' U) :
    ∃ g : Duration p, 0 ≤ g ∧ g.Supported U ∧ ∀ ε, 0 < ε → Packet g t ε := by
  have hc := continuous_fold (p := p) t.smooth.continuous tc.hasCompactSupport
  have hm : MemLp (fold t) ∞ (volume : Measure (Phase p)) :=
    hc.memLp_of_hasCompactSupport (.of_compactSpace _)
  let g : Duration p := hm.toLp _
  have hg : g =ᵐ[volume] fold t := hm.coeFn_toLp
  refine ⟨g,Duration.nonneg_iff.mpr ?_,?_, fun ε hε => ⟨tc,tn,?_,?_⟩⟩
  · filter_upwards [hg] with q hq; rw [hq]; exact fold_nonneg tn _
  · filter_upwards [hg] with q hq hu; rw [hq]
    exact fold_eq_zero fun x hx => by_contra fun h => hu
      (hx ▸ (show of p x ∈ U from ts (subset_tsupport _ h)))
  · rw [Duration.mass_eq, integral_congr_ae hg, integral_fold p t.integrable]; rfl
  · exact lt_of_eq_of_lt (integral_eq_zero_of_ae
      (hg.mono fun _ h => by simp [h])) hε

lemma mismatch (D : Density) (hf : 0 ≤ f) (hF : IsClosed F) (hs : f.Supported F)
    {E : Seam} (hc : E.Compact) (hK : IsClosed K)
    (hd : ∀ z ∈ tsupport E, ∀ q ∈ F, z • q ∉ K) :
    ∃ g : Duration p, 0 ≤ g ∧ g.Supported Kᶜ ∧ SideF E f g := by
  obtain ⟨a,b,h,k⟩ := lift_supported hf hF.measurableSet hs
  have ha : tsupport a ⊆ of p ⁻¹' F := closure_minimal k (hF.preimage continuous_of)
  let W := of p ⁻¹' Kᶜ
  have ow : IsOpen W := hK.isOpen_compl.preimage continuous_of
  let m : TimeAxis × TimeAxis → TimeAxis := fun x => x.1 * x.2
  have cm : Continuous m := continuous_fst.mul continuous_snd
  have sub : tsupport E ×ˢ tsupport a ⊆ m ⁻¹' W := fun x hx => hd x.1 hx.1 _ (ha hx.2)
  obtain ⟨_,u,-,ou,s₁,s₂,k⟩ := generalized_tube_lemma hc.hasCompactSupport h.compact
    (ow.preimage cm) sub
  obtain ⟨V,hv,-,hv₁,hv₂⟩ := exists_compact_closed_between h.compact ou s₂
  let Z := m '' (tsupport E ×ˢ V)
  have hz : IsCompact Z := (hc.hasCompactSupport.prod hv).image cm
  have szk : Z ⊆ W := image_subset_iff.mpr ((prod_mono s₁ hv₂).trans k)
  obtain ⟨t,tn,tc,tw,tb⟩ := D.bump _ _ hz ow szk
  obtain ⟨C,hC⟩ := E.bounded
  obtain ⟨M,hM⟩ := (hz.image (ratio_continuous (b+1))).bddAbove
  let N := max 0 (C+M)
  have hn : 0 ≤ N := le_max_left ..
  let S := N • t
  have sw : tsupport S ⊆ W := by
    apply Subset.trans _ tw
    exact closure_mono fun x hx e => hx (by change N * t x = 0; rw [e,mul_zero])
  obtain ⟨g,gn,gw,hg⟩ := fixed_packet (t := S) (tc.smul _) (smul_nonneg hn tn) sw
  refine ⟨g,gn,gw,sideF_of_packet (fun ε hε => ?_)⟩
  obtain ⟨s,hs,hv,sb⟩ := h.packet_in D (lt_min hε zero_lt_one) isOpen_interior
    ((subset_tsupport a).trans hv₁)
  refine ⟨s,S,hs.mono (min_le_left ..),hg ε hε, side_of_base ?_⟩
  intro x y hx hy
  have xz : x ∈ Z := ⟨(x/y,y), ⟨subset_tsupport _ hx.ne',
    interior_subset (hv (subset_tsupport _ hy.ne'))⟩, div_mul_cancel ..⟩
  calc
    _ ≤ x.R * C + (b+1) :=
      add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC _)) x.R_pos.le)
        (sb.mono (add_le_add le_rfl (min_le_right ..)) y)
    _ ≤ x.R * (C+M) := by
      rw [mul_add]; exact add_le_add le_rfl ((div_le_iff₀' x.R_pos).mp (hM ⟨x,xz,rfl⟩))
    _ ≤ x.R * S x := by
      apply mul_le_mul_of_nonneg_left _ x.R_pos.le
      exact le_trans (le_max_right ..) (le_mul_of_one_le_right hn (tb x xz))

lemma uniform_approx (D : Density) {a : Phase p → ℝ} (ha : Continuous a)
    (hn : ∀ q, 0 ≤ a q) (hε : 0 < ε) :
    ∃ s : Seam, 0 ≤ s ∧ s.Compact ∧ ∀ q, |fold s q - a q| ≤ ε := by
  obtain ⟨β,hβ,hc,hβn,eq⟩ := exists_spike p
  let g (x : TimeAxis) := β x * a (of p x)
  have hg : Continuous g := hβ.mul (ha.comp continuous_of)
  have hgc : HasCompactSupport g := hc.mul_right (f' := a ∘ of p)
  obtain ⟨K,hk,-,hk',-⟩ := exists_compact_closed_between hgc isOpen_univ (subset_univ _)
  obtain ⟨δ,hd,sm⟩ := fold_small p hk hε
  obtain ⟨s,sn,sc,sk,se⟩ := D.approx g hg hgc (fun _ => mul_nonneg (hβn _) (hn _)) _
    isOpen_interior hk' _ hd
  refine ⟨s,sn,sc,fun q => ?_⟩
  have ds := DeckInt.continuous (p := p) s.smooth.continuous sc.hasCompactSupport
  have dg := DeckInt.continuous (p := p) hg hgc
  have : fold g q = a q := by unfold g; rw [fold_mul_pull,eq,one_mul]
  rw [← this, ← fold_sub ds dg]
  apply sm _ (ds.sub dg) _ se
  intro x hx; by_contra h
  have sz : s x = 0 := by_contra fun e => h (interior_subset (sk (subset_tsupport _ e)))
  have gz : g x = 0 := by_contra fun e => h (interior_subset (hk' (subset_tsupport _ e)))
  exact hx (by simp [sz,gz])

lemma phase_integrable {a : Phase p → ℝ} (h : Continuous a) : Integrable a :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma caps_mass {a d : Phase p → ℝ} (ac : Continuous a) (dc : Continuous d)
    (ai : (∫ q, |a q - f q|) ≤ ε) (di : (∫ q, |d q - f q|) ≤ ε) :
    (∫ q, max (a q) (d q)) ≤ mass f + (ε + ε) := by
  rw [Duration.mass_eq]
  apply le_trans _ (add_le_add le_rfl (add_le_add ai di))
  have aa := cap_integrable f ac
  have dd := cap_integrable f dc
  refine le_trans ?_ ((integral_add f.integrable (aa.add dd)).trans
    (congrArg _ (integral_add aa dd))).le
  apply integral_mono (phase_integrable (ac.max dc)) (f.integrable.add (aa.add dd))
  intro q
  change max (a q) (d q) ≤ f q + (|a q - f q| + |d q - f q|)
  exact max_le (by linarith [le_abs_self (a q - f q), abs_nonneg (d q - f q)])
    (by linarith [le_abs_self (d q - f q), abs_nonneg (a q - f q)])

lemma filler (D : Density) (b : ℝ) {a : Phase p → ℝ} (ha : Continuous a)
    (hai : (∫ q, a q) ≤ mass f + (ε + ε)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ B : PhaseBlock p n,
      ∃ c : Seam, c.Compact ∧ 0 ≤ c ∧ Late b c ε ∧
        ∀ r ∈ B.phases, ∀ q, a q + foldAt c r q + ε ≤ mass f + 6*ε + c.mu := by
  obtain ⟨A,hA⟩ := (isCompact_range ha).bddAbove
  obtain ⟨s,sn,sc,e⟩ := uniform_approx D (a := fun q => A - a q) (continuous_const.sub ha)
    (fun q => sub_nonneg.mpr (hA ⟨q,rfl⟩)) hε
  have lo : A - ε - (∫ q, a q) ≤ s.mu := by
    calc
      _ = ∫ q, A - ε - a q := by
        rw [integral_sub (integrable_const _) (phase_integrable ha)]
        simp
      _ ≤ ∫ q : Phase p, fold s q := by
        apply integral_mono (phase_integrable (continuous_const.sub ha))
          (integrable_fold p s.integrable)
        intro q; change A - ε - a q ≤ _
        linarith only [(abs_le.mp (e q)).1]
      _ = s.mu := integral_fold p s.integrable
  filter_upwards [(close (p := p) sc b hε).small] with n hn
  intro B; obtain ⟨y,hl,he⟩ := hn B
  refine ⟨shift s y, shift_compact sc _, shift_nonneg sn _, hl, fun r hr q => ?_⟩
  rw [shift_mu]
  linarith only [lo, hai, he r hr q, (abs_le.mp (e q)).2]

def FitsCap {n : ℕ} (B : PhaseBlock p n) (ε : ℝ) (P : Pole) (s : Seam) (u : ℝ) : Prop :=
  ∀ r ∈ B.phases, ∀ q : Phase p, P (.inl q.place.1) + foldAt s r q + ε ≤ u

lemma compare (D : Density) {n} {B : PhaseBlock p n} {b : ℝ} {P Q : Pole} {s t : Seam}
    (hs : Tracks b B f P s ε) (ht : Tracks b B f Q t ε) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ C : PhaseBlock p m, C.phases ⊆ B.phases →
      ∃ c : Seam, ∃ u, c.Compact ∧ 0 ≤ c ∧ Late b c ε ∧
        u - c.mu = mass f + 6*ε ∧
        FitsCap C ε P (s+c) u ∧ FitsCap C ε Q (t+c) u := by
  obtain ⟨a,ac,ai,ar⟩ := hs.cap
  obtain ⟨d,dc,di,dr⟩ := ht.cap
  filter_upwards [filler D b (ac.max dc) (caps_mass ac dc ai di) hε] with m hm
  intro C hC
  obtain ⟨c,cc,cn,cl,k⟩ := hm C
  have cd := DeckInt.continuous (p := p) c.smooth.continuous cc.hasCompactSupport
  refine ⟨c,_,cc,cn,cl,add_sub_cancel_right _ _,?_,?_⟩
  · intro r hr q
    change _ + foldAt (fun x => s x + c x) r q + ε ≤ _
    rw [foldAt_add (DeckInt.continuous s.smooth.continuous hs.compact.hasCompactSupport) cd,
      ← add_assoc]
    apply le_trans _ (k r hr q)
    exact add_le_add (add_le_add (le_max_of_le_left (ar r (hC hr) q)) le_rfl) le_rfl
  · intro r hr q
    change _ + foldAt (fun x => t x + c x) r q + ε ≤ _
    rw [foldAt_add (DeckInt.continuous t.smooth.continuous ht.compact.hasCompactSupport) cd,
      ← add_assoc]
    apply le_trans _ (k r hr q)
    exact add_le_add (add_le_add (le_max_of_le_right (dr r (hC hr) q)) le_rfl) le_rfl

end Implant
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer

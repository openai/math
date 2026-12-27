module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tracks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Implant.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Implant


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology MeasureTheory

namespace BSD.P3.Absolute.Ground

open P2 Phase WeilGroup Implant

variable {p : Nat.Primes} {W : Coloring}
  {A B C : Tile p W} {K L : Set (Phase p)} {q : Phase p}
  {E F : Seam} {a b r s : ℝ}

variable {S U : Set TimeAxis}

private lemma bump (hS : IsCompact S) (hU : IsOpen U) (h : S ⊆ U) (M : ℝ) :
    ∃ E : Seam, EdgeOK E ∧ tsupport E ⊆ U ∧ ∀ z ∈ S, M < E z := by
  obtain ⟨E,he,hc,hu,hb⟩ := density.bump _ _ hS hU h
  obtain ⟨r,k⟩ := exists_gt (max 0 M)
  obtain ⟨hr,hr'⟩ := max_lt_iff.mp k
  refine ⟨r • E,(EdgeOK.smul ⟨he,hc⟩ hr.le),?_,fun z hz => ?_⟩
  · refine Subset.trans (closure_mono ?_) hu
    intro z hz k; exact hz (show r * E z = 0 by rw [k,mul_zero])
  · exact hr'.trans_le (le_mul_of_one_le_right hr.le (hb z hz))

/-- Compare edge cuts using strict order on incidences. -/
theorem discrepancy (hE : EdgeOK E) (hF : EdgeOK F)
    (hk : IsClosed K) (hl : IsClosed L)
    (h : ∀ z ∈ tsupport F, ∀ q ∈ L, z • q ∈ K → F z < E z) :
    ∃ G : Seam, EdgeOK G ∧ Miss K L G ∧ F ≤ E + G := by
  let S := tsupport F ∩ {z | E z ≤ F z}
  have hs : IsCompact S := hF.compact.hasCompactSupport.inter_right
    (isClosed_le E.smooth.continuous F.smooth.continuous)
  obtain ⟨U,V,hu,-,hsu,hlv,k⟩ := generalized_tube_lemma hs hl.isCompact
    (hk.isOpen_compl.preimage (show Continuous (fun x : TimeAxis × Phase p => x.1 • x.2) by fun_prop))
    (fun _ hx he => (h _ hx.1.1 _ hx.2 he).not_ge hx.1.2)
  obtain ⟨M,hM⟩ := (hs.image F.smooth.continuous).bddAbove
  obtain ⟨G,hG,hU,hp⟩ := bump hs hu hsu M
  refine ⟨G,hG,fun z hz q hq => k (a := (z,q)) ⟨hU hz,hlv hq⟩,fun z => ?_⟩
  change F z ≤ E z + G z
  by_cases hz : F z ≤ E z
  · exact hz.trans (le_add_of_nonneg_right (hG.nn z))
  have hz' := lt_of_not_ge hz
  have hm : z ∈ S :=
    ⟨subset_tsupport _ (lt_of_le_of_lt (hE.nn z) hz').ne',hz'.le⟩
  exact (hM ⟨z,hm,rfl⟩).trans (((hp z hm).le).trans (le_add_of_nonneg_left (hE.nn z)))

theorem exists_thick (A B : Tile p W) (r) :
    ∃ E, EdgeOK E ∧ Thick A B univ univ r E := by
  obtain ⟨M,hM⟩ := (A.compact_slab.image (ratio_continuous r)).bddAbove
  obtain ⟨E,hE,-,h⟩ := bump ((A.compact_slab.prod B.compact_slab).image
    (continuous_fst.div' continuous_snd)) isOpen_univ (subset_univ _) M
  exact ⟨E,hE,fun x hx y hy => (div_lt_iff₀' x.R_pos).mp
    ((hM ⟨x,hx.1,rfl⟩).trans_lt (h _ ⟨(x,y),⟨hx.1,hy.1⟩,rfl⟩))⟩

private lemma tube (hk : IsClosed K) (hl : IsClosed L)
    (h : Thick A B K L r E) :
    ∃ δ > 0, ∃ U V : Set TimeAxis, IsOpen U ∧ IsOpen V ∧
      A.patch K ⊆ U ∧ B.patch L ⊆ V ∧
      ∀ x ∈ U, ∀ y ∈ V, r + δ + δ < E.thick x y := by
  have hA := A.compact_patch hk
  have hB := B.compact_patch hl
  obtain ⟨s,hs,k⟩ := (hA.prod hB).exists_forall_le' (thick_cont E).continuousOn
    (a := r) (fun _ hz => h _ hz.1 _ hz.2)
  let δ := (s-r)/3
  have i : r + δ + δ < s := by unfold δ; linarith
  obtain ⟨U,V,hu,hv,hau,hbv,t⟩ := generalized_tube_lemma hA hB
    (isOpen_lt (continuous_const (y := r + δ + δ)) (thick_cont E))
    (fun z hz => i.trans_le (k z hz))
  exact ⟨δ,by unfold δ; linarith,U,V,hu,hv,hau,hbv,
    fun x hx y hy => t (a := (x,y)) ⟨hx,hy⟩⟩

private lemma guard {P Q : Seam} {δ : ℝ} {U V : Set TimeAxis}
    (h : ∀ x ∈ U, ∀ y ∈ V, a + b + δ + δ < E.thick x y)
    (hs : tsupport P ⊆ U) (ht : tsupport Q ⊆ V)
    (ha : Strength P (a+δ)) (hb : Strength Q (b+δ)) :
    Profile.Triangle P.transpose Q.transpose E := by
  apply triangle_of_base
  intro x y hx hy
  refine (add_le_add (ha _) (hb _)).trans ?_
  linarith only [h _ (hs (subset_tsupport _ hx.ne')) _ (ht (subset_tsupport _ hy.ne'))]

private lemma packet (A : Tile p W) (hk : MeasurableSet K)
    (ha : 0 ≤ a) (hu : IsOpen U)
    (h : A.heart ∩ of p ⁻¹' K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Seam, Packet (Duration.cut K (a • A.mark)) P ε ∧ tsupport P ⊆ U ∧
      Strength P (a+ε) := by
  let d := K.indicator (fun _ => a)
  let g (x : TimeAxis) := A.model x * d (of p x)
  have hs : Function.support g ⊆ A.heart ∩ of p ⁻¹' K := by
    intro x hx
    constructor
    · exact by_contra fun hh => hx (by simp [g,Tile.model,hh])
    · show of p x ∈ K
      exact by_contra fun hk => hx (by simp [g,d,hk])
  have hp (x) (hx : g x ≠ 0) : x.R * g x = a := by
    obtain ⟨hh,hk : of p x ∈ K⟩ := hs hx
    simp [g,Tile.model,d,hh,hk]
  have lift : Lift (Duration.cut K (a • A.mark)) g a := by
    refine ⟨fun x => ?_, A.measurable_model.mul
      ((measurable_const.indicator hk).comp measurable_of),?_,?_,?_⟩
    · by_cases hx : g x = 0
      · exact hx.ge
      · exact (mul_nonneg_iff_of_pos_left x.R_pos).mp ((hp _ hx).symm ▸ ha)
    · exact HasCompactSupport.of_support_subset_isCompact A.compact_slab
        (fun _ hx => A.body_sub (A.heart_sub (hs hx).1))
    · intro x
      by_cases hx : g x = 0
      · rwa [hx,mul_zero]
      exact (hp _ hx).le
    · filter_upwards [A.fold_model_ae,Lp.coeFn_smul a A.mark,
        Duration.cut_ae hk (a • A.mark)] with q hq e e'
      unfold g
      rw [fold_mul_pull,hq,e']
      by_cases h : q ∈ K
      · rw [indicator_of_mem h,e]
        simp [d,h,mul_comm]
      · simp [d,h]
  exact lift.packet_in density hε hu (hs.trans h)

/-- Triangle with restricted marks. -/
theorem guard_marks (hk : IsClosed K) (hl : IsClosed L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Thick A B K L (a+b) E) :
    TriangleF (Duration.cut K (a • A.mark)) (Duration.cut L (b • B.mark)) E := by
  obtain ⟨δ,hδ,U,V,hu,hv,hau,hbv,t⟩ := tube hk hl h
  apply triangleF_of_packet
  intro ε hε
  obtain ⟨P,hP,hs,hpa⟩ := packet A hk.measurableSet ha hu
    (fun _ hx => hau ⟨A.body_sub (A.heart_sub hx.1),hx.2⟩) (lt_min hε hδ)
  obtain ⟨Q,hQ,ht,hqb⟩ := packet B hl.measurableSet hb hv
    (fun _ hx => hbv ⟨B.body_sub (B.heart_sub hx.1),hx.2⟩) (lt_min hε hδ)
  exact ⟨P,Q,hP.mono (min_le_left ..),hQ.mono (min_le_left ..),
    guard t hs ht (hpa.mono (by gcongr; exact min_le_right ..))
      (hqb.mono (by gcongr; exact min_le_right ..))⟩

private lemma upper (hs : IsCompact S) (hu : IsOpen U) (hsu : S ⊆ U)
    (ha : 0 ≤ a) (hb : a < b) :
    ∃ P : Seam, EdgeOK P ∧ tsupport P ⊆ U ∧ Strength P b ∧
      ∀ x ∈ S, a < x.R * P x := by
  obtain ⟨V,hv,-,hsv,hvu⟩ := exists_compact_closed_between hs hu hsu
  obtain ⟨χ,e₁,e₀,hc,hχ⟩ := exists_continuous_one_zero_of_isCompact hs
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hsv)
  let c := (a+b)/2
  have hc0 : 0 ≤ c := by unfold c; linarith
  let g (x : TimeAxis) := χ x * (c / x.R)
  have cg : Continuous g := χ.continuous.mul (ratio_continuous c)
  have cp : HasCompactSupport g := hc.mul_right
  have nn (x) : 0 ≤ g x := mul_nonneg (hχ x).1 (div_nonneg hc0 x.R_pos.le)
  have supp : tsupport g ⊆ V := closure_minimal (by
    intro x hx; by_contra k
    have : χ x = 0 := e₀ (mt (@interior_subset _ _ _ x) k)
    exact hx (by simp [g,this])) hv.isClosed
  obtain ⟨Y,hy,-,hvy,hyu⟩ := exists_compact_closed_between hv hu hvu
  obtain ⟨M,hM⟩ := (hy.image TimeType.continuous_R).bddAbove
  have hm : 0 < max 1 M := lt_max_of_lt_left zero_lt_one
  let δ := (b-a)/4
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨P,hP,hpc,hpy,err⟩ := density.approx g cg cp nn _ isOpen_interior
    (supp.trans hvy) _ (div_pos hd hm)
  have bound (x) (hx : x ∈ Y) : |x.R * P x - χ x * c| ≤ δ := by
    have e : χ x * c = x.R * g x := by
      rw [show g x = _ from rfl, mul_left_comm x.R, mul_div_cancel₀ _ x.R_ne_zero]
    rw [e,← mul_sub,abs_mul,abs_of_pos x.R_pos]
    refine (mul_le_mul_of_nonneg
      (le_max_of_le_right (b := 1) (hM ⟨x,hx,rfl⟩)) (err x) x.R_pos.le (div_nonneg hd.le hm.le)).trans ?_
    exact (mul_div_cancel₀ _ hm.ne').le
  refine ⟨P,⟨hP,hpc⟩,hpy.trans (interior_subset.trans hyu),?_,?_⟩
  · intro x
    by_cases hx : P x = 0
    · rw [hx,mul_zero]; exact ha.trans hb.le
    have h := (abs_le.mp (bound _ (interior_subset (hpy (subset_tsupport _ hx))))).2
    have i := mul_le_of_le_one_left hc0 (hχ x).2
    unfold c δ at *
    linarith only [h,i,hb]
  · intro x hx
    have h := (abs_le.mp (bound _ (interior_subset (hvy (interior_subset (hsv hx)))))).1
    rw [e₁ hx,Pi.one_apply,one_mul] at h
    unfold c δ at h
    linarith only [h,hb]

private lemma fiber (hs : IsCompact S) {R : Set (TimeAxis × TimeAxis)}
    (hR : IsOpen R) (h : ∀ x ∈ S, ∀ y ∈ B.slab, of p y = q → (x,y) ∈ R) :
    ∃ L ∈ 𝓝 q, IsClosed L ∧ ∀ x ∈ S, ∀ y ∈ B.patch L, (x,y) ∈ R := by
  have bad := (((hs.prod B.compact_slab).inter_right hR.isClosed_compl).image
    ((continuous_of (p := p)).comp continuous_snd)).isClosed
  obtain ⟨L,hq,hL,k⟩ := exists_mem_nhds_isClosed_subset
    (bad.isOpen_compl.mem_nhds (x := q) (by
      rintro ⟨⟨x,y⟩,⟨⟨hx,hy⟩,hn⟩,e⟩
      exact hn (h x hx y hy e)))
  exact ⟨L,hq,hL,fun x hx y hy => by_contra fun hn =>
    k hy.2 ⟨(x,y),⟨⟨hx,hy.1⟩,hn⟩,rfl⟩⟩

private lemma edgeOK_shift (h : EdgeOK E) (y) : EdgeOK (shift E y) :=
  ⟨shift_nonneg h.nn y, shift_compact h.compact y⟩

private lemma deck_unit {w : WeilGroup p} (hw : w ∈ W.kernel p) : (deck w).R = 1 := by
  simp [TimeType.R,(W.mem_kernel.mp hw).1]

private lemma covers (hk : IsClosed K) {z} (hz : z ∈ B.slab)
    (h : ∀ x ∈ A.patch K, a < x.R * E x) :
    ∃ L ∈ 𝓝 (of p z), IsClosed L ∧ Thick A B K L a (shift E z) := by
  apply fiber (A.compact_patch hk) (isOpen_lt continuous_const (thick_cont _))
  intro x hx y hy e
  change a < x.R * shift E z (x/y)
  obtain ⟨w,hw,rfl⟩ := B.same_phase hy hz e
  rw [shift_apply, ← mul_assoc, div_mul_cancel]
  simpa only [TimeType.mul_R,deck_unit hw,mul_one] using h _ (A.kernel_patch hw hx)

/-- For the triangle through a third tile `C`. -/
theorem guard_pair (hk : IsClosed K) (hl : IsClosed L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Thick A B K L (a+b) E) (hq : q ∈ C.hull) :
    ∃ N ∈ 𝓝 q, IsClosed N ∧ ∃ P Q : Seam, EdgeOK P ∧ EdgeOK Q ∧
      Thick A C K N a P ∧ Thick B C L N b Q ∧
      Profile.Triangle P.transpose Q.transpose E := by
  obtain ⟨z,hz,rfl⟩ := hq
  obtain ⟨δ,hδ,U,V,hu,hv,hau,hbv,t⟩ := tube hk hl h
  obtain ⟨P,hP,hs,hpa,hg⟩ := upper (A.compact_patch hk) hu hau ha
    (lt_add_of_pos_right _ hδ)
  obtain ⟨Q,hQ,ht,hqb,hd⟩ := upper (B.compact_patch hl) hv hbv hb
    (lt_add_of_pos_right _ hδ)
  obtain ⟨M,hm,hM,hmp⟩ := covers hk hz hg
  obtain ⟨N,hn,hN,hnq⟩ := covers hl hz hd
  exact ⟨_,inter_mem hm hn,hM.inter hN,_,_,edgeOK_shift hP z,edgeOK_shift hQ z,
    hmp.restrict Subset.rfl inter_subset_left,
    hnq.restrict Subset.rfl inter_subset_right,
    triangle_shift (guard t hs ht hpa hqb) z⟩

private lemma cheap (ha : 0 ≤ a) (hb : a * A.cost < b) :
    ∃ E : Seam, EdgeOK E ∧ E.mu < b ∧ ∀ x ∈ A.slab, a < x.R * E x := by
  obtain ⟨r,hr,hrb⟩ := exists_between ((lt_div_iff₀ A.cost_pos).mpr hb)
  have hd := sub_pos.mpr ((lt_div_iff₀ A.cost_pos).mp hrb)
  obtain ⟨Y,hy,-,hsy,-⟩ := exists_compact_closed_between A.compact_slab isOpen_univ (subset_univ _)
  obtain ⟨M,hM⟩ := (hy.image (ratio_continuous r)).bddAbove
  have hm : 0 < max 1 M := lt_max_of_lt_left zero_lt_one
  obtain ⟨U,hsu,hu,-,herr⟩ := A.compact_slab.measurableSet.exists_isOpen_sdiff_lt (μ := volume)
    A.compact_slab.measure_lt_top.ne (ENNReal.ofReal_pos.mpr (div_pos hd hm)).ne'
  obtain ⟨E,hE,heu,hstr,h⟩ := upper A.compact_slab (hu.inter isOpen_interior)
    (subset_inter hsu hsy) ha hr
  refine ⟨E,hE,?_,h⟩
  have he : (∫ x in U \ A.slab, E x) < b - r * A.cost := by
    refine (Real.le_norm_self _).trans_lt ((norm_setIntegral_le_of_norm_le_const
      (C := max 1 M) (herr.trans ENNReal.ofReal_lt_top) ?_).trans_lt
        ((lt_div_iff₀' hm).mp (ENNReal.toReal_lt_of_lt_ofReal herr)))
    intro x _
    rw [Real.norm_of_nonneg (show 0 ≤ E x from hE.nn x)]
    by_cases hx : E x = 0
    · rw [hx]; exact hm.le
    have hy := interior_subset (heu (subset_tsupport _ hx)).2
    exact (hstr.div x).trans (le_max_of_le_right (hM ⟨x,hy,rfl⟩))
  have hl : (∫ x in A.slab, E x) ≤ r * A.cost := by
    rw [A.cost_eq,← integral_const_mul]
    exact setIntegral_mono_on E.integrable.integrableOn (A.integrable_slab.const_mul _)
      A.compact_slab.measurableSet (fun x _ => by simpa [div_eq_mul_inv] using hstr.div x)
  rw [setIntegral_sdiff A.compact_slab.measurableSet E.integrable.integrableOn hsu,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hx => by_contra fun k => hx (heu (subset_tsupport _ k)).1),
    ← Profile.mu] at he
  linarith only [hl,he]

theorem trial_upper (ha : 0 ≤ a) (hb : a * A.cost < b) (hq : q ∈ B.hull) :
    ∃ L ∈ 𝓝 q, IsClosed L ∧ ∃ E : Seam, EdgeOK E ∧ E.mu < b ∧
      Thick A B univ L a E := by
  obtain ⟨z,hz,rfl⟩ := hq
  obtain ⟨E,hE,hb,h⟩ := cheap ha hb
  obtain ⟨L,hq,hL,ht⟩ := covers (A := A) isClosed_univ hz (fun x hx => h x hx.1)
  exact ⟨L,hq,hL,_,edgeOK_shift hE z,(shift_mu E z).trans_lt hb,ht⟩

private lemma large (ha : 0 < a) (hb : b < a * A.cost) :
    ∃ E : Seam, EdgeOK E ∧ b < E.mu ∧ tsupport E ⊆ A.heart ∧
      ∀ x, x.R * E x < a := by
  obtain ⟨r,hr,hra⟩ := exists_between (max_lt ha ((div_lt_iff₀ A.cost_pos).mpr hb))
  obtain ⟨hr0,hrb⟩ := max_lt_iff.mp hr
  obtain ⟨E,hE,hs,ht⟩ := packet A .univ hr0.le A.open_heart inter_subset_left
    (half_pos (sub_pos.mpr hra))
  rw [Duration.cut_univ] at hE
  refine ⟨E,⟨hE.nonneg,hE.compact⟩,?_,hs,fun x => (ht x).trans_lt (by linarith)⟩
  rw [hE.mass_eq,Duration.mass_smul]
  exact (div_lt_iff₀ A.cost_pos).mp hrb

private lemma ts_shift {z y} (hz : z ∈ tsupport (shift E y)) :
    z * y ∈ tsupport E := by
  have : (shift E y).toProfile.toFun = E ∘ (· * y) := funext (shift_apply E y)
  rw [this] at hz
  exact tsupport_comp_subset_preimage E (continuous_id.mul continuous_const) hz

theorem trial_lower (ha : 0 < a) (hb : b < a * A.cost) (hq : q ∈ B.hull) :
    ∃ L ∈ 𝓝 q, IsClosed L ∧ ∃ E : Seam, EdgeOK E ∧ b < E.mu ∧
      Thin A B L a E ∧ Miss A.vividᶜ (B.hull ∩ L) E := by
  obtain ⟨z,hz,rfl⟩ := hq
  obtain ⟨E,hE,he,hs,ht⟩ := large ha hb
  let F := shift E z
  have hF := edgeOK_shift hE z
  obtain ⟨L,hq,hL,k⟩ := fiber (B := B) (q := of p z) hF.compact.hasCompactSupport
    ((A.open_heart.preimage (continuous_fst.mul continuous_snd)).inter
      (isOpen_lt ((thick_cont F).comp ((continuous_fst.mul continuous_snd).prodMk continuous_snd))
        (continuous_const (y := a)))) (by
          intro x hx y hy e
          change x * y ∈ A.heart ∧ F.thick (x*y) y < a
          obtain ⟨w,hw,rfl⟩ := B.same_phase hz hy e.symm
          rw [← mul_assoc]
          refine ⟨(A.heart_deck (hs (ts_shift hx)) w).mpr hw, ?_⟩
          rw [Profile.thick, TimeType.mul_R, deck_unit hw, mul_one,
            mul_assoc, mul_div_cancel_right, show F = _ from rfl, shift_apply]
          exact ht _)
  refine ⟨L,hq,hL,F,hF,he.trans_eq (shift_mu E z).symm,?_,?_⟩
  · intro x hx y hy _
    obtain ⟨i,j⟩ := k x hx y hy
    exact ⟨A.body_sub (A.heart_sub i),le_of_lt j⟩
  · rintro x hx _ ⟨⟨y,hy,rfl⟩,hq⟩ hh
    exact hh ⟨_,(k x hx y ⟨hy,hq⟩).1,rfl⟩

end BSD.P3.Absolute.Ground

end OAI.NumberTheory.BirchSwinnertonDyer

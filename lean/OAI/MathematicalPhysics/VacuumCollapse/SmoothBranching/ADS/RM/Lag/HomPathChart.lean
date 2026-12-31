module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.HomTransCompensate
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereAreaStereo

/-!
# Lag kernel geometry

## Chart densities at short lag

Change of variables from chart velocity to frame velocity. Explicit
formula away from zero lag; division extends smoothly across zero lag
where it reduces to the change-of-frame matrix. A compact inverse
function argument then allows the change of variables throughout the
support and constructs a smooth density, also computing it at zero lag.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped Extensions.Matrix

open Set Filter MeasureTheory
open scoped ContDiff Topology FastInstances FastInstances.Elementwise Matrix Matrix.Norms.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {P E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Inverse stereographic coordinate at the group unit, in our scaling. -/
def unst (q : S3) := (2 : ℝ) • sph.stereo true q

abbrev sheet : Set S3 := (sph.stereo true).source

theorem open_sheet : IsOpen sheet := (sph.stereo true).open_source

theorem stereo_mem (v) : stereo v ∈ sheet :=
  (sph.stereo true).map_target (by rw [sph.stereo_target]; trivial)

theorem sheet_one : (1 : S3) ∈ sheet := stereo_zero ▸ stereo_mem 0

theorem stereo_unst {q} (hq : q ∈ sheet) : stereo (unst q) = q := by
  rw [stereo, unst, smul_smul, show 1/2 * (2:ℝ) = 1 by norm_num, one_smul,
    (sph.stereo _).left_inv hq]

theorem unst_stereo (v) : unst (stereo v) = v := by
  rw [stereo, unst, (sph.stereo _).right_inv (by rw [sph.stereo_target]; trivial),
    smul_smul, show (2:ℝ) * (1/2) = 1 by norm_num, one_smul]

theorem unst_one : unst 1 = 0 := by rw [← stereo_zero, unst_stereo]

theorem Plot.unst_cd {q : P → S3} {x} (h : Plot q x) (hx : q x ∈ sheet) :
    ContDiffAt ℝ ∞ (fun y => unst (q y)) x :=
  (contDiffAt_const (c := (2:ℝ))).smul (h.post ((sph.isChart true ∞).cdAt hx).cmAt)

namespace Roll

abbrev Param := V 3 × ℝ
abbrev Data := Param × V 3

variable (pt : V 3 → S3)

def step (w : Data) :=
  pt (w.1.1 - w.1.2 • w.2) * (pt w.1.1)⁻¹

def roll : Data → V 3 :=
  Division.quot (fun w => -w.1.2) (fun w => unst (step pt w))

theorem step_zero (x u) : step pt ((x, 0), u) = 1 := by simp [step]

theorem unst_zero (w : Data) : -w.1.2 = 0 → unst (step pt w) = 0 := by
  rcases w with ⟨⟨x, l⟩, u⟩
  rintro (h : -l = 0)
  rw [neg_eq_zero.mp h, step_zero, unst_one]

theorem lands {w : Data} (hw : step pt w ∈ sheet) :
    sample (pt w.1.1) w.1.2 (roll pt w) = pt (w.1.1 - w.1.2 • w.2) := by
  have he : -w.1.2 • roll pt w = unst (step pt w) :=
    Division.smul_quot (f := fun w : Data => -w.1.2) (g := fun w => unst (step pt w))
      (unst_zero pt w)
  rw [sample, he, stereo_unst hw, step, inv_mul_cancel_right]

variable {pt} (hp : Cd (flat 3) S3 ∞ pt)
include hp

theorem pt_cd : ContDiff ℝ ∞ (sph.incl ∘ pt) :=
  cm_flat_iff.mp (sph.cm_incl.comp hp)

theorem step_plot (w) : Plot (step pt) w := by
  refine Plot.mul ?_ (Plot.inv ?_)
  · exact (pt_cd hp).contDiffAt.comp w
      (contDiffAt_fst.fst.sub (contDiffAt_fst.snd.smul contDiffAt_snd))
  · exact (pt_cd hp).contDiffAt.comp w contDiffAt_fst.fst

omit hp in
theorem sheet_zero (x u) : step pt ((x, 0), u) ∈ sheet := by rw [step_zero]; exact sheet_one

theorem cd {w} (hw : step pt w ∈ sheet) : ContDiffAt ℝ ∞ (roll pt) w := by
  refine Division.contDiffAt_quot le_rfl contDiffAt_fst.snd.neg ?_ ?_
    (.of_forall (unst_zero pt))
  · simpa using (step_plot hp w).unst_cd hw
  · let Q : Data →L[ℝ] ℝ := -((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
    change fderiv ℝ Q w ≠ 0
    rw [Q.hasFDerivAt.fderiv]
    intro h
    have : -(1:ℝ) = 0 := DFunLike.congr_fun h ((0, 1), 0)
    norm_num at this

/-- Frame velocity at zero lag. -/
def frameMatrix (pt : V 3 → S3) (x : V 3) : Mat 3 3 :=
  S3.coframe (pt x) * jac (flat 3) S3 pt x

theorem boundary (x u) :
    roll pt ((x, 0), u) = frameMatrix pt x *ᵥ u := by
  let path (t : ℝ) : Data := ((x, -t), u)
  have hp0 : path 0 = ((x, 0), u) := by simp [path]
  have hs : step pt (path 0) ∈ sheet := hp0.symm ▸ sheet_zero x u
  have hc : ContDiffAt ℝ ∞ path 0 :=
    (contDiffAt_const.prodMk contDiffAt_id.neg).prodMk contDiffAt_const
  have hd := ((cd hp hs).comp 0 hc).differentiableAt (by simp)
  have hv : HasDerivAt (fun t => t • roll pt (path t)) (roll pt ((x, 0), u)) 0 := by
    simpa [hp0] using! (hasDerivAt_id' _).smul hd.hasDerivAt
  have hx : HasDerivAt (fun t : ℝ => (pt (x + t • u)).1)
      (S3.basisAt (pt x) (roll pt ((x, 0), u))) 0 := by
    apply (((mulQB.flip (pt x).1).hasFDerivAt).comp_hasDerivAt _
      (stereo_deriv hv (by simp))).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually
      ((step_plot hp _).continuousAt.eventually (open_sheet.mem_nhds hs))]
      with t ht
    have he := lands pt ht
    change _ = (stereo _ * pt x).1
    simpa only [sample, path, neg_neg, neg_smul, sub_neg_eq_add] using! congrArg sph.incl he.symm
  have hd : HasFDerivAt (sph.incl ∘ pt) (fderiv ℝ (sph.incl ∘ pt) x) (x + (0:ℝ) • u) := by
    rw [zero_smul, add_zero]
    exact ((pt_cd hp).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hh : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)
  have hder := hd.comp_hasDerivAt _ hh
  have he := hx.unique hder
  rw [frameMatrix, ← Matrix.mulVec_mulVec, S3.coframe_mulVec,
    sph.frame_jac ((hp x).of_le (by simp)), mderiv_flat, ← he, S3.mulQ_inv_basis,
    imQ_packQ]

def lift (pt : V 3 → S3) (w : Data) := (w.1, roll pt w)

def factor (pt : V 3 → S3) (w : Data) :=
  (fderiv ℝ (fun u => roll pt (w.1, u)) w.2).det

theorem cd_factor {w} (hw : step pt w ∈ sheet) : ContDiffAt ℝ ∞ (factor pt) w := by
  have he : Matrix.det ∘ ⇑(matCL 3 3).symm = fun L => L.det :=
    funext fun L => LinearMap.det_toMatrix' L.toLinearMap
  have hm : ContDiff ℝ ∞ (fun L : V 3 →L[ℝ] V 3 => L.det) :=
    he ▸ contDiff_det.comp (matCL 3 3).symm.contDiff
  have hg : ContDiffAt ℝ ∞ (Function.uncurry (fun (w : Data) u => roll pt (w.1, u)))
      (w, w.2) := (cd hp hw).comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact hm.contDiffAt.comp _ (hg.fderiv contDiffAt_snd (by simp))

theorem boundary_factor (x u) : factor pt ((x, 0), u) = (frameMatrix pt x).det := by
  have he : (fun v => roll pt ((x, 0), v)) = ⇑(matCL _ _ (frameMatrix pt x)) :=
    funext (boundary hp x)
  simp only [factor, he, ContinuousLinearMap.fderiv]
  exact LinearMap.det_toLin' _

def Good (pt : V 3 → S3) (w : Data) := step pt w ∈ sheet ∧ factor pt w ≠ 0

theorem good_nhd {w} (hw : Good pt w) : ∀ᶠ y in 𝓝 w, Good pt y :=
  ((step_plot hp w).continuousAt.eventually (open_sheet.mem_nhds hw.1)).and
    ((cd_factor hp hw.1).continuousAt.eventually_ne hw.2)

theorem strict {w} (hw : Good pt w) :
    ∃ e : Data ≃L[ℝ] Data, HasStrictFDerivAt (lift pt) (e : Data →L[ℝ] Data) w := by
  rcases w with ⟨p, u⟩
  let D := fderiv ℝ (roll pt) (p, u)
  let L : Data →L[ℝ] Data := (ContinuousLinearMap.fst ℝ _ _).prod D
  have hd := cd hp hw.1
  have hr := (hd.differentiableAt (by simp)).hasFDerivAt
  have hL : HasStrictFDerivAt (lift pt) L (p, u) :=
    (contDiffAt_fst.prodMk hd).hasStrictFDerivAt' (hasFDerivAt_fst.prodMk hr) (by simp)
  have hi : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a, v⟩ hn
    have ha : a = 0 := congrArg Prod.fst hn
    subst a
    refine Prod.ext rfl ?_
    let d := fderiv ℝ (fun v => roll pt (p, v)) u
    have he : d v = D (0, v) :=
      DFunLike.congr_fun (hr.comp u ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id u))).fderiv v
    apply (d.toContinuousLinearEquivOfDetNeZero hw.2).injective
    change d v = d 0
    rw [he, map_zero]
    exact congrArg Prod.snd hn
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv, hL⟩

omit hp in
theorem cutoff [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K)
    (h : U ∈ 𝓝ˢ K) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ x, η x ∈ Icc 0 1) ∧ tsupport η ⊆ U ∧ (∀ᶠ x in 𝓝ˢ K, η x = 1) := by
  obtain ⟨V, hV, hKV, hVU⟩ := mem_nhdsSet_iff_exists.mp h
  obtain ⟨D, hD, hKD, hDV⟩ := exists_compact_between hK hV hKV
  obtain ⟨f, hs, hf, hfr⟩ :=
    (isOpen_interior (s := D)).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨a, ha, he⟩ := hK.exists_forall_le' hf.continuous.continuousOn
    (fun x hx => (hfr (mem_range_self x)).1.lt_of_ne' (hs.ge (hKD hx)))
  let η x := Real.smoothTransition (f x / (a/2))
  have inc : Function.support η ⊆ D := by
    apply subset_trans _ interior_subset
    rw [← hs]
    intro x hx hn
    exact hx (by simp [η, hn])
  refine ⟨η, Real.smoothTransition.contDiff.comp (hf.div_const _),
    HasCompactSupport.of_support_subset_isCompact hD inc,
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    (closure_minimal inc hD.isClosed).trans (hDV.trans hVU), ?_⟩
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  filter_upwards [hf.continuous.continuousAt.eventually
    (lt_mem_nhds ((half_lt_self ha).trans_le (he x hx)))] with y hy
  exact Real.smoothTransition.one_of_one_le ((one_le_div (half_pos ha)).mpr hy.le)

variable {C U : Set Data}
theorem localize (hC : IsCompact C) (hg : ∀ w ∈ C, Good pt w)
    (hi : InjOn (lift pt) C) (hU : U ∈ 𝓝ˢ C) :
    ∃ D η, IsOpen D ∧ tsupport η ⊆ D ∧ (∀ w ∈ D, Good pt w ∧ w ∈ U) ∧
      InjOn (lift pt) D ∧ ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ w ∈ C, η w = (1 : ℝ)) ∧
      lift pt '' {w | η w = 1} ∈ 𝓝ˢ (lift pt '' C) := by
  obtain ⟨W, hW, hI⟩ := hi.exists_mem_nhdsSet hC
    (fun w hw => continuousAt_fst.prodMk (cd hp (hg w hw).1).continuousAt)
    (fun w hw => by
      obtain ⟨e, he⟩ := strict hp (hg w hw)
      exact ⟨_, (he.toOpenPartialHomeomorph _).open_source.mem_nhds
        he.mem_toOpenPartialHomeomorph_source, (he.toOpenPartialHomeomorph _).injOn⟩)
  have hn : {w | Good pt w} ∈ 𝓝ˢ C :=
    mem_nhdsSet_iff_forall.mpr fun w hw => good_nhd hp (hg w hw)
  obtain ⟨D, hD, hCD, hsub⟩ :=
    mem_nhdsSet_iff_exists.mp (inter_mem hW (inter_mem hn hU))
  obtain ⟨η, hη, hK, _, ht, he⟩ := cutoff hC (hD.mem_nhdsSet.mpr hCD)
  replace he := eventually_nhdsSet_iff_forall.mp he
  refine ⟨D, η, hD, ht, fun w hw => (hsub hw).2, hI.mono (hsub.trans inter_subset_left),
    hη, hK, fun w hw => (he w hw).self_of_nhds, mem_nhdsSet_iff_forall.mpr ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨_, hh⟩ := strict hp (hg w hw)
  rw [← hh.map_nhds_eq_of_equiv]
  exact image_mem_map (he w hw)

def weight (pt : V 3 → S3) (L : Lag E F) (η : Data → ℝ) (w : Data) :=
  η w • |factor pt w| • L.near (pt w.1.1) w.1.2 (roll pt w)

omit hp in
theorem weight_support {L : Lag E F} {η : Data → ℝ} {w}
    (hn : weight pt L η w ≠ 0) : w ∈ tsupport η :=
  subset_closure (show η w ≠ 0 from fun he => hn (by rw [weight, he, zero_smul]))

theorem cd_weight {L : Lag E F} (h : L.Valid) {η} (hη : ContDiff ℝ ∞ η)
    (hg : ∀ w ∈ tsupport η, Good pt w) :
    ContDiff ℝ ∞ (weight pt L η) := by
  refine contDiff_iff_contDiffAt.mpr fun w => ?_
  by_cases hw : w ∈ tsupport η
  · obtain ⟨hs, hn⟩ := hg w hw
    exact hη.contDiffAt.smul (((cd_factor hp hs).norm ℝ hn).smul
      (h.near_plot ((pt_cd hp).contDiffAt.comp _ contDiffAt_fst.fst)
        contDiffAt_fst.snd (cd hp hs)))
  · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hw]
      with _ hn using not_ne_iff.mp fun h => hn (weight_support h)

omit hp in
private theorem changeV {s : Set (V 3)} (hs : MeasurableSet s)
    {m : V 3 → V 3}
    (hd : ∀ u ∈ s, HasFDerivWithinAt m (fderiv ℝ m u) s u)
    (hm : InjOn m s)
    (g k : V 3 → F)
    (hpre : ∀ v ∉ m '' s, g v = 0)
    (hval : ∀ u ∈ s, |(fderiv ℝ m u).det| • g (m u) = k u)
    (hout : ∀ u ∉ s, k u = 0) :
    (∫ v, g v) = ∫ u, k u :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero hpre).symm.trans
    ((integral_image_eq_integral_abs_det_fderiv_smul _ hs hd hm g).trans
      ((setIntegral_congr_fun hs hval).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero hout)))

theorem integral {L : Lag E F} (h : L.Valid) {η : Data → ℝ} {D}
    (hD : IsOpen D) (hs : tsupport η ⊆ D)
    (hg : ∀ w ∈ D, Good pt w) (hi : InjOn (lift pt) D)
    (x l) (he : ∀ v, slow v → ((x, l), v) ∈ lift pt '' {w | η w = 1})
    (f : S3 → E) :
    (∫ v, L.near (pt x) l v (f (sample (pt x) l v))) =
      ∫ u, weight pt L η ((x, l), u) (f (pt (x - l • u))) := by
  let j (u : V 3) := ((x, l), u)
  let V := j ⁻¹' D
  let m u := roll pt (j u)
  let g (v : SmoothBranching.V 3) := L.near (pt x) l v (f (sample (pt x) l v))
  have hV : MeasurableSet V :=
    (hD.preimage (continuous_const.prodMk continuous_id)).measurableSet
  have hm : InjOn m V :=
    fun u hu v hv he => congrArg Prod.snd
      (hi (x₁ := j u) (x₂ := j v) hu hv (Prod.ext rfl he))
  have hd u (hu : u ∈ V) : HasFDerivWithinAt m (fderiv ℝ m u) V u :=
    (((cd hp (hg _ hu).1).comp u
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
        |>.hasFDerivAt.hasFDerivWithinAt
  have pre v (hv : L.near (pt x) l v ≠ 0) : ∃ u ∈ V, η (j u) = 1 ∧ m u = v := by
    obtain ⟨⟨p, u⟩, hw, ee⟩ := he v (h.near_supp hv).2
    have ep : p = (x, l) := congrArg Prod.fst ee
    subst p
    change η (j u) = 1 at hw
    have hu : j u ∈ Function.support η := hw.trans_ne one_ne_zero
    exact ⟨u, hs (subset_closure hu), hw, congrArg Prod.snd ee⟩
  refine changeV hV hd hm g (fun u => weight pt L η (j u) (f (pt (x - l • u)))) ?_ ?_ ?_
  · intro v hv
    have hz : L.near (pt x) l v = 0 := not_ne_iff.mp fun hn =>
      let ⟨u, hu, _, he⟩ := pre v hn
      hv ⟨u, hu, he⟩
    simp [g, hz]
  · intro u hu
    have hy : sample (pt x) l (m u) = pt (x - l • u) :=
      lands pt (w := j u) ((hg _ hu).1)
    unfold weight
    rw [← hy, smul_apply, smul_apply]
    change _ = η (j u) • |(fderiv ℝ m u).det| • g (m u)
    by_cases hz : L.near (pt x) l (m u) = 0
    · simp [g, hz]
    · obtain ⟨v, hv, hη, ee⟩ := pre _ hz
      rw [hm hv hu ee] at hη
      rw [hη, one_smul]
  · intro u hu
    have hz : weight pt L η (j u) = 0 :=
      not_ne_iff.mp fun hn => hu (hs (weight_support hn))
    rw [hz]
    rfl

/-- Roll the kernel in a chart around a compact set. A further
amplitude support constraint is optional (`U`). -/
theorem chart {L : Lag E F} (h : L.Valid) {K} (hK : IsCompact K)
    (R : V 3 → Mat 3 3) (hc : Continuous R)
    (hr : ∀ x ∈ K, frameMatrix pt x * R x = 1)
    (hu : ∀ x ∈ K, ∀ v, slow v → U ∈ 𝓝 ((x, 0), R x *ᵥ v)) :
    ∃ X ∈ 𝓝ˢ K, ∃ δ : ℝ, 0 < δ ∧ ∃ A,
      NearChart L pt X δ A ∧
      (∀ x l u, A (x, l, u) ≠ 0 → ((x, l), u) ∈ U) ∧
      (∀ x ∈ K, ∀ u, A (x, 0, u) =
        |(frameMatrix pt x).det| • L.near (pt x) 0 (frameMatrix pt x *ᵥ u)) := by
  let j (p : V 3 × V 3) : Data := ((p.1, 0), R p.1 *ᵥ p.2)
  let C := j '' (K ×ˢ {v | slow v})
  have hC : IsCompact C :=
    (hK.prod isCompact_slow).image
      ((continuous_fst.prodMk continuous_const).prodMk
        ((hc.comp continuous_fst).matrix_mulVec continuous_snd))
  have hU : U ∈ 𝓝ˢ C := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro _ ⟨⟨x, v⟩, hm, rfl⟩
    exact hu x hm.1 v hm.2
  have he x (hx : x ∈ K) v : lift pt (j (x, v)) = ((x, 0), v) := by
    simp [lift, j, boundary hp, Matrix.mulVec_mulVec, hr x hx]
  have hi : InjOn (lift pt) C := by
    rintro _ ⟨⟨x, u⟩, hu, rfl⟩ _ ⟨⟨y, v⟩, hv, rfl⟩ hh
    rw [he x hu.1, he y hv.1] at hh
    cases hh; rfl
  have hg : ∀ w ∈ C, Good pt w := by
    rintro _ ⟨⟨x, u⟩, hu, rfl⟩
    refine ⟨sheet_zero _ _, ?_⟩
    dsimp only [j]
    rw [boundary_factor hp]
    intro hn
    apply zero_ne_one' ℝ
    rw [← Matrix.det_one (n := Fin 3), ← hr x hu.1, Matrix.det_mul, hn, zero_mul]
  obtain ⟨D, η, hD, ht, hg', hi', hη, hηK, hone, hrect⟩ := localize hp hC hg hi hU
  have hw : ((K ×ˢ {(0:ℝ)}) ×ˢ {v | slow v}) ⊆ lift pt '' C := by
    rintro ⟨⟨x, r⟩, v⟩ ⟨⟨hx, hr⟩, hv⟩
    rcases mem_singleton_iff.mp hr with rfl
    exact ⟨_, mem_image_of_mem _ (show (x, v) ∈ _ from ⟨hx, hv⟩), he x hx v⟩
  replace hrect := nhdsSet_mono hw hrect
  rw [(hK.prod isCompact_singleton).nhdsSet_prod_eq isCompact_slow,
    hK.nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton] at hrect
  obtain ⟨W, hW, B, hB, hsub⟩ := mem_prod_iff.mp hrect
  obtain ⟨X, hX, S, hS, hW⟩ := mem_prod_iff.mp hW
  obtain ⟨δ, hδ, hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  refine ⟨X, hX, δ, hδ, fun w => weight pt L η ((w.1, w.2.1), w.2.2), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (cd_weight hp h hη (fun w hw => (hg' w (ht hw)).1)).comp
      ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd)
  · have hK' : HasCompactSupport (weight pt L η) :=
      HasCompactSupport.of_support_subset_isCompact hηK (fun _ hn => weight_support hn)
    exact hK'.comp_homeomorph (Homeomorph.prodAssoc _ _ _).symm
  · intro x l hx hl hl' f
    have hs : l ∈ S := hδ' (by simpa [abs_of_pos hl])
    exact integral hp h hD ht (fun w hw => (hg' w hw).1) hi' x l
      (fun _ hv => hsub ⟨hW ⟨hx, hs⟩, subset_of_mem_nhdsSet hB hv⟩) f
  · exact fun _ _ _ hn => (hg' _ (ht (weight_support hn))).2
  · intro x hx u
    dsimp only [weight]
    rw [boundary_factor hp, boundary hp]
    by_cases hz : L.near (pt x) 0 (frameMatrix pt x *ᵥ u) = 0
    · simp [hz]
    · have hj : ((x, 0), u) ∈ C :=
        ⟨(x, frameMatrix pt x *ᵥ u), ⟨hx, (h.near_supp hz).2⟩, by
          simp [j, Matrix.mulVec_mulVec, mul_eq_one_comm.mp (hr x hx)]⟩
      rw [hone _ hj, one_smul]

end Roll

namespace Valid
variable {L : Lag E F}

theorem atlas [LocalGeoAPI] (h : L.Valid) (s : SPatch) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ A,
    NearChart L s.pt {x | ‖x‖ ≤ 1 / 3} δ A ∧
    ∀ x u, ‖x‖ ≤ 1 / 3 →
      A (x, 0, u) = |(s.cot x).det| • L.near (s.pt x) 0 ((s.cot x)ᵀ *ᵥ u) := by
  have hK : IsCompact {x : V 3 | ‖x‖ ≤ 1 / 3} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : V 3) (1/3)
  have hr x : Roll.frameMatrix s.pt x = (s.cot x)ᵀ := s.jac_pt x
  obtain ⟨X, hX, δ, hδ, A, ha, _, he⟩ := Roll.chart s.cd_pt h hK
    (fun x => (s.freq x)ᵀ) s.contDiff_freq.continuous.matrix_transpose
    (fun x _ => by rw [hr, ← Matrix.transpose_mul, s.freq_cot, Matrix.transpose_one])
    (fun _ _ _ _ => univ_mem)
  refine ⟨δ, hδ, A, ⟨ha.smooth, ha.compact,
    fun hx => ha.formula (subset_of_mem_nhdsSet hX hx)⟩,
    fun x u hx => ?_⟩
  rw [he x hx, hr, Matrix.det_transpose]

theorem center (h : L.Valid) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ A,
    NearChart L S3.exp {x | rad x ≤ δ} δ A ∧
    ∀ x l u, 1 / 2 < rad u → A (x, l, u) = 0 := by
  have hr x (hx : x ∈ ({0} : Set (V 3))) :
      Roll.frameMatrix S3.exp x * 1 = 1 := by
    rw [mem_singleton_iff.mp hx, mul_one, Roll.frameMatrix,
      S3.exp_zero, S3.jac_exp_zero, S3.coframe_mul_frame]
  have hu (x : V 3) (v) (hv : slow v) :
      {w : Roll.Data | rad w.2 < 1/2} ∈ 𝓝 ((x, 0), (1 : Mat 3 3) *ᵥ v) := by
    rw [Matrix.one_mulVec]
    exact (isOpen_lt (continuous_rad.comp continuous_snd) continuous_const).mem_nhds
      (lt_of_le_of_lt hv (by norm_num))
  obtain ⟨X, hX, d, hd, A, ha, he, _⟩ := Roll.chart S3.cd_exp h isCompact_singleton
    (fun _ => 1) continuous_const hr (fun x _ => hu x)
  rw [nhdsSet_singleton] at hX
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hX
  refine ⟨min d r, lt_min hd hr, A, ⟨ha.smooth, ha.compact, ?_⟩,
    fun _ _ _ hv => not_ne_iff.mp fun hn => hv.not_gt (he _ _ _ hn)⟩
  intro x l hx hl hl'
  apply ha.formula _ hl (le_min_iff.mp hl').1
  exact hs (by simpa using (norm_le_rad x).trans (le_min_iff.mp hx).2)

end Valid

/-!
## Smooth delayed kernels

Change of variables for the image of a compactly supported density in
rotated, dilated stereographic coordinates. Gives delayed-lag densities
on the whole sphere. Finishes the lag-chart API.

-/

theorem integral_affine (f : V 3 → E) (a) {c : ℝ} (hc : c ≠ 0) :
    (∫ v, f v) = |c|^3 • ∫ v, f (a + c • v) := by
  rw [volume.integral_comp_smul (fun v => f (a+v)), integral_add_left_eq_self,
    abs_inv, abs_pow, show Module.finrank ℝ (V 3) = 3 by simp [V],
    smul_inv_smul₀ (pow_ne_zero _ (abs_ne_zero.mpr hc))]

theorem area_turn (f : S3 → E) (p q : S3) :
    (∫ r, f (p * r * q) ∂area3) = ∫ r, f r ∂area3 := by
  have h := (S3.area_mp_mul_right q).comp (S3.area_mp_mul_left p)
  exact h.integral_comp (h.measurable.measurableEmbedding
    (fun _ _ he => mul_left_cancel (mul_right_cancel he))) f

theorem prob_turn (f : S3 → E) (p q : S3) :
    (∫ r, f (p * r * q) ∂prob3) = ∫ r, f r ∂prob3 := by
  rw [prob3, sph.prob, integral_smul_measure, integral_smul_measure, area_turn]

/-- Rotated and dilated stereographic chart. -/
structure View where
  left : S3
  right : S3
  base : V 3
  scale : ℝ

namespace View

variable (d : View)

def see (v : V 3) := d.left * stereo (d.base + d.scale • v) * d.right

def jac (v : V 3) :=
  ((area3 univ)⁻¹).toReal * |(1/2) * d.scale|^3 *
    sph.factor ((1/2 : ℝ) • (d.base + d.scale • v))^3

theorem jac_pos (hd : d.scale ≠ 0) (v) : 0 < d.jac v := by
  have ha : 0 < (area3 univ).toReal :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)
  rw [jac, ENNReal.toReal_inv]
  exact mul_pos (mul_pos (inv_pos.mpr ha)
    (pow_pos (abs_pos.mpr (mul_ne_zero (by norm_num) hd)) _))
    (pow_pos (sph.factor_pos _) _)

theorem integral (hd : d.scale ≠ 0) (g : S3 → E) :
    (∫ r, g r ∂prob3) = ∫ v, d.jac v • g (d.see v) := by
  rw [prob3, sph.prob, integral_smul_measure, ← area_turn g d.left d.right,
    sph.integral_stereo true,
    integral_affine _ ((1/2 : ℝ) • d.base) (mul_ne_zero (show (1/2:ℝ) ≠ 0 by norm_num) hd),
    ← integral_smul, ← integral_smul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only [jac, see]
  simp only [stereo, smul_add, smul_smul, mul_assoc]

def back (r) := d.left⁻¹ * r * d.right⁻¹
def loc (r) := d.scale⁻¹ • (unst (d.back r) - d.base)

theorem back_see (v) : d.back (d.see v) = stereo (d.base + d.scale • v) := by
  simp [back, see, mul_assoc]

theorem sheet_see (v) : d.back (d.see v) ∈ sheet := by
  rw [back_see]; exact stereo_mem _

theorem loc_see (hd : d.scale ≠ 0) (v) : d.loc (d.see v) = v := by
  rw [loc, back_see, unst_stereo, add_sub_cancel_left, inv_smul_smul₀ hd]

theorem see_loc (hd : d.scale ≠ 0) {r} (hr : d.back r ∈ sheet) :
    d.see (d.loc r) = r := by
  rw [see, loc, smul_inv_smul₀ hd, add_sub_cancel, stereo_unst hr, back]
  simp [mul_assoc]

def push (A : V 3 → E) (r : S3) : E := by
  classical
  exact if d.back r ∈ sheet then (d.jac (d.loc r))⁻¹ • A (d.loc r) else 0

theorem push_zero {A : V 3 → E} (h : ∀ v, A v = 0) (r) : d.push A r = 0 := by
  simp [push, h]

theorem push_integral (hd : d.scale ≠ 0)
    (A : V 3 → E →L[ℝ] F) (g : S3 → E) :
    (∫ r, d.push A r (g r) ∂prob3) = ∫ v, A v (g (d.see v)) := by
  rw [d.integral hd]
  refine integral_congr_ae (.of_forall fun v => ?_)
  beta_reduce
  rw [push, ite_eq_left (sheet_see d v), d.loc_see hd, smul_apply,
    smul_inv_smul₀ (d.jac_pos hd v).ne']

structure Smooth (d : P → View) (x : P) : Prop where
  left : Plot (fun y => (d y).left) x
  right : Plot (fun y => (d y).right) x
  base : ContDiffAt ℝ ∞ (fun y => (d y).base) x
  scale : ContDiffAt ℝ ∞ (fun y => (d y).scale) x

namespace Smooth
variable {d : P → View} {x : P} {v : P → V 3} {r : P → S3}

theorem const (e : View) : Smooth (fun _ => e) x :=
  ⟨.const, .const, contDiffAt_const, contDiffAt_const⟩

theorem comp {g : E → P} {z} (h : Smooth d (g z)) (hg : ContDiffAt ℝ ∞ g z) :
    Smooth (fun y => d (g y)) z :=
  ⟨h.left.comp hg, h.right.comp hg, h.base.comp _ hg, h.scale.comp _ hg⟩

theorem plot_see (h : Smooth d x) (hv : ContDiffAt ℝ ∞ v x) :
    Plot (fun y => (d y).see (v y)) x :=
  (h.left.mul (.lagStereo (h.base.add (h.scale.smul hv)))).mul h.right

theorem cd_jac (h : Smooth d x) (hn : (d x).scale ≠ 0)
    (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => (d y).jac (v y)) x :=
  (contDiffAt_const.mul
    ((((contDiffAt_const (c := (1/2:ℝ))).mul h.scale).norm ℝ
      (mul_ne_zero (by norm_num) hn)).pow 3)).mul
    (((sph.contDiff_factor ∞).contDiffAt.comp _
      ((h.base.add (h.scale.smul hv)).const_smul (1/2:ℝ))).pow _)

theorem cd_push {A : P → V 3 → E} {K} (hK : IsCompact K)
    (h : Smooth d x) (hn : (d x).scale ≠ 0) (hr : Plot r x)
    (hc : ∀ v, ContDiffAt ℝ ∞ (Function.uncurry A) (x, v))
    (hs : ∀ y v, A y v ≠ 0 → v ∈ K) :
    ContDiffAt ℝ ∞ (fun y => (d y).push (A y) (r y)) x := by
  by_cases hz : (d x).back (r x) ∈ sheet
  · have hb : Plot (fun y => (d y).back (r y)) x := (h.left.inv.mul hr).mul h.right.inv
    have hv : ContDiffAt ℝ ∞ (fun y => (d y).loc (r y)) x :=
      (h.scale.inv hn).smul ((hb.unst_cd hz).sub h.base)
    refine (((h.cd_jac hn hv).inv ((d x).jac_pos hn _).ne').smul
      ((hc _).comp x (contDiffAt_id.prodMk hv))).congr_of_eventuallyEq ?_
    filter_upwards [hb.continuousAt.eventually (open_sheet.mem_nhds hz)] with y hy
    change _ ∈ sheet at hy
    rw [push, ite_eq_left hy]
    rfl
  · have ht : ∀ᶠ p : P × V 3 in 𝓝 x ×ˢ 𝓝ˢ K, (d p.1).see p.2 ≠ r p.1 := by
      rw [← nhdsSet_singleton, ← isCompact_singleton.nhdsSet_prod_eq hK]
      apply eventually_nhdsSet_iff_forall.mpr
      rintro ⟨y, v⟩ ⟨hy, _⟩
      obtain rfl := mem_singleton_iff.mp hy
      have hn : (d y).see v ≠ r y := fun he => hz (he ▸ sheet_see _ v)
      exact ((((h.comp contDiffAt_fst).plot_see contDiffAt_snd).continuousAt.prodMk
        (hr.comp contDiffAt_fst).continuousAt).tendsto
        (isClosed_diagonal.isOpen_compl.mem_nhds hn))
    obtain ⟨Y, hY, S, hS, hsub⟩ := mem_prod_iff.mp ht
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [hY, h.scale.continuousAt.eventually_ne hn] with y hy hn
    by_cases he : (d y).back (r y) ∈ sheet
    · have ha : A y ((d y).loc (r y)) = 0 :=
        not_ne_iff.mp fun hh =>
          hsub (a := (y, _)) ⟨hy, subset_of_mem_nhdsSet hS (hs _ _ hh)⟩
            ((d y).see_loc hn he)
      rw [push, ite_eq_left he, ha, smul_zero]
    · rw [push, ite_eq_right he]

end Smooth
end View

def delayed (d : S3 → ℝ → View) (A : S3 → ℝ → V 3 → E →L[ℝ] F) : Lag E F where
  near := 0
  far q l := if 0 < l then (d q l).push (A q l) else 0

/-- Smooth coefficient depending on `q, l, v`. -/
def KernelSmooth (A : S3 → ℝ → V 3 → E) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {q : P → S3} {l : P → ℝ} {v : P → V 3} {x}, Plot q x →
    ContDiffAt ℝ ∞ l x → ContDiffAt ℝ ∞ v x →
    ContDiffAt ℝ ∞ (fun y => A (q y) (l y) (v y)) x

structure ViewPath (d : S3 → ℝ → View) : Prop where
  smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {q : P → S3} {l : P → ℝ} {x} : Plot q x → ContDiffAt ℝ ∞ l x →
      View.Smooth (fun y => d (q y) (l y)) x
  open_scale (q) {l} : 0 < l → (d q l).scale ≠ 0

namespace ViewPath
variable {d : S3 → ℝ → View} {A : S3 → ℝ → V 3 → E →L[ℝ] F}

theorem far_integral (h : ViewPath d) (q) {l} (hl : 0 < l) (g : S3 → E) :
    (∫ r, (delayed d A).far q l r (g r) ∂prob3)
      = ∫ v, A q l v (g ((d q l).see v)) := by
  simp only [delayed, ite_eq_left hl]
  exact View.push_integral _ (h.open_scale _ hl) _ _

theorem valid (h : ViewPath d) (hc : KernelSmooth A) {K} (hK : IsCompact K)
    (hs : ∀ q l v, A q l v ≠ 0 → v ∈ K)
    {δ : ℝ} (hδ : 0 < δ)
    (hlag : ∀ q l v, 0 < l → A q l v ≠ 0 → l ∈ Icc δ (1/4)) :
    (delayed d A).Valid := by
  have zero q l r (hz : l ∉ Icc δ (1/4)) : (delayed d A).far q l r = 0 := by
    dsimp only [delayed]
    split
    · rename_i hl
      exact View.push_zero _ (fun v => not_ne_iff.mp fun hn => hz (hlag _ _ _ hl hn)) _
    · rfl
  refine ⟨fun _ _ _ => contDiffAt_const, fun hn => False.elim (hn rfl),
    ⟨1, zero_lt_one, fun _ _ _ _ _ _ => rfl⟩, ?_,
    ⟨δ, hδ, fun hn => not_not.mp fun hz => hn (zero _ _ _ hz)⟩⟩
  intro q l r
  by_cases hx : l ∈ Icc δ (1/4)
  · have hl := hδ.trans_le hx.1
    have hq : Plot (fun w => sph.toSph w.1) (q.1, l, r.1) :=
      .decode q contDiffAt_fst rfl
    refine (View.Smooth.cd_push (A := fun w : V 4 × ℝ × V 4 => A (sph.toSph w.1) w.2.1)
      hK (h.smooth hq contDiffAt_snd.fst) (h.open_scale _ hl)
      (.decode r contDiffAt_snd.snd rfl) (fun v =>
        hc (.decode q contDiffAt_fst.fst rfl) contDiffAt_fst.snd.fst contDiffAt_snd)
      (fun _ => hs _ _)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.fst.continuousAt.eventually (lt_mem_nhds hl)]
      with w hw
    simp only [delayed, ite_eq_left (show 0 < w.2.1 from hw)]
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.fst.continuousAt.eventually
      (isClosed_Icc.isOpen_compl.mem_nhds hx)] with w hw
    exact zero _ _ _ hw

end ViewPath

theorem Valid.geometryProof [LocalGeoAPI] {L : Lag E F} (h : L.Valid) : Geometry L := by
  refine ⟨h.atlas, h.center, ?_⟩
  intro χ hc h0
  let A q l v := χ l • L.near q l v
  let d (q : S3) (l : ℝ) : View := ⟨1, q, 0, -l⟩
  have hd : ViewPath d :=
    ⟨fun hq hl => ⟨.const, hq, contDiffAt_const, hl.neg⟩,
      fun _ {_} hl => neg_ne_zero.mpr hl.ne'⟩
  refine ⟨delayed d A, ?_, rfl, ?_⟩
  · obtain ⟨δ, hδ, hz⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h0
    have hs q l v (hn : A q l v ≠ 0) := h.near_supp
      (show L.near q l v ≠ 0 from fun he => hn (by simp [A, he]))
    refine hd.valid
      (fun hq hl hv => (hc.contDiffAt.comp _ hl).smul (h.near_plot hq hl hv))
      isCompact_slow (fun _ _ _ hn => (hs _ _ _ hn).2) hδ ?_
    intro q l v hl hn
    refine ⟨le_of_not_gt (fun he => hn ?_), (le_abs_self l).trans (hs _ _ _ hn).1⟩
    have hz' : χ l = 0 := hz (by simpa [abs_of_pos hl] using he.le)
    simp [A, hz']
  · intro q l hl f
    rw [hd.far_integral q hl, ← integral_smul]
    simp [d, A, View.see, sample]

theorem chartProvider [LocalGeoAPI] : LagChartAPI where
  geometry := fun h => h.geometryProof

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Lag.chartProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag

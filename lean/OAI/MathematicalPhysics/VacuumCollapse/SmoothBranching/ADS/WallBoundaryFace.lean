module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant

/-!
# The timelike face

First properties of the manifold with boundary in `Wall.Dirichlet`.

* Ball coordinates and cylinder metric
* `RelOpen`, `CdNear`
* `Wall.Basic`: closure, face, local defining comparison tools
* `Wall.IsParam`, `Wall.Dirichlet`: the marking as a local diffeomorphism
  respecting the conformal and causal structures
* Locality, restrictions
* Representative coordinates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

attribute [local irreducible] CdWithinAt HasJacWithinAt

/-! ## Ball -/

section
variable {x : V 3} {p : V 4}

lemma mem_disk : x ∈ disk ↔ rad x ≤ 1 := by
  rw [← sq_le_sq₀ (rad_nonneg x) zero_le_one, one_pow, rad_sq]
  rfl

lemma isCompact_disk : IsCompact disk := by
  rw [show disk = {x | rad x ≤ 1} from Set.ext fun _ => mem_disk]
  exact isCompact_rad_le _

lemma sphere_mem_disk (θ : sph 2) : θ.1 ∈ disk := θ.2.le

lemma convex_disk : Convex ℝ disk := by
  intro x hx y hy a b ha hb e
  apply mem_disk.mpr
  apply le_trans (rad_add_le ..)
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  simpa only [mul_one, e] using add_le_add
    (mul_le_mul_of_nonneg_left (mem_disk.mp hx) ha)
    (mul_le_mul_of_nonneg_left (mem_disk.mp hy) hb)

lemma mem_interior_disk : x ∈ interior disk ↔ rad x < 1 := by
  rw [mem_interior_iff_mem_nhds]
  constructor
  · intro h
    have h' : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
      simpa only [id_eq, one_smul] using
        ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1)).smul
          (tendsto_const_nhds (x := x)))
    obtain ⟨t, ht, he⟩ := ((eventually_mem_nhdsWithin).and (h'.eventually h)).exists
    replace ht : 1 < t := ht
    have hj := zero_lt_one.trans ht
    change t • x ∈ disk at he
    rw [mem_disk, rad_smul, abs_of_pos hj] at he
    exact lt_of_not_ge (fun hn => (le_mul_of_one_le_right hj.le hn).trans he |>.not_gt ht)
  · intro h
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds h)]
      with y hy using mem_disk.mpr (le_of_lt hy)

lemma zero_mem_interior_disk : 0 ∈ interior disk := mem_interior_disk.mpr (by simp)

lemma closure_interior_disk : closure (interior disk) = disk := by
  rw [convex_disk.closure_interior_eq_closure_of_nonempty_interior ⟨_, zero_mem_interior_disk⟩,
    isCompact_disk.isClosed.closure_eq]

lemma uniqueDiffOn_disk : UniqueDiffOn ℝ disk :=
  uniqueDiffOn_convex convex_disk ⟨_, zero_mem_interior_disk⟩

lemma disk_cases (hx : x ∈ disk) :
    x ∈ interior disk ∨ ∃ θ : sph 2, θ.1 = x :=
  (mem_disk.mp hx).lt_or_eq.imp mem_interior_disk.mpr
    (fun e => ⟨⟨x, rad_eq_one.mp e⟩, rfl⟩)

lemma mem_tube : p ∈ tube ↔ sp p ∈ disk := Iff.rfl

lemma tx_mem_tube {t : ℝ} : tx t x ∈ tube ↔ x ∈ disk := by rw [mem_tube, sp_tx]

lemma isClosed_tube : IsClosed tube := isCompact_disk.isClosed.preimage continuous_sp

lemma sheet_subset_tube : sheet ⊆ tube :=
  image_subset_iff.mpr fun _ hx => tx_mem_tube.mpr hx

lemma isCompact_sheet : IsCompact sheet :=
  isCompact_disk.image (continuous_const.tx continuous_id')

lemma sheet_nonempty : sheet.Nonempty :=
  ⟨_, mem_image_of_mem _ (interior_subset zero_mem_interior_disk)⟩

lemma defZ_nonneg : 0 ≤ defZ p ↔ p ∈ tube := by
  rw [defZ, sub_nonneg, sph.factor, le_div_iff₀ (sph.one_add_dot_pos _), mem_tube, one_mul]
  change _ ↔ sp p ⬝ᵥ sp p ≤ 1
  constructor <;> intro h <;> linarith

lemma defZ_pos : 0 < defZ p ↔ sp p ∈ interior disk := by
  rw [defZ, sub_pos, sph.factor, lt_div_iff₀ (sph.one_add_dot_pos _), one_mul,
    mem_interior_disk, ← sq_lt_sq₀ (rad_nonneg _) zero_le_one, one_pow, rad_sq]
  constructor <;> intro h <;> linarith

lemma defZ_zero : defZ p = 0 ↔ rad (sp p) = 1 := by
  rw [eq_comm, le_antisymm_iff, defZ_nonneg, ← not_lt, defZ_pos, mem_tube, mem_disk,
    mem_interior_disk, not_lt, ← le_antisymm_iff]

lemma cd_defZ (k : ℕ∞ω) : Cd (flat 4) line k defZ :=
  (cd_iff_contDiff (flat 4) line).mpr
    (((sph.contDiff_factor _).comp contDiff_sp).sub contDiff_const)

lemma jac_defZ (p v : V 4) :
    (jac (flat 4) line defZ p *ᵥ v) 0 = -(sph.factor (sp p)^2 * sp p ⬝ᵥ sp v) := by
  rw [jac_mulVec]
  change fderiv ℝ (fun p => (sph.factor ∘ spCLM 3) p - 1) p v = _
  rw [fderiv_sub_const, fderiv_comp _ (sph.differentiableAt_factor _) (spCLM 3).differentiableAt,
    (spCLM 3).fderiv, ContinuousLinearMap.comp_apply, sph.fderiv_factor]
  rfl

lemma jac_defZ_ne (he : defZ p = 0) : jac (flat 4) line defZ p ≠ 0 := by
  intro h
  have hj := jac_defZ p p
  rw [h, Matrix.zero_mulVec, rad_eq_one.mp (defZ_zero.mp he), sub_eq_zero.mp he] at hj
  norm_num at hj

end

/-! ## Background and cylinder -/

lemma contDiff_bg (k : ℕ∞ω) : ContDiff ℝ k bg := by
  refine contDiff_pi.mpr (fun i => contDiff_pi.mpr (fun j => ?_))
  by_cases h : i = j
  · subst j
    simp only [bg, Matrix.diagonal_apply_eq]
    split
    · exact contDiff_const
    · exact ((sph.contDiff_factor _).comp contDiff_sp).pow _
  · simp only [bg, Matrix.diagonal_apply_ne _ h]
    exact contDiff_const

lemma bil_bg (p v w : V 4) :
    bil (bg p) v w = -(v 0 * w 0) + sph.factor (sp p)^2 * sp v ⬝ᵥ sp w := by
  rw [bil, dotProduct, Fin.sum_univ_succ]
  simp only [bg, Matrix.mulVec_diagonal, Fin.succ_ne_zero, ↓reduceIte, dotProduct, sp_apply,
    neg_mul, one_mul, mul_neg, Finset.mul_sum]
  simp only [mul_left_comm _ (sph.factor (sp p) ^ 2)]

lemma time_bg (p : V 4) : (Rep.wall bg).h.time p (tx 1 0) := by
  apply (Cone.ofSlice_time ..).mpr
  rw [bil_bg, tx_zero, sp_tx, zero_dotProduct]
  norm_num

lemma sliced_bg (p : V 4) : Sliced (bg p) := by
  apply sliced_of_pos (g := bg p) (Matrix.isSymm_diagonal _) (time_bg p).1
  intro v hv hn
  rw [bil_bg, hv, zero_mul, neg_zero, zero_add, ← rad_sq]
  refine mul_pos (pow_pos (sph.factor_pos _) _) (pow_pos (rad_pos_iff.mpr ?_) _)
  intro e
  apply hn
  rw [← tx_sp v, hv, e, tx_zero_zero]

lemma regular_bg (k : ℕ∞ω) : (Rep.wall bg).h.Regular k univ :=
  Lor.regular_flat.mpr ⟨Lor.goodOn_flat.mpr ⟨fun p _ => (sliced_bg p).good,
    ((contDiff_bg k).continuous.cone_ofSlice sliced_bg).continuousOn⟩,
    isOpen_univ, (contDiff_bg k).contDiffOn⟩

section
variable {n m : ℕ} {M : Mfd m} {t : M → ℝ} {x : M → V n} {k : ℕ∞ω} {p : M}

lemma cdAt_tx (ht : CdAt M line k t p) (hx : CdAt M (flat n) k x p) :
    CdAt M (flat (n + 1)) k (fun y => tx (t y) (x y)) p := by
  have h : Cd (line ×ᵐ flat n) (flat (n + 1)) k (fun y => tx y.1 y.2) :=
    (cd_iff_contDiff (line ×ᵐ flat n) (flat (n + 1))).mpr
      (contDiff_fst.tx contDiff_snd)
  exact h.cdAt.comp p (ht.prodMk hx)

lemma jac_tx_mulVec (ht : CdAt M line 1 t p) (hx : CdAt M (flat n) 1 x p) (v : V m) :
    jac M (flat (n + 1)) (fun y => tx (t y) (x y)) p *ᵥ v =
      tx ((jac M line t p *ᵥ v) 0) (jac M (flat n) x p *ᵥ v) := by
  let e : V (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have he := (cd_iff_contDiff (flat (n+1)) line (k := 1)).mpr e.contDiff
  have hs := (cd_iff_contDiff (flat (n+1)) (flat n) (k := 1)).mpr (spCLM n).contDiff
  have jt := jac_comp p he.cdAt (cdAt_tx ht hx)
  have jx := jac_comp p hs.cdAt (cdAt_tx ht hx)
  rw [show (e : V (n+1) → ℝ) ∘ (fun y => tx (t y) (x y)) = t from
    funext fun y => tx_zero (t y) (x y)] at jt
  rw [show (spCLM n : V (n+1) → V n) ∘ (fun y => tx (t y) (x y)) = x from
    funext fun y => sp_tx (t y) (x y)] at jx
  rw [jt, jx, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    jac_mulVec (flat (n+1)) line, jac_mulVec (flat (n+1)) (flat n) (f := spCLM n),
    e.fderiv, (spCLM n).fderiv]
  exact (tx_sp _).symm

end

lemma reg_cyl {k : ℕ∞ω} : Reg cyl k :=
  reg_line.prod (sph.reg 2 _)

lemma cd_cylMap {k : ℕ∞ω} : Cd cyl (flat 4) k cylMap := fun _ =>
  cdAt_tx (cd_fst reg_line).cdAt ((sph.cd_incl _).comp (cd_snd (sph.reg 2 _))).cdAt

lemma jac_cylMap (q : cyl) (v : V 3) :
    jac cyl (flat 4) cylMap q *ᵥ v = tx (v 0) (sph.frame q.2 *ᵥ sp v) := by
  have hf : Cd cyl line 1 Prod.fst := cd_fst reg_line
  have hs : Cd cyl (sph 2) 1 Prod.snd := cd_snd (sph.reg 2 _)
  change jac cyl (flat 4) (fun q => tx q.1 (n := 3) ((sph.incl (n := 2) ∘ Prod.snd) q)) q *ᵥ v = _
  rw [jac_tx_mulVec hf.cdAt ((sph.cd_incl _).comp hs).cdAt, jac_comp q (sph.cd_incl 1).cdAt hs.cdAt,
    jac_fst, jac_snd, ← Matrix.mulVec_mulVec, fstMat_mulVec, vprod_symm_fst, sndMat_mulVec]
  have e : ((vprod 1 2).symm v).2 = sp v := by
    funext i
    rw [vprod_symm_snd]
    fin_cases i <;> rfl
  rw [e]
  rfl

lemma defZ_cylMap (q : cyl) : defZ (cylMap q) = 0 := by
  rw [defZ_zero, cylMap, sp_tx, rad_eq_one]
  exact q.2.2

lemma mem_range_cylMap {p : V 4} : p ∈ range cylMap ↔ defZ p = 0 :=
  ⟨by rintro ⟨q, rfl⟩; exact defZ_cylMap q,
    fun h => ⟨(p 0, ⟨sp p, rad_eq_one.mp (defZ_zero.mp h)⟩), tx_sp p⟩⟩

lemma injective_cylMap : Function.Injective cylMap := by
  intro x y e
  exact Prod.ext (congrFun e 0) (Subtype.ext (congrArg (sp (n := 3)) e))

lemma jac_cylMap_time (q : cyl) :
    jac cyl (flat 4) cylMap q *ᵥ Pi.single 0 1 = tx 1 0 := by
  rw [jac_cylMap, sp_single_zero, Matrix.mulVec_zero, Pi.single_eq_same]

lemma bil_cylMetric (q : cyl) (v w : V 3) :
    bil (cylMetric q) v w = -(v 0 * w 0) + bil (sph.round q.2) (sp v) (sp w) := by
  change bil (pull (bg (cylMap q)) (jac cyl (flat 4) cylMap q)) v w = _
  rw [bil_pull, jac_cylMap, jac_cylMap, bil_bg, tx_zero, tx_zero, sp_tx, sp_tx,
    sub_eq_zero.mp (defZ_cylMap q), one_pow, one_mul, ← sph.dot_round]
  rfl

lemma bil_cylMetric_time (q : cyl) (v : V 3) :
    bil (cylMetric q) (Pi.single 0 1) v = -v 0 := by
  rw [bil_cylMetric, sp_single_zero, bil_zero_left, add_zero, Pi.single_eq_same, one_mul]

lemma cylMetric_zero_zero (q : cyl) : cylMetric q 0 0 = -1 := by
  rw [← bil_single (cylMetric q) 0 0, bil_cylMetric_time, Pi.single_eq_same]

lemma sliced_cylMetric (q : cyl) : Sliced (cylMetric q) := by
  refine sliced_of_pos (u := Pi.single 0 1)
    ((sliced_bg (cylMap q)).isSymm.pull _) ?_ ?_
  · rw [bil_single, cylMetric_zero_zero]
    exact neg_one_lt_zero
  · intro v hv hn
    rw [bil_cylMetric, hv, zero_mul, neg_zero, zero_add]
    apply sph.round_pos
    intro e
    apply hn
    rw [← tx_sp v, hv, e, tx_zero_zero]

lemma isMetricAt_cylMetric (k : ℕ∞ω) (q : cyl) : cyl.IsMetricAt k cylMetric q where
  tensorAt :=
    ((regular_bg k).isMetricAt (mem_univ (cylMap q))).tensorAt.pullback cd_cylMap.cdAt
  eventually_isSymm := Eventually.of_forall fun q => (sliced_cylMetric q).isSymm
  det_ne := (sliced_cylMetric q).det_ne

/-! ## Relative openness and ambient smoothness -/

namespace RelOpen
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A B U V : Set X}

lemma nhds_eq (h : RelOpen A U) {x : X} (hx : x ∈ A) : 𝓝[A] x = 𝓝[U] x :=
  (nhdsWithin_mono x h.subset).antisymm (nhdsWithin_le_of_mem (h.mem x hx))

lemma refl (U : Set X) : RelOpen U U := ⟨subset_rfl, fun _ _ => self_mem_nhdsWithin⟩

lemma trans (h : RelOpen A B) (hb : RelOpen B U) : RelOpen A U :=
  ⟨h.subset.trans hb.subset, fun x hx => (hb.nhds_eq (h.subset hx)) ▸ h.mem x hx⟩

lemma mono (h : RelOpen A U) (h₁ : A ⊆ B) (h₂ : B ⊆ U) : RelOpen A B :=
  ⟨h₁, fun x hx => nhdsWithin_mono _ h₂ (h.mem x hx)⟩

lemma inter (h : RelOpen A U) (hb : RelOpen B U) : RelOpen (A ∩ B) U :=
  ⟨inter_subset_left.trans h.subset, fun x hx => inter_mem (h.mem x hx.1) (hb.mem x hx.2)⟩

lemma inter_open (h : RelOpen A U) (ho : IsOpen B) : RelOpen (A ∩ B) U :=
  ⟨inter_subset_left.trans h.subset,
    fun x hx => inter_mem (h.mem x hx.1) (nhdsWithin_le_nhds (ho.mem_nhds hx.2))⟩

lemma open_inter (ho : IsOpen A) (h : RelOpen B U) : RelOpen (A ∩ B) U :=
  inter_comm B A ▸ h.inter_open ho

lemma exists_open (h : RelOpen A U) : ∃ O, IsOpen O ∧ A = U ∩ O := by
  refine ⟨interior (U \ A)ᶜ, isOpen_interior, Set.ext fun x => ⟨fun hx => ⟨h.subset hx, ?_⟩, ?_⟩⟩
  · obtain ⟨s, hx, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (h.mem _ hx)
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset hx fun _ hs' hn => hn.2 (hs ⟨hs', hn.1⟩))
  · rintro ⟨hu, hi⟩
    by_contra ha
    exact (interior_subset hi) ⟨hu, ha⟩

lemma isOpen (h : RelOpen A U) (hu : IsOpen U) : IsOpen A := by
  obtain ⟨O, ho, rfl⟩ := h.exists_open
  exact hu.inter ho

lemma preimage {S : Set Y} {f : Y → X} (h : RelOpen A U)
    (hc : ContinuousOn f S) (hm : MapsTo f S U) : RelOpen (S ∩ f ⁻¹' A) S :=
  ⟨inter_subset_left, fun _ hx => inter_mem self_mem_nhdsWithin
    ((hc _ hx.1).tendsto_nhdsWithin hm (h.mem _ hx.2))⟩

lemma interior_eq (h : RelOpen A U) : interior A = A ∩ interior U := by
  obtain ⟨O, ho, rfl⟩ := h.exists_open
  rw [interior_inter, ho.interior_eq]
  exact Subset.antisymm
    (fun _ hx => ⟨⟨interior_subset hx.1, hx.2⟩, hx.1⟩)
    (fun _ hx => ⟨hx.2, hx.1.2⟩)

end RelOpen

section
variable {i j l : ℕ} {M : Mfd i} {N : Mfd j} {L : Mfd l} {k k' : ℕ∞ω}
  {U U' : Set M} {V : Set N} {f f' : M → N} {g : N → L} {x : M}

lemma cdNear_iff : CdNear M N k f U ↔ ∀ x ∈ U, ∀ᶠ y in 𝓝 x, CdAt M N k f y := by
  constructor
  · rintro ⟨O, ho, hu, hc⟩ _ hx
    exact (ho.eventually_mem (hu hx)).mono fun _ hy => hc.cdAt (ho.mem_nhds hy)
  · intro h
    refine ⟨interior {x | CdAt M N k f x}, isOpen_interior,
      fun _ hx => mem_interior_iff_mem_nhds.mpr (h _ hx), fun _ hx => ?_⟩
    exact (show CdAt M N k f _ from interior_subset hx).cdWithinAt

lemma CdNear.eventually (h : CdNear M N k f U) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, CdAt M N k f y :=
  cdNear_iff.mp h x hx

lemma CdNear.cdAt (h : CdNear M N k f U) (hx : x ∈ U) : CdAt M N k f x :=
  (h.eventually hx).self_of_nhds

lemma CdNear.cdOn (h : CdNear M N k f U) : CdOn M N k f U :=
  fun _ hx => (h.cdAt hx).cdWithinAt

lemma CdNear.continuousOn (h : CdNear M N k f U) : ContinuousOn f U :=
  h.cdOn.continuousOn

lemma CdNear.of_le (h : CdNear M N k f U) (hk : k' ≤ k) : CdNear M N k' f U :=
  cdNear_iff.mpr fun _ hx => (h.eventually hx).mono fun _ hy => hy.of_le hk

lemma CdNear.mono (h : CdNear M N k f U) (hu : U' ⊆ U) : CdNear M N k f U' :=
  cdNear_iff.mpr fun _ hx => h.eventually (hu hx)

lemma CdNear.congr (h : CdNear M N k f U) (he : ∀ x ∈ U, f' =ᶠ[𝓝 x] f) :
    CdNear M N k f' U :=
  cdNear_iff.mpr fun x hx => ((h.eventually hx).and (he x hx).eventually_nhds).mono
    fun _ hy => hy.1.congr_of_eventuallyEq hy.2

lemma CdNear.comp (hg : CdNear N L k g V) (hf : CdNear M N k f U) (hm : MapsTo f U V) :
    CdNear M L k (g ∘ f) U := by
  refine cdNear_iff.mpr fun _ hx => ?_
  filter_upwards [hf.eventually hx, (hf.cdAt hx).continuousAt.eventually (hg.eventually (hm hx))]
    with y hy hz using hz.comp y hy

lemma cdNear_of_cd (hf : Cd M N k f) : CdNear M N k f U :=
  ⟨_, isOpen_univ, subset_univ _, hf.cdOn⟩

end

lemma exists_openPartialHomeomorph_of_injOn {n : ℕ} {M N : Mfd n} [Nonempty M]
    {k : ℕ∞ω} {f : M → N} {S : Set M} (hk : 1 ≤ k)
    (ho : IsOpen S) (hf : CdOn M N k f S)
    (hd : ∀ x ∈ S, (jac M N f x).det ≠ 0) (hi : InjOn f S) :
    ∃ e : OpenPartialHomeomorph M N, ⇑e = f ∧ e.source = S ∧ CdOn N M k e.symm e.target := by
  have h : IsOpenMap (S.domRestrict f) := by
    intro T hT
    rw [domRestrict_eq, image_comp]
    have hs : Subtype.val '' T ⊆ S := image_val_subset
    exact (hf.mono hs).isOpen_image hk (ho.isOpenMap_subtype_val T hT)
      (fun _ hx => hd _ (hs hx))
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv ..)
    hf.continuousOn h ho, rfl, rfl, ?_⟩
  exact CdOn.symm hf hk hd

lemma exists_chart_of_det {n : ℕ} {M : Mfd n} {k : ℕ∞ω} {f : M → V n} {S : Set M} {x : M}
    (hk : 1 ≤ k) (hf : ∀ᶠ y in 𝓝 x, CdAt M (flat n) k f y)
    (hd : (jac M (flat n) f x).det ≠ 0) (hs : S ∈ 𝓝 x) :
    ∃ e : OpenPartialHomeomorph M (V n), ⇑e = f ∧ x ∈ e.source ∧ e.source ⊆ S ∧ IsChart M k e := by
  have h := hf.self_of_nhds
  obtain ⟨i, hx, he, -⟩ := h.local_inverse hk hd
  obtain ⟨T, ht, ho, hx'⟩ := mem_nhds_iff.mp (inter_mem hs (inter_mem (i.open_source.mem_nhds hx)
    (hf.and (h.eventually_det_ne hk hd))))
  have hf' : CdOn M (flat n) k f T := fun _ hy => (ht hy).2.2.1.cdWithinAt
  have hi : InjOn f T := (i.injOn.congr he.symm).mono fun _ hy => (ht hy).2.1
  have : Nonempty M := ⟨x⟩
  obtain ⟨e, rfl, rfl, hs⟩ := exists_openPartialHomeomorph_of_injOn hk ho hf'
    (fun _ hy => (ht hy).2.2.2) hi
  exact ⟨e, rfl, hx', ht.trans inter_subset_left, hf', hs⟩

/-! ## Transverse defining function -/

section
variable {n : ℕ} {M : Mfd (n+1)} {k : ℕ∞ω} {x : M} {r s : M → ℝ}

private lemma exists_align_matrix (A : Mat 1 (n+1)) (h : A ≠ 0) :
    ∃ B : Mat (n+1) (n+1), B.det ≠ 0 ∧ (A * B) 0 0 ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, A 0 j ≠ 0 := by
    by_contra! hn
    apply h
    ext i j
    rw [Subsingleton.elim i 0]
    exact hn j
  exact ⟨(1 : Mat (n+1) (n+1)).submatrix id (Equiv.swap 0 j),
    by rw [Matrix.det_permute', Matrix.det_one, mul_one]; exact_mod_cast Units.ne_zero _,
    by simpa [Matrix.mul_apply, Matrix.one_apply]⟩

private lemma det_tx (A : Mat (n+1) (n+1)) (R : Mat 1 (n+1))
    (ha : ∀ v, A *ᵥ v = tx ((R *ᵥ v) 0) (sp v)) (hr : R 0 0 ≠ 0) : A.det ≠ 0 := by
  have hz (v) (h : A *ᵥ v = 0) : v = 0 := by
    rw [ha] at h
    have hs : sp v = 0 := congrArg sp h
    have ht : (R *ᵥ v) 0 = 0 := congrFun h 0
    rw [← tx_sp v, hs, tx_single_zero] at ht
    simp [Matrix.mulVec_single, hr] at ht
    rw [← tx_sp v, ht, hs, tx_zero_zero]
  exact mulVec_injective_iff_det_ne.mp fun _ _ h =>
    sub_eq_zero.mp (hz _ (by rw [Matrix.mulVec_sub, h, sub_self]))

lemma cd_sp : Cd (flat (n+1)) (flat n) k sp :=
  cd_flat_iff.mpr contDiff_sp

lemma jac_sp (x v : V (n+1)) :
    jac (flat (n+1)) (flat n) sp x *ᵥ v = sp v := by
  rw [jac_mulVec, show sp = ⇑(spCLM n) from rfl, (spCLM n).fderiv]
  rfl

lemma exists_chart_coord (hk : 1 ≤ k)
    (hg : ∀ᶠ y in 𝓝 x, CdAt M M k id y)
    (hr : ∀ᶠ y in 𝓝 x, CdAt M line k r y)
    (hd : jac M line r x ≠ 0) {S : Set M} (hs : S ∈ 𝓝 x) :
    ∃ e : OpenPartialHomeomorph M (V (n+1)), x ∈ e.source ∧ e.source ⊆ S ∧
      IsChart M k e ∧ ∀ y, e y 0 = r y := by
  obtain ⟨B, hb, hn⟩ := exists_align_matrix _ hd
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp hg
  obtain ⟨i, hx', -, hz, hi, hj⟩ := exists_chart_with_jac ho
    (fun _ hy => (show CdAt _ _ _ _ _ from hu hy).cdWithinAt) hx hb
  let f (y) := tx (r y) ((sp ∘ i) y)
  have hf : ∀ᶠ y in 𝓝 x, CdAt M (flat (n+1)) k f y := by
    filter_upwards [hr, i.open_source.eventually_mem hx'] with _ hr hy
    exact cdAt_tx hr (cd_sp.cdAt.comp _ (hi.cdAt hy))
  have h := (hi.of_le hk).jac_right_inv hx'
  rw [hz, hj] at h
  have hd' : (jac M (flat (n+1)) f x * B).det ≠ 0 := by
    refine det_tx _ _ (fun v => ?_) hn
    have ci := (hi.of_le hk).cdAt hx'
    unfold f
    rw [← Matrix.mulVec_mulVec, jac_tx_mulVec (hr.self_of_nhds.of_le hk)
      (cd_sp.cdAt.comp _ ci), jac_comp _ cd_sp.cdAt ci,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, h, Matrix.mul_one, jac_sp]
  rw [Matrix.det_mul, mul_ne_zero_iff] at hd'
  obtain ⟨e, he, hx, hs, hc⟩ := exists_chart_of_det hk hf hd'.1 hs
  exact ⟨e, hx, hs, hc, fun y => by rw [he]; exact tx_zero (r y) _⟩

lemma map_nhds_of_jac_ne_zero (hr : CdAt M line 1 r x) (hd : jac M line r x ≠ 0) :
    map r (𝓝 x) = 𝓝 (r x) := by
  obtain ⟨e, hx, -, -, he⟩ := exists_chart_coord le_rfl (Eventually.of_forall M.reg_one)
    (hr.eventually M.reg_one reg_line (by decide)) hd univ_mem
  rw [← show Function.eval 0 ∘ e = r from funext he, ← map_map, e.map_nhds_eq hx]
  exact (isOpenMap_eval _).map_nhds_eq (continuous_apply _).continuousAt

/-- Hadamard lemma along a hypersurface. -/
lemma exists_div (hk : k ≤ ∞)
    (hg : ∀ᶠ y in 𝓝 x, CdAt M M (k + 1) id y)
    (hr : ∀ᶠ y in 𝓝 x, CdAt M line (k + 1) r y)
    (hs : ∀ᶠ y in 𝓝 x, CdAt M line (k + 1) s y)
    (hd : jac M line r x ≠ 0) (hx : r x = 0)
    (hz : ∀ᶠ y in 𝓝 x, r y = 0 → s y = 0) :
    ∃ q : M → ℝ, (∀ᶠ y in 𝓝 x, CdAt M line k q y) ∧ (∀ᶠ y in 𝓝 x, s y = q y * r y) := by
  obtain ⟨e, hex, he, ce, heq⟩ := exists_chart_coord le_add_self hg hr hd (hs.and hz)
  have hcs : ContDiffOn ℝ (k + 1) (s ∘ e.symm) e.target :=
    fun _ hy => ((cdAt_iff_contDiffAt (flat _) line).mp
      ((he (e.map_target hy)).1.comp _ (ce.symm_cdAt hy))).contDiffWithinAt
  obtain ⟨K, ho, hc, hk'⟩ := exists_mem_nhds_isClosed_subset
    (e.open_target.mem_nhds (e.map_source hex))
  obtain ⟨j, rfl⟩ := WithTop.ne_top_iff_exists.mp (hk.trans_lt (by decide)).ne
  obtain ⟨S, hS, heS, -⟩ := PDE.exists_secant_on hc e.open_target hk' hcs
  let u : V (n+1) := Pi.single 0 1
  let g (p : V (n+1)) := p - p 0 • u
  have hg : ContDiff ℝ j g :=
    contDiff_id.sub ((contDiff_apply ..).smul contDiff_const)
  let Q (p) := S (p, g p) u
  have hQ : Cd (flat (n+1)) line j Q :=
    (cd_iff_contDiff (flat _) line).mpr
      ((hS.comp (contDiff_id.prodMk hg)).clm_apply contDiff_const)
  refine ⟨Q ∘ e, (e.open_source.eventually_mem hex).mono fun _ hy =>
    hQ.cdAt.comp _ ((ce.cdAt hy).of_le (self_le_add_right _ _)), ?_⟩
  have h := (e.continuousAt hex).tendsto
  have h' := hg.continuous.continuousAt.tendsto.comp h
  rw [show g (e x) = e x by simp [g, heq, hx]] at h'
  filter_upwards [e.open_source.eventually_mem hex, h.eventually ho, h'.eventually ho]
    with y hy he₁ he₂
  change g (e y) ∈ K at he₂
  have hzero : s (e.symm (g (e y))) = 0 := by
    apply (he (e.map_target (hk' he₂))).2
    rw [← heq, e.right_inv (hk' he₂)]
    simp [g, u]
  have t := heS _ he₁ _ he₂
  rw [Function.comp_apply, Function.comp_apply, e.left_inv hy, hzero, sub_zero,
    show e y - g (e y) = e y 0 • u by simp [g], heq, map_smul, smul_eq_mul] at t
  exact t.trans (mul_comm _ _)

lemma jac_of_mul (hr : CdAt M line 1 r x) {q : M → ℝ} (hq : CdAt M line 1 q x)
    (hx : r x = 0) (he : ∀ᶠ y in 𝓝 x, s y = q y * r y) :
    jac M line s x = q x • jac M line r x := by
  rw [jac_congr (show s =ᶠ[𝓝 x] fun y => q y * r y from he),
    ((hq.hasJacAt le_rfl).mul (hr.hasJacAt le_rfl)).jac, hx, zero_smul, add_zero]

lemma exists_pos_div (hk₁ : 1 ≤ k) (hk : k ≤ ∞)
    (hg : ∀ᶠ y in 𝓝 x, CdAt M M (k + 1) id y)
    (hr : ∀ᶠ y in 𝓝 x, CdAt M line (k + 1) r y)
    (hs : ∀ᶠ y in 𝓝 x, CdAt M line (k + 1) s y)
    (hd : jac M line r x ≠ 0) (hd' : jac M line s x ≠ 0) (hx : r x = 0)
    (hz : ∀ᶠ y in 𝓝 x, r y = 0 → s y = 0)
    (hp : ∃ᶠ y in 𝓝 x, 0 < r y ∧ 0 ≤ s y) :
    ∃ q : M → ℝ, (∀ᶠ y in 𝓝 x, CdAt M line k q y) ∧
      (∀ᶠ y in 𝓝 x, 0 < q y ∧ s y = q y * r y) := by
  obtain ⟨q, hq, he⟩ := exists_div hk hg hr hs hd hx hz
  rw [jac_of_mul (hr.self_of_nhds.of_le le_add_self) (hq.self_of_nhds.of_le hk₁) hx he] at hd'
  have hc := hq.self_of_nhds.continuousAt
  have hpos : 0 < q x := by
    by_contra! hn
    have hlt : q x < 0 := hn.lt_of_ne fun eq => hd' (by rw [eq, zero_smul])
    obtain ⟨y, ⟨hyr, hys⟩, hye, hy⟩ :=
      (hp.and_eventually (he.and (hc.eventually (gt_mem_nhds hlt)))).exists
    exact hys.not_gt (hye.symm ▸ mul_neg_of_neg_of_pos hy hyr)
  exact ⟨q, hq, (hc.eventually (lt_mem_nhds hpos)).and he⟩

end

/-! ## Regular conformal scaling -/

section
open Cone.Extensions
variable {M : Mfd 4} {k : ℕ∞ω} {g : Lor M} {U : Set M} {r : M → ℝ}

/-- Multiply by a scalar field. -/
def rescale (g : Lor M) (r : M → ℝ) : Lor M := ⟨fun x => (g.cone x).scale (r x)⟩

lemma rescale_inChart (g : Lor M) (r : M → ℝ) (e : OpenPartialHomeomorph M (V 4)) :
    (rescale g r).inChart e = rescale (g.inChart e) (r ∘ e.symm) :=
  Lor.ext (funext fun _ => Cone.pull_scale ..)

lemma rescale_regular (h : g.Regular k U) (hr : CdOn M line k r U) (hp : ∀ x ∈ U, 0 < r x) :
    (rescale g r).Regular k U where
  good _ hx := (h.good _ hx).scale (hp _ hx)
  isOpen := h.isOpen
  reg := h.reg
  reg₂ := h.reg₂
  cont x hx p hp' := by
    let i := M.chart p
    have he : r ∘ i.symm ∘ i =ᶠ[𝓝 x] r :=
      (i.open_source.eventually_mem hp').mono fun _ hy => congrArg r (i.left_inv hy)
    rw [rescale_inChart]
    have hy := (hr.continuousOn x hx).congr_of_eventuallyEq (he.filter_mono nhdsWithin_le_nhds)
      he.self_of_nhds
    exact (h.cont x hx p hp').cone_scale hy
      (Lor.inChart_good (M.isChart p) hp' (h.good _ hx)) (he.self_of_nhds.symm ▸ hp x hx)
  smooth x hx p he := by
    have ht := (hr.cdAt (h.isOpen.mem_nhds hx)).contDiffAt he (line.mem _)
    rw [rescale_inChart]
    exact (contDiffAt_pi.mp ht 0).smul (h.smooth x hx p he)

end

/-! ## Basic wall -/

namespace Wall

variable {M : Mfd 4} {W : Wall M} {k l : ℕ∞ω} {U U' : Set M} {x : M}

lemma face_subset : W.face U ⊆ U := fun _ hx => hx.1

lemma face_mono (h : U ⊆ U') : W.face U ⊆ W.face U' :=
  fun _ hx => ⟨h hx.1, hx.2⟩

lemma dom_mono (h : U ⊆ U') : W.dom U ⊆ W.dom U' :=
  image_mono (face_mono h)

lemma g_time (W : Wall M) : W.g.time = W.h.time := rfl

lemma g_cone (hx : 0 < W.Ω x) :
    W.g.cone x = (W.h.cone x).scale (W.Ω x ^ 2)⁻¹ := by simp [g, hx]

lemma g_causal (W : Wall M) : W.g.causal = W.h.causal := by
  ext x v
  apply Cone.scale_causal
  split <;> positivity

lemma face_relOpen (h : RelOpen U' U) :
    RelOpen (W.face U') (W.face U) := by
  obtain ⟨O, ho, rfl⟩ := h.exists_open
  rw [show W.face (U ∩ O) = W.face U ∩ O by ext; exact and_right_comm]
  exact (RelOpen.refl _).inter_open ho

namespace Basic

lemma one_le (h : W.Basic k U) : 1 ≤ k := (by decide : (1:ℕ∞ω) ≤ 2).trans h.low

lemma nonneg (h : W.Basic k U) (hx : x ∈ U) : 0 ≤ W.Ω x :=
  h.isOpen.subset hx

lemma reg₂ (h : W.Basic k U) : Reg M 2 := by
  obtain ⟨_, -, hr⟩ := h.regularNear
  exact hr.reg₂

lemma reg (h : W.Basic k U) : CdNear M M (k + 1) id U := by
  obtain ⟨O, ho, hr⟩ := h.regularNear
  exact ⟨O, hr.isOpen, ho, hr.reg⟩

lemma goodOn (h : W.Basic k U) : W.h.GoodOn U := by
  obtain ⟨O, ho, hr⟩ := h.regularNear
  exact hr.toGoodOn.mono ho

lemma good (h : W.Basic k U) (hx : x ∈ U) : (W.h.cone x).Good :=
  h.goodOn.good x hx

lemma isMetricAt (h : W.Basic k U) (hx : x ∈ U) : M.IsMetricAt k W.h.mat x := by
  obtain ⟨O, ho, hr⟩ := h.regularNear
  exact hr.isMetricAt (ho hx)

lemma eventually (h : W.Basic k U) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, y ∈ U ↔ 0 ≤ W.Ω y := by
  filter_upwards [eventually_nhdsWithin_iff.mp (h.isOpen.mem x hx)]
    with _ hy using ⟨h.nonneg, hy⟩

lemma eventually_face (h : W.Basic k U) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, y ∈ W.face U ↔ W.Ω y = 0 := by
  filter_upwards [h.eventually hx] with y hy
  exact ⟨fun h => h.2, fun h => ⟨hy.mpr h.ge, h⟩⟩

lemma map_nhds (h : W.Basic k U) (hx : x ∈ W.face U) :
    map W.Ω (𝓝 x) = 𝓝 0 :=
  hx.2 ▸ map_nhds_of_jac_ne_zero ((h.cdNear.cdAt hx.1).of_le h.one_le)
    (h.transverse x hx)

lemma pos (h : W.Basic k U) (hx : x ∈ interior U) : 0 < W.Ω x := by
  have hx' := interior_subset hx
  refine (h.nonneg hx').lt_of_ne fun he => ?_
  have f := frequently_lt_nhds (0:ℝ)
  rw [← h.map_nhds ⟨hx', he.symm⟩, frequently_map] at f
  obtain ⟨y, hy, hy'⟩ :=
    (f.and_eventually (isOpen_interior.eventually_mem hx)).exists
  exact (h.nonneg (interior_subset hy')).not_gt hy

lemma interior_iff (h : W.Basic k U) :
    x ∈ interior U ↔ x ∈ U ∧ 0 < W.Ω x := by
  refine ⟨fun hx => ⟨interior_subset hx, h.pos hx⟩,
    fun ⟨hx, hp⟩ => mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [h.eventually hx, (h.cdNear.cdAt hx).continuousAt.eventually
    (eventually_gt_nhds hp)] with _ hy hp using hy.mpr hp.le

lemma dichotomy (h : W.Basic k U) (hx : x ∈ U) :
    x ∈ interior U ∨ x ∈ W.face U :=
  (h.nonneg hx).lt_or_eq.imp (fun hp => h.interior_iff.mpr ⟨hx, hp⟩)
    (fun he => ⟨hx, he.symm⟩)

lemma face_eq (h : W.Basic k U) : W.face U = U \ interior U :=
  Set.ext fun _ => ⟨fun hx => ⟨hx.1, fun hn => (h.pos hn).ne' hx.2⟩,
    fun hx => (h.dichotomy hx.1).resolve_left hx.2⟩

lemma closure (h : W.Basic k U) : U ⊆ closure (interior U) := by
  intro x hx
  rcases h.dichotomy hx with hi | hf
  · exact subset_closure hi
  have f := frequently_gt_nhds (0:ℝ)
  rw [← h.map_nhds hf, frequently_map] at f
  exact mem_closure_iff_frequently.mpr
    ((f.and_eventually (h.eventually hx)).mono
      fun _ hy => h.interior_iff.mpr ⟨hy.2.mpr hy.1.le, hy.1⟩)

lemma regular (h : W.Basic k U) : W.h.Regular k (interior U) := by
  obtain ⟨O, ho, hr⟩ := h.regularNear
  exact hr.mono isOpen_interior (interior_subset.trans ho)

lemma phys (h : W.Basic k U) : W.g.Regular k (interior U) := by
  refine (rescale_regular h.regular (((h.cdNear.cdOn.mono interior_subset).pow 2).inv
    (fun x hx => (pow_pos (h.pos hx) 2).ne')) (fun _ hx => inv_pos.mpr
      (pow_pos (h.pos hx) 2))).congr ?_
  exact fun _ hx => g_cone (h.pos hx)

lemma chart (h : W.Basic k U) (hx : x ∈ W.face U) :
    ∃ e : OpenPartialHomeomorph M (V 4), x ∈ e.source ∧ IsChart M k e ∧
      (∀ y, e y 0 = W.Ω y) ∧ (∀ y ∈ e.source, y ∈ U ↔ 0 ≤ W.Ω y) := by
  obtain ⟨e, he, hs, hc, heq⟩ := exists_chart_coord h.one_le
    ((h.reg.of_le le_self_add).eventually hx.1) (h.cdNear.eventually hx.1)
    (h.transverse x hx) (h.eventually hx.1)
  exact ⟨e, he, hc, heq, fun _ hy => hs hy⟩

end Basic

/-! ## Parametrizations -/

lemma injective_of_pull {m n : ℕ} {G : Mat m m} {A : Mat m n} (h : (pull G A).det ≠ 0) :
    Function.Injective A.mulVec := by
  intro x y e
  apply mulVec_injective_iff_det_ne.mpr h
  rw [pull, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_mulVec]

variable {D : Set cyl} {f : cyl → M} {q : cyl}

namespace IsParam

lemma cdAt (p : W.IsParam k U D f) (hq : q ∈ D) : CdAt cyl M k f q :=
  p.cd.cdAt (p.isOpen.mem_nhds hq)

lemma rank (p : W.IsParam k U D f) (hq : q ∈ D) :
    Function.Injective (jac cyl M f q).mulVec := by
  obtain ⟨a, ha, he⟩ := p.conformal q hq
  suffices (W.h.first cyl f q).det ≠ 0 from injective_of_pull this
  rw [he, Matrix.det_smul]
  exact mul_ne_zero (pow_pos ha _).ne' (sliced_cylMetric q).det_ne

lemma cone_scale (p : W.IsParam k U D f) (h : W.Basic k U) (hq : q ∈ D) :
    ∃ a : ℝ, 0 < a ∧ (W.h.cone (f q)).pull (jac cyl M f q) =
      (Cone.ofSlice (cylMetric q)).scale a := by
  obtain ⟨a, ha, he⟩ := p.conformal q hq
  have g := (h.good (p.maps hq).1).pull_of_exists_time (p.rank hq) ⟨_, p.time q hq⟩
  refine ⟨a, ha, g.eq_of_time ((sliced_cylMetric q).good.scale ha) he (p.time q hq) ?_⟩
  rw [Cone.scale_time, Cone.ofSlice_time, bil_single, cylMetric_zero_zero]
  norm_num

lemma causal_iff (p : W.IsParam k U D f) (h : W.Basic k U) (hq : q ∈ D) (v : V 3) :
    W.h.causal (f q) (jac cyl M f q *ᵥ v) ↔ (Cone.ofSlice (cylMetric q)).causal v := by
  obtain ⟨a, ha, he⟩ := p.cone_scale h hq
  exact ((h.good (p.maps hq).1).pull_causal_of_exists_time ⟨_, p.time q hq⟩).symm.trans
    (by rw [he, Cone.scale_causal _ ha])

lemma time_iff (p : W.IsParam k U D f) (h : W.Basic k U) (hq : q ∈ D) (v : V 3) :
    W.h.time (f q) (jac cyl M f q *ᵥ v) ↔ (Cone.ofSlice (cylMetric q)).time v := by
  obtain ⟨a, ha, he⟩ := p.cone_scale h hq
  rw [← Cone.scale_time _ a _, ← he]
  rfl

lemma tangent (p : W.IsParam k U D f) (h : W.Basic k U) (hq : q ∈ D) :
    jac M line W.Ω (f q) * jac cyl M f q = 0 := by
  have he : W.Ω ∘ f =ᶠ[𝓝 q] fun _ => 0 :=
    (p.isOpen.eventually_mem hq).mono fun _ hy => (p.maps hy).2
  rw [← jac_comp q ((h.cdNear.cdAt (p.maps hq).1).of_le h.one_le)
    ((p.cdAt hq).of_le h.one_le), jac_congr he, jac_const]

lemma retraction (p : W.IsParam k U D f) (h : W.Basic k U) (hq : q ∈ D) :
    ∃ r : M → cyl, ∀ᶠ y in 𝓝 (f q),
      CdAt M cyl k r y ∧ r y ∈ D ∧ (W.Ω y = 0 → f (r y) = y) := by
  obtain ⟨e, he, ce, heq, -⟩ := h.chart (p.maps hq)
  let b := sp ∘ e
  have cb y hy : CdAt M (flat 3) k b y := cd_sp.cdAt.comp _ (ce.cdAt hy)
  have hbc : ∀ᶠ z in 𝓝 q, CdAt cyl (flat 3) k (b ∘ f) z := by
    filter_upwards [p.isOpen.eventually_mem hq, (p.cdAt hq).continuousAt.eventually
      (e.open_source.eventually_mem he)] with y hy hz using (cb _ hz).comp _ (p.cdAt hy)
  have hd : (jac cyl (flat 3) (b ∘ f) q).det ≠ 0 := by
    have he' : e ∘ f =ᶠ[𝓝 q] fun y => tx 0 ((b ∘ f) y) :=
      (p.isOpen.eventually_mem hq).mono fun y hy => by
        simpa only [b, Function.comp_apply, heq, (p.maps hy).2] using (tx_sp (e (f y))).symm
    have he1 := ce.of_le h.one_le
    refine mulVec_injective_iff_det_ne.mp fun v w hv => p.rank hq ?_
    apply mulVec_injective_iff_det_ne.mpr (he1.det_jac_ne he)
    have t := jac_tx_mulVec (cdAt_const (y := (0:ℝ))) (hbc.self_of_nhds.of_le h.one_le)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← jac_comp q (he1.cdAt he) ((p.cdAt hq).of_le h.one_le), jac_congr he', t, t, hv]
    simp [jac_const]
  have hs := (p.isOpen.eventually_mem hq).and ((p.cdAt hq).continuousAt.eventually
    (e.open_source.eventually_mem he))
  obtain ⟨i, hi, hiq, his, hic⟩ := exists_chart_of_det h.one_le hbc hd hs
  have hb : b (f q) ∈ i.target := (show i q = b (f q) from congrFun hi q) ▸ i.map_source hiq
  refine ⟨i.symm ∘ b, ?_⟩
  filter_upwards [e.open_source.eventually_mem he,
    (cb _ he).continuousAt.eventually (i.open_target.eventually_mem hb)] with y hy hz
  have hs' := his (i.map_target hz)
  refine ⟨(hic.symm_cdAt hz).comp _ (cb _ hy), hs'.1, fun hh => e.injOn hs'.2 hy ?_⟩
  have hsp : sp (e (f (i.symm (b y)))) = sp (e y) := by
    have H := i.right_inv hz
    rw [hi] at H
    exact H
  rw [← tx_sp (e y), ← tx_sp (e (f _)), heq, heq, (p.maps hs'.1).2, hh, hsp]

lemma mark_eq (p : W.IsParam k U D f) (hq : q ∈ D) (he : f q = x) :
    W.mark x = q := he ▸ p.mark q hq

lemma inv (p : W.IsParam k U D f) (hx : x ∈ f '' D) :
    W.mark x ∈ D ∧ f (W.mark x) = x := by
  obtain ⟨q, hq, rfl⟩ := hx
  rw [p.mark q hq]
  exact ⟨hq, rfl⟩

lemma injOn (p : W.IsParam k U D f) : InjOn W.mark (f '' D) :=
  LeftInvOn.injOn (f₁' := f) fun _ hx => (p.inv hx).2

lemma subset_dom (p : W.IsParam k U D f) : D ⊆ W.dom U :=
  fun _ hq => ⟨_, p.maps hq, p.mark _ hq⟩

lemma relOpen (p : W.IsParam k U D f) (h : W.Basic k U) :
    RelOpen (f '' D) (W.face U) := by
  refine ⟨p.maps.image_subset, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨r, hr⟩ := p.retraction h hq
  filter_upwards [hr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with _ hy hz using ⟨_, hy.2.1, hy.2.2 hz.2⟩

lemma unique (p : W.IsParam k U D f) (h : W.Basic k U) {f' : cyl → M} {D' : Set cyl}
    (p' : W.IsParam k U D' f') (hq : q ∈ D) (hq' : q ∈ D') (he : f q = f' q) :
    f =ᶠ[𝓝 q] f' := by
  have t := (p'.cd.continuousOn q hq').tendsto_nhdsWithin p'.maps
  rw [p'.isOpen.nhdsWithin_eq hq'] at t
  filter_upwards [t.eventually ((p.relOpen h).mem _ ⟨_, hq, he⟩),
    p'.isOpen.eventually_mem hq'] with y hy hy'
  exact (congrArg f (p'.mark y hy')).symm.trans (p.inv hy).2

lemma mono (p : W.IsParam k U D f) {D' : Set cyl} (ho : IsOpen D') (hs : D' ⊆ D) :
    W.IsParam k U D' f :=
  ⟨ho, fun _ hx => p.maps (hs hx), fun _ hx => p.mark _ (hs hx), p.cd.mono hs,
    fun _ hx => p.conformal _ (hs hx), fun _ hx => p.time _ (hs hx)⟩

lemma of_maps (p : W.IsParam k U D f) (hm : MapsTo f D U') :
    W.IsParam k U' D f :=
  { p with maps := fun _ hx => ⟨hm hx, (p.maps hx).2⟩ }

lemma of_le (p : W.IsParam k U D f) (hl : l ≤ k) : W.IsParam l U D f :=
  { p with cd := p.cd.of_le hl }

lemma of_local (ho : IsOpen D)
    (p : ∀ q ∈ D, ∃ E g, W.IsParam k U E g ∧ q ∈ E ∧ f =ᶠ[𝓝 q] g) :
    W.IsParam k U D f where
  isOpen := ho
  maps q hq := by
    obtain ⟨_, _, h, hx, he⟩ := p q hq
    exact he.self_of_nhds.symm ▸ h.maps hx
  mark q hq := by
    obtain ⟨_, _, h, hx, he⟩ := p q hq
    rw [he.self_of_nhds, h.mark _ hx]
  cd q hq := by
    obtain ⟨_, _, h, hx, he⟩ := p q hq
    exact ((h.cdAt hx).congr_of_eventuallyEq he).cdWithinAt
  conformal q hq := by
    obtain ⟨_, g, h, hx, he⟩ := p q hq
    have e : W.h.first cyl f q = W.h.first cyl g q := by
      change pull (W.h.mat (f q)) (jac _ _ _ _) = _
      rw [he.self_of_nhds, jac_congr he]
      rfl
    rw [e]
    exact h.conformal _ hx
  time q hq := by
    obtain ⟨_, _, h, hx, he⟩ := p q hq
    rw [he.self_of_nhds, jac_congr he]
    exact h.time _ hx

lemma congr (p : W.IsParam k U D f) {g : cyl → M} (he : EqOn g f D) :
    W.IsParam k U D g :=
  of_local p.isOpen fun _ hq => ⟨_, _, p, hq,
    he.eventuallyEq_of_mem (p.isOpen.mem_nhds hq)⟩

end IsParam

namespace Dirichlet

lemma through (h : W.Dirichlet k U) (hx : x ∈ W.face U) :
    ∃ D f, W.IsParam k U D f ∧ W.mark x ∈ D ∧ f (W.mark x) = x := by
  obtain ⟨D, f, p, hx⟩ := h.param_exists x hx
  exact ⟨_, _, p, p.inv hx⟩

lemma dom_open (h : W.Dirichlet k U) : IsOpen (W.dom U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨_, _, p, hm, -⟩ := h.through hx
  exact mem_of_superset (p.isOpen.mem_nhds hm) p.subset_dom

lemma cd_mark (h : W.Dirichlet k U) : CdOn M cyl k W.mark (W.face U) := by
  intro x hx
  obtain ⟨D, f, p, q, hq, rfl⟩ := h.param_exists _ hx
  obtain ⟨r, hr⟩ := p.retraction h.toBasic hq
  have he : W.mark =ᶠ[𝓝[W.face U] (f q)] r := by
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hz
    exact p.mark_eq hy.2.1 (hy.2.2 hz.2)
  exact hr.self_of_nhds.1.cdWithinAt.congr_of_eventuallyEq he
    (he.self_of_nhdsWithin hx)

lemma locally_inj (h : W.Dirichlet k U) (hx : x ∈ W.face U) :
    ∃ A ∈ 𝓝[W.face U] x, InjOn W.mark A := by
  obtain ⟨D, f, p, hx⟩ := h.param_exists x hx
  exact ⟨_, (p.relOpen h.toBasic).mem x hx, p.injOn⟩

lemma exists_time (h : W.Dirichlet k U) (hx : x ∈ W.face U) :
    ∃ v, W.h.time x v ∧ jac M line W.Ω x *ᵥ v = 0 := by
  obtain ⟨D, f, p, q, hq, rfl⟩ := h.param_exists _ hx
  exact ⟨_, p.time q hq,
    by rw [Matrix.mulVec_mulVec, p.tangent h.toBasic hq, Matrix.zero_mulVec]⟩

lemma normal_pos (h : W.Dirichlet k U) (hx : x ∈ W.face U) :
    0 < bil (W.h.mat x)⁻¹ (jac M line W.Ω x 0) (jac M line W.Ω x 0) := by
  obtain ⟨v, hv, he⟩ := h.exists_time hx
  have g := h.good hx.1
  change 0 < bil (W.h.cone x).g⁻¹ _ _
  rw [← bil_raise g.isSymm g.det_ne]
  refine g.perp_pos (g.neg hv) ?_ ?_
  · rw [bil_raise_right g.det_ne]
    exact congrFun he 0
  · intro e
    have z : jac M line W.Ω x 0 = 0 := by
      rw [← mulVec_inv_mulVec₀ g.det_ne (jac M line W.Ω x 0), e, Matrix.mulVec_zero]
    apply h.transverse x hx
    ext i j
    rw [Subsingleton.elim i 0]
    exact congrFun z j

lemma isParam_of_continuousOn (h : W.Dirichlet k U) (ho : IsOpen D)
    (hc : ContinuousOn f D) (hm : MapsTo f D (W.face U))
    (he : ∀ q ∈ D, W.mark (f q) = q) :
    W.IsParam k U D f := by
  refine IsParam.of_local ho fun q hq => ?_
  obtain ⟨E, g, p, hq', he'⟩ := h.through (hm hq)
  rw [he q hq] at hq' he'
  have t := (hc q hq).tendsto_nhdsWithin hm
  rw [ho.nhdsWithin_eq hq] at t
  refine ⟨_, _, p, hq', ?_⟩
  filter_upwards [t.eventually ((p.relOpen h.toBasic).mem _ ⟨_, hq', he'⟩),
    ho.eventually_mem hq] with y hy hz
  exact (p.inv hy).2.symm.trans (congrArg g (he y hz))

lemma isParam_of_injOn [Nonempty M] (h : W.Dirichlet k U) (hi : InjOn W.mark (W.face U)) :
    W.IsParam k U (W.dom U) (W.param U) := by
  apply IsParam.of_local h.dom_open
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨D, f, p, hq, -⟩ := h.through hx
  refine ⟨_, _, p, hq, ?_⟩
  filter_upwards [p.isOpen.eventually_mem hq] with y hy
  exact (congrArg (W.param U) (p.mark y hy)).symm.trans
    (hi.leftInvOn_invFunOn (p.maps hy))

end Dirichlet

lemma Good.isParam [Nonempty M] (h : W.Good k U) :
    W.IsParam k U (W.dom U) (W.param U) :=
  h.isParam_of_injOn h.injOn

lemma Good.param_mark [Nonempty M] (h : W.Good k U) (hx : x ∈ W.face U) :
    W.param U (W.mark x) = x :=
  h.injOn.leftInvOn_invFunOn hx

/-! ## Locality -/

lemma Basic.of_le (h : W.Basic k U) (hl : 2 ≤ l) (hle : l ≤ k) :
    W.Basic l U where
  low := hl
  high := hle.trans h.high
  isOpen := h.isOpen
  regularNear := by
    obtain ⟨O, ho, hr⟩ := h.regularNear
    exact ⟨O, ho, hr.of_le hle⟩
  cdNear := h.cdNear.of_le hle
  transverse := h.transverse

lemma Dirichlet.of_le (h : W.Dirichlet k U) (hl : 2 ≤ l) (hle : l ≤ k) :
    W.Dirichlet l U where
  toBasic := h.toBasic.of_le hl hle
  param_exists x hx := by
    obtain ⟨_, _, p, hx⟩ := h.param_exists x hx
    exact ⟨_, _, p.of_le hle, hx⟩

lemma Local.of_le (h : W.Local k U) (hl : 2 ≤ l) (hle : l ≤ k) :
    W.Local l U :=
  ⟨h.toDirichlet.of_le hl hle, h.einstein.of_le hle⟩

lemma Good.of_le (h : W.Good k U) (hl : 2 ≤ l) (hle : l ≤ k) :
    W.Good l U :=
  ⟨h.toLocal.of_le hl hle, h.injOn⟩

lemma Basic.mono (h : W.Basic k U) (ho : RelOpen U' U) :
    W.Basic k U' := by
  obtain ⟨O, hs, hr⟩ := h.regularNear
  exact ⟨h.low, h.high, ho.trans h.isOpen, ⟨O, ho.subset.trans hs, hr⟩, h.cdNear.mono ho.subset,
    fun x hx => h.transverse x (face_mono ho.subset hx)⟩

lemma IsParam.restrict (p : W.IsParam k U D f) (ho : RelOpen U' U) :
    W.IsParam k U' (D ∩ f ⁻¹' U') f :=
  (p.mono ((ho.preimage p.cd.continuousOn (fun _ hx => (p.maps hx).1)).isOpen p.isOpen)
    inter_subset_left).of_maps (fun _ hx => hx.2)

lemma Dirichlet.mono (h : W.Dirichlet k U) (ho : RelOpen U' U) :
    W.Dirichlet k U' where
  toBasic := h.toBasic.mono ho
  param_exists x hx := by
    obtain ⟨D, f, p, q, hq, rfl⟩ := h.param_exists _ (face_mono ho.subset hx)
    exact ⟨_, _, p.restrict ho, q, ⟨hq, hx.1⟩, rfl⟩

lemma Local.mono (h : W.Local k U) (ho : RelOpen U' U) :
    W.Local k U' :=
  ⟨h.toDirichlet.mono ho, h.einstein.mono isOpen_interior (interior_mono ho.subset)⟩

lemma Good.mono (h : W.Good k U) (ho : RelOpen U' U) :
    W.Good k U' :=
  ⟨h.toLocal.mono ho, h.injOn.mono (face_mono ho.subset)⟩

lemma regularNear_of_local {g : Lor M} (hr : Reg M 2)
    (p : ∀ x ∈ U, ∃ O, x ∈ O ∧ g.Regular k O) :
    ∃ O, U ⊆ O ∧ g.Regular k O := by
  let A := {x | ∃ O, x ∈ O ∧ g.Regular k O}
  have ho : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨O, hx, h⟩
    exact mem_of_superset (h.isOpen.mem_nhds hx) fun _ hy => ⟨O, hy, h⟩
  exact ⟨A, fun x hx => p x hx, Lor.regular_of_locally hr ho (fun _ hx => hx)⟩

lemma Basic.of_cover (hl : 2 ≤ k) (hk : k ≤ ∞) (hr : Reg M 2)
    (p : ∀ x ∈ U, ∃ A, x ∈ A ∧ A ⊆ U ∧ W.Basic k A) :
    W.Basic k U where
  low := hl
  high := hk
  isOpen := by
    constructor
    · intro x hx
      obtain ⟨_, hx, -, h⟩ := p x hx
      exact h.nonneg hx
    · intro x hx
      obtain ⟨_, hx, hs, h⟩ := p x hx
      exact mem_of_superset (h.isOpen.mem _ hx) hs
  regularNear := regularNear_of_local hr fun x hx => by
    obtain ⟨_, hx, -, h⟩ := p x hx
    obtain ⟨O, ho, hg⟩ := h.regularNear
    exact ⟨O, ho hx, hg⟩
  cdNear := cdNear_iff.mpr fun x hx => by
    obtain ⟨_, hx, -, h⟩ := p x hx
    exact h.cdNear.eventually hx
  transverse x hx := by
    obtain ⟨_, ha, -, h⟩ := p x hx.1
    exact h.transverse x ⟨ha, hx.2⟩

lemma Dirichlet.of_cover (hl : 2 ≤ k) (hk : k ≤ ∞) (hr : Reg M 2)
    (p : ∀ x ∈ U, ∃ A, x ∈ A ∧ A ⊆ U ∧ W.Dirichlet k A) :
    W.Dirichlet k U where
  toBasic := Basic.of_cover hl hk hr fun x hx => by
    obtain ⟨_, hx, hs, h⟩ := p x hx
    exact ⟨_, hx, hs, h.toBasic⟩
  param_exists x hx := by
    obtain ⟨_, ha, hs, h⟩ := p x hx.1
    obtain ⟨_, _, e, hx⟩ := h.param_exists x ⟨ha, hx.2⟩
    exact ⟨_, _, e.of_maps (fun _ hy => hs (e.maps hy).1), hx⟩

lemma Local.of_cover (hl : 2 ≤ k) (hk : k ≤ ∞) (hr : Reg M 2)
    (p : ∀ x ∈ U, ∃ A, x ∈ A ∧ A ⊆ U ∧ W.Local k A) :
    W.Local k U := by
  have h : W.Dirichlet k U := Dirichlet.of_cover hl hk hr fun x hx => by
    obtain ⟨_, hx, hs, h⟩ := p x hx
    exact ⟨_, hx, hs, h.toDirichlet⟩
  refine ⟨h, Lor.einstein_of_locally hr isOpen_interior fun x hx => ?_⟩
  obtain ⟨_, ha, -, g⟩ := p x (interior_subset hx)
  exact ⟨_, g.interior_iff.mpr ⟨ha, h.pos hx⟩, g.einstein⟩

end Wall

/-! ## Uniqueness of derivatives -/

lemma uniqueJacWithinAt_of_chart {n : ℕ} {M : Mfd n} {f : V n → M} {S : Set (V n)}
    {U : Set M} {x : V n} (hu : UniqueDiffWithinAt ℝ S x) (hm : MapsTo f S U)
    (hf : CdAt (flat n) M 1 f x) (hd : (jac (flat n) M f x).det ≠ 0) :
    UniqueJacWithinAt M U (f x) := by
  let A := jac (flat n) M f x
  let e := ContinuousLinearEquiv.equivOfInverse (matCL n n A) (matCL n n (A⁻¹))
    (inv_mulVec_mulVec₀ hd) (mulVec_inv_mulVec₀ hd)
  let g := M.chart (f x) ∘ f
  have hx := hf.continuousAt ((M.chart (f x)).open_source.mem_nhds (M.mem _))
  have t : HasJacWithinAt (flat n) M f A (S ∩ f ⁻¹' (M.chart (f x)).source) x :=
    (hf.hasJacAt le_rfl).hasJacWithinAt
  unfold HasJacWithinAt at t
  have r : HasFDerivWithinAt g e.toContinuousLinearMap (S ∩ f ⁻¹' (M.chart (f x)).source) x := t.2
  refine (r.uniqueDiffWithinAt_of_continuousLinearEquiv e (hu.inter hx)).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (show (M.chart (f x)).symm (M.chart (f x) (f y)) ∈ U by
    rw [(M.chart (f x)).left_inv hy.2]
    exact hm hy.1)

namespace Wall.Basic
variable {M : Mfd 4} {W : Wall M} {U : Set M} {x : M} {k : ℕ∞ω}

lemma uniqueJac (h : W.Basic k U) (hx : x ∈ U) : UniqueJacWithinAt M U x := by
  rcases h.dichotomy hx with hi | hf
  · exact uniqueJacWithinAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨e, he, ce, heq, heU⟩ := h.chart hf
  let f : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let S : Set (V 4) := {y | 0 ≤ f y}
  have hc : Convex ℝ S := convex_halfSpace_ge f.isLinear _
  have hne : (interior S).Nonempty := by
    use tx 1 0
    rw [mem_interior_iff_mem_nhds]
    apply f.continuous.continuousAt
    exact le_mem_nhds (zero_lt_one (α := ℝ))
  have hu : UniqueDiffWithinAt ℝ S (e x) :=
    uniqueDiffOn_convex hc hne _ (show 0 ≤ e x 0 by rw [heq, hf.2])
  have ht := e.map_source he
  have ce1 := ce.of_le h.one_le
  rw [← e.left_inv he]
  refine uniqueJacWithinAt_of_chart (hu.inter (e.open_target.mem_nhds ht))
    ?_ (ce1.symm_cdAt ht) (ce1.det_jac_symm_ne ht)
  intro y hy
  rw [heU _ (e.map_target hy.2), ← heq, e.right_inv hy.2]
  exact hy.1

lemma jac_congr {n : ℕ} {N : Mfd n} {f g : M → N}
    (h : W.Basic k U) (hx : x ∈ U)
    (hf : CdAt M N 1 f x) (hg : CdAt M N 1 g x) (he : f =ᶠ[𝓝[U] x] g) :
    jac M N f x = jac M N g x :=
  (hf.hasJacAt le_rfl).hasJacWithinAt.unique (h.uniqueJac hx)
    ((hg.hasJacAt le_rfl).hasJacWithinAt.congr_of_eventuallyEq_of_mem he hx)

end Wall.Basic

/-! ## Representative coordinates -/

namespace Rep

variable {k : ℕ∞ω} {U : Set (V 4)} (a : Rep)

lemma open_iff : a.wall.Open U ↔ RelOpen U tube := by
  rw [Wall.Open, ← show {p | 0 ≤ defZ p} = tube from Set.ext fun _ => defZ_nonneg]
  rfl

lemma mark_cylMap (q : cyl) : a.wall.mark (cylMap q) = q :=
  Function.leftInverse_invFun injective_cylMap q

lemma cylMap_mark {p : V 4} (hp : defZ p = 0) :
    cylMap (a.wall.mark p) = p := by
  obtain ⟨q, rfl⟩ := mem_range_cylMap.mpr hp
  rw [mark_cylMap]

lemma injOn : InjOn a.wall.mark (a.wall.face U) :=
  LeftInvOn.injOn (f₁' := cylMap) fun _ hx => cylMap_mark _ hx.2

lemma dom_eq : a.wall.dom U = cylMap ⁻¹' U := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_preimage, cylMap_mark _ hp.2]
    exact hp.1
  · intro h
    exact ⟨cylMap q, ⟨h, defZ_cylMap q⟩, mark_cylMap ..⟩

lemma basic (hl : 2 ≤ k) (hk : k ≤ ∞) (ho : RelOpen U tube)
    (hr : ∃ O, U ⊆ O ∧ a.wall.h.Regular k O) :
    a.wall.Basic k U :=
  ⟨hl, hk, (open_iff _).mpr ho, hr, cdNear_of_cd (cd_defZ _),
    fun _ hx => jac_defZ_ne hx.2⟩

lemma regular_of_sliced (ho : IsOpen U) (hc : ContDiffOn ℝ k a U)
    (hs : ∀ p ∈ U, Sliced (a p)) :
    a.wall.h.Regular k U :=
  Lor.regular_flat.mpr ⟨Lor.goodOn_flat.mpr ⟨fun p hp => (hs p hp).good,
    hc.continuousOn.cone_ofSlice hs⟩, ho, hc⟩

lemma isParam (h : a.wall.Dirichlet k U) :
    a.wall.IsParam k U (cylMap ⁻¹' U) cylMap := by
  apply h.isParam_of_continuousOn (dom_eq a ▸ h.dom_open)
    ((cd_cylMap (k := 1)).cdOn.continuousOn) _
    (fun q _ => a.mark_cylMap q)
  exact fun q hq => ⟨hq, defZ_cylMap q⟩

lemma dirichlet (h : a.wall.Basic k U)
    (hc : ∀ q, cylMap q ∈ U → ∃ r : ℝ, 0 < r ∧
      a.wall.h.first cyl cylMap q = r • cylMetric q) :
    a.wall.Dirichlet k U := by
  have ho : IsOpen (cylMap ⁻¹' U) := by
    obtain ⟨O, ho, rfl⟩ := h.isOpen.exists_open
    rw [preimage_inter, preimage_eq_univ_iff.mpr ?_, univ_inter]
    · exact ho.preimage (cd_cylMap (k := 1)).continuous
    · rintro _ ⟨q, rfl⟩
      exact (defZ_cylMap q).ge
  refine ⟨h, fun p hp => ⟨_, cylMap, ⟨ho, fun q hq => ⟨hq, defZ_cylMap q⟩,
    fun q _ => mark_cylMap a q, cd_cylMap.cdOn, hc, ?_⟩, ?_⟩⟩
  · intro q hq
    obtain ⟨r, hr, he⟩ := hc q hq
    apply (Cone.ofSlice_time ..).mpr
    constructor
    · rw [← bil_pull]
      change bil (a.wall.h.first cyl cylMap q) _ _ < _
      rw [he, smul_bil, bil_single, cylMetric_zero_zero]
      simpa only [mul_neg_one, neg_lt_zero]
    · rw [jac_cylMap_time, tx_zero]
      exact zero_lt_one
  · obtain ⟨q, rfl⟩ := mem_range_cylMap.mpr hp.2
    exact ⟨q, hp.1, rfl⟩

lemma good (h : a.wall.Local k U) : a.wall.Good k U :=
  ⟨h, a.injOn⟩

end Rep

lemma dirichlet_bg : (Rep.wall bg).Dirichlet ∞ tube :=
  Rep.dirichlet bg (Rep.basic bg (by decide) le_rfl (RelOpen.refl _)
    ⟨_, subset_univ _, regular_bg _⟩)
    (fun _ _ => ⟨1, zero_lt_one, by rw [one_smul]; rfl⟩)

lemma mem_interior_tube {p : V 4} :
    p ∈ interior tube ↔ sp p ∈ interior disk := by
  rw [dirichlet_bg.interior_iff, ← defZ_pos]
  exact ⟨And.right, fun h => ⟨defZ_nonneg.mp h.le, h⟩⟩

lemma cd_tx {n : ℕ} {k : ℕ∞ω} (t : ℝ) : Cd (flat n) (flat (n+1)) k (tx t) :=
  cd_flat_iff.mpr (contDiff_const.tx contDiff_id)

lemma jac_tx {n : ℕ} (t : ℝ) (x : V n) :
    jac (flat n) (flat (n+1)) (tx t) x = sliceIncl n := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have h := jac_tx_mulVec (cdAt_const (y := t)) ((flat n).reg_one x)
    (Pi.single j 1)
  rw [jac_const, jac_id, Matrix.zero_mulVec, Matrix.one_mulVec] at h
  rw [sliceIncl_mulVec]
  exact h

lemma first_tx (g : Lor (flat 4)) (t : ℝ) (x : V 3) :
    g.first (flat 3) (tx t) x = sliceMetric (g.mat (tx t x)) := by
  change pull _ (jac _ _ _ _) = _
  rw [jac_tx, pull_sliceIncl]

lemma adapted_bg : Rep.Adapted bg :=
  ⟨fun _ _ => by rw [first_tx]; exact (sliced_bg _).sliceMetric_posDef,
    fun p _ => time_bg p⟩

namespace Rep

variable {a : Rep} {U : Set (V 4)}

lemma Adapted.slice (h : a.Adapted) (hs : sheet ⊆ U) :
    a.wall.Slice U (tx 0) where
  cdNear := cdNear_of_cd (cd_tx 0)
  spacelike := h.spacelike
  maps := mapsTo_iff_image_subset.mpr hs
  boundary x := ⟨hs (mem_image_of_mem _ (sphere_mem_disk x)), defZ_cylMap (0, x)⟩
  mark x := mark_cylMap a (0, x)
  injOn _ _ _ _ e := congrArg (sp (n := 3)) e

lemma Germ.compatible (h : a.Germ) : a.Compatible := by
  obtain ⟨U, hs, g⟩ := h.solution
  refine ⟨h.toAdapted, ⟨U, hs, g.toDirichlet⟩, fun x hx j => ?_⟩
  have hi : tx 0 x ∈ interior U := g.interior_iff.mpr
    ⟨hs (mem_image_of_mem _ (interior_subset hx)), defZ_pos.mpr (by rw [sp_tx]; exact hx)⟩
  have he : (flat 4).ricci a.wall.g.mat + (3:ℝ) • a.wall.g.mat =ᶠ[𝓝 (tx 0 x)] 0 := by
    filter_upwards [isOpen_interior.eventually_mem hi] with y hy
    rw [Pi.add_apply, Pi.smul_apply, g.einstein.ricci y hy, neg_smul, neg_add_cancel, Pi.zero_apply]
  rw [(he.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_zero]
  rfl

lemma Germ.admissible (h : a.Germ) : a.data.Admissible := ⟨a, h.compatible, rfl⟩

end Rep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomLag
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation

/-!
# Toolbox for lag integrals

Plot smoothness, basic integrability, and velocity-space description.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology FastInstances FastInstances.Normed

section Plots

variable {P E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Smooth plots -/

variable {x : P}

/-- Smooth plot of the spatial sphere. -/
def Plot (q : P → S3) (x : P) : Prop :=
  ContDiffAt ℝ ∞ (fun y => (q y).1) x

/-- Smooth plot of spacetime. -/
structure StagePlot (p : P → ESU) (x : P) : Prop where
  fst : ContDiffAt ℝ ∞ (fun y => (p y).1) x
  snd : Plot (fun y => (p y).2) x

theorem decode_val (q : S3) : sph.toSph q.1 = q := sph.toSph_incl q

theorem cmAt_iff_spatial {k : ℕ∞ω} {f : S3 → E} {r : S3} :
    CmAt S3 k f r ↔ ContDiffAt ℝ k (fun v => f (sph.toSph v)) r.1 := by
  constructor
  · intro h
    have h' : CmAt S3 k f (sph.toSph r.1) := (decode_val r).symm ▸ h
    exact cmAt_flat_iff.mp (h'.comp _ (sph.cdAt_toSph (sph.incl_ne_zero r)))
  · intro h
    have hi : CmAt S3 k (fun r => r.1) r := (sph.cd_incl _ _).cmAt
    simpa only [Function.comp_def, decode_val] using hi.postcomp h

namespace Plot

variable {q r : P → S3}

theorem val (h : Plot q x) : ContDiffAt ℝ ∞ (fun y => (q y).1) x := h

theorem continuousAt (h : Plot q x) : ContinuousAt q x :=
  sph.isometry_incl.isEmbedding.isInducing.continuousAt_iff.mpr h.val.continuousAt

theorem const {q : S3} : Plot (fun _ => q) x := contDiffAt_const

theorem congr (hq : Plot q x) (h : r =ᶠ[𝓝 x] q) : Plot r x :=
  hq.val.congr_of_eventuallyEq (h.fun_comp Subtype.val)

theorem comp {g : E → P} {z} (h : Plot q (g z)) (hg : ContDiffAt ℝ ∞ g z) :
    Plot (fun y => q (g y)) z := h.val.comp _ hg

theorem post {f : S3 → E} (h : Plot q x) (hf : CmAt S3 ∞ f (q x)) :
    ContDiffAt ℝ ∞ (fun y => f (q y)) x := by
  simpa only [Function.comp_def, decode_val] using (cmAt_iff_spatial.mp hf).comp x h.val

theorem post_cd {f : S3 → S3} (h : Plot q x) (hf : CdAt S3 S3 ∞ f (q x)) :
    Plot (fun y => f (q y)) x :=
  h.post (sph.cdAt_iff_incl.mp hf).cmAt

theorem toSph {v : P → V 4} (h : ContDiffAt ℝ ∞ v x) (hne : v x ≠ 0) :
    Plot (fun y => sph.toSph (v y)) x :=
  (cdAt_flat_iff.mp (sph.cdAt_iff_incl.mp (sph.cdAt_toSph hne))).comp _ h

/-- Frequently used with the side condition `rfl`. -/
theorem decode (r : S3) {v : P → V 4} (h : ContDiffAt ℝ ∞ v x) (he : v x = r.1) :
    Plot (fun y => sph.toSph (v y)) x :=
  toSph h (he.symm ▸ sph.incl_ne_zero r)

end Plot

def mulQB : V 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => LinearMap.toContinuousLinearMap (leftQ v)
      map_add' := fun v w => ContinuousLinearMap.ext (add_mulQ v w)
      map_smul' := fun a v => ContinuousLinearMap.ext fun w => smul_mulQ v w a }

theorem contDiffAt_mulQ {v w : P → V 4} {k : ℕ∞ω}
    (hv : ContDiffAt ℝ k v x) (hw : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (fun y => mulQ (v y) (w y)) x :=
  (mulQB.contDiff.contDiffAt.comp _ hv).clm_apply hw

namespace Plot

variable {q r : P → S3}

theorem mul (hq : Plot q x) (hr : Plot r x) :
    Plot (fun y => q y * r y) x := contDiffAt_mulQ hq.val hr.val

theorem inv (hq : Plot q x) : Plot (fun y => (q y)⁻¹) x :=
  conjQL.toContinuousLinearMap.contDiff.contDiffAt.comp _ hq.val

theorem neg (hq : Plot q x) : Plot (fun y => -q y) x := hq.val.neg

theorem lagStereo {v : P → V 3} (h : ContDiffAt ℝ ∞ v x) :
    Plot (fun y => stereo (v y)) x :=
  (sph.contDiff_param true _).contDiffAt.comp _ (h.const_smul (1/2 : ℝ))

theorem sample {l : P → ℝ} {v : P → V 3}
    (hq : Plot q x) (hl : ContDiffAt ℝ ∞ l x) (hv : ContDiffAt ℝ ∞ v x) :
    Plot (fun y => sample (q y) (l y) (v y)) x :=
  (lagStereo (hl.neg.smul hv)).mul hq

end Plot

/-- Ambient spacetime vector space. -/
abbrev Ambient := ℝ × V 4

def amb (p : ESU) : Ambient := (p.1, p.2.1)
def unpack (w : Ambient) : ESU := (w.1, sph.toSph w.2)

theorem unpack_amb (p : ESU) : unpack (amb p) = p :=
  Prod.ext rfl (decode_val p.2)

theorem cm_amb {k} : Cm ESU k amb := by
  have h : Cd ESU ESU k id := reg_line.prod (sph.reg _ _)
  exact fun p => (h p).fst.cmAt.prodMk (sph.cdAt_iff_incl.mp (h p).snd).cmAt

theorem cdAt_unpack {k} {w} (hw : w.2 ≠ (0 : V 4)) :
    CdAt (line ×ᵐ flat 4) ESU k unpack w := by
  have h : CdAt (line ×ᵐ flat 4) (line ×ᵐ flat 4) k id w := reg_line.prod reg_flat w
  exact h.fst.prodMk ((sph.cdAt_toSph hw).comp _ h.snd)

theorem cmAt_iff_stage {k} {f : ESU → E} {p} :
    CmAt ESU k f p ↔ ContDiffAt ℝ k (fun w => f (unpack w)) (amb p) := by
  constructor
  · intro h
    have h' : CmAt ESU k f (unpack (amb p)) := (unpack_amb p).symm ▸ h
    exact (cmAt_iff_contDiffAt _).mp
      (h'.comp (amb p) (cdAt_unpack (sph.incl_ne_zero p.2)))
  · intro h
    simpa only [Function.comp_def, unpack_amb] using (cm_amb p).postcomp h

namespace StagePlot

variable {p : P → ESU}

theorem amb (h : StagePlot p x) : ContDiffAt ℝ ∞ (fun y => amb (p y)) x :=
  h.fst.prodMk h.snd.val

theorem continuousAt (h : StagePlot p x) : ContinuousAt p x :=
  h.fst.continuousAt.prodMk_nhds h.snd.continuousAt

theorem const {r : ESU} : StagePlot (fun _ => r) x := ⟨contDiffAt_const, .const⟩

theorem prod {t : P → ℝ} {q : P → S3} (ht : ContDiffAt ℝ ∞ t x) (hq : Plot q x) :
    StagePlot (fun y => (t y, q y)) x := ⟨ht, hq⟩

theorem comp {g : E → P} {z} (h : StagePlot p (g z)) (hg : ContDiffAt ℝ ∞ g z) :
    StagePlot (fun y => p (g y)) z := ⟨h.fst.comp _ hg, h.snd.comp hg⟩

theorem post {f : ESU → E} (h : StagePlot p x) (hf : CmAt ESU ∞ f (p x)) :
    ContDiffAt ℝ ∞ (fun y => f (p y)) x := by
  simpa only [Function.comp_def, unpack_amb] using (cmAt_iff_stage.mp hf).comp x h.amb

theorem decode (p : ESU) : StagePlot unpack (Lag.amb p) :=
  ⟨contDiffAt_fst, .decode p.2 contDiffAt_snd rfl⟩

end StagePlot

namespace Valid

variable {L : Lag E F}

theorem near_plot (h : L.Valid) {q : P → S3} {l : P → ℝ} {v : P → V 3}
    (hq : Plot q x) (hl : ContDiffAt ℝ ∞ l x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => L.near (q y) (l y) (v y)) x := by
  simpa only [Function.comp_def, decode_val] using
    (h.near_smooth (q x) (l x) (v x)).comp x (hq.val.prodMk (hl.prodMk hv))

theorem far_plot (h : L.Valid) {q r : P → S3} {l : P → ℝ}
    (hq : Plot q x) (hl : ContDiffAt ℝ ∞ l x) (hr : Plot r x) :
    ContDiffAt ℝ ∞ (fun y => L.far (q y) (l y) (r y)) x := by
  simpa only [Function.comp_def, decode_val] using
    (h.far_smooth (q x) (l x) (r x)).comp x (hq.val.prodMk (hl.prodMk hr.val))

variable {X : Type} [TopologicalSpace X]

theorem continuous_near (h : L.Valid) {q : X → S3} {l : X → ℝ} {v : X → V 3}
    (hq : Continuous q) (hl : Continuous l) (hv : Continuous v) :
    Continuous (fun y => L.near (q y) (l y) (v y)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  simpa only [Function.comp_def, decode_val] using
    (h.near_smooth (q z) (l z) (v z)).continuousAt.comp (x := z)
      (hq.subtype_val.prodMk (hl.prodMk hv)).continuousAt

theorem continuous_far (h : L.Valid) {q r : X → S3} {l : X → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hr : Continuous r) :
    Continuous (fun y => L.far (q y) (l y) (r y)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  simpa only [Function.comp_def, decode_val] using
    (h.far_smooth (q z) (l z) (r z)).continuousAt.comp (x := z)
      (hq.subtype_val.prodMk (hl.prodMk hr.subtype_val)).continuousAt

end Valid

variable {X : Type} [TopologicalSpace X]

theorem continuous_s3_mul {p q : X → S3} (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun y => p y * q y) :=
  sph.isometry_incl.isEmbedding.isInducing.continuous_iff.mpr
    ((mulQB.continuous.comp hp.subtype_val).clm_apply hq.subtype_val)

theorem continuous_sample {q : X → S3} {l : X → ℝ} {v : X → V 3}
    (hq : Continuous q) (hl : Continuous l) (hv : Continuous v) :
    Continuous (fun y => sample (q y) (l y) (v y)) := by
  have hs : Continuous stereo :=
    (sph.continuous_stereo_symm _).comp (continuous_id.const_smul (1/2 : ℝ))
  exact continuous_s3_mul (hs.comp (hl.neg.smul hv)) hq

end Plots

/-! ## Tame functions and integrability -/

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Strongly measurable and maps compact sets to relatively compact sets. -/
structure Tame (f : X → E) : Prop where
  meas : StronglyMeasurable f
  maps : ∀ {K}, IsCompact K → ∃ K', IsCompact K' ∧ MapsTo f K K'

namespace Tame

variable {f : X → E}

theorem of_continuous [SecondCountableTopology X] [OpensMeasurableSpace X]
    (hf : Continuous f) : Tame f :=
  ⟨hf.stronglyMeasurable, fun h => ⟨_, h.image hf, mapsTo_image _ _⟩⟩

theorem bound (hf : Tame f) {K} (hK : IsCompact K) :
    ∃ C, ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨_, hc, hf⟩ := hf.maps hK
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  exact ⟨C, fun _ hx => hC _ (hf hx)⟩

theorem comp {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace X] [OpensMeasurableSpace Y] {g : Y → X}
    (hf : Tame f) (hg : Continuous g) : Tame (fun y => f (g y)) := by
  refine ⟨hf.meas.comp_measurable hg.measurable, fun h => ?_⟩
  obtain ⟨_, hc, hf⟩ := hf.maps (h.image hg)
  exact ⟨_, hc, hf.comp (mapsTo_image _ _)⟩

theorem post {g : E → F} (hf : Tame f) (hg : Continuous g) :
    Tame (fun x => g (f x)) := by
  refine ⟨hg.comp_stronglyMeasurable hf.meas, fun h => ?_⟩
  obtain ⟨_, hc, hf⟩ := hf.maps h
  exact ⟨_, hc.image hg, (mapsTo_image _ _).comp hf⟩

theorem prod {g : X → F} (hf : Tame f) (hg : Tame g) : Tame (fun x => (f x, g x)) := by
  refine ⟨hf.meas.prodMk hg.meas, fun h => ?_⟩
  obtain ⟨_, hc, hf⟩ := hf.maps h
  obtain ⟨_, hc', hg⟩ := hg.maps h
  exact ⟨_, hc.prod hc', fun _ hx => ⟨hf hx, hg hx⟩⟩

theorem clm_apply [NormedSpace ℝ E] [NormedSpace ℝ F] {L : X → E →L[ℝ] F}
    (hL : Tame L) (hf : Tame f) : Tame (fun x => L x (f x)) :=
  (hL.prod hf).post (continuous_fst.clm_apply continuous_snd)

variable {μ : Measure X} {K : Set X}

theorem integrable [IsFiniteMeasure μ] (hf : Tame f)
    (h : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.bound h
  exact (integrable_const C).mono' hf.meas.aestronglyMeasurable (hμ.mono hC)

variable [T2Space X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]

theorem integrableOn (hf : Tame f) (h : IsCompact K) : IntegrableOn f K μ := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact h.measure_lt_top⟩
  exact hf.integrable h (ae_restrict_mem h.measurableSet)

theorem integrable_supp (hf : Tame f) (h : IsCompact K) (hs : ∀ x, f x ≠ 0 → x ∈ K) :
    Integrable f μ :=
  (integrableOn_iff_integrable_of_support_subset (fun x => hs x)).mp (hf.integrableOn h)

end Tame
end

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {L : Lag E F}

theorem clm_ne {A : E →L[ℝ] F} {u : E} (h : A u ≠ 0) : A ≠ 0 := by
  rintro rfl
  exact h rfl

theorem isCompact_slow : IsCompact {v | slow v} := by
  apply (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_le continuous_rad continuous_const)
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_rad v).trans hv

def nearFn (L : Lag E F) (f : ESU → E) (p : ESU) (l : ℝ) (v : V 3) : F :=
  L.near p.2 l v (f (p.1 - l, sample p.2 l v))

def farFn (L : Lag E F) (f : ESU → E) (p : ESU) (l : ℝ) (r : S3) : F :=
  L.far p.2 l r (f (p.1 - l, r))

namespace Valid

variable {f : ESU → E}

theorem tame_near (h : L.Valid) (hf : Tame f) (p) :
    Tame (fun w : ℝ × V 3 => L.nearFn f p w.1 w.2) :=
  (Tame.of_continuous (h.continuous_near continuous_const continuous_fst continuous_snd)).clm_apply
    (hf.comp ((continuous_const.sub continuous_fst).prodMk
      (continuous_sample continuous_const continuous_fst continuous_snd)))

theorem tame_far (h : L.Valid) (hf : Tame f) (p) :
    Tame (fun w : ℝ × S3 => L.farFn f p w.1 w.2) :=
  (Tame.of_continuous (h.continuous_far continuous_const continuous_fst continuous_snd)).clm_apply
    (hf.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))

theorem integrable_near (h : L.Valid) (hf : Tame f) (p l) : Integrable (L.nearFn f p l) :=
  ((h.tame_near hf p).comp (continuous_const.prodMk continuous_id)).integrable_supp
    isCompact_slow fun _ hne => (h.near_supp (clm_ne hne)).2

theorem integrable_far (h : L.Valid) (hf : Tame f) (p l) : Integrable (L.farFn f p l) prob3 :=
  ((h.tame_far hf p).comp (continuous_const.prodMk continuous_id)).integrable
    isCompact_univ (.of_forall fun _ => mem_univ _)

theorem integrable₂_near (h : L.Valid) (hf : Tame f) (p) :
    Integrable (fun l => ∫ v, L.nearFn f p l v) :=
  ((h.tame_near hf p).integrable_supp (isCompact_Icc.prod isCompact_slow) fun _ hne =>
    let he := h.near_supp (clm_ne hne)
    ⟨abs_le.mp he.1, he.2⟩).integral_prod_left

theorem integrable₂_far (h : L.Valid) (hf : Tame f) (p) :
    Integrable (fun l => ∫ r, L.farFn f p l r ∂prob3) := by
  obtain ⟨δ, _, hd⟩ := h.far_supp
  exact ((h.tame_far hf p).integrable_supp (isCompact_Icc.prod isCompact_univ) fun _ hne =>
    ⟨hd (clm_ne hne), mem_univ _⟩).integral_prod_left

end Valid

/-! ## Joint velocity space -/

/-- Velocity parameter; left = near term, right = far term. -/
abbrev Vels := V 3 ⊕ S3

namespace Vels

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Smooth plot of velocity space. -/
def Smooth (v : P → Vels) (x : P) : Prop :=
  (∃ u, ContDiffAt ℝ ∞ u x ∧ v =ᶠ[𝓝 x] fun y => Sum.inl (u y)) ∨
    (∃ r, Plot r x ∧ v =ᶠ[𝓝 x] fun y => Sum.inr (r y))

namespace Smooth

variable {x : P} {v : P → Vels}

theorem inl {u} (h : ContDiffAt ℝ ∞ u x) : Smooth (fun y => Sum.inl (u y)) x :=
  Or.inl ⟨u, h, .rfl⟩

theorem inr {r} (h : Plot r x) : Smooth (fun y => Sum.inr (r y)) x :=
  Or.inr ⟨r, h, .rfl⟩

theorem const {a} : Smooth (fun _ => a) x := by
  cases a
  · exact .inl contDiffAt_const
  · exact .inr .const

theorem comp {g : E → P} {z} (h : Smooth v (g z)) (hg : ContDiffAt ℝ ∞ g z) :
    Smooth (fun y => v (g y)) z := by
  rcases h with ⟨_, h, he⟩ | ⟨_, h, he⟩
  · exact Or.inl ⟨_, h.comp _ hg, he.comp_tendsto hg.continuousAt⟩
  · exact Or.inr ⟨_, h.comp hg, he.comp_tendsto hg.continuousAt⟩

end Smooth

abbrev Space := ℝ × V 3 × V 4

def code : Vels → Space :=
  Sum.elim (fun v => (-1, v, 0)) (fun r => (1, 0, r.1))

def read (w : Space) : Vels :=
  if w.1 < 0 then Sum.inl w.2.1 else Sum.inr (sph.toSph w.2.2)

theorem continuous_code : Continuous code :=
  (continuous_const.prodMk (continuous_id.prodMk continuous_const)).sumElim
    (continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val))

theorem read_code (v : Vels) : read (code v) = v := by
  cases v <;> simp [read, code, decode_val]

theorem smooth_read (v : Vels) : Smooth read (code v) := by
  cases v with
  | inl u =>
      left
      refine ⟨_, contDiffAt_snd.fst, ?_⟩
      filter_upwards [continuous_fst.continuousAt.eventually
        (gt_mem_nhds (show (code (Sum.inl u)).1 < 0 from neg_neg_of_pos one_pos))] with z hz
      exact ite_eq_left hz
  | inr r =>
      right
      refine ⟨_, .decode r contDiffAt_snd.snd rfl, ?_⟩
      filter_upwards [continuous_fst.continuousAt.eventually
        (lt_mem_nhds (show 0 < (code (Sum.inr r)).1 from one_pos))] with z hz
      exact ite_eq_right (not_lt_of_ge (le_of_lt hz))

theorem Smooth.decode (v : Vels) {x : P} {w}
    (h : ContDiffAt ℝ ∞ w x) (he : w x = code v) : Smooth (fun y => read (w y)) x :=
  (show Smooth read (w x) from he.symm ▸ smooth_read v).comp h

end Vels

open Topology

scoped instance : BorelSpace Vels := by
  refine ⟨le_antisymm ?_ ?_⟩
  · intro s hs
    obtain ⟨hl, hr⟩ := measurableSet_sum_iff.mp hs
    have he : Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) = s := by
      refine Subset.antisymm (union_subset (image_preimage_subset ..) (image_preimage_subset ..)) ?_
      rintro (x|x) hx
      · exact Or.inl ⟨x,hx,rfl⟩
      · exact Or.inr ⟨x,hx,rfl⟩
    let : MeasurableSpace Vels := borel _
    have : BorelSpace Vels := ⟨rfl⟩
    rw [← he]
    exact MeasurableSet.union
      (IsClosedEmbedding.inl.measurableEmbedding.measurableSet_image' hl)
      (IsClosedEmbedding.inr.measurableEmbedding.measurableSet_image' hr)
  · refine MeasurableSpace.generateFrom_le fun s (hs : IsOpen s) => ?_
    exact ⟨(hs.preimage continuous_inl).measurableSet, (hs.preimage continuous_inr).measurableSet⟩

def vBox : Set Vels := Sum.inl '' {v | slow v} ∪ range Sum.inr

theorem isCompact_vBox : IsCompact vBox :=
  (isCompact_slow.image continuous_inl).union (isCompact_range continuous_inr)

def vVol : Measure Vels :=
  Measure.map Sum.inl (volume.restrict {v | slow v}) + Measure.map Sum.inr prob3

instance : IsFiniteMeasure vVol := by
  have : IsFiniteMeasure (volume.restrict {v | slow v}) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_slow.measure_lt_top⟩
  unfold vVol
  infer_instance

theorem ae_vVol {P : Vels → Prop} :
    (∀ᵐ v ∂vVol, P v) ↔
      (∀ᵐ v ∂(volume.restrict {v | slow v}), P (Sum.inl v)) ∧ (∀ᵐ r ∂prob3, P (Sum.inr r)) :=
  ae_add_measure_iff.trans (and_congr
    IsClosedEmbedding.inl.measurableEmbedding.ae_map_iff
    IsClosedEmbedding.inr.measurableEmbedding.ae_map_iff)

theorem ae_vBox : ∀ᵐ v ∂vVol, v ∈ vBox :=
  ae_vVol.mpr
    ⟨(ae_restrict_mem isCompact_slow.measurableSet).mono fun v hv => Or.inl ⟨v, hv, rfl⟩,
     .of_forall fun r => Or.inr ⟨r, rfl⟩⟩

theorem integral_vVol {f : Vels → E} (hf : Integrable f vVol) :
    (∫ v, f v ∂vVol) =
      (∫ v in {v | slow v}, f (Sum.inl v)) + ∫ r, f (Sum.inr r) ∂prob3 := by
  obtain ⟨hl, hr⟩ := integrable_add_measure.mp hf
  rw [vVol, integral_add_measure hl hr,
    IsClosedEmbedding.inl.measurableEmbedding.integral_map,
    IsClosedEmbedding.inr.measurableEmbedding.integral_map]

/-- Amplitude on joint velocity space. -/
def amp (L : Lag E F) (q : S3) (l : ℝ) : Vels → E →L[ℝ] F :=
  Sum.elim (L.near q l) (L.far q l)

/-- Sample on joint velocity space. -/
def spot (q : S3) (l : ℝ) : Vels → S3 := Sum.elim (sample q l) id

def look (p : ESU) (l : ℝ) (v : Vels) : ESU := (p.1 - l, spot p.2 l v)

/-- Smoothness on spatial-point × lag × velocity. -/
def Fine (A : S3 → ℝ → Vels → E) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}
    {q : P → S3} {l : P → ℝ} {v : P → Vels},
    Plot q x → ContDiffAt ℝ ∞ l x → Vels.Smooth v x →
      ContDiffAt ℝ ∞ (fun y => A (q y) (l y) (v y)) x

theorem Valid.fine (h : L.Valid) : Fine L.amp := by
  rintro P _ _ x q l v hq hl (⟨_, hv, he⟩|⟨_, hv, he⟩)
  · apply (h.near_plot hq hl hv).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    exact congrArg (L.amp _ _) hy
  · apply (h.far_plot hq hl hv).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    exact congrArg (L.amp _ _) hy

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}

theorem Plot.spot {q : P → S3} {l v}
    (hq : Plot q x) (hl : ContDiffAt ℝ ∞ l x) (hv : Vels.Smooth v x) :
    Plot (fun y => spot (q y) (l y) (v y)) x := by
  rcases hv with ⟨_, hv, he⟩ | ⟨_, hv, he⟩
  · exact (hq.sample hl hv).congr (he.mono fun y => congrArg (Lag.spot _ _))
  · exact hv.congr (he.mono fun y => congrArg (Lag.spot _ _))

theorem StagePlot.look {p : P → ESU} {l v}
    (hp : StagePlot p x) (hl : ContDiffAt ℝ ∞ l x) (hv : Vels.Smooth v x) :
    StagePlot (fun y => look (p y) (l y) (v y)) x :=
  ⟨hp.fst.sub hl, hp.snd.spot hl hv⟩

section
omit [MeasurableSpace X]

theorem Fine.continuous {A : S3 → ℝ → Vels → E} (h : Fine A)
    {q : X → S3} {l v} (hq : Continuous q) (hl : Continuous l) (hv : Continuous v) :
    Continuous (fun y => A (q y) (l y) (v y)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have ha : ContDiffAt ℝ ∞ (fun w : V 4 × ℝ × Vels.Space =>
      A (sph.toSph w.1) w.2.1 (Vels.read w.2.2)) ((q x).1, l x, Vels.code (v x)) :=
    h (.decode (q x) contDiffAt_fst rfl) contDiffAt_snd.fst
      (.decode (v x) contDiffAt_snd.snd rfl)
  simpa only [Function.comp_def, decode_val, Vels.read_code] using
    ha.continuousAt.comp (x := x)
      (hq.subtype_val.prodMk (hl.prodMk (Vels.continuous_code.comp hv))).continuousAt

theorem Valid.continuous_amp (h : L.Valid) {q : X → S3} {l v}
    (hq : Continuous q) (hl : Continuous l) (hv : Continuous v) :
    Continuous (fun x => L.amp (q x) (l x) (v x)) := Fine.continuous h.fine hq hl hv

theorem continuous_spot {q : X → S3} {l v}
    (hq : Continuous q) (hl : Continuous l) (hv : Continuous v) :
    Continuous (fun x => spot (q x) (l x) (v x)) := by
  have h : Fine (fun q l v => (spot q l v).1) := fun hq hl hv => (hq.spot hl hv).val
  exact sph.isometry_incl.isEmbedding.isInducing.continuous_iff.mpr (h.continuous hq hl hv)

theorem continuous_look {p : X → ESU} {l v}
    (hp : Continuous p) (hl : Continuous l) (hv : Continuous v) :
    Continuous (fun x => look (p x) (l x) (v x)) :=
  (hp.fst.sub hl).prodMk (continuous_spot hp.snd hl hv)

end

theorem Valid.amp_supp (h : L.Valid) {q l v} (hne : L.amp q l v ≠ 0) :
    |l| ≤ 1 / 4 ∧ v ∈ vBox := by
  cases v with
  | inl v =>
      obtain ⟨hl, hv⟩ := h.near_supp hne
      exact ⟨hl, Or.inl ⟨v, hv, rfl⟩⟩
  | inr r =>
      obtain ⟨_, hd, hs⟩ := h.far_supp
      obtain ⟨hl, hu⟩ := hs hne
      exact ⟨(le_of_eq (abs_of_pos (hd.trans_le hl))).trans hu, Or.inr ⟨r, rfl⟩⟩

/-! ## Single-integral description -/

abbrev lVol : Measure ℝ := volume.restrict (Ioc 0 (1 / 2))
abbrev boxVol : Measure (ℝ × Vels) := lVol.prod vVol
def box : Set (ℝ × Vels) := Icc 0 (1 / 2) ×ˢ vBox

theorem isCompact_box : IsCompact box := isCompact_Icc.prod isCompact_vBox

theorem ae_lVol : ∀ᵐ l ∂lVol, l ∈ Ioc 0 (1 / 2) :=
  ae_restrict_mem measurableSet_Ioc

theorem ae_box : ∀ᵐ z ∂boxVol, z ∈ box :=
  ((Measure.quasiMeasurePreserving_fst.ae ae_lVol).and
    (Measure.quasiMeasurePreserving_snd.ae ae_vBox)).mono fun _ h =>
      ⟨⟨h.1.1.le, h.1.2⟩, h.2⟩

def integrand (L : Lag E F) (f : ESU → E) (p : ESU) (z : ℝ × Vels) : F :=
  L.amp p.2 z.1 z.2 (f (look p z.1 z.2))

def layer (L : Lag E F) (f : ESU → E) (p : ESU) (l : ℝ) : F :=
  ∫ v, L.integrand f p (l,v) ∂vVol

namespace Valid
variable {f : ESU → E}

theorem tame (h : L.Valid) (hf : Tame f) (p) : Tame (L.integrand f p) :=
  (Tame.of_continuous (h.continuous_amp continuous_const continuous_fst continuous_snd)).clm_apply
    (hf.comp (continuous_look continuous_const continuous_fst continuous_snd))

theorem integrable (h : L.Valid) (hf : Tame f) (p) :
    Integrable (L.integrand f p) boxVol :=
  (h.tame hf p).integrable isCompact_box ae_box

theorem integrable_vel (h : L.Valid) (hf : Tame f) (p l) :
    Integrable (fun v => L.integrand f p (l,v)) vVol :=
  ((h.tame hf p).comp (continuous_const.prodMk continuous_id)).integrable isCompact_vBox ae_vBox

theorem integrable_layer (h : L.Valid) (hf : Tame f) (p) :
    Integrable (L.layer f p) lVol :=
  (h.integrable hf p).integral_prod_left

theorem layer_eq (h : L.Valid) (hf : Tame f) (p l) :
    L.layer f p l =
      (∫ v, L.nearFn f p l v) + (∫ r, L.farFn f p l r ∂prob3) := by
  rw [layer, integral_vVol (h.integrable_vel hf p l)]
  refine congrArg (· + _) (setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := L.nearFn f p l) ?_)
  exact fun v hv => not_ne_iff.mp fun hne => hv (h.near_supp (clm_ne hne)).2

theorem act_layer (h : L.Valid) (hf : Tame f) (p) :
    L.act f p = ∫ l, L.layer f p l ∂lVol := by
  calc
    _ = ∫ l in Ioi (0 : ℝ), L.layer f p l := by
      unfold act nearAct farAct
      simp_rw [h.layer_eq hf p]
      exact (integral_add (h.integrable₂_near hf p).integrableOn
        (h.integrable₂_far hf p).integrableOn).symm
    _ = _ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      intro l hl
      have hzero (v) : L.integrand f p (l,v) = 0 := by
        by_contra he
        exact hl.2 ⟨hl.1, ((le_abs_self l).trans (h.amp_supp (clm_ne he)).1).trans (by norm_num)⟩
      simp [layer, hzero]

theorem act_integral (h : L.Valid) (hf : Tame f) (p) :
    L.act f p = ∫ z, L.integrand f p z ∂boxVol :=
  (h.act_layer hf p).trans (integral_prod _ (h.integrable hf p)).symm

end Valid

/-! ## Validity constructors -/

def ofAmp (A : S3 → ℝ → Vels → E →L[ℝ] F) : Lag E F :=
  ⟨fun q l v => A q l (Sum.inl v), fun q l r => A q l (Sum.inr r)⟩

theorem ofAmp_amp (A : S3 → ℝ → Vels → E →L[ℝ] F) : (ofAmp A).amp = A := by
  funext q l v
  cases v <;> rfl

/-- Allowed support with transverse bound and far delay both `δ`. -/
def window (δ : ℝ) (q : S3) (l : ℝ) : Vels → Prop :=
  Sum.elim
    (fun v => (|l| ≤ 1 / 4 ∧ slow v) ∧
      (δ ≤ |S3.z q| ∨ δ ≤ |l| ∨ δ ≤ |S3.xyz q ⬝ᵥ v|))
    (fun _ => l ∈ Icc δ (1 / 4))

theorem window_mono {δ δ' q l v} (hd : δ ≤ δ') :
    window δ' q l v → window δ q l v := by
  cases v
  · exact fun h => ⟨h.1, h.2.imp (le_trans hd) (Or.imp (le_trans hd) (le_trans hd))⟩
  · exact fun h => ⟨hd.trans h.1, h.2⟩

theorem continuous_xyz : Continuous S3.xyz :=
  continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_subtype_val

theorem continuous_z : Continuous S3.z :=
  (continuous_apply _).comp continuous_subtype_val

theorem isClosed_window (δ v) :
    IsClosed {w : S3 × ℝ | window δ w.1 w.2 v} := by
  cases v with
  | inl v =>
      exact ((isClosed_le continuous_snd.abs continuous_const).inter
        (isCompact_slow.isClosed.preimage continuous_const)).inter
        ((isClosed_le continuous_const (continuous_z.comp continuous_fst).abs).union
         ((isClosed_le continuous_const continuous_snd.abs).union
           (isClosed_le continuous_const
             ((continuous_xyz.comp continuous_fst).dotProduct continuous_const).abs)))
  | inr r => exact isClosed_Icc.preimage continuous_snd

theorem Valid.windowed (h : L.Valid) :
    ∃ δ, 0 < δ ∧ ∀ q l v, L.amp q l v ≠ 0 → window δ q l v := by
  obtain ⟨a, ha, ha'⟩ := h.transverse
  obtain ⟨b, hb, hb'⟩ := h.far_supp
  refine ⟨_, lt_min ha hb, ?_⟩
  rintro q l (v | r) hne
  · refine window_mono (min_le_left ..) ⟨h.near_supp hne, ?_⟩
    by_contra! hc
    exact hne (ha' _ _ _ hc.1 hc.2.1 hc.2.2)
  · exact window_mono (min_le_right ..) (hb' hne)

theorem valid_mk (ha : Fine L.amp) {δ} (hd : 0 < δ)
    (hw : ∀ q l v, L.amp q l v ≠ 0 → window δ q l v) : L.Valid where
  near_smooth q _ _ :=
    ha (.decode q contDiffAt_fst rfl) contDiffAt_snd.fst (.inl contDiffAt_snd.snd)
  far_smooth q _ r :=
    ha (.decode q contDiffAt_fst rfl) contDiffAt_snd.fst
      (.inr (.decode r contDiffAt_snd.snd rfl))
  near_supp {q l v} h := (hw q l (Sum.inl v) h).1
  transverse := ⟨δ, hd, by
    intro q l v hq hl hv
    by_contra hne
    rcases (hw q l (Sum.inl v) hne).2 with h | h | h
    · exact hq.not_ge h
    · exact hl.not_ge h
    · exact hv.not_ge h⟩
  far_supp := ⟨δ, hd, fun {q l r} => hw q l (Sum.inr r)⟩

theorem valid_ofAmp {A : S3 → ℝ → Vels → E →L[ℝ] F} (ha : Fine A)
    {δ} (hd : 0 < δ) (hw : ∀ q l v, A q l v ≠ 0 → window δ q l v) :
    (ofAmp A).Valid :=
  valid_mk (by rw [ofAmp_amp]; exact ha) hd (by rw [ofAmp_amp]; exact hw)

/-- Add two kernels. -/
def plus (L K : Lag E F) : Lag E F :=
  ofAmp (fun q l v => L.amp q l v + K.amp q l v)

theorem plus_near (L K : Lag E F) : (L.plus K).near = L.near + K.near := rfl
theorem plus_far (L K : Lag E F) : (L.plus K).far = L.far + K.far := rfl

theorem Valid.plus_ok {K} (h : L.Valid) (k : K.Valid) : (L.plus K).Valid := by
  obtain ⟨_, ha, wa⟩ := h.windowed
  obtain ⟨_, hb, wb⟩ := k.windowed
  refine valid_ofAmp (fun hq hl hv => (h.fine hq hl hv).add (k.fine hq hl hv)) (lt_min ha hb) ?_
  intro q l v hne
  by_cases he : L.amp q l v = 0
  · rw [he, zero_add] at hne
    exact window_mono (min_le_right ..) (wb _ _ _ hne)
  exact window_mono (min_le_left ..) (wa _ _ _ he)

theorem Valid.plus_act {K} (h : L.Valid) (k : K.Valid)
    {f} (hf : Tame f) (p) : (L.plus K).act f p = L.act f p + K.act f p := by
  rw [(h.plus_ok k).act_integral hf, h.act_integral hf, k.act_integral hf,
    ← integral_add (h.integrable hf p) (k.integrable hf p)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  unfold integrand plus
  rw [ofAmp_amp]
  rfl

/-! ## Splitting off the far tail -/

/-- Keep the near term only, further multiplying by a lag cutoff. -/
def short (L : Lag E F) (χ : ℝ → ℝ) : Lag E F :=
  ⟨fun q l v => χ l • L.near q l v, 0⟩

theorem short_near (χ : ℝ → ℝ) (q l v) :
    (L.short χ).near q l v = χ l • L.near q l v := rfl

private def farPart (L : Lag E F) : Lag E F := ⟨0, L.far⟩

namespace Valid

private theorem farPart_ok (h : L.Valid) : L.farPart.Valid where
  near_smooth _ _ _ := contDiffAt_const
  near_supp H := (H rfl).elim
  transverse := ⟨1, one_pos, fun _ _ _ _ _ _ => rfl⟩
  far_smooth := h.far_smooth
  far_supp := h.far_supp

theorem short_ok (h : L.Valid) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) :
    (L.short χ).Valid where
  near_smooth q l v :=
    (hc.contDiffAt.comp _ contDiffAt_snd.fst).smul (h.near_smooth q l v)
  near_supp H := h.near_supp (fun he => H (by rw [short_near, he, smul_zero]))
  transverse := by
    obtain ⟨δ, hd, hd'⟩ := h.transverse
    exact ⟨δ, hd, fun _ _ _ ha hb hc => by rw [short_near, hd' _ _ _ ha hb hc, smul_zero]⟩
  far_smooth _ _ _ := contDiffAt_const
  far_supp := ⟨1, one_pos, fun H => (H rfl).elim⟩

theorem layer_near (h : L.Valid) (ho : L.far = 0)
    {f} (hf : Tame f) (p l) :
    L.layer f p l = ∫ v, L.nearFn f p l v := by
  rw [h.layer_eq hf]
  simp [farFn, ho]

theorem layer_far (h : L.Valid) (ho : L.near = 0)
    {f} (hf : Tame f) (p l) :
    L.layer f p l = ∫ r, L.farFn f p l r ∂prob3 := by
  rw [h.layer_eq hf]
  simp [nearFn, ho]

theorem layer_short (h : L.Valid) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ)
    {f} (hf : Tame f) (p l) :
    (L.short χ).layer f p l = χ l • ∫ v, L.nearFn f p l v := by
  rw [(h.short_ok hc).layer_near rfl hf, ← integral_smul]
  rfl

variable [LagChartAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem split_act (h : L.Valid) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ)
    (h0 : χ =ᶠ[𝓝 0] 1) :
    ∃ K : Lag E F, K.Valid ∧ K.near = 0 ∧
      ∀ {f}, Tame f → ∀ p, L.act f p = (L.short χ).act f p + K.act f p := by
  have he : (fun l => 1 - χ l) =ᶠ[𝓝 0] 0 := h0.mono fun _ hl => sub_eq_zero.mpr hl.symm
  obtain ⟨K, k, ho, hm⟩ := h.geometry.move _ (contDiff_const.sub hc) he
  have s := h.short_ok hc
  have r := h.farPart_ok
  refine ⟨_, k.plus_ok r, by rw [plus_near, ho, zero_add]; rfl, fun {f} hf p => ?_⟩
  rw [k.plus_act r hf, ← add_assoc, h.act_layer hf, s.act_layer hf, k.act_layer hf,
    r.act_layer hf, ← integral_add' (s.integrable_layer hf p) (k.integrable_layer hf p),
    ← integral_add ((s.integrable_layer hf p).add (k.integrable_layer hf p))
      (r.integrable_layer hf p)]
  refine integral_congr_ae (ae_lVol.mono ?_)
  intro l hl
  dsimp only [Pi.add_apply]
  rw [h.layer_eq hf, h.layer_short hc hf, k.layer_far ho hf, r.layer_far rfl hf]
  have hk : (1 - χ l) • (∫ v, L.nearFn f p l v) = ∫ r, K.farFn f p l r ∂prob3 :=
    hm p.2 l hl.1 (fun r => f (p.1 - l,r))
  rw [← hk, ← add_smul, add_sub_cancel, one_smul]
  rfl

theorem trim_act (h : L.Valid) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ)
    (h0 : χ =ᶠ[𝓝 0] 1) :
    ∃ K : Lag E F, K.Valid ∧ K.near = (L.short χ).near ∧
      ∀ {f}, Tame f → L.act f = K.act f := by
  obtain ⟨_, k, ho, he⟩ := h.split_act hc h0
  have s := h.short_ok hc
  refine ⟨_, s.plus_ok k, by rw [plus_near, ho, add_zero], fun hf => funext fun p => ?_⟩
  rw [s.plus_act k hf, he hf]

end Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Overlay.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIOverlay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.GaugeState
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant

/-!
# The gate overlay

Clamp spatially into the guide cylinder. Split the Dirac residual into a force
supported outside and a guide error supported inside (both vanish through the
gate). Solve with this force; compare against the guide outside by uniqueness
with spacelike barrier. Discharge inside, using exactness through the gate and
draining to gate and bottom. This works uniformly for running families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Overlay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Ultra CEFE Sweep
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Exact part -/

open Engine
open Tame (residual)

structure Setup (P : Type) where
  D : Deck
  B : Basin
  κ : ℝ
  z : P → V 4 → Raw
  v : P → V 3 → RawSp
  c : ℝ

namespace Setup
open SmoothBranching.Extensions

variable {P : Type} (s : Setup P)

def clamp (y : V 3) : V 3 :=
  y + Real.smoothTransition (100 * (rad y - 0.27)) • (((0.28 / rad y) - 1) • y)

variable {x : V 4} {y : V 3}

lemma clamp_eq (h : rad y ≤ 0.27) : clamp y = y := by
  rw [clamp, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]

lemma clamp_far (h : 0.27 ≤ rad y) : rad (clamp y) ∈ Icc 0.27 0.28 := by
  unfold clamp
  set a := Real.smoothTransition _
  have ha : 0 ≤ a := Real.smoothTransition.nonneg (100 * (rad y - 0.27))
  have hb : a ≤ 1 := Real.smoothTransition.le_one (100 * (rad y - 0.27))
  have hp : 0 < rad y := by linarith
  have he : (1+a*(0.28 / rad y - 1))*rad y = (1-a)*rad y + a*0.28 := by field_simp; ring
  have hn : 0 ≤ 1+a*(0.28 / rad y - 1) :=
    nonneg_of_mul_nonneg_left (he.symm ▸ add_nonneg (mul_nonneg (sub_nonneg.mpr hb) hp.le)
      (mul_nonneg ha (by norm_num))) hp
  rw [smul_smul]; nth_rw 1 [← one_smul ℝ y]; rw [← add_smul, rad_smul, abs_of_nonneg hn, he]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hb), ha]
  · rcases le_total (rad y) 0.28 with h'|h'
    · linarith only [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hb)]
    · rw [show a = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
      norm_num

lemma clamp_mem (y) : clamp y ∈ foot := by
  rcases le_total (rad y) 0.27 with h|h
  · rw [clamp_eq h]; exact h.trans (by norm_num)
  · exact (clamp_far h).2.trans (by norm_num)

lemma cd_clamp : ContDiff ℝ ∞ clamp := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  rcases lt_or_ge (rad z) 0.27 with h|h
  · exact contDiffAt_id.congr_of_eventuallyEq
      ((continuous_rad.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hz => clamp_eq hz.le)
  have hr := contDiffAt_rad (k := ∞) (show z ≠ 0 by rintro rfl; norm_num at h)
  exact contDiffAt_id.add ((Real.smoothTransition.contDiff.contDiffAt.comp z
    (contDiffAt_const.mul (hr.sub contDiffAt_const))).smul
    (((contDiffAt_const.div hr (by linarith)).sub contDiffAt_const).smul contDiffAt_id))

def clip (x : V 4) := tx (x 0) (clamp (sp x))

lemma cd_clip : ContDiff ℝ ∞ clip := by
  exact (contDiff_apply ℝ ℝ 0).tx (cd_clamp.comp contDiff_sp)

lemma clip_eq (h : R x < 0.27) : clip =ᶠ[𝓝 x] id :=
  (((continuous_rad.comp continuous_sp).continuousAt).eventually (gt_mem_nhds h)).mono
    fun _ hz => by rw [clip, clamp_eq hz.le, tx_sp]; rfl

lemma clip_tx (y) : clip (tx 0 y) = tx 0 (clamp y) := by simp [clip]

def A (u : Raw) := u.A 0
def W (u : Raw) := stateOf u.spatial
def Z (p : P) := s.z p ∘ clip
def a (p : P) := A ∘ s.Z p
def w (p : P) := W ∘ s.Z p
def d (p : P) := stateOf ∘ s.v p ∘ clamp
def res (p : P) := residual (s.a p) (s.w p)
def gate := s.D.gate s.B.k ∘ clip
def e (p : P) (x : V 4) := if s.B.level ≤ s.gate x then s.res p x else 0
def f (p : P) := s.res p - s.e p
def sys (p : P) := system (s.a p) (s.f p)

def band := {x : V 4 | x 0 ∈ Icc 0 s.B.top}
def low := {x | s.gate x ≤ s.B.level}
def K := tube s.B.top s.c 0
def out (u : P → Engine.Field) (p : P) (x : V 4) :=
  if s.B.level ≤ s.D.gate s.B.k x then (s.sys p).raw (u p) x else s.z p x

lemma cd_A : ContDiff ℝ ∞ A :=
  (contDiff_apply ℝ _ 0).comp contDiff_snd.fst

lemma cd_spatial : ContDiff ℝ ∞ Raw.spatial := by
  refine contDiff_fst.prodMk (ContDiff.prodMk ?_ contDiff_snd.snd.snd)
  exact contDiff_pi.mpr fun i => (contDiff_apply ℝ _ i.succ).comp contDiff_snd.fst

lemma cd_W [StateAPI] {u : Raw} (ht : Thread u.cof 0) : ContDiffAt ℝ ∞ W u :=
  (StateAPI.cd_stateOf _ (a := u.A 0) (by rw [stateOf_spatial_cof]; exact ht.toTimeFrame)).comp
    u cd_spatial.contDiffAt

lemma cof (p x) : (s.w p x).cof (s.a p x) = (s.Z p x).cof := stateOf_spatial_cof _

section
variable {u : V 4 → Raw} {κ : ℝ}

lemma true_res [DecodeAPI] (h : ∀ᶠ y in 𝓝 x, TrueAt κ u y) :
    residual (A ∘ u) (W ∘ u) x = 0 := by
  obtain ⟨op, ho, hz⟩ := DecodeAPI.decoded_residual
  have ht := h.self_of_nhds
  refine (hz u x (ht.cd.of_le (by decide)) ht.thread.toTimeFrame).trans ?_
  have he : (fun q => unsplitAt u q 0) =ᶠ[𝓝 x] fun _ => 0 := h.mono fun _ t => t.exact.eqn
  dsimp only
  have hh : parts (fun q => unsplitAt u q 0) x = 0 := by
    funext i; rw [parts, pd, he.fderiv_eq]; simp
  rw [ht.exact.eqn, hh]
  exact (ho _ ht.thread.toTimeFrame).2

lemma wedge (u : V 4 → Raw) (x : V 4) :
    hWedge (legs (u x).A) (u x).r = (unsplitAt u x 0).H := by
  change _ = _ - hTarget _ 0
  rw [show hTarget (u x).I.Ω 0 = 0 by funext i; rw [hTarget, Pi.zero_apply, smul_zero]; rfl, sub_zero]

lemma true_raw [StateAPI] (h : TrueAt κ u x) :
    (W (u x)).raw 1 (A (u x)) = u x :=
  StateAPI.recode_eq_self h.thread.toTimeFrame (by rw [wedge, h.exact.eqn]; rfl)

end

lemma box_band {r} : box s.B.top r 0 ⊆ s.band := fun _ hx => by simpa [band] using hx.1
lemma K_band : s.K ⊆ s.band := fun _ hx => by simpa [band] using hx.1
lemma cyl_band : s.B.cyl ⊆ s.band := fun _ hx => ⟨hx.1.1.1, hx.2⟩

variable [TopologicalSpace P]

structure Ready : Prop where
  geom : s.D.Geometry
  c : 0 ≤ s.c
  fit : Fits s.D s.B s.κ s.z
  cut : Cut s.D s.B s.κ s.z s.v
  fast : ∀ᶠ x in 𝓝ˢ s.band, ∀ p, (s.Z p x).cof ∈ pace s.c
  frame (y p) : Thread ((s.d p y).cof (s.a p (tx 0 y))) 0

namespace Ready
variable {s} (h : s.Ready)
include h

lemma l : 0 ≤ s.B.top := (by norm_num : (0:ℝ) ≤ 0.03).trans h.fit.admissible.top.1

lemma clip_maps : MapsTo clip s.band s.B.cyl := by
  intro x hx
  simp only [clip, Basin.cyl, slab, R, mem_ofPred_eq, tx_zero, sp_tx]
  exact ⟨⟨⟨hx.1, hx.2.trans h.fit.admissible.top.2⟩, clamp_mem _⟩, hx.2⟩
lemma cyl_ground : tx 0 ⁻¹' s.B.cyl = foot := by ext; simp [Basin.cyl, slab, R, foot, h.l]; norm_num

lemma box_K : box s.B.top 1 0 ⊆ s.K := by
  intro x hx
  obtain ⟨ha, hb⟩ := s.box_band hx
  have hr : |x 0| ≤ 1 := by rw [abs_of_nonneg ha]; linarith [h.fit.admissible.top.2]
  refine ⟨hx.1, le_trans (b := 1) ?_ (by linarith [mul_nonneg h.c (sub_nonneg.mpr hr)])⟩
  rw [← tx_sp x, norm_tx]
  exact max_le hr hx.2

lemma cyl_K : s.B.cyl ⊆ s.K := fun x hx =>
  h.box_K ⟨by simpa [band] using s.cyl_band hx,
    (norm_le_rad _).trans (hx.1.2.trans (by norm_num))⟩

lemma cont : Continuous s.gate := (h.geom.continuous_gate _).comp cd_clip.continuous

lemma short (hx : x ∈ s.B.inside s.D) : R x < 0.27 := by
  by_contra! hr
  linarith [h.geom.outer hx.1.1 hr _ h.fit.admissible.k, hx.2,
    (abs_le.mp h.fit.admissible.level).1]

lemma high (hb : x ∈ s.band) (hg : s.B.level ≤ s.gate x) : x ∈ s.B.inside s.D := by
  have hx : clip x ∈ s.B.inside s.D := ⟨h.clip_maps hb, hg⟩
  rcases lt_or_ge (R x) 0.27 with hr|hr
  · exact (show clip x = x from (clip_eq hr).eq_of_nhds) ▸ hx
  · exact False.elim ((h.short hx).not_ge (by simpa [clip, R] using (clamp_far hr).1))

lemma gate_eq (hx : x ∈ s.B.inside s.D) : s.gate x = s.D.gate s.B.k x :=
  congrArg (s.D.gate s.B.k) (clip_eq (h.short hx)).eq_of_nhds

lemma seam (hb : x ∈ s.band) (hg : s.gate x = s.B.level) : x ∈ s.B.gate s.D :=
  let t := h.high hb hg.ge; ⟨t.1, (h.gate_eq t).symm.trans hg⟩

lemma band_union : s.B.inside s.D ∪ (s.band ∩ s.low) = s.band := by
  refine Subset.antisymm (union_subset (fun _ hx => s.cyl_band hx.1) inter_subset_left)
    (fun x hx => ?_)
  exact (le_total s.B.level (s.gate x)).imp (h.high hx) (fun g => ⟨hx, g⟩)

lemma heal : ∀ᶠ x in 𝓝ˢ (s.B.inside s.D), clip x = x :=
  eventually_nhdsSet_iff_forall.mpr fun _ hx => clip_eq (h.short hx)

omit h [TopologicalSpace P] in
lemma in_gate : s.B.gate s.D ⊆ s.B.inside s.D := fun _ hx => ⟨hx.1, hx.2.ge⟩

lemma true_Z : ∀ᶠ x in 𝓝ˢ (s.B.gate s.D), ∀ p, TrueAt s.κ (s.Z p) x := by
  filter_upwards [h.fit.solves,
    h.heal.eventually_nhdsSet.filter_mono (nhdsSet_mono in_gate)] with x hx he
  exact fun p => (hx p).congr (he.mono fun _ hh => congrArg (s.z p) hh)

section
variable [DecodeAPI]

lemma seam_res (hx : x ∈ s.B.gate s.D) : ∀ᶠ y in 𝓝 x, ∀ p, s.res p y = 0 := by
  filter_upwards [(h.true_Z.filter_mono (nhds_le_nhdsSet hx)).eventually_nhds] with y hy
  exact fun p => true_res (hy.mono fun _ t => t p)

lemma e_hi : ∀ᶠ x in 𝓝ˢ (s.B.inside s.D), ∀ p, s.e p x = s.res p x := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  rcases hx.2.lt_or_eq with lt|eq
  · rw [← h.gate_eq hx] at lt
    exact (h.cont.continuousAt.eventually (lt_mem_nhds lt)).mono fun _ hy _ => ite_eq_left hy.le
  · exact (h.seam_res ⟨hx.1, eq.symm⟩).mono fun _ hr p => by simp [e, hr p]

lemma f_hi : ∀ᶠ x in 𝓝ˢ (s.B.inside s.D), ∀ p, s.f p x = 0 :=
  h.e_hi.mono fun _ he p => sub_eq_zero.mpr (he p).symm

lemma e_lo : ∀ᶠ x in 𝓝ˢ (s.band ∩ s.low), ∀ p, s.e p x = 0 := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  rcases (show s.gate x ≤ s.B.level from hx.2).lt_or_eq with lt|eq
  · exact (h.cont.continuousAt.eventually (gt_mem_nhds lt)).mono fun _ hy _ => ite_eq_right hy.not_ge
  · exact (h.seam_res (h.seam hx.1 eq)).mono fun _ hr p => by simp [e, hr p]

end

lemma runs_Z : Runs s.Z s.band :=
  ((cd_clip.continuous.tendsto_nhdsSet h.clip_maps).eventually h.fit.runs).mono
    fun _ hr p => cd_clip.contDiffAt.tendsCAt.andThen (hr p)

lemma runs_a : Runs s.a s.band := h.runs_Z.post cd_A

lemma through_w : ∀ᶠ x in 𝓝ˢ s.band, ∀ p, (s.w p x).cof (s.a p x) ∈ pace s.c :=
  h.fast.mono fun x hf p => (s.cof p x).symm ▸ hf p

omit h in
lemma runs_one {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : P → V 4 → F} {T} (hg : Runs g T) :
    Runs (fun p => one (g p)) T :=
  hg.prodMk (hg.fderiv.post (g := fun m i => m (Pi.single i 1))
    (contDiff_pi.mpr fun _ => contDiff_id.clm_apply contDiff_const))

variable [StateAPI]

lemma runs_w : Runs s.w s.band := by
  filter_upwards [h.runs_Z, h.fast] with x hr hf
  exact fun p => (hr p).andThen (cd_W (pace_thread _ _ (hf p))).tendsCAt

lemma runs_d (y p) : TendsCAt ∞ (𝓝 p) s.d (s.d p) y :=
  (cd_clamp.contDiffAt.tendsCAt.andThen (h.cut.runs.here (clamp_mem _) p)).andThen
    (StateAPI.cd_stateOf _ (h.frame y p).toTimeFrame).tendsCAt

lemma runs_res : Runs s.res s.band := by
  unfold res
  simp_rw [res_eq]
  filter_upwards [runs_one h.runs_w, runs_one h.runs_a, h.through_w] with x hw ha ht
  intro p
  exact ((hw p).prodMk (ha p)).andThen
    (op_cd (s := (one (s.w p) x, one (s.a p) x)) (pace_thread _ _ (ht p))).tendsCAt

lemma runs_e [DecodeAPI] : Runs s.e s.band := by
  have hi : Runs s.e (s.B.inside s.D) :=
    (h.runs_res.mono (fun _ hx => s.cyl_band hx.1)).congr
      (h.e_hi.mono fun _ he p => (he p).symm)
  have lo : Runs s.e (s.band ∩ s.low) :=
    (runs_param (c := fun _ => 0) continuous_const).congr
      (h.e_lo.mono fun _ he p => (he p).symm)
  rw [← h.band_union]
  exact Eventually.union hi lo

lemma runs_f [DecodeAPI] : Runs s.f s.band := h.runs_res.sub h.runs_e
end Ready

def Found (u : P → Engine.Field) :=
  ∀ᶠ x in 𝓝ˢ (box s.B.top (s.c+2) 0), ∀ p, SmoothNear (u p) x ∧
    residual (s.a p) (u p) x = s.f p x ∧ (x 0 = 0 → u p x = s.d p (sp x)) ∧
    (u p x).cof (s.a p x) ∈ pace s.c

namespace Ready

variable {s} (h : s.Ready)
include h

lemma radius (hx : x ∈ s.B.gate s.D) : 0 < R x := by
  by_contra! he
  linarith [h.geom.inner hx.1.1 (he.trans (by norm_num)) _ h.fit.admissible.k, hx.2,
    (abs_le.mp h.fit.admissible.level).2]

lemma down_seam (hx : x ∈ s.B.gate s.D) (p : P)
    (hs : ∀ᶠ y in 𝓝 x, (s.sys p).Sol .space (s.w p) y) :
    Down .space ((s.sys p).lor (s.w p)) s.low x := by
  let g := (s.sys p).metric (s.w p)
  let d := s.D.dgate s.B.k
  have he := clip_eq (h.short (in_gate hx))
  have hs0 := hs.self_of_nhds
  have cd := h.geom.cd_gate s.B.k (h.radius hx)
  have hd : ContinuousAt d x := continuousAt_pi.mpr fun i =>
    (cd.pd i (show 1+1 ≤ ∞ by decide)).continuousAt
  have hl : ∀ᶠ y in 𝓝 x, bil (g y)⁻¹ (d y) (d y) < 0 := by
    refine ((hs0.cd_metric.continuousAt.matrix_inv hs0.upright.sliced.det_ne).bil hd hd).eventually
      (gt_mem_nhds (a := (0:ℝ)) ?_)
    change bil (pull _ ((s.w p x).cof (s.a p x)))⁻¹ _ _ < 0
    rw [s.cof, Z, Function.comp_apply, he.eq_of_nhds]
    exact h.fit.spacelike x hx p
  apply down_barrier (f := s.D.gate s.B.k)
  · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hr : ∀ᶠ y in 𝓝 x, 0 < R y :=
      (continuous_rad.comp continuous_sp).continuousAt.eventually (lt_mem_nhds (h.radius hx))
    filter_upwards [hr, hs, hl] with y hy hp hk
    refine wTimeAt_of_fderiv ((h.geom.cd_gate _ hy).of_le (by decide)) ?_
    have hm : (Cone.ofSlice (g y)).mono (d y) := by
      refine (hp.upright.sliced.good.mono_iff_bil hp.upright.time).mpr ⟨hk.le, ?_⟩
      rw [show d y = _ from h.geom.dgate _ hy, dotProduct, Fin.sum_univ_succ]
      simp
      exact le_trans (by norm_num) (h.geom.lapse _).1.le
    intro v hv
    rw [fderiv_apply_eq_sum_pd]
    exact (hm v hv).trans_eq (dotProduct_comm _ _)
  · exact nhdsWithin_le_nhds (he.mono fun y hy => by simp [hx.2, low, gate, hy])

lemma inside_K : s.B.inside s.D ⊆ s.K := fun _ hx => h.cyl_K hx.1

lemma gate_low : s.B.gate s.D ⊆ s.K ∩ s.low :=
  fun _ hx => ⟨h.inside_K (in_gate hx), ((h.gate_eq (in_gate hx)).trans hx.2).le⟩

lemma drained_in {g} (hd : Drained .space g s.K) :
    DrainedTo .space g (s.B.inside s.D) (s.B.gate s.D) := by
  have he : s.B.inside s.D = s.K ∩ {x | s.B.level ≤ s.gate x} :=
    Subset.antisymm (fun x hx => ⟨h.inside_K hx, hx.2.trans_eq (h.gate_eq hx).symm⟩)
      (fun _ hx => h.high (s.K_band hx.1) hx.2)
  have hf : s.B.gate s.D = s.K ∩ {x | s.gate x = s.B.level} :=
    Subset.antisymm (fun x hx => ⟨(h.gate_low hx).1, (h.gate_eq (in_gate hx)).trans hx.2⟩)
      (fun _ hx => h.seam (s.K_band hx.1) hx.2)
  refine ⟨he.symm ▸ hd.compact.inter_right (isClosed_le continuous_const h.cont),
    fun _ hx => hd.sub (h.inside_K hx),
    hf.symm ▸ hd.compact.inter_right (isClosed_eq h.cont continuous_const), in_gate,
    fun x hx hp => ?_, fun x hx hp => False.elim (hp.not_ge hx.1.1.1.1.1)⟩
  have lt : s.B.level < s.gate x := by
    rw [h.gate_eq hx.1]
    exact hx.1.2.lt_of_not_ge fun le => hx.2 ⟨hx.1.1, le.antisymm hx.1.2⟩
  rw [he]
  exact (hd.pos _ (h.inside_K hx.1) hp).inter
    (Down.of_mem (nhdsWithin_le_nhds (h.cont.continuousAt (le_mem_nhds lt))))

variable [StateAPI] [DecodeAPI]

lemma station_low : Station s.a s.f s.w (s.K ∩ s.low) ∅ := by
  have hb : s.K ∩ s.low ⊆ s.band := fun _ hx => s.K_band hx.1
  have hs : ∀ᶠ x in 𝓝ˢ (s.K ∩ s.low), ∀ p, (s.sys p).Sol .space (s.w p) x := by
    filter_upwards [h.runs_a.mono hb, h.runs_w.mono hb, h.runs_f.mono hb,
      h.through_w.filter_mono (nhdsSet_mono hb),
      h.e_lo.filter_mono (nhdsSet_mono (inter_subset_inter_left _ s.K_band))]
      with x ha hw hf ht he
    exact fun p => solves (ha p).contDiffAt (hf p).contDiffAt (hw p).contDiffAt
      (pace_thread _ _ (ht p)) (by rw [f, Pi.sub_apply, he p, sub_zero]; rfl)
  refine ⟨h.runs_a.mono hb, h.runs_w.mono hb, hs, fun p => ?_⟩
  have hd : Drained .space ((s.sys p).lor (s.w p)) s.K :=
    drained h.c h.l ⟨le_rfl, zero_le_one⟩
      ((h.through_w.filter_mono (nhdsSet_mono s.K_band)).mono fun _ ht => ht p)
  apply Drained.toEmpty
  refine ⟨hd.compact.inter_right (isClosed_le h.cont continuous_const),
    fun _ hx => hd.sub hx.1, fun x hx hp => (hd.pos _ hx.1 hp).inter ?_,
    fun _ hx hp => False.elim (hp.not_ge (hb hx).1)⟩
  rcases (show s.gate x ≤ s.B.level from hx.2).lt_or_eq with lt|eq
  · exact Down.of_mem (nhdsWithin_le_nhds (h.cont.continuousAt (ge_mem_nhds lt)))
  · exact h.down_seam (h.seam (hb hx) eq) p
      ((hs.filter_mono (nhds_le_nhdsSet hx)).mono fun _ t => t p)

end Ready

structure Stage (u : P → Engine.Field) : Prop extends Ready s where
  stable : ∀ᶠ x in 𝓝ˢ s.K, ∀ p, Stable s.a s.f s.d u x p s.c
  runs : Runs u s.K

variable {s} {u : P → Engine.Field}

lemma Ready.stage [StateAPI] [DecodeAPI] [Stability] [Propagation] [FirstCountableTopology P]
    (h : s.Ready) (hu : s.Found u) : s.Stage u := by
  have hs : ∀ᶠ x in 𝓝ˢ (box s.B.top (s.c+2) 0), ∀ p, Stable s.a s.f s.d u x p s.c := by
    filter_upwards [hu, h.runs_a.mono s.box_band, h.runs_f.mono s.box_band] with x ht ha hf
    intro p
    obtain ⟨hn, he, hb, hp⟩ := ht p
    have cd := hn.self_of_nhds
    exact ⟨solves (ha p).contDiffAt (hf p).contDiffAt cd (pace_thread _ _ hp) he,
      hp, cd, ha p, hf p, h.runs_d _ _, hb⟩
  exact ⟨h, hs.filter_mono (nhdsSet_mono (tube_sub h.c zero_le_one)), Engine.runs h.c h.l hs⟩

namespace Stage

open Ready

variable (h : s.Stage u)
include h

omit h in
lemma bottom {K : Set (V 4)} : Tendsto (tx 0) (𝓝ˢ (tx 0 ⁻¹' K)) (𝓝ˢ K) :=
  ((contDiff_const.tx (contDiff_id (n := ∞))).continuous.tendsto_nhdsSet fun _ hx => hx)

lemma sol : ∀ᶠ x in 𝓝ˢ s.K, ∀ p, (s.sys p).Sol .space (u p) x :=
  h.stable.mono fun _ hs p => (hs p).sol

lemma base : ∀ᶠ y in 𝓝ˢ (tx 0 ⁻¹' s.K), ∀ p, u p (tx 0 y) = s.d p y :=
  (bottom.eventually h.stable).mono fun _ t p => by simpa using (t p).bottom (by simp)

lemma station_hi : Station s.a s.f u (s.B.inside s.D) (s.B.gate s.D) :=
  ⟨h.runs_a.mono (h.inside_K.trans s.K_band), h.runs.mono h.inside_K,
    h.sol.filter_mono (nhdsSet_mono h.inside_K), fun p =>
    h.drained_in (drained h.c h.l ⟨le_rfl, zero_le_one⟩ (h.stable.mono fun _ t => (t p).pace))⟩

lemma runs_raw : Runs (fun p => (s.sys p).raw (u p)) s.K :=
  (h.runs.prodMk ((runs_param (c := fun _ => (1:ℝ)) continuous_const).prodMk
    (h.runs_a.mono s.K_band))).post cd_stateRaw

lemma cut_heal : ∀ᶠ y in 𝓝ˢ (tx 0 ⁻¹' s.B.inside s.D), clamp y = y :=
  (bottom.eventually h.heal).mono fun _ hh => by
    rw [clip_tx] at hh
    simpa using congrArg sp hh

variable [StateAPI]

lemma data_eq : ∀ᶠ y in 𝓝ˢ (tx 0 ⁻¹' s.B.inside s.D), ∀ p,
    (s.sys p).data (s.d p) y = s.v p y := by
  filter_upwards [h.cut_heal] with y he
  intro p
  calc
    _ = spatialOf (s.d p y) := StateAPI.raw_spatial ..
    _ = s.v p (clamp y) := StateAPI.spatialOf_stateOf (h.frame y p).toTimeFrame
    _ = _ := congrArg (s.v p) he

lemma initial : ∀ᶠ y in 𝓝ˢ (tx 0 ⁻¹' s.B.inside s.D), ∀ p,
    ContDiffAt ℝ 1 (s.d p) y ∧ u p (tx 0 y) = s.d p y ∧
    (s.sys p).Initial (s.d p) s.κ y := by
  filter_upwards [h.cut.solves, h.cut_heal, h.data_eq.eventually_nhdsSet,
    h.base.filter_mono (nhdsSet_mono (preimage_mono h.inside_K))] with y hs he hd hb
  intro p
  refine ⟨(h.runs_d _ _).contDiffAt.of_le (by decide), hb p,
    ⟨(hs p).cons.congr (hd.mono fun _ hr => (hr p).symm), ?_, stateOf_ψ _⟩⟩
  change (s.v p (clamp y)).I.dot (s.v p (clamp y)).I = _
  rw [he]; exact (hs p).normEq

variable [DecodeAPI] [Propagation] [CompactSpace P]

lemma agrees : ∀ᶠ x in 𝓝ˢ (s.K ∩ s.low), ∀ p, s.w p x = u p x := by
  apply h.station_low.unique u (h.sol.filter_mono (nhdsSet_mono inter_subset_left))
  have hm : MapsTo clamp (tx 0 ⁻¹' (s.K ∩ s.low)) (tx 0 ⁻¹' s.B.outside s.D) := by
    intro y hy
    change tx 0 (clamp y) ∈ s.B.outside s.D
    rw [← clip_tx]
    exact ⟨h.clip_maps (s.K_band hy.1), hy.2⟩
  filter_upwards [(cd_clamp.continuous.tendsto_nhdsSet hm).eventually h.cut.agrees,
    h.base.filter_mono (nhdsSet_mono (preimage_mono inter_subset_left))] with y hy hb
  intro p
  rw [hb p]
  change stateOf (s.z p (clip _)).spatial = stateOf (s.v p (clamp y))
  rw [clip_tx, hy p]
  rfl

lemma gate_raw : ∀ᶠ x in 𝓝ˢ (s.B.gate s.D), ∀ p,
    (s.sys p).raw (u p) x = s.z p x := by
  filter_upwards [h.agrees.filter_mono (nhdsSet_mono h.gate_low), h.true_Z,
    h.heal.filter_mono (nhdsSet_mono in_gate)] with x he ht hh
  intro p
  rw [Problem.raw, ← he p]
  exact (true_raw (ht p)).trans (congrArg (s.z p) hh)

lemma full : ∀ᶠ x in 𝓝ˢ (s.B.inside s.D), ∀ p, (s.sys p).Full (u p) s.κ x := by
  apply h.station_hi.full h.f_hi h.initial
  filter_upwards [h.agrees.filter_mono (nhdsSet_mono h.gate_low), h.gate_raw.eventually_nhdsSet,
    h.fit.solves] with x he hr ht
  intro p
  refine ⟨(ht p).exact.congr (hr.mono fun _ eq => eq p), ?_⟩
  rw [← he p]; exact stateOf_ψ _

lemma in_eq : ∀ᶠ x in 𝓝ˢ (s.B.inside s.D), ∀ p,
    s.out u p x = (s.sys p).raw (u p) x := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  rcases hx.2.lt_or_eq with lt|eq
  · exact ((h.geom.continuous_gate _).continuousAt.eventually (lt_mem_nhds lt)).mono
      fun _ hy _ => ite_eq_left hy.le
  · have hg : x ∈ s.B.gate s.D := ⟨hx.1, eq.symm⟩
    exact (h.gate_raw.filter_mono (nhds_le_nhdsSet hg)).mono
      fun _ he p => by simp [out, he p]

lemma out_eq : ∀ᶠ x in 𝓝ˢ (s.B.outside s.D), ∀ p,
    s.out u p x = s.z p x := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  rcases hx.2.lt_or_eq with lt|eq
  · exact ((h.geom.continuous_gate _).continuousAt.eventually (gt_mem_nhds lt)).mono
      fun _ hy _ => ite_eq_right hy.not_ge
  · have hg : x ∈ s.B.gate s.D := ⟨hx.1, eq⟩
    exact (h.gate_raw.filter_mono (nhds_le_nhdsSet hg)).mono
      fun _ he p => by simp [out, he p]

omit h [StateAPI] [DecodeAPI] [Propagation] [CompactSpace P] [TopologicalSpace P] in
lemma both : s.B.cyl = s.B.inside s.D ∪ s.B.outside s.D :=
  Subset.antisymm (fun _ hx =>
    (le_total s.B.level _).imp (fun d => ⟨hx, d⟩) (fun d => ⟨hx, d⟩))
    (union_subset (fun _ hx => hx.1) (fun _ hx => hx.1))

lemma bottom_eq : ∀ᶠ y in 𝓝ˢ foot, ∀ p, cutSp (s.out u p) 0 y = s.v p y := by
  rw [← h.cyl_ground, both, preimage_union]
  apply Eventually.union
  · filter_upwards [bottom.eventually h.in_eq, h.initial, h.data_eq] with y he hi hd
    intro p
    rw [cutSp, he p, Problem.raw, (hi p).2.1]
    exact hd p
  · filter_upwards [bottom.eventually h.out_eq, h.cut.agrees] with y he ha
    intro p
    rw [ha p, cutSp, he p]; rfl

lemma true_out : ∀ᶠ x in 𝓝ˢ (s.B.inside s.D), ∀ p,
    TrueAt s.κ (s.out u p) x := by
  filter_upwards [h.full, h.in_eq.eventually_nhdsSet, h.runs_raw.mono h.inside_K, h.station_hi.sol]
      with x hf he hr hs
  exact fun p => TrueAt.congr
    ⟨⟨(hr p).contDiffAt, (hs p).thread⟩, (hf p).1⟩ (he.mono fun _ hh => hh p)

lemma inside_A : ∀ᶠ x in 𝓝ˢ (s.B.inside s.D), ∀ p, A (s.out u p x) = s.a p x := by
  filter_upwards [h.in_eq] with x he
  intro p
  rw [he p]
  rfl

lemma inside_W : ∀ᶠ x in 𝓝ˢ (s.B.inside s.D), ∀ p, W (s.out u p x) = u p x := by
  filter_upwards [h.in_eq, h.full, h.station_hi.sol] with x he hf hs
  intro p
  rw [he p, Problem.raw, W]
  change stateOf ((u p x).raw 1 _).spatial = _
  rw [StateAPI.raw_spatial]
  exact StateAPI.stateOf_spatialOf (hs p).thread.toTimeFrame (hf p).2

omit h [TopologicalSpace P] [StateAPI] [DecodeAPI] [Propagation] [CompactSpace P] in
lemma rel {E : Type} [TopologicalSpace E] {K S : Set E} {Q : E → Prop}
    (h : ∀ᶠ x in 𝓝ˢ K, Q x) (x : E) (hx : x ∈ K) : ∀ᶠ y in 𝓝[S] x, Q y :=
  h.filter_mono (nhdsWithin_le_nhds.trans (nhds_le_nhdsSet hx))

lemma identify {p : P} {g : V 4 → Raw}
    (hg : ∀ᶠ x in 𝓝ˢ (s.B.inside s.D), TrueAt s.κ g x)
    (ha : ∀ᶠ x in 𝓝ˢ (s.B.inside s.D), A (g x) = s.a p x)
    (he : g =ᶠ[𝓝ˢ (s.B.outside s.D)] s.out u p)
    (hb : cutSp g 0 =ᶠ[𝓝ˢ foot] cutSp (s.out u p) 0) :
    g =ᶠ[𝓝ˢ s.B.cyl] s.out u p := by
  have hs : ∀ᶠ x in 𝓝ˢ (s.B.inside s.D), (s.sys p).Sol .space (W ∘ g) x := by
    filter_upwards [hg.eventually_nhdsSet, ha.eventually_nhdsSet, h.f_hi, h.station_hi.gauge,
      h.runs_f.mono (h.inside_K.trans s.K_band)] with x ht ha hf hr hr'
    have t := ht.self_of_nhds
    refine solves (hr p).contDiffAt (hr' p).contDiffAt ((cd_W t.thread).comp _ t.cd) ?_ ?_
    · rw [← ha.self_of_nhds, Function.comp_apply, A, W, stateOf_spatial_cof]; exact t.thread
    · exact (res_congr (a := A ∘ g) ha .rfl).symm.trans ((true_res ht).trans (hf p).symm)
  have hz := h.inside_W
  have eq := Propagation.unique (P := s.sys p) rfl (h.station_hi.drained p)
    (rel ((h.station_hi.sol.mono fun _ k => k p).and hs))
    (by
      rw [← h.cyl_ground] at hb
      refine rel (K := tx 0 ⁻¹' s.B.inside s.D) ?_
      filter_upwards [bottom.eventually hz,
        hb.filter_mono (nhdsSet_mono (preimage_mono (show s.B.inside s.D ⊆ s.B.cyl from
          fun _ ht => ht.1)))] with y hy hw
      exact (hy p).symm.trans (congrArg stateOf hw.symm))
    (by
      have he' : s.B.gate s.D ⊆ s.B.outside s.D := fun _ t => ⟨t.1, t.2.le⟩
      apply rel
      filter_upwards [hz.filter_mono (nhdsSet_mono in_gate),
        he.filter_mono (nhdsSet_mono he')] with x hx he
      exact (hx p).symm.trans (congrArg W he.symm))
  have eq' : ∀ᶠ x in 𝓝ˢ (s.B.inside s.D), u p x = W (g x) :=
    eventually_nhdsSet_iff_forall.mpr fun x hx => by simpa using eq x hx
  rw [both]
  refine Eventually.union ?_ he
  filter_upwards [eq', h.in_eq, hg, ha] with x hx he ht ha
  rw [he p, Problem.raw, hx]
  change _ = (W (g x)).raw 1 (s.a p x)
  rw [← ha, true_raw ht]

lemma finish [InitialAPI] : End s.D s.B s.κ s.z s.v (s.out u) := by
  refine ⟨?_, h.true_out, h.out_eq, h.bottom_eq, ?_⟩
  · rw [both]
    exact Eventually.union ((h.runs_raw.mono h.inside_K).congr
      (h.in_eq.mono fun _ e p => (e p).symm))
      ((h.fit.runs.mono (fun _ hx => hx.1)).congr (h.out_eq.mono fun _ e p => (e p).symm))
  intro p hz hv
  have mc : MapsTo turn s.B.cyl s.B.cyl := fun x hx =>
    ⟨(turn_mem_slab x).mpr hx.1, (turn_zero x).trans_le hx.2⟩
  have ti := cd_turn.continuous.tendsto_nhdsSet
    (show MapsTo turn (s.B.inside s.D) (s.B.inside s.D) from fun x hx =>
      ⟨mc hx.1, by rw [Deck.gate_turn]; exact hx.2⟩)
  apply h.identify
  · exact (ti.eventually h.true_out).mono fun _ ht => (ht p).twist
  · have hi : s.B.inside s.D ⊆ s.B.cyl := fun _ hx => hx.1
    filter_upwards [ti.eventually h.inside_A, hz.filter_mono (nhdsSet_mono hi), h.heal,
      ti.eventually h.heal] with x ha he hx hy
    have eq : (s.out u p (turn x)).A 0 = (s.z p (turn x)).A 0 := by
      simpa only [A, a, Z, Function.comp_apply, hy] using ha p
    change (parityRaw _).A 0 = (s.z p (clip x)).A 0
    rw [temporal_parity, eq, ← temporal_parity, hx, ← he]
    rfl
  · have mo : MapsTo turn (s.B.outside s.D) (s.B.outside s.D) := fun _ hx =>
      ⟨mc hx.1, by rw [Deck.gate_turn]; exact hx.2⟩
    have ho : s.B.outside s.D ⊆ s.B.cyl := fun _ hx => hx.1
    filter_upwards [(cd_turn.continuous.tendsto_nhdsSet mo).eventually h.out_eq, h.out_eq,
      hz.filter_mono (nhdsSet_mono ho)] with x ht he hz
    rw [twist, ht p, he p]; exact hz
  · have mn : MapsTo (fun y => -y) foot foot := fun _ hy => by simpa [foot, rad_neg] using hy
    filter_upwards [(continuous_neg.tendsto_nhdsSet mn).eventually h.bottom_eq,
      h.bottom_eq, hv] with y hn he hp
    rw [cutSp_twist, hn p, he p, hp]

end Stage
end Setup

/-!
## Overlay solve and rates

At low orders use the small PEC error, applying the WP engine with
the small guide error. Propagate as in Exact, then for high orders
use the tame estimate on an inner rectangular box. On its sides we
already agree with the (extended) Dirac guide. To obtain the final
subpower bounds we interpolate directly on the closed cylinder.
-/

namespace Setup
open Ultra.Extensions

variable {P : Type} [TopologicalSpace P] {σ T : Hy ℝ}

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ F] in
lemma lift_near (hs : σ ≺ 1) {x y : Hy F} {z}
    (h : ‖x-y‖ ≲[Budget.base] σ) (hy : Near (𝓝 z) y) : Near (𝓝 z) x :=
  hy.trans_dist (by
    simp only [dist_eq_norm', near_zero_iff]
    exact (Budget.bound_base.mp h).trans_strict hs)

variable {f g : Hy (E → F)} {x : Hy E} {n : ℕ}

lemma lift_jet (hs : σ ≺ 1)
    (h : JetAt .base n σ (f - g) x) (hg : JetAt .base n 1 g x) :
    JetAt .base n 1 f x := by
  refine ((h.mono (Budget.bound_base.mpr hs.bound)).add hg).congr ?_
  exact .of_forall (.of_forall fun y => (sub_add_cancel _ _).symm)

lemma compare [FiniteDimensional ℝ F] [CompleteSpace G] {W : F → G} {z : F}
    (hs : σ ≺ 1) (h : JetAt .base n σ (f - g) x)
    (hg : JetAt .base n 1 g x) (hz : Near (𝓝 z) (g x)) (hw : ContDiffAt ℝ ∞ W z) :
    JetAt .base n σ (W ∘ f - W ∘ g) x := by
  have hr : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ((n : ℕ∞ω)+1) W y := by
    rw [← Nat.cast_add_one]
    exact (hw.of_le (cast_le_infty _)).eventually (by simp)
  obtain ⟨r, rp, rh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hr
  obtain ⟨s, cs, eq, -⟩ := PDE.exists_secant (f := W) n (isCompact_closedBall z r)
    (fun _ hy => rh hy)
  have hf := lift_jet hs h hg
  have hn : Near (𝓝 z) (f x) := lift_near hs h.val hz
  have k := (hf.prodMk hg).comp_left (.of_near cs.contDiffAt (hn.prodMk hz)) (.const _)
  have b := k.clm_apply h (.const _)
  simp only [one_mul] at b
  apply b.congr
  have ev : ∀ᶠ y in 𝓝 z, y ∈ Metric.closedBall z r := Metric.closedBall_mem_nhds _ rp
  filter_upwards [hf.cd, hg.cd, hn.ev ev.eventually_nhds, hz.ev ev.eventually_nhds] with _ a b hf hg
  filter_upwards [a.continuousAt.eventually hf, b.continuousAt.eventually hg] with _ ha hb
  exact eq _ ha _ hb

end

structure Scale (s : Hy (Setup P)) (c : ℝ) (σ T : Hy ℝ) : Prop where
  pos : Ev (0 < σ)
  small : σ ≺ 1
  one_le : Ev (1 ≤ T)
  cpos : 0 ≤ c
  c_eq : Ev (s.c = c)
  fit : Ev (Fits s.D s.B s.κ s.z)
  geom : Ev s.D.Geometry
  cut : Ev (Cut s.D s.B s.κ s.z s.v)
  fast (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ s.B.cyl) →
    ∃ m ∈ pace c, Near (𝓝 m) (s.z p x).cof
  z (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ s.B.cyl) →
    SteadyAt 5000 T (s.z p) x
  v (p : Hy P) (y : Hy (V 3)) : Ev (y ∈ foot) →
    SteadyAt 3000 T (s.v p) y
  residual (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ s.B.inside s.D) →
    JetAt .base 5000 σ (mismatch s.κ (s.z p)) x
  close (p : Hy P) (y : Hy (V 3)) : Ev (y ∈ foot) →
    JetAt .base 3000 σ (s.v p - cutSp (s.z p) 0) y

namespace Scale
open scoped PolyFamily

variable {s : Hy (Setup P)} {c : ℝ} {x : Hy (V 4)} {y : Hy (V 3)}

lemma cd_cof : ContDiff ℝ ∞ Raw.cof := by poly_fam

variable (h : Scale s c σ T)
include h

lemma high : 1 ≲ T := Bound.of_le (.of_forall zero_le_one) h.one_le

lemma length : Ev (s.B.top ∈ Icc 0.03 0.25) := h.fit.mono fun t => t.admissible.top

lemma clip_maps : Ev (MapsTo clip s.band s.B.cyl) := h.length.mono fun hl _ hx => by
  simp only [clip, Basin.cyl, slab, R, mem_ofPred_eq, tx_zero, sp_tx]
  exact ⟨⟨⟨hx.1, hx.2.trans hl.2⟩, clamp_mem _⟩, hx.2⟩

lemma map (hx : Ev (x ∈ s.band)) : Ev (clip x ∈ s.B.cyl) :=
  (h.clip_maps.and hx).mono fun t => t.1 t.2

lemma ground (y : Hy (V 3)) : Ev (tx 0 y ∈ s.band) :=
  h.length.mono fun hl => by
    simp only [band, mem_ofPred_eq, tx_zero]; exact ⟨le_rfl, (by norm_num : (0:ℝ) ≤ 0.03).trans hl.1⟩

lemma near (p : Hy P) (hx : Ev (x ∈ s.band)) :
    ∃ u : Raw, Thread u.cof 0 ∧ Near (𝓝 u) (s.Z p x) := by
  obtain ⟨m, hm, hn⟩ := h.fast p _ (h.map hx)
  obtain ⟨u, hu⟩ := bud_near (h.z p _ (h.map hx)).low.val
  exact ⟨u, (hn.unique (hu.map_nhds cd_cof.continuous.continuousAt)) ▸ pace_thread _ _ hm, hu⟩

lemma near_d [StateAPI] (p : Hy P) (y : Hy (V 3)) :
    ∃ b, Near (𝓝 b) (s.Z p (tx 0 y)).spatial ∧ Near (𝓝 b) (s.v p (clamp y)) ∧
      ContDiffAt ℝ ∞ stateOf b ∧ Ev (Thread ((s.d p y).cof (s.a p (tx 0 y))) 0) := by
  obtain ⟨u, t, n⟩ := h.near p (h.ground y)
  have nz := n.map_nhds cd_spatial.continuous.continuousAt
  have nv : Near (𝓝 u.spatial) (s.v p (clamp y)) :=
    lift_near h.small (h.close p _ (.of_forall (clamp_mem y))).val
      (by simpa [Z, cutSp, clip_tx] using nz)
  have t' : Thread ((stateOf u.spatial).cof (u.A 0)) 0 := by rw [stateOf_spatial_cof]; exact t
  have cd := StateAPI.cd_stateOf ∞ t'.toTimeFrame
  refine ⟨_, nz, nv, cd, ?_⟩
  exact (((nv.map_nhds cd.continuousAt).prodMk (n.map_nhds cd_A.continuous.continuousAt)).map_nhds
    (cd_coframe (k := ∞)).continuous.continuousAt).open isOpen_thread t'

lemma ready [StateAPI] [CompactSpace P] : Ev s.Ready := by
  have t : Ev (∀ y p, Thread ((s.d p y).cof (s.a p (tx 0 y))) 0) :=
    ev_forall.mpr fun y => ev_forall.mpr fun p => (h.near_d p y).choose_spec.2.2.2
  have f : Ev (∀ x ∈ s.B.cyl, ∀ p, (s.z p x).cof ∈ pace c) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun p => by
      obtain ⟨_, hm, n⟩ := h.fast p x hx
      exact n.open isOpen_interior hm
  filter_upwards [h.c_eq, h.geom, h.fit, h.cut, h.clip_maps, t, f] with _ ec hg hz hv hm ht hf
  refine ⟨hg, h.cpos.trans_eq ec.symm, hz, hv, ?_, ht⟩
  rw [ec]
  have e := through_family (s := s.B.cyl) (Q := fun x p => (s.z p x).cof ∈ pace c)
    fun x hx p => (cd_cof.continuous.continuousAt.tendsto.comp (hz.runs.here hx p).tendsto)
      (isOpen_interior.mem_nhds (hf _ hx p))
  exact (cd_clip.continuous.tendsto_nhdsSet hm).eventually e

variable {r : ℝ}

lemma top : ∃ l : ℝ, Near (𝓝 l) s.B.top ∧ 0 < l := by
  obtain ⟨l, hl, n⟩ := isCompact_Icc.exists_near h.length
  exact ⟨l, n, (by norm_num : (0:ℝ) < 0.03).trans_le hl.1⟩

lemma xnear (hx : Ev (x ∈ box s.B.top r 0)) : ∃ a, Near (𝓝 a) x := by
  obtain ⟨l, n, -⟩ := h.top
  obtain ⟨a, _, t⟩ := (limit_box n (.const _) hx).near
  exact ⟨_, t⟩

lemma bottom (hy : Ev (‖y‖ ≤ r)) : Ev (tx 0 y ∈ box s.B.top r 0) :=
  ((h.ground y).and hy).mono fun t => ⟨by simpa [band] using t.1, by simpa using t.2⟩

omit h [TopologicalSpace P] in
lemma slot (hx : Ev (x ∈ box s.B.top r 0)) : Ev (x ∈ s.band) :=
  hx.mono fun t => s.box_band t

lemma steady_Z (p : Hy P) (hx : Ev (x ∈ box s.B.top r 0)) :
    SteadyAt 5000 T (s.Z p) x :=
  (h.z p _ (h.map (slot hx))).pre (.of_near cd_clip.contDiffAt (h.xnear hx).choose_spec)

lemma steady_a (p : Hy P) (hx : Ev (x ∈ box s.B.top r 0)) :
    SteadyAt 5000 T (s.a p) x :=
  (h.steady_Z p hx).post_smooth cd_A.contDiffAt (h.near p (slot hx)).choose_spec.2 h.high

variable [StateAPI]

lemma steady_w (p : Hy P) (hx : Ev (x ∈ box s.B.top r 0)) :
    SteadyAt 5000 T (s.w p) x := by
  obtain ⟨_, t, n⟩ := h.near p (slot hx)
  exact (h.steady_Z p hx).post_smooth (cd_W t) n h.high

lemma data (p : Hy P) (hy : Ev (‖y‖ ≤ r)) :
    SteadyAt 3000 T (s.d p) y ∧
    JetAt .base 1450 σ (fun z => s.w p (tx 0 z) - s.d p z) y := by
  obtain ⟨b, n, m, cd, -⟩ := h.near_d p y
  obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : V 3) r).exists_near
    (x := y) (hy.mono fun t => by simpa using t)
  have j : AllJetAt .base 1 clamp y := .of_near cd_clamp.contDiffAt ha
  have k := (h.v p _ (.of_forall (clamp_mem y))).pre j
  refine ⟨k.post_smooth cd m h.high, ?_⟩
  have l := (j 3000).comp_left (h.close p _ (.of_forall (clamp_mem y))) (.const _)
  have cmp := compare (f := fun z => (s.Z p (tx 0 z)).spatial) h.small ?_ k.low m cd
  · exact cmp.of_le (ev_const.mpr (by decide))
  · refine l.neg.congr (.of_forall (.of_forall fun z => ?_))
    simp [Z, cutSp, clip_tx]

omit [StateAPI] in
lemma robust (p : Hy P) (hx : Ev (x ∈ s.band)) :
    Robust ((s.w p x).cof (s.a p x)) := by
  obtain ⟨_, m, n⟩ := h.fast p _ (h.map hx)
  simp only [Setup.cof]
  exact ⟨_, pace_thread _ _ m, n⟩

variable [CompactSpace P] [DecodeAPI]

lemma high_error (p : Hy P) (hx : Ev (x ∈ s.B.inside s.D)) :
    JetAt .base 1450 σ (s.e p) x := by
  obtain ⟨op, co, eq⟩ := DecodeAPI.decoded_residual
  have hb := hx.mono fun t => s.cyl_band t.1
  have hz := h.z p x (hx.mono fun t => t.1)
  have ht : Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (s.z p) y ∧ Thread (s.z p y).cof 0) := by
    filter_upwards [h.ready, hx, hb] with _ hr hx hb
    filter_upwards [eventually_nhdsSet_iff_forall.mp hr.fit.runs _ hx.1,
      hr.fast.filter_mono (nhds_le_nhdsSet hb),
      hr.heal.filter_mono (nhds_le_nhdsSet hx)] with y hy hf hh
    exact ⟨(hy p).contDiffAt, pace_thread _ _ (by simpa [Z, hh] using hf p)⟩
  let f : Hy (V 4 → Raw × Frm Raw) := one (s.z p)
  let e' : Hy (V 4 → Res × Frm Res) := one (fun y => unsplitAt (s.z p) y 0)
  have jf : JetAt .base 4999 1 f x := jet_one hz.low
  have je : JetAt .base 4999 σ e' x := jet_one (h.residual p _ hx).snd
  obtain ⟨b, n⟩ := bud_near jf.val
  obtain ⟨m, t, hc⟩ := h.fast p _ (hx.mono fun k => k.1)
  obtain rfl : m = b.1.cof := hc.unique (n.fst.map_nhds cd_cof.continuous.continuousAt)
  have hd : JetAt .base 4999 σ ((fun y => (f y, e' y)) - fun y => (f y, 0)) x :=
    (JetAt.zero.prodMk je).congr (.of_forall (.of_forall fun _ => by simp))
  have step := compare h.small hd (jf.prodMk .zero) (n.prodMk (.const _))
    ((co _ (pace_thread _ _ t).toTimeFrame).1 ∞ _)
  refine (step.congr (g := s.e p) ?_).of_le (ev_const.mpr (by decide))
  filter_upwards [ht, h.ready, hx] with _ ht hr hx
  filter_upwards [hr.e_hi.filter_mono (nhds_le_nhdsSet hx),
    (hr.heal.filter_mono (nhds_le_nhdsSet hx)).eventually_nhds, ht] with y he hh ht
  change _ = op (_, _) - op (_, _)
  rw [he p, (co _ ht.2.toTimeFrame).2, sub_zero]
  refine (Engine.res_congr ?_ ?_).trans (eq (s.z p) _ (ht.1.of_le (by decide))
    ht.2.toTimeFrame)
  · exact hh.mono fun _ e => congrArg (A ∘ (s.z p)) e
  · exact hh.mono fun _ e => congrArg (W ∘ (s.z p)) e

lemma forces (p : Hy P) (hx : Ev (x ∈ box s.B.top r 0)) :
    JetAt .base 1450 σ (s.e p) x ∧ SteadyAt 50 T (s.f p) x := by
  have he : Ev (x ∈ s.B.inside s.D ∪ (s.band ∩ s.low)) :=
    (h.ready.and (slot hx)).mono fun t => by rw [t.1.band_union]; exact t.2
  rcases ev_or.mp he with k|k
  · refine ⟨h.high_error p k, fun _ => JetAt.zero.congr ?_⟩
    exact (h.ready.and k).mono fun t =>
      (t.1.f_hi.filter_mono (nhds_le_nhdsSet t.2)).mono fun _ hy => hy p
  · have hz : Ev (s.e p =ᶠ[𝓝 x] fun _ => 0) := (h.ready.and k).mono fun t =>
      (t.1.e_lo.filter_mono (nhds_le_nhdsSet t.2)).mono fun _ hy => hy p
    have g : SteadyAt 4999 T (s.res p) x :=
      steady_res h.high (h.steady_a p hx) (h.steady_w p hx) (h.robust p (slot hx))
    exact ⟨JetAt.zero.congr hz, (g.of_le (by decide)).congr
      (hz.mono fun e => e.mono fun _ eq => by rw [f, Pi.sub_apply, eq, sub_zero])⟩

structure Answer (s : Hy (Setup P)) (σ : Hy ℝ) (u : Hy (P → Engine.Field)) : Prop where
  stage : Ev (s.Stage u)
  close (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ s.K) →
    JetAt .base 40 σ (u p - s.w p) x

lemma answer [WP] [Seeley.Theory] [Stability] [Propagation] [FirstCountableTopology P] :
    ∃ u : Hy (P → Engine.Field), Answer s σ u := by
  obtain ⟨l, n, t⟩ := h.top
  obtain ⟨u, sol, close⟩ := gather (R := c+4) (d := s.d) isOpen_interior (pace_thread c)
    h.pos h.small n t
    ⟨h.ready.mono fun hr => hr.runs_a.mono s.box_band,
      fun p _ hx => ((h.steady_a p hx).of_le (by decide)).low⟩
    ⟨h.ready.mono fun hr => hr.runs_e.mono s.box_band, fun p _ hx => (h.forces p hx).1⟩
    ⟨h.ready.mono fun hr => hr.runs_w.mono s.box_band,
      fun p _ hx => ((h.steady_w p hx).of_le (by decide)).low⟩
    (fun p _ hx => by simp only [Setup.cof]; exact h.fast p _ (h.map (slot hx)))
    (fun p _ hy => ⟨h.ready.mono fun hr => Eventually.of_forall fun _ =>
      (hr.runs_d _ _).contDiffAt, (h.data p hy).2⟩)
  rw [show c+4-2=c+2 by ring] at sol close
  refine ⟨u, ?_, fun p x hx => close p x ?_⟩
  · filter_upwards [h.ready, h.c_eq, sol] with _ hr ec hs
    apply hr.stage
    rw [Found, ec]
    exact hs
  · exact (h.c_eq.and hx).mono fun k => by
      rw [← k.1]; exact tube_sub (k.1.symm ▸ h.cpos) zero_le_one k.2

variable [Propagation] {u : Hy (P → Engine.Field)}

lemma steady_u [Tame.API] (a : Answer s σ u) (p : Hy P)
    (hx : Ev (x ∈ box s.B.top 1 0)) : SteadyAt 40 T (u p) x := by
  have eq (l : ℝ) : Tame.box l 1 = box l 1 0 := by simp [Tame.box, box]
  have k {x : Hy (V 4)} (hx : Ev (x ∈ box s.B.top 1 0)) : Ev (x ∈ s.K) :=
    (h.ready.and hx).mono fun t => t.1.box_K t.2
  refine Tame.API.tame (L := s.B.top) (R := 1) (a := s.a p) ?_ x (by simpa only [eq] using hx)
  refine ⟨h.length.mono fun hl => ⟨(by norm_num : (0:ℝ) ≤ 0.03).trans hl.1,
    hl.2.trans (by norm_num)⟩, .of_forall ⟨zero_le_one, le_rfl⟩, h.one_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [eq]
  all_goals intro y hy
  · exact (a.stage.and (k hy)).mono fun t =>
      ⟨(t.1.runs_a.here (s.K_band t.2) p).contDiffAt, (t.1.runs.here t.2 p).contDiffAt⟩
  · obtain ⟨b, n⟩ := bud_near ((h.steady_w p hy).prodMk (h.steady_a p hy)).low.val
    exact ⟨_, thread_shadow (h.robust p (slot hy))
      (n.map_nhds (cd_coframe (k := ∞)).continuous.continuousAt),
      ((lift_near h.small (a.close p y (k hy)).val n.fst).prodMk n.snd).map_nhds
        (cd_coframe (k := ∞)).continuous.continuousAt⟩
  · exact lift_jet h.small (a.close p y (k hy)) ((h.steady_w p hy).of_le (by decide)).low
  · exact (h.steady_a p hy).of_le (by decide)
  · apply (h.forces p hy).2.congr
    filter_upwards [a.stage, k hy] with _ ht hy
    refine (ht.sol.filter_mono (nhds_le_nhdsSet hy)).mono fun _ hg => ?_
    have hz := (hg p).eqn
    rw [sys, system_resid, sub_eq_zero] at hz
    exact hz
  · intro hn
    apply ((h.steady_w p hy).of_le (by decide)).congr
    filter_upwards [a.stage, k hy, hn] with _ ht hy hn
    have hl : y ∈ s.low := by
      by_contra hf
      have he := ht.short (ht.high (s.K_band hy) (le_of_not_ge hf))
      rw [R] at he
      exact (norm_le_rad (sp y)).not_gt (by linarith)
    exact (ht.agrees.filter_mono (nhds_le_nhdsSet (show y ∈ s.K ∩ s.low from ⟨hy, hl⟩))).mono
      fun _ j => (j p).symm
  · apply ((h.data p hy).1.of_le (by decide)).congr
    filter_upwards [a.stage, k (h.bottom hy)] with _ ht hy
    change y ∈ tx 0 ⁻¹' s.K at hy
    exact (ht.base.filter_mono (nhds_le_nhdsSet hy)).mono fun _ t => t p

lemma rates [Tame.API] (a : Answer s σ u) (p : Hy P) (hx : Ev (x ∈ s.B.cyl)) :
    SteadyAt 40 T (s.out u p - s.z p) x ∧ ‖(s.out u p - s.z p) x‖ ≲[Budget.base] σ := by
  rcases ev_or.mp (show Ev (x ∈ s.B.outside s.D ∪ s.B.inside s.D) from
    hx.mono fun t => by rw [union_comm, ← Stage.both]; exact t) with ho|hi
  · have he : Ev (s.out u p - s.z p =ᶠ[𝓝 x] fun _ => 0) :=
      (a.stage.and ho).mono fun t => (t.1.out_eq.filter_mono (nhds_le_nhdsSet t.2)).mono
        fun _ e => sub_eq_zero.mpr (e p)
    exact ⟨fun _ => JetAt.zero.congr he, (JetAt.zero (k := 0) |>.congr he).val⟩
  have hb : Ev (x ∈ box s.B.top 1 0) := hx.mono fun t =>
    ⟨by simpa [band] using s.cyl_band t, (norm_le_rad _).trans (t.1.2.trans (by norm_num))⟩
  have he : Ev (s.out u p =ᶠ[𝓝 x] (s.sys p).raw (u p)) :=
    (a.stage.and hi).mono fun t =>
      (t.1.in_eq.filter_mono (nhds_le_nhdsSet t.2)).mono fun _ k => k p
  have cd : ContDiff ℝ ∞ (fun b : State × TAlg => b.1.raw 1 b.2) :=
    cd_stateRaw.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have ga := (h.steady_a p hb).of_le (show 40 ≤ _ by decide)
  have gz := (h.z p x hx).of_le (show 40 ≤ _ by decide)
  constructor
  · have gu := (h.steady_u a p hb).prodMk ga
    obtain ⟨_, n⟩ := bud_near gu.low.val
    exact ((gu.post_smooth cd.contDiffAt n h.high).congr he).sub gz
  have gw := (((h.steady_w p hb).of_le (by decide)).prodMk ga).low
  obtain ⟨_, nw⟩ := bud_near gw.val
  have du : JetAt .base 40 σ
      ((fun y => (u p y, s.a p y)) - fun y => (s.w p y, s.a p y)) x :=
    ((a.close p x ((a.stage.and hx).mono fun t => t.1.cyl_K t.2)).prodMk JetAt.zero).congr
      (.of_forall (.of_forall fun _ => by simp))
  have op := compare h.small du gw nw cd.contDiffAt
  obtain ⟨J, j⟩ := StateAPI.recode_error
  obtain ⟨b, n⟩ := bud_near gz.low.val
  obtain ⟨m, t, nm⟩ := h.fast p x hx
  obtain rfl : m = b.cof := nm.unique (n.map_nhds cd_cof.continuous.continuousAt)
  have d : JetAt .base 40 σ
      ((fun y => (s.z p y, (unsplitAt (s.z p) y 0).H)) - fun y => (s.z p y, 0)) x :=
    (JetAt.zero.prodMk ((h.residual p x hi).of_le (ev_const.mpr (by decide))).snd.snd.snd.snd).congr
      (.of_forall (.of_forall fun _ => by simp [mismatch, Res.H]))
  have diff := compare h.small d (gz.low.prodMk .zero) (n.prodMk (.const _))
    ((j _ (pace_thread _ _ t).toTimeFrame).1 ∞ _)
  refine ((op.add diff).congr (g := s.out u p - s.z p) ?_).val
  filter_upwards [h.ready, hi, he] with _ ht hi he
  filter_upwards [ht.heal.filter_mono (nhds_le_nhdsSet hi),
    ht.fast.filter_mono (nhds_le_nhdsSet (s.cyl_band hi.1)), he] with y hy hf he
  have ee : s.Z p y = s.z p y := congrArg (s.z p) hy
  have hr := (pace_thread _ _ (hf p)).toTimeFrame
  rw [ee] at hr
  change s.out u p y - s.z p y = (s.sys p).raw (u p) y - recode (s.Z p y) +
      (J (s.z p y, (unsplitAt (s.z p) y 0).H) - J _)
  rw [ee, (j _ hr).2.1, sub_zero, ← wedge, ← (j _ hr).2.2, sub_add_sub_cancel, he]

end Scale

lemma convex (b : Basin) : Convex ℝ b.cyl := by
  rintro x ⟨⟨tx, rx⟩, xb⟩ y ⟨⟨ty, ry⟩, yb⟩ c d hc hd h
  refine ⟨⟨convex_Icc _ _ tx ty hc hd h, ?_⟩,
    convex_Iic b.top (show x 0 ∈ Iic b.top from xb) yb hc hd h⟩
  change rad (c • sp x + d • sp y) ≤ _
  apply (rad_add_le _ _).trans
  rw [rad_smul, rad_smul, abs_of_nonneg hc, abs_of_nonneg hd]
  exact convex_Iic (0.29:ℝ) (show R x ∈ _ from rx) ry hc hd h

lemma cone [SlabAPI] {B : Hy Basin} {x : Hy (V 4)} (hx : Ev (x ∈ B.cyl)) (hl : Ev (0.03 ≤ B.top)) :
    InterpCone .base (fun y => Ev (y ∈ B.cyl)) x 1 := by
  let m : V 4 := tx 0.01 0
  have hm : ∀ᶠ y in 𝓝 m, y ∈ slab ∧ y 0 ≤ 0.03 := by
    have lo : 0 < m 0 := by norm_num [m]
    have hi : m 0 < 0.03 := by norm_num [m]
    have md : R m < 0.29 := by norm_num [m, R]
    filter_upwards [(continuous_apply 0).continuousAt.eventually (le_mem_nhds lo),
      (continuous_apply 0).continuousAt.eventually (ge_mem_nhds hi),
      (continuous_rad.comp continuous_sp).continuousAt.eventually (ge_mem_nhds md)]
      with y h k v
    exact ⟨⟨⟨h, k.trans (by norm_num)⟩, v⟩, k⟩
  obtain ⟨r, rp, hr⟩ := Metric.mem_nhds_iff.mp hm
  obtain ⟨_, -, n⟩ := SlabAPI.compact_slab.exists_near (x := x) (hx.mono fun t => t.1)
  have b : 1 ≲[Budget.base] r := Budget.bound_base.mpr
    ⟨r⁻¹, by positivity, .of_forall (by intro; dsimp only; rw [abs_of_pos rp, inv_mul_cancel₀ rp.ne', abs_one])⟩
  exact (InterpCone.of_convex (S := B.cyl) (.of_forall (by intro i; exact convex B)) (.of_forall rp.le) hx
    (hl.mono fun ht _ hy => ⟨(hr hy).1, (hr hy).2.trans ht⟩)
    ((bud (n.sub (.const m))).trans b)).scale b

lemma interp {f : Hy (V 4 → Raw)} {x : Hy (V 4)} {Q : Hy (V 4) → Prop}
    (hc : InterpCone .base Q x 1) (hp : Ev (0 < σ)) (hs : σ ≺ 1) (ht : Ev (0 < T))
    (h : ∀ y : Hy (V 4), Q y → SteadyAt 40 T f y ∧ ‖f y‖ ≲[Budget.base] σ) :
    TiltAt (.subpow 0 σ⁻¹) σ (fun _ => T) f x := by
  have u : Huge 0 σ⁻¹ := by
    intro a ha
    obtain ⟨r, eq⟩ := std_zero_iff.mp ha
    have n : Near (𝓝 0) (r * σ) := by simpa using (Near.const r).mul (near_zero_iff.mpr hs)
    filter_upwards [eq, hp, n.ev_lt (.const 1) one_pos] with _ e p t
    rw [e, ← one_div]; exact (lt_div_iff₀ p).mpr t
  have high (y) (hy : Q y) (k : ℕ) : JetAt .base k (T^k) f y :=
    ((h y hy).1 k).of_le (.of_forall (Nat.le_add_left k 40))
  refine TiltAt.of_jet (ht.mono fun t => t.ne') fun j =>
    ⟨(high x hc.mem j).cd, u.bound_subpow_iff.mpr fun ε hε p => ?_⟩
  obtain ⟨r, t⟩ := std_zero_iff.mp hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < r from
    ev_const.mp ((t.and p).mono fun k => k.1 ▸ k.2))
  let θ : ℝ := 1 / (n + 1)
  let k := j*(n+1)
  have kj : (k:ℝ)*θ = j := by dsimp [θ, k]; push_cast; field_simp
  have θ1 : θ ≤ 1 := one_div_le_one_div_of_le one_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) |>.trans_eq (div_one _)
  have b := hc.jet_interp (j := j) (.const k) (fun y hy => (h y hy).2)
    (fun y hy => high y hy k) (.of_forall (show 0 ≤ θ by unfold θ; positivity))
    (.of_forall θ1) (.of_forall kj.ge)
  obtain ⟨C, -, be⟩ := Budget.bound_base.mp b.bound
  filter_upwards [hp, ht, t, be,
    u.rpow (.const _) (.of_forall (sub_pos.mpr (show θ < r from hn))) C (.const C)]
    with _ hσ hT e he ho
  apply he.trans
  rw [abs_of_pos hσ, abs_of_pos (pow_pos hT k), ← Real.rpow_natCast_mul hT.le, kj,
      Real.rpow_natCast, abs_of_pos (by positivity), e, abs_of_pos (by positivity)]
  rw [Real.rpow_sub hσ, Real.rpow_one, div_eq_mul_inv, ← Real.inv_rpow hσ.le]
  apply (mul_le_mul_of_nonneg_right ho.le (by positivity)).trans_eq
  rw [mul_comm σ, mul_assoc, ← mul_assoc, ← Real.rpow_add (inv_pos.mpr hσ), sub_add_cancel]

end Setup

variable [SlabAPI] [StateAPI] [DecodeAPI] [Propagation] [WP] [Stability]
  [Seeley.Theory] [Tame.API] [InitialAPI]

lemma overlayAPI : OverlayAPI := by
  constructor
  intro P _ _ _ _ D B σ T κ z v hz hv
  obtain ⟨c, t, k⟩ := Engine.uniform_pace
    (q := fun a : P × V 4 => a.2 ∈ B.cyl)
    (m := fun a => (z a.1 a.2).cof) (fun a => hz.robust a.1 a.2)
  let s : Hy (Setup P) := ⟨D, B, κ, z, v, c⟩
  have h : Setup.Scale s c σ T :=
    ⟨hz.pos, hz.small, hz.one_le, t.le, .of_forall rfl, hz.fits, .of_forall hz.deck.geometry,
      hv.cut, fun p x => k (p, x), hz.steady, hv.steady, hz.residual, hv.close⟩
  obtain ⟨u, a⟩ := h.answer
  exact ⟨s.out u, a.stage.mono (fun t => t.finish),
    fun p x hx => Setup.interp (Setup.cone hx (h.length.mono fun r => r.1))
      h.pos h.small (h.one_le.mono fun g => one_pos.trans_le g) (fun _ => h.rates a p)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Seed.Overlay.overlayAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Overlay

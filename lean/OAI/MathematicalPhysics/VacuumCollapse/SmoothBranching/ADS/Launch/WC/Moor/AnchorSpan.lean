module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Moor.AnchorCord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatchFlat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Anchoring: moving into a finite-dimensional space and correcting charges

After radial movement, the constraints within the goal region
are solved except for a source compactly supported in a fixed band.
We move this source into a space of dimension ≤10, using the
patch solver on the physical data. Part of ADS launch theorem
(also SB ADg2).

Then we apply the obstruction reader. The resulting charge has
secants very close to the identity. This both forces injectivity
of reading on the small space, and lets us zero the constraints
by varying columns appropriately. Gives the `WC.Anchor` step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Moor

set_option autoImplicit false

noncomputable section

open scoped RealLinear

open Filter Set Canvas Constraint
open scoped ContDiff Real Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open Radial Ultra Years

/-! ## Working band and physical variables -/

section

def ringSet : Set (V 3) := Patch.shell 0.5 0.95
def band : Set (V 3) := rad ⁻¹' Ioo 0.4 1

variable {x : V 3} {p : V 4} {g : Tensor}

local macro "region " "[" hs:term,* "]" : tactic =>
  `(tactic| rlinear (expand := [Margins, yard, disk, zone, outer, Guard, rim]) [$hs,*])

lemma ring_sub : ringSet ⊆ band :=
  fun _ hx => ⟨lt_of_lt_of_le (by norm_num) hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
lemma ring_closed : IsClosed ringSet := isClosed_Icc.preimage continuous_rad
lemma band_open : IsOpen band := isOpen_Ioo.preimage continuous_rad
lemma band_short (hx : x ∈ band) : rad x < π/2 := by linarith [hx.2, Real.two_le_pi]
lemma band_disk : band ⊆ disk := fun _ hx => (band_short hx).le
lemma closure_band : closure band ⊆ disk :=
  closure_minimal band_disk (isCompact_rad_le _).isClosed
lemma compact_closure : IsCompact (closure band) :=
  (isCompact_rad_le _).of_isClosed_subset isClosed_closure closure_band
lemma ring_compact : IsCompact ringSet :=
  (isCompact_rad_le _).of_isClosed_subset ring_closed (ring_sub.trans band_disk)
lemma band_z (hx : x ∈ band) : 0 < z (tx 0 x) :=
  z_pos ((chi_tx0 x).trans_lt (band_short hx))
lemma band_outer [Request] [Design] [Moment] (hm : Margins) (hx : x ∈ band) :
    tx 0 x ∈ outer := by
  region [hm, hx.1, hx.2, chi_tx0 x, time_tx0 x]

def film (p : V 4) := z p ^ 2 + expNegInvGlue (Real.cos 1 - z p)

lemma film_pos (p) : 0 < film p := by
  by_cases hz : z p = 0
  · refine add_pos_of_nonneg_of_pos (sq_nonneg _) (expNegInvGlue.pos_of_pos ?_)
    rw [hz, sub_zero]
    exact Real.cos_one_pos
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hz) (expNegInvGlue.nonneg _)

/-- Go to physical variables on band. -/
def zoom (g : Tensor) : Tensor := fun p => (film p)⁻¹ • g p
def back (g : Tensor) : Tensor := fun p => film p • g p

lemma zoom_phys (g : Tensor) (hx : x ∈ band) : zoom g =ᶠ[𝓝 (tx 0 x)] phys 1 g := by
  filter_upwards [continuous_radius.continuousAt.eventually
    (gt_mem_nhds ((chi_tx0 x).trans_lt hx.2))] with p hp
  rw [zoom, film, expNegInvGlue.zero_of_nonpos, add_zero]
  · rfl
  rw [z_eq]
  exact sub_nonpos.mpr (Real.cos_le_cos_of_nonneg_of_le_pi (rad_nonneg _)
    (by linarith [Real.two_le_pi]) hp.le)

lemma zoom_back (g : Tensor) : zoom (back g) = g :=
  funext fun p => inv_smul_smul₀ (film_pos p).ne' _

lemma back_zoom (g : Tensor) : back (zoom g) = g :=
  funext fun p => smul_inv_smul₀ (film_pos p).ne' _

section
variable [CoreAPI]

lemma film_cd : ContDiff ℝ ∞ film :=
  (CoreAPI.smooth_z.pow 2).add (expNegInvGlue.contDiff.comp (contDiff_const.sub CoreAPI.smooth_z))

lemma film_sm : Smooth film p := Eventually.of_forall fun _ => film_cd.contDiffAt
lemma film_inv : Smooth (fun p => (film p)⁻¹) p :=
  Eventually.of_forall fun p => film_cd.contDiffAt.inv (film_pos p).ne'

lemma Sheet.zoomed (h : Sheet g p) : Sheet (zoom g) p :=
  ⟨film_inv.smul h.sm, h.ns.mono fun p h => h.smul (inv_pos.mpr (film_pos p))⟩

lemma Sheet.backed (h : Sheet g p) : Sheet (back g) p :=
  ⟨film_sm.smul h.sm, h.ns.mono fun p h => h.smul (film_pos p)⟩

lemma zoom_res [SecondAPI] (h : Sheet g (tx 0 x)) (hx : x ∈ band) :
    Res (-3) (data (zoom g)) x = scale (z (tx 0 x)) (probe g (tx 0 x)) :=
  phys_res h (band_z hx) h.zoomed (zoom_phys g hx)

variable [Request] [Design] [Scene] [Dial] {G : Hy ArrayFamily} {R : Tensor}

lemma Yard.zoomed (h : Yard G R) : Yard (fun a => zoom (G a)) (zoom R) :=
  ⟨fun hp => (h.model hp).zoomed, fun ha hp => (h.clean ha hp).mono Sheet.zoomed,
    fun hp => (h.cord hp).mul_left film_inv⟩

lemma Yard.backed (h : Yard G R) : Yard (fun a => back (G a)) (back R) :=
  ⟨fun hp => (h.model hp).backed, fun ha hp => (h.clean ha hp).mono Sheet.backed,
    fun hp => (h.cord hp).mul_left film_sm⟩

end

/-! ## Patching -/

abbrev sample (g : Tensor) := data (zoom g)
abbrev blank := sample emptyMetric

lemma Sheet.valid [SecondAPI] (h : Sheet g (tx 0 x)) : Data.ValidAt (data g) x :=
  ⟨h.data_good.1, h.data_good.2⟩

lemma nice [SecondAPI] [CoreAPI] {D : Set (V 3)}
    (h : ∀ x ∈ D, Sheet g (tx 0 x)) :
    Patch.Good D (sample g) :=
  ⟨fun x hx => (h x hx).zoomed.smooth_data.cd.contDiffWithinAt,
    fun x hx => (h x hx).zoomed.valid⟩

structure Shuttle where
  cols : Submodule ℝ Source
  fin : Module.Finite ℝ cols
  size : Module.finrank ℝ cols ≤ 10
  δ : ℝ
  pos : 0 < δ
  corr : Patch.Map
  law : Patch.Solves (-3) blank ringSet band cols δ corr

lemma shuttle [SecondAPI] [CoreAPI] [EmptyAPI] [Patch.API] [Change.API] :
    Nonempty Shuttle := by
  have hw {D : Set (V 3)} (hd : D ⊆ band) : Patch.Good D blank :=
    nice (fun _ hx => sheet_empty (tx_ball (band_disk (hd hx))))
  have hd : Patch.Region ringSet := Patch.API.shell (by norm_num) (by norm_num)
  obtain ⟨S, hs, hf, hr⟩ := Patch.detect_small hd (hw (interior_subset.trans ring_sub)) (-3)
  obtain ⟨δ, hδ, c, hc⟩ := Patch.API.solve hd band_open ring_sub (hw subset_rfl) hs
  exact ⟨⟨S, hf, hr, δ, hδ, c, hc⟩⟩

def requestRing (g : Tensor) : Source :=
  band.indicator (fun x => -(scale (z (tx 0 x)) (probe g (tx 0 x))))

def packet (s : Shuttle) (g : Tensor) : Pair :=
  s.corr (-3) (sample g) (requestRing g)

def target (s : Shuttle) (g : Tensor) : Pair := sample g + packet s g

def update (s : Shuttle) (g : Tensor) : Tensor :=
  back (primitive (zoom g) (target s g))

abbrev Fits (s : Shuttle) (g : Tensor) :=
  Patch.Small (-3) blank ringSet band s.δ (-3) (sample g) (requestRing g)

lemma Fits.out {s : Shuttle} (h : Fits s g) (hx : x ∉ ringSet) :
    target s g =ᶠ[𝓝 x] sample g := by
  filter_upwards [ring_closed.isOpen_compl.mem_nhds hx] with y hy
  have e : packet s g y = 0 := by_contra fun he => hy (s.law.supp h he)
  rw [target, Pi.add_apply, e, add_zero]

/-- Changes are localized to ring. -/
lemma Fits.coast [CoreAPI] {s : Shuttle} (h : Fits s g)
    (hs : Sheet g (tx 0 (sp p))) (hx : sp p ∉ ringSet) :
    update s g =ᶠ[𝓝 p] g := by
  filter_upwards [continuous_sp.continuousAt.eventually
    ((cd_zero.continuous.continuousAt.eventually hs.eventually).and
      (ring_closed.isOpen_compl.mem_nhds hx))] with q ⟨hs, hx⟩
  rw [update, back, primitive_self hs.zoomed (h.out hx)]
  exact congrFun (back_zoom g) q

lemma Fits.nil [CoreAPI] {s : Shuttle} (h : Fits s g)
    (hs : Sheet g (tx 0 (sp p))) (hz : ∀ x ∈ band, probe g (tx 0 x) = 0) :
    update s g p = g p := by
  have hr : requestRing g = 0 := by
    funext x
    by_cases hx : x ∈ band
    · simp [requestRing, hx, hz x hx]
    · simp [requestRing, hx]
  have ht : target s g = sample g := by
    rw [target, packet, hr, s.law.zero h.zero, add_zero]
  rw [update, back, ht, primitive_self hs.zoomed .rfl]
  exact congrFun (back_zoom g) p

lemma jet_support {b : Budget} {A : Hy ℝ} {f : Hy Source}
    (hs : Ev (∀ x, x ∉ ringSet → f x = 0))
    (h : ∀ x : Hy (V 3), Ev (x ∈ ringSet) → AllJetAt b A f x) (x : Hy (V 3)) :
    AllJetAt b A f x := by
  by_cases hx : Ev (x ∈ ringSet)
  · exact h _ hx
  refine AllJetAt.zero.congr ?_
  filter_upwards [ev_not.mpr hx, hs] with i hx hs
  exact (Eventually.mono (ring_closed.isOpen_compl.mem_nhds hx)) fun y hy => hs y hy

variable [Request] [Design] [Scene] [Dial]
variable {G H : Hy ArrayFamily} {x : Hy (V 3)} {a : Hy Index}

/-- No residual incurred on band in a pinned zero-column case. -/
def Placid (H : Hy ArrayFamily) : Prop :=
  Ev (∀ a ∈ rangeSet, Pin a.1 → a.2 = 0 → ∀ x ∈ band, probe (H a) (tx 0 x) = 0)

lemma Move.placid [Columns] [Sparse] (m : Move G H) (h : Adjustable G) :
    Placid H := by
  filter_upwards [m.save, ready h, margins] with i hs hr hm a ha hp hz x hx
  have ho := band_outer hm hx
  have ht (p) : Guard a p := .inr (.inr ⟨hp, hz⟩)
  refine (probe_eq (g := G a) ?_).trans (hr a ha _ ho (ht _))
  have hl := (chi_tx0 x).trans_lt (band_short hx)
  filter_upwards [eventually_zone (z_outer ho),
    continuous_radius.continuousAt.eventually (gt_mem_nhds hl)] with p hu hl
  exact hs a ha p (hu hl.le) (ht p)

structure Loom (H : Hy ArrayFamily) : Prop extends Yard H emptyMetric where
  iso : Isolated H
  placid : Placid H
  request {x : Hy (V 3)} (hx : Ev (x ∈ ringSet)) :
    Free (fun a => requestRing (H a)) x

lemma loom_of_move [Columns] [Sparse] [CoreAPI] (h : Adjustable G) (m : Move G H)
    (hi : Isolated H) : Loom H := by
  refine ⟨m.toYard, hi, m.placid h, fun {x} hx => ?_⟩
  have hu := hx.mono fun hx => ring_sub hx
  have hp := m.slice_probe h ((margins.and hu).mono fun ⟨hm, hx⟩ => band_outer hm hx)
  have hz : Smooth (fun x => z (tx 0 x)) (shade x) :=
    Eventually.of_forall fun _ => (CoreAPI.smooth_z.comp cd_zero).contDiffAt
  have hs := band_z (ring_sub (ring_closed.mem_of_tendsto hp.lit hx))
  have hc := ((Cord.std hp.lit hz).pair hp).post
    (of_ana (cd_scale contDiffAt_fst contDiffAt_snd hs.ne').neg)
  simp only [map_zero, neg_zero] at hc
  refine hc.congr (hu.mono fun hx => ?_)
  filter_upwards [band_open.mem_nhds hx] with y hy a _
  rw [requestRing, indicator_of_mem hy]

namespace Loom
variable [Sparse] (h : Loom H)
include h

lemma supp (ha : In a) : Ev (∀ x, x ∉ ringSet → requestRing (H a) x = 0) := by
  filter_upwards [h.iso, margins, ha] with i hi hm ha x hx
  by_cases hu : x ∈ band
  · rw [requestRing, indicator_of_mem hu, hi a ha _ (band_outer hm hu), map_zero, neg_zero]
    change ¬ (0.5 ≤ rad x ∧ rad x ≤ 0.95) at hx
    region [hx, chi_tx0 x]
  · exact indicator_of_notMem hu _

lemma request_fee (ha : In a) (x : Hy (V 3)) :
    AllJetAt .base toll (requestRing (H a)) x := by
  refine jet_support (h.supp ha) (fun _ hx => ?_) x
  exact ((h.request hx).close ha).cost.congr (.of_forall
    (Eventually.of_forall fun _ => (sub_zero _).symm))

variable [CoreAPI]

omit [Sparse] in
lemma fee (ha : In a) (hx : Ev (x ∈ band)) :
    AllJetAt .base toll (sample (H a) - blank) x :=
  ((h.zoomed.raw (hx.mono fun hx => band_disk hx)).close ha).cost

lemma fits [SecondAPI] (s : Shuttle) (ha : In a) : Ev (Fits s (H a)) := by
  have hr : Ev (∀ x ∈ ringSet, Smooth (requestRing (H a)) x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => ((h.request hx).reg ha).left
  filter_upwards [h.all, ha, hr, h.supp ha,
    Patch.cBall_small (fun x hx => h.fee ha hx 10) toll_small s.pos,
    Patch.cBall_small (s := univ) (fun x _ => h.request_fee ha x 10) toll_small s.pos]
    with i hs ha hr hz hv hf
  refine ⟨by simpa using s.pos.le,
    nice (fun x hx => hs a ha _ (slice_in (band_disk hx))), hv,
    contDiff_iff_contDiffAt.mpr (fun x => ?_),
    fun x hx => by_contra fun hx' => hx (hz x hx'), hf⟩
  by_cases hx : x ∈ ringSet
  · exact (hr x hx).cd
  exact contDiffAt_const.congr_of_eventuallyEq
    (Eventually.mono (ring_closed.isOpen_compl.mem_nhds hx) fun y hy => hz y hy)

lemma paid (ha : In a) (hx : Ev (x ∈ band)) :
    AllJetAt .base 1 (sample (H a) - blank) x :=
  (h.fee ha hx).mono toll_small.bound

variable [SecondAPI]

lemma fits_all (s : Shuttle) : Ev (∀ a ∈ rangeSet, Fits s (H a)) :=
  ev_forall.mpr fun _ => ev_imp.mpr (h.fits s)

lemma packet_free (s : Shuttle) (hx : Base x) :
    Free (fun a => packet s (H a)) x := by
  refine Cord.free hx.lit ?_ ?_ ?_
  · intro a ha
    have hv : Ev (TendsCOn ∞ (𝓝[rangeSet] a) (fun a => sample (H a))
        (sample (H a)) (closure band)) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun hy =>
        ((h.zoomed.raw (hy.mono fun hy => closure_band hy)).reg ha).right
    have hf : Ev (TendsCOn ∞ (𝓝[rangeSet] a) (fun a => requestRing (H a))
        (requestRing (H a)) ringSet) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun hy => ((h.request hy).reg ha).right
    filter_upwards [ha, h.fits_all s, hv, hf] with i ha hs hv hf
    refine ⟨Eventually.of_forall (fun _ => (s.law.smooth (hs a ha)).contDiffAt), ?_⟩
    have hw (y) (hy : y ∈ closure band) :=
      (h.zoomed.model (tx_ball (closure_band hy))).smooth_data.cd
    exact s.law.tendsCOn le_rfl ring_compact compact_closure hw
      (mem_of_superset self_mem_nhdsWithin (fun _ hb => hs _ hb)) (hs a ha)
      tendsto_const_nhds hv hf x trivial
  · intro q hq b c hb hc k
    have hv (y : Hy (V 3)) (hy : Ev (y ∈ band)) :=
      (h.zoomed.raw (hy.mono fun hy => band_disk hy)).lip hq hb hc
    have hf : ∀ y : Hy (V 3), AllJetAt .base ‖b-c‖
        (requestRing (H (q, b)) - requestRing (H (q, c))) y := by
      refine jet_support ?_ (fun _ hy => (h.request hy).lip hq hb hc)
      filter_upwards [h.supp (hq.pair hb), h.supp (hq.pair hc)] with i h1 h2 y hy
      rw [Pi.sub_apply, h1 y hy, h2 y hy, sub_self]
    obtain ⟨C, _, hl⟩ := s.law.estimate k
    have hΛ : (-3:ℝ) - (-3) ≲[.base] ‖b-c‖ :=
      Budget.base.of_at (Budget.base.const 0) (.of_forall (by simp))
    simpa only [one_mul, packet] using Patch.lip_jet (.of_forall hl) (Budget.base.const C)
      (h.fits s (hq.pair hb)) (h.fits s (hq.pair hc)) (.refl _)
      (fun _ hy => h.paid (hq.pair hb) hy _)
      (fun y => (h.request_fee (hq.pair hb) y).mono toll_small.bound _)
      (fun _ hy => h.paid (hq.pair hc) hy _)
      (fun y => (h.request_fee (hq.pair hc) y).mono toll_small.bound _)
      hΛ (fun _ hy => hv _ hy _) (fun y => hf y _)
      (fun _ hy => by simp only [one_mul]; exact hv _ hy _)
      (fun y => by simp only [one_mul]; exact hf y _) x
  · intro q hq
    exact s.law.allJet (h.fits s hq.at0)
      ((slack_small hq).bound.trans (gap.bound.trans (b1.of_bound toll_small.strict.bound)))
      (fun _ hy => (h.paid hq.at0 hy).mono_budget b1.base_le)
      (jet_support (h.supp hq.at0) (fun _ hy => Cord.cheap (h.request hy) hq)) x

lemma change (s : Shuttle) :
    ChangeTo (fun a => zoom (H a)) (zoom emptyMetric) (fun a => target s (H a)) := by
  refine ⟨h.zoomed, fun hx => (h.zoomed.raw hx).add_free (h.packet_free s hx), ?_⟩
  intro a x ha hx
  filter_upwards [h.fits s ha, h.zoomed.clean ha hx.tx0] with i hf hs
  filter_upwards [cd_zero.continuous.continuousAt.eventually hs.eventually] with y hy
  by_cases hu : y ∈ band
  · have hv := (s.law.good hf).valid y hu
    exact ⟨hv.pos.isHermitian, hv.symm⟩
  rw [(hf.out (fun hr => hu (ring_sub hr))).eq_of_nhds]
  exact ⟨hy.data_good.1.isHermitian, hy.data_good.2⟩

lemma move (s : Shuttle) : Move H (fun a => update s (H a)) := by
  refine ⟨by simpa only [back_zoom] using! (h.change s).yard.backed, fun hp => ?_, ?_, ?_⟩
  · suffices Cord (fun a => update s (H a)) (fun a => back (zoom (H a)))
        (back (zoom emptyMetric)) _ by simpa only [back_zoom]
    exact ((h.change s).move hp).mul_left film_sm
  · filter_upwards [margins, h.fits_all s, h.all, h.placid] with i hm hf hs hz a ha p hp hg
    have ht := hs _ ha _ (slice_in (show sp p ∈ disk from hp.2))
    by_cases h0 : Pin a.1 ∧ a.2 = 0
    · exact (hf _ ha).nil ht (hz a ha h0.1 h0.2)
    exact ((hf _ ha).coast ht (fun hr => by region [hm, hg, h0, show 0.5 ≤ χ p from hr.1])).eq_of_nhds
  · filter_upwards [h.fits_all s, h.all] with i hf hs a ha p hp hw
    have ht := hs _ ha _ (slice_in (show sp p ∈ disk from hp.2))
    refine ((hf _ ha).coast ht ?_).mono fun _ he _ => he
    exact fun hr => (band_short (ring_sub hr)).ne hw

lemma realization (s : Shuttle) :
    Ev (∀ a ∈ rangeSet, ∀ x ∈ band,
      sample (update s (H a)) =ᶠ[𝓝 x] target s (H a)) := by
  refine ev_forall.mpr fun _ => ev_imp.mpr fun ha => ev_forall.mpr fun _ =>
    ev_imp.mpr fun hx => ?_
  filter_upwards [(h.change s).realize ha (hx.mono fun hx => band_disk hx)] with i he
  rwa [sample, update, zoom_back]

end Loom

/-! ## Compression conclusion -/

def cargo (g : Tensor) : Source := band.indicator (fun x => probe g (tx 0 x))

def offload : Source →ₗ[ℝ] Source where
  toFun f := band.indicator (fun x => scale (z (tx 0 x))⁻¹ (f x))
  map_add' f g := by
    funext x
    by_cases hx : x ∈ band <;> simp [hx]
  map_smul' c f := by
    funext x
    by_cases hx : x ∈ band <;> simp [hx]

/-- The band reads all remaining constraints and answers live in a
small-dimensional space. -/
structure Compressed (H : Hy ArrayFamily) (S : Submodule ℝ Source) : Prop where
  fin : Module.Finite ℝ S
  size : Module.finrank ℝ S ≤ 10
  mem : Ev (∀ a ∈ rangeSet, cargo (H a) ∈ S)
  reads : Ev (∀ a ∈ rangeSet, ∀ x, tx 0 x ∈ outer → cargo (H a) x = probe (H a) (tx 0 x))

lemma Loom.compressed [Sparse] [CoreAPI] [SecondAPI] (h : Loom H) (s : Shuttle) :
    Compressed (fun a => update s (H a)) (s.cols.map offload) := by
  have := s.fin
  refine ⟨by infer_instance, (Submodule.finrank_map_le _ _).trans s.size, ?_, ?_⟩
  · filter_upwards [h.fits_all s, h.all, (h.move s).all, h.realization s] with i hf hg hk he a ha
    let f := Res (-3) (target s (H a)) - Res (-3) (sample (H a)) - requestRing (H a)
    refine ⟨f, s.law.col (hf a ha), ?_⟩
    suffices hz : EqOn (fun x => scale (z (tx 0 x))⁻¹ (f x))
        (fun x => probe (update s (H a)) (tx 0 x)) band from indicator_congr hz
    intro x hx
    have hp := slice_in (band_disk hx)
    have hreq : requestRing (H a) x = -Res (-3) (sample (H a)) x := by
      rw [requestRing, indicator_of_mem hx, sample, zoom_res (hg a ha _ hp) hx]
    have hr : f x = Res (-3) (sample (update s (H a))) x := by
      rw [Patch.res_congr _ (he a ha x hx)]
      exact (congrArg (_ - ·) hreq).trans ((sub_neg_eq_add _ _).trans (sub_add_cancel _ _))
    dsimp only
    rw [hr, sample, zoom_res (hk a ha _ hp) hx, scale_inv_scale (band_z hx).ne']
  · filter_upwards [h.iso, h.all, h.fits_all s] with i hi hg hf a ha x hp
    by_cases hx : x ∈ band
    · exact indicator_of_mem hx _
    rw [cargo, indicator_of_notMem hx, probe_eq ((hf a ha).coast ?_ ?_), hi a ha _ hp]
    · change ¬ (0.4 < rad x ∧ rad x < 1) at hx
      region [hx, chi_tx0 x]
    · rw [sp_tx]
      exact hg a ha _ (z_outer hp)
    · rw [sp_tx]
      exact fun hr => hx (ring_sub hr)

theorem compress [Sparse] [Columns] [SecondAPI] [Change.API]
    [CoreAPI] [EmptyAPI] [Radial.API] [Patch.API] (h : Adjustable G) :
    ∃ K S, Move G K ∧ Compressed K S := by
  obtain ⟨H, m, hi⟩ := radial_move h
  have l := loom_of_move h m hi
  obtain ⟨s⟩ := shuttle
  exact ⟨_, _, m.trans (l.move s), l.compressed s⟩

end

/-! ## Charge secants -/

abbrev Reading := V 3 → V 4

def unpackCargo : Source →ₗ[ℝ] Reading where
  toFun f x := scan (tx 0 x) (f x)
  map_add' f g := funext fun x => map_add (scan _) (f x) (g x)
  map_smul' c f := funext fun x => map_smul (scan _) c (f x)

def gaugeLin (g : Tensor) : Reading := fun x => (lin emptyMetric g (tx 0 x)).col 0

structure Reader [Columns] where
  L : Reading →ₗ[ℝ] Coeff
  C : ℝ
  bound (w : Reading) (a : ℝ) :
    (∀ x, rad x < π/2 → ContinuousAt w x ∧ ‖w x‖ ≤ a * z (tx 0 x)^4) →
    ‖L w‖ ≤ C * a
  exact_read (T : ℝ) (ht : 0 < T) (g : Tensor) (b : Coeff) :
    (∀ p ∈ zone T, IsTensor g p ∧ Lead g b p) → L (gaugeLin g) = b

lemma reader [Columns] [Obstruction] : Nonempty Reader := by
  obtain ⟨L, ⟨C, h⟩, e⟩ := Obstruction.read
  exact ⟨⟨L, C, h, e⟩⟩

def Reader.weigh [Columns] (r : Reader) : Source →ₗ[ℝ] Coeff := r.L.comp unpackCargo

def residue (f g : Tensor) (p : V 4) : V 4 :=
  sense (pack f p) - sense (pack g p) -
    fderiv ℝ sense (pack emptyMetric p) (pack f p - pack g p)

section
variable [Canvas.API] [CoreAPI] [EmptyAPI]
variable {p : V 4} {f g : Tensor}

lemma thick_residue {T : ℝ}
    (h : ∀ p ∈ zone T, Sheet f p ∧ Sheet g p ∧ Hem f p ∧ Hem g p)
    (hp : p ∈ zone T) : Thick 4 (residue f g) p := by
  refine Thick.of_wall ?_ (hp.2.trans_lt half_lt_pi) ?_
  · obtain ⟨hf, hg, _⟩ := h p hp
    have hs := sheet_empty hp.2
    exact ((hf.sm.pack.mpost (smooth_sense (y := pack f p) hs.s hf.s)).sub
      (hg.sm.pack.mpost (smooth_sense (y := pack g p) hs.s hg.s))).sub
      ((hs.sm.pack.mpost (smooth_sense (y := pack emptyMetric _) hs.s hs.s).fderiv).clm_apply
        (hf.sm.pack.sub hg.sm.pack))
  · filter_upwards [eventually_zone hp] with x hx hw
    obtain ⟨hf, hg, hf0, hg0⟩ := h x (hx hw.le)
    have hs := sheet_empty hw.le
    have ha := order_pack hf.sm hs.sm (hf0 hw) (z_wall hw)
    have hb := order_pack hg.sm hs.sm (hg0 hw) (z_wall hw)
    have hd := ha.sub hb
    rw [sub_sub_sub_cancel_right] at hd
    exact (hd.remainder ha hb (by decide) hs.sm.pack.cd
      (smooth_sense (y := pack emptyMetric _) hs.s hs.s).cd).of_le
      (by decide)

end

section
variable [Request] [Design] [Scene] [Dial] [Columns]
variable {G H : Hy ArrayFamily} {S : Submodule ℝ Source}
variable [Sparse]

local macro "region " "[" hs:term,* "]" : tactic =>
  `(tactic| rlinear (expand := [Margins, yard, disk, zone, outer, Guard, Save, rim]) [$hs,*])

lemma core_agree (h : Adjustable G) (m : Move G H) :
    Ev (∀ a ∈ rangeSet, ∀ p ∈ yard, χ p < rim →
      H a =ᶠ[𝓝 p] G (a.1, 0)) := by
  filter_upwards [margins, h.inner, m.save] with i hm hi hs a ha p hp hl
  filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds hl), eventually_zone hp]
    with y hy h
  have hu := h (by region [hm, hy])
  rw [hs a ha y hu (by region [hm, hy]), hi a ha y hu (by region [hm, hy])]

variable (h : Adjustable G) (m : Move G H)
variable {q : Hy Control} (hq : Pilot q) {b c : Hy Coeff} (hb : Ball b) (hc : Ball c)
include h m hq hb hc

lemma cargo_diff (k : Compressed H S) :
    Ev (∀ x ∈ disk, cargo (H (q, b)) x - cargo (H (q, c)) x =
      probe (H (q, b)) (tx 0 x) - probe (H (q, c)) (tx 0 x)) := by
  filter_upwards [margins, hq.pair hb, hq.pair hc, core_agree h m, k.reads]
    with i hm hb hc he hr x hx
  by_cases ho : tx 0 x ∈ outer
  · rw [hr _ hb x ho, hr _ hc x ho]
  have hl : χ (tx 0 x) < rim := by region [hm, ho, time_tx0 x, tx_ball hx]
  have hu : x ∉ band := fun hx => ho (band_outer hm hx)
  rw [probe_eq (he _ hb _ (slice_in hx) hl), probe_eq (he _ hc _ (slice_in hx) hl)]
  simp [cargo, hu]

variable [Canvas.API] [CoreAPI] [EmptyAPI]

omit [Sparse] in
lemma residue_facts :
    Ev (∀ p ∈ yard, Thick 4 (residue (H (q, b)) (H (q, c))) p) := by
  filter_upwards [m.regular h, hq.pair hb, hq.pair hc] with i hr hb hc p hp
  exact thick_residue (fun y hy =>
    ⟨sheet_basic (hr _ hb y hy).1, sheet_basic (hr _ hc y hy).1,
      (hr _ hb y hy).2.1, (hr _ hc y hy).2.1⟩) hp

lemma peel_fee {p : Hy (V 4)} (hp : Here p) :
    AllJetAt .base (toll * ‖b - c‖) (peel 4 (residue (H (q, b)) (H (q, c)))) p := by
  have fee {y : Hy (V 4)} (hy : Here y) :
      AllJetAt .base (toll * ‖b - c‖) (residue (H (q, b)) (H (q, c))) y :=
    let w := (m.cord hy).pack
    let hs := hy.canvas.sliced
    (w.span hq hb hc).remainder (w.close (hq.pair hb)) (w.close (hq.pair hc))
      (smooth_sense (y := pack emptyMetric _) hs hs).cd
  rcases hp.canvas.wall_le.eq_or_lt with he | hl
  · refine all_peel_collar hp.lit he (hp.mono fun h => h.2) ?_
    intro y _ hy
    have hu : Here y := by
      filter_upwards [hy, hp] with i hy hp using ⟨by rw [hy.1]; exact hp.1, hy.2⟩
    exact ⟨((residue_facts h m hq hb hc).and hu).mono fun hy => hy.1 _ hy.2, fee hu⟩
  exact all_peel_away hp.lit (z_pos hl).ne' (fee hp)

lemma peel_small {ε : ℝ} (hε : 0 < ε) :
    Ev (∀ p ∈ yard, ‖peel 4 (residue (H (q, b)) (H (q, c))) p‖ ≤ ε * ‖b-c‖) := by
  refine ev_forall.mpr fun _ => ev_imp.mpr fun hp => ?_
  have hv := Budget.bound_base.mp (peel_fee h m hq hb hc hp).val
  simpa only [one_mul, abs_norm] using
    hv.trans_little (toll_small.strict.little.mul_bound (.refl _)) hε

lemma secant (k : Compressed H S) (r : Reader) :
    Ev (‖r.weigh (cargo (H (q, b))) - r.weigh (cargo (H (q, c))) - (b-c)‖ ≤
      2⁻¹ * ‖b-c‖) := by
  let ε := (2:ℝ)⁻¹ / (|r.C| + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hC : r.C * ε ≤ 2⁻¹ :=
    (mul_le_mul_of_nonneg_right (show r.C ≤ |r.C|+1 by linarith [le_abs_self r.C]) hε.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  filter_upwards [cargo_diff h m hq hb hc k, residue_facts h m hq hb hc, peel_small h m hq hb hc hε,
    m.lead h, m.all, hq, hb, hc] with i hd ht hv hl hs hq hb hc
  let f := H (q, b)
  let g := H (q, c)
  let w := unpackCargo (cargo f - cargo g) - gaugeLin (f - g)
  have hf := hs (q, b) ⟨hq, hb⟩
  have hg := hs (q, c) ⟨hq, hc⟩
  have hm p hp := (hf p hp).t.sub (hg p hp).t
  have hr := r.exact_read (26*r0) (mul_pos (by norm_num) r0_pos) (f-g) (b-c)
    (fun p hp => ⟨hm p hp, hl q hq b hb c hc p hp⟩)
  have hw : r.L w = r.weigh (cargo f) - r.weigh (cargo g) - (b-c) := by
    rw [show w = _ from rfl, map_sub, hr, map_sub, map_sub]; rfl
  rw [← hw]
  refine (r.bound w (ε * ‖b-c‖) ?_).trans
    ((mul_assoc ..).symm.trans_le (mul_le_mul_of_nonneg_right hC (norm_nonneg _)))
  have he x (hx : x ∈ disk) : w x = residue f g (tx 0 x) := by
    change scan _ (cargo _ _ - cargo _ _) - _ = _
    have hu := slice_in hx
    rw [hd x hx, map_sub, residue, pack_sub (hf _ hu).sm (hg _ hu).sm, sense_lin hu.2 (hm _ hu)]
    rfl
  intro x hx
  have hu := slice_in hx.le
  have hk := ht _ hu
  constructor
  · exact (hk.1.continuousAt.comp cd_zero.continuous.continuousAt).congr
      ((continuous_rad.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hy => (he _ hy.le).symm)
  · have hz := z_pos ((chi_tx0 x).trans_lt hx)
    rw [he x hx.le, ← peel_ne (k := 4) (f := residue f g) hz.ne', norm_smul,
      Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hv _ hu) (by positivity)

end

/-! ## Charge itself -/

lemma continuous_fin (L : Source →ₗ[ℝ] Coeff) (S : Submodule ℝ Source) [Module.Finite ℝ S] :
    ContinuousOn L S :=
  continuousOn_iff_continuous_domRestrict.mpr (L.comp S.subtype).continuous_of_finiteDimensional

lemma bound_fin (L : Source →ₗ[ℝ] Coeff) (S : Submodule ℝ Source) [Module.Finite ℝ S]
    {b : Budget} {A : Hy ℝ} {f : Hy Source} (hf : Ev (f ∈ S))
    (h : ∀ x, ‖f x‖ ≲[b] A) : ‖L f‖ ≲[b] A := by
  by_contra hn
  have ht : A ≺[b] ‖L f‖ := hn
  have hp : Ev (0 < ‖L f‖) := ht.nz.mono fun h => lt_of_le_of_ne (norm_nonneg _) h.symm
  have hn : Near (𝓝[(S : Set Source)] 0) (‖L f‖⁻¹ • f) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr (fun x => ?_), ?_⟩
    · have hs : ‖f x‖ ≺[b] ‖L f‖ := fun hd => ht (hd.trans (h x))
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hp, hs.strict.lt_mul hε] with i hp hs
      simp only [Pi.smul_apply, Pi.zero_apply, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_norm] at hs ⊢
      exact (inv_mul_lt_iff₀ hp).mpr (by rwa [mul_comm])
    · filter_upwards [hf] with i hi using S.smul_mem _ hi
  have ho := hn.ev ((continuous_fin L S _ S.zero_mem).tendsto.norm.eventually
    (gt_mem_nhds (show ‖L 0‖ < 1 by simp)))
  obtain ⟨i, hi, hl⟩ := (Filter.Eventually.and hp ho).exists
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hi.le),
    inv_mul_cancel₀ hi.ne'] at hl
  exact lt_irrefl _ hl

variable [Request] [Design] [Columns]

omit [Request] [Design] in
def charge [Dial] (r : Reader) (H : ArrayFamily) (a : Index) :=
  r.weigh (cargo (H a))

section
variable [Scene] [Dial] [Sparse] [CoreAPI] {G H : Hy ArrayFamily}
variable (h : Adjustable G) (m : Move G H) {S : Submodule ℝ Source}
include h m

lemma probe_band {x : Hy (V 3)} (hx : Ev (x ∈ band)) :
    Free (fun a x => probe (H a) (tx 0 x)) x :=
  m.slice_probe h ((margins.and hx).mono fun hh => band_outer hh.1 hh.2)

lemma charge_center (k : Compressed H S) (r : Reader) {q : Hy Control} (hq : Pilot q) :
    ‖charge r H (q, 0)‖ ≲[b1] slack q := by
  have := k.fin
  refine bound_fin _ S ((k.mem.and hq.at0).mono fun hh => hh.1 _ hh.2) (fun x => ?_)
  by_cases hx : x ∈ band
  · simp only [cargo, indicator_of_mem hx]
    exact (Cord.cheap (probe_band h m (.of_forall hx)) hq).val
  simp only [cargo, indicator_of_notMem hx, norm_zero]
  exact .zero

lemma charge_cont (k : Compressed H S) (r : Reader) :
    Ev (ContinuousOn (charge r H) rangeSet) := by
  have := k.fin
  have hu : Ev (∀ a ∈ rangeSet, ∀ x ∈ band, TendsCAt ∞ (𝓝[rangeSet] a)
      (fun a x => probe (H a) (tx 0 x)) (fun x => probe (H a) (tx 0 x)) x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ha => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hx => ((probe_band h m hx).reg ha).right
  filter_upwards [hu, k.mem] with i hu hs
  refine (continuous_fin r.weigh S).comp (fun a ha => tendsto_pi_nhds.mpr (fun x => ?_)) hs
  by_cases hx : x ∈ band
  · simp only [cargo, indicator_of_mem hx]
    have hh := (hu a ha x hx).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
    exact hh
  · simp only [cargo, indicator_of_notMem hx]
    exact tendsto_const_nhds

end

/-! ## Zeroing charges -/

section
variable [Moment]

structure Afloat (F : Coeff → Coeff) : Prop where
  cont : ContinuousOn F coeffs
  sec (a) (ha : a ∈ coeffs) (b) (hb : b ∈ coeffs) :
    ‖F a - F b - (a-b)‖ ≤ 2⁻¹ * ‖a-b‖
  center : ‖F 0‖ < √m / 2

omit [Columns] in
lemma coeff_iff (a : Coeff) : a ∈ coeffs ↔ ‖a‖ ≤ √m := by
  simp [coeffs, Metric.mem_closedBall]

namespace Afloat
variable {F : Coeff → Coeff}

omit [Columns] in
/-- Contraction (with the shortcut of compactness here). -/
lemma image (h : Afloat F) : F '' coeffs ∈ 𝓝 0 := by
  have h0 : ‖0 - F 0‖ < √m / 2 := by simpa using h.center
  refine mem_of_superset (((continuous_id.sub continuous_const).norm.continuousAt).eventually
    (gt_mem_nhds h0)) ?_
  intro y hy
  change ‖y - F 0‖ < √m / 2 at hy
  obtain ⟨a, ha, hm⟩ := (show IsCompact coeffs from isCompact_closedBall ..).exists_isMinOn
    ⟨_, zero_mem_coeffs⟩ ((continuousOn_const (c := y)).sub h.cont).norm
  let b := y - F a + a
  have hb : b ∈ coeffs := by
    have hs := h.sec a ha 0 zero_mem_coeffs
    rw [sub_zero] at hs
    rw [coeff_iff, show b = y - F 0 - (F a - F 0 - a) by dsimp [b]; abel]
    exact (norm_sub_le ..).trans (by linarith [(coeff_iff _).mp ha])
  have hs := h.sec b hb a ha
  rw [show b-a = _ from add_sub_cancel_right .., sub_sub_sub_cancel_right, norm_sub_rev (F b)] at hs
  have hu : ‖y - F a‖ ≤ ‖y - F b‖ := hm hb
  exact ⟨a, ha, (sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith : ‖y - F a‖ ≤ 0))).symm⟩

end Afloat

omit [Columns]

def pickRoot (F : Coeff → Coeff) : Coeff := Classical.epsilon fun b => b ∈ coeffs ∧ F b = 0

lemma Afloat.root {F : Coeff → Coeff} (h : Afloat F) :
    pickRoot F ∈ coeffs ∧ F (pickRoot F) = 0 :=
  Classical.epsilon_spec (show ∃ a ∈ coeffs, F a = 0 from (mem_of_mem_nhds h.image : 0 ∈ F '' coeffs))

lemma Afloat.estimate {F : Coeff → Coeff} (h : Afloat F) {a} (ha : a ∈ coeffs) :
    ‖pickRoot F - a‖ ≤ 2 * ‖F a‖ := by
  rw [norm_sub_rev]
  have hs := h.sec a ha _ h.root.1
  rw [h.root.2, sub_zero] at hs
  linarith [norm_sub_norm_le (a - pickRoot F) (F a), norm_sub_rev (a - pickRoot F) (F a)]

lemma Afloat.price {F : Coeff → Coeff} (h : Afloat F) :
    ‖pickRoot F‖ ≤ 2 * ‖F 0‖ := by simpa using h.estimate zero_mem_coeffs

lemma Afloat.unload {S : Submodule ℝ Source} [Module.Finite ℝ S]
    (hs : Module.finrank ℝ S ≤ 10)
    {P : Coeff → Source} {L : Source →ₗ[ℝ] Coeff}
    (h : Afloat (fun a => L (P a))) (hp : ∀ a ∈ coeffs, P a ∈ S) :
    P (pickRoot (fun a => L (P a))) = 0 := by
  let l := L.comp S.subtype
  have hr : (LinearMap.range l : Set Coeff) ∈ 𝓝 0 :=
    mem_of_superset h.image (by rintro _ ⟨a, ha, rfl⟩; exact ⟨⟨_, hp a ha⟩, rfl⟩)
  have hu : LinearMap.range l = ⊤ := by
    refine top_unique (fun x _ => ?_)
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi 0) ((tendsto_id (x := 𝓝 (0:ℝ))).smul (tendsto_const_nhds (x := x))))
    obtain ⟨t, ht, hx⟩ := (eventually_mem_nhdsWithin.and (ht.eventually hr)).exists
    change 0 < t at ht
    simpa [ht.ne'] using (LinearMap.range l).smul_mem t⁻¹ (show t • x ∈ _ from hx)
  have hd := l.finrank_range_add_finrank_ker
  rw [hu, finrank_top, show Module.finrank ℝ Coeff = 10 by simp [Coeff, V]] at hd
  have hk : LinearMap.ker l = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  let y : S := ⟨_, hp _ h.root.1⟩
  have hy : y ∈ LinearMap.ker l := LinearMap.mem_ker.mpr h.root.2
  rw [hk] at hy
  exact congrArg Subtype.val (Submodule.mem_bot .. |>.mp hy)

variable [Dial]

def choice (F : Index → Coeff) (q : Control) : Coeff :=
  pickRoot (fun b => F (q, b))

lemma choice_cont {F : Index → Coeff} (hf : ContinuousOn F rangeSet)
    (h : ∀ q ∈ controlSet, Afloat (fun b => F (q, b))) :
    ContinuousOn (choice F) controlSet := by
  intro q hq
  let a := choice F q
  have ha := (h q hq).root
  have ht : ContinuousOn (fun y => 2 * ‖F (y, a)‖) controlSet :=
    continuousOn_const.mul (hf.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hy => ⟨hy, ha.1⟩)).norm
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hl : 2 * ‖F (q, a)‖ < ε := by simpa [a, choice, ha.2] using hε
  filter_upwards [self_mem_nhdsWithin, (ht q hq).tendsto.eventually (gt_mem_nhds hl)] with y hy he
  rw [dist_eq_norm]
  exact lt_of_le_of_lt ((h y hy).estimate ha.1) he

end

variable [Dial] [Scene] {G H : Hy ArrayFamily} {S : Submodule ℝ Source}

/-- A choice knob setting charge to zero and costing within slack. -/
structure Pilotage (H : Hy ArrayFamily) (u : Hy (Control → Coeff)) : Prop where
  good : Ev (∀ q ∈ controlSet, u q ∈ coeffs ∧ cargo (H (q, u q)) = 0 ∧ (Pin q → u q = 0))
  cont : Ev (ContinuousOn u controlSet)
  fee {q : Hy Control} (hq : Pilot q) : ‖u q‖ ≲[b1] slack q

variable [Sparse] [CoreAPI]

section
variable [Canvas.API] [EmptyAPI]
variable (h : Adjustable G) (m : Move G H) (k : Compressed H S)
include h m k

lemma afloat (r : Reader) :
    Ev (∀ q ∈ controlSet, Afloat (fun b => charge r H (q, b))) := by
  refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
  have ht : ‖charge r H (q, 0)‖ ≺[b1] √ADS.m :=
    fun hd => slack_gap hq (hd.trans (charge_center h m k r hq))
  have hs : Ev (∀ b ∈ coeffs, ∀ c ∈ coeffs,
      ‖charge r H (q, b) - charge r H (q, c) - (b-c)‖ ≤ 2⁻¹ * ‖b-c‖) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hb => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hc => secant h m hq hb hc k r
  filter_upwards [charge_cont h m k r, hq, hs, ht.strict.lt_mul (show (0:ℝ) < 2⁻¹ by norm_num)]
    with i hf hq hs ht
  refine ⟨hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨hq, hy⟩), hs, ?_⟩
  rwa [abs_norm, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm, ← div_eq_mul_inv] at ht

lemma pilotage (r : Reader) : Pilotage H (choice (charge r H)) := by
  have := k.fin
  have ha := afloat h m k r
  refine ⟨?_, ((charge_cont h m k r).and ha).mono fun hh => choice_cont hh.1 hh.2, ?_⟩
  · filter_upwards [ha, m.placid h, k.mem] with i ha hp hs q hq
    refine ⟨(ha q hq).root.1, ?_, fun hn => ?_⟩
    · exact Afloat.unload (L := r.weigh) (P := fun b => cargo (H (q, b))) k.size (ha q hq)
        (fun b hb => hs _ ⟨hq, hb⟩)
    have hz : cargo (H (q, 0)) = 0 := by
      funext x
      by_cases hx : x ∈ band
      · simp [cargo, hx, hp _ (pair_zero hq) hn rfl x hx]
      · simp [cargo, hx]
    have he : charge r H (q, 0) = 0 := by rw [charge, hz, map_zero]
    simpa [choice, he] using (ha q hq).price
  · intro q hq
    suffices ‖choice (charge r H) q‖ ≲[b1] ‖charge r H (q, 0)‖ from
      this.trans (charge_center h m k r hq)
    apply b1.of_at (b1.const 2)
    filter_upwards [ha, hq] with i ha hq
    rw [abs_norm, abs_norm]
    exact (ha q hq).price

end

/-! ## The Anchor step -/

omit [Scene] [Dial] [Columns] [Sparse] [CoreAPI] in
lemma z25_in [Moment] : zone (25*r0) ⊆ yard := zone_mono (by linarith [r0_pos])

lemma at_port (h : Adjustable G) (m : Move G H) (k : Compressed H S)
    {u : Hy (Control → Coeff)} (l : Pilotage H u) :
    Anchored G (fun q => H (q, u q)) where
  regular := by
    filter_upwards [l.good, m.regular h] with i hl hg q hq p hp
    exact hg _ ⟨hq, (hl q hq).1⟩ p (z25_in hp)
  support := by
    filter_upwards [margins, l.good, m.save, h.inner] with i hm hl hs hi q hq p hp hv
    have ha : (q, u q) ∈ rangeSet := ⟨hq, (hl q hq).1⟩
    have hg : Guard (q, u q) p := by
      rcases hv with h0|h0|h0
      · exact .inl h0
      · exact .inr (.inl h0)
      exact .inr (.inr ⟨h0, (hl q hq).2.2 h0⟩)
    rw [hs _ ha p (z25_in hp) hg]
    rcases (hv.keep hm).small hm with h0|h0
    · exact hi _ ha p (z25_in hp) h0
    · rw [(hl q hq).2.2 h0]
  varies := by
    have hr : Ev (∀ a ∈ rangeSet, ∀ p ∈ yard, TendsCAt ∞ (𝓝[rangeSet] a) H (H a) p) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun ha => ev_forall.mpr fun _ =>
        ev_imp.mpr fun hp => ((m.cord hp).reg ha).right
    filter_upwards [l.good, l.cont, hr] with i hl hc hr q hq p hp
    have hu : MapsTo (fun q => (q, u q)) controlSet rangeSet :=
      fun _ hy => ⟨hy, (hl _ hy).1⟩
    exact (hr _ (hu hq) p (z25_in hp)).reindex
      ((continuousWithinAt_id.prodMk (hc q hq)).tendsto_nhdsWithin hu)
  constraint := by
    filter_upwards [m.all, l.good, k.reads] with i hs hl hr q hq p hp
    have ha : (q, u q) ∈ rangeSet := ⟨hq, (hl q hq).1⟩
    refine shell_of_probe (hs _ ha p (z_outer hp)) ?_
    have he : tx 0 (sp p) = p := hp.1 ▸ tx_sp p
    rw [← he, ← hr _ ha _ (by rwa [he]), (hl q hq).2.1]
    rfl
  cost {q p} hp := by
    have hq : Pilot q := hp.left
    have hc := m.cost (p := p) (hp.right.mono fun hp => z25_in hp)
    have hu : Ball (u q) := (l.good.and hq).mono fun hh => (hh.1 _ hh.2).1
    have he := hc.lip hq hu (.of_forall zero_mem_coeffs)
    simp only [sub_zero] at he
    exact all_trans ((he.mono_budget b1.base_le).mono (l.fee hq)) (hc.fine hq).cost

public theorem provideAnchor [Canvas.API] [EmptyAPI] [Obstruction] [SecondAPI]
    [Change.API] [Radial.API] [Patch.API] : Anchor where
  anchor h := by
    obtain ⟨H, S, m, k⟩ := compress h
    obtain ⟨r⟩ := reader
    exact ⟨_, at_port h m k (pilotage h m k r)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Launch.WC.Moor.provideAnchor

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Moor

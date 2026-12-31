module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.ReapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Evolve
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.FaceOptic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStepDomain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Leg.GeometryThread
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MiddleReference
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGlobalCap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# Through-margin stability on the future slab

The starting point of a perturbation step: we have quiet fillings
and new cores with a nearby fold. We evolve into an entire fixed
neighborhood of the original late slab, including through a
neighborhood of the entire old horizon.

Here the middle solver is also used for matching, not just
existence: we prescribe the continuation across the bottom near
the cut by local identification with the quiet solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Filling

variable {r : NP.Rig} {a : V 4 → V 4} {f : Filling} {y : V 4}

private lemma Good.physical (hf : f.Good r a) (hy : y ∈ interior r.K) :
    Coord.IsMetricAt ∞ f.physical y ∧ Sliced (f.physical y) :=
  let m := hf.in_body hy
  ⟨hf.valid.regular_lor.isMetricAt_flat m, hf.valid.sliced_physical _ m⟩

variable {u : ℕ → Filling}

private lemma Conv.physical (h : Conv r atTop u f) (hf : f.Good r a) (hy : y ∈ interior r.K) :
    TendsCAt ∞ atTop (fun i => (u i).physical) f.physical y :=
  let b := h.bulk _ hy
  ((b.2.1.inv (hf.valid.positive _ (hf.in_body hy)).ne').pow 2).smul b.1

private lemma Conv.data [SurfaceAPI] (h : Conv r atTop u f)
    (hr : r.Good) (hf : f.Good r a) (hu : ∀ᶠ i in atTop, (u i).Good r a)
    (x : V 3) :
    TendsCAt ∞ atTop (fun i => (u i).data r) (f.data r) x := by
  have m := hr.σ_interior x
  obtain ⟨g, l⟩ := hf.physical m
  refine (h.physical hf m).induced_ofSlice hr.cd_σ.contDiffAt.tendsCAt l
    g.eventually_isSymm ?_ (hf.data_vac.vac _).pos
  filter_upwards [tendsto_fst.eventually hu,
    tendsto_snd.eventually (isOpen_interior.eventually_mem m)]
    with z hi hm using (hi.physical hm).1.isSymm

end Filling

/-!
## Internal configuration for the old-solution perturbation
-/

section
open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star

/-- Bundle the input to the perturbation with one choice of
replies from the existing core offer. There is a generous budget
of derivatives at the start, so that after evolving, changing
gauge and trimming we still have enough regularity to pass all
the readouts of interest. -/
structure Scene extends Sol where
  k : ℕ
  j : ℕ
  hk : 42 ≤ k
  hj : k + 500 ≤ j
  ε : ℝ
  he : 0 < ε
  row : Row
  mass : 0 < row.mass
  r : NP.Rig
  rig : r.Good
  a : V 4 → V 4
  f : Filling
  u : ℕ → Filling
  hf : f.Good r a
  hu : ∀ᶠ i in atTop, (u i).Good r a
  conv : Filling.Conv r atTop u f
  ok : toSol.Good (k+500) row ε r f
  clean : Clean j c
  ci : ℕ → Core
  replies : ∀ᶠ i in atTop, Clean j (ci i) ∧ row.reply (ci i) ∧
    (ci i).lam = 0 ∧ (ci i).d.scale row.mass⁻¹ = (u i).data r
  tends : Core.Tends j atTop ci c

namespace Scene
variable (s : Scene)

/-- Full fold data to evolve. -/
def D (i : ℕ) : Data := (s.ci i).fold.scale s.row.mass⁻¹

/-- Future evolution step. -/
structure Future (G : ℕ → V 4 → Mat 4 4) : Prop
    extends Evolved (s.k+100) s.toSol s.u G where
  data {x} : tx 0 x ∈ s.b.late.K →
    ∀ᶠ z in atTop ×ˢ 𝓝 x, Coord.sliceData (G z.1) 0 z.2 = s.D z.1 z.2

/-- Target for a given choice of replies. -/
def Continues : Prop :=
  ∃ new, Sol.Step s.k s.row s.ε s.r s.u new s.toSol

end Scene

/-- It suffices to continue after getting a stable heading. -/
theorem perturb_of_continues [SurfaceAPI] (solve : ∀ s : Scene, s.Continues) : PerturbAPI where
  step := by
    intro inst₁ inst₂ row J k hr hk hj ε he r hg a f u hf hu hc s hs
    have hM := hr.sample_match.pos
    let v : ℕ → Inp := fun i => ⟨0, ((u i).data r).scale row.mass⟩
    have hv : ∀ᶠ i in atTop, (v i).Valid := by
      filter_upwards [hu] with i hi
      have h := hi.data_vac.scale hM.ne'
      exact ⟨fun _ => .of_forall fun _ => h.cd.contDiffAt,
        fun _ => .of_forall fun _ => Data.vacAtΛ_zero.mpr (h.vac _)⟩
    have ht : Inp.Tends atTop v s.c.toInp := by
      refine ⟨?_, ?_⟩
      · rw [hs.zero]; exact tendsto_const_nhds
      · intro x hx
        refine (Data.tendsCAt_scale (hc.data hg hf hu x)
          (tendsto_const_nhds (x := row.mass))).congr (.of_forall fun _ => rfl) ?_
        have eq := hs.join.launch hx
        change f.data r =ᶠ[𝓝 x] _ at eq
        filter_upwards [eq] with y hy
        simpa only [Data.scale_inv_scale _ hM.ne'] using Data.scale_congr hy row.mass
    obtain ⟨ci, hci, ht'⟩ := hr.perturb hs.reply ⟨_, tendsto_id⟩ hv ht
    refine solve ⟨s, k, J+50000, hk, le_trans hj (Nat.le_add_right _ _),
      ε, he, row, hM, r, hg, a, f, u, hf, hu, hc, hs,
      CoreClean.clean (hr.good hs.reply), ci, ?_, ht'⟩
    filter_upwards [hci] with i hi
    refine ⟨CoreClean.clean (hr.good hi.1), hi.1, ?_⟩
    rw [hi.2]
    exact ⟨rfl, Data.scale_scale_inv _ hM.ne'⟩

end

/-!
## Outflow implies dependence on the bottom
-/

section
open SmoothBranching.PDE

private lemma step {K : Set (V 4)} {p : V 4} {g : V 4 → Mat 4 4}
    {f : V 4 → ℝ} {k : ℕ∞ω} (hk : 1 ≤ k)
    (hs : Sliced (g p)) (hf : Label k K f) (hp : p ∈ K)
    (ho : f p = 0 → Bichar.Optical g f p) :
    PastStep g {q | f q ≤ 0} p := by
  obtain ⟨ht, ha, hb⟩ := hf hp
  rcases ht.lt_or_eq with h | h
  · exact .of_mem_nhds ((ha h).mono fun _ h => h.le)
  have hc := (hb h).of_le hk
  refine PastStep.sublevel h.le hc.continuousAt (fun _ =>
    ⟨hc.differentiableAt one_ne_zero, fun v vt hv => ?_⟩)
  have ht := neg_pos.mpr (ho h).2
  have hm : bil (g p) v (-((g p)⁻¹ *ᵥ grad f p)) < 0 := by
    refine hs.good.bil_time_causal ⟨hv, vt⟩
      (hs.causal_iff.mpr ⟨?_, ht.le⟩)
      (fun hz => ht.ne' (congrFun hz 0))
    rw [bil_neg_left, bil_neg_right, neg_neg, hs.bil_raise_left]
    exact (ho h).1.le
  rw [bil_neg_right, bil_comm hs.isSymm, hs.bil_raise_left, neg_lt_zero, ← d_dot] at hm
  exact hm

lemma Scene.base (s : Scene) : BaseSet s.G s.b.late.K where
  compact := s.ok.shape.late.compact
  past {p} hp ht := by
    have hk : (1 : ℕ∞ω) ≤ ((s.k + 500 : ℕ) : ℕ∞ω) := by norm_cast; omega
    have hs := (s.ok.fits.future.vacuum hp).self_of_nhds.2.1
    have hu := step hk hs s.ok.shape.late.label_h hp
      (fun h => (s.ok.fits.future.optical hp h).self_of_nhds)
    have hf := step hk hs s.ok.shape.late.label hp
      (fun h => (s.ok.fits.late_optical s.ok.shape hk s.he hp h).self_of_nhds)
    have he : PastStep s.G {q | s.b.h q ≤ 0 → s.b.late.f q ≤ 0 → q ∈ s.b.late.K} p := by
      apply PastStep.of_mem_nhds
      filter_upwards [s.ok.shape.late.local_iff hp,
        (continuous_apply 0).continuousAt.eventually (le_mem_nhds ht)]
        with q hq qt hh hf using hq.mpr ⟨qt, hh, hf⟩
    exact ((hu.inter hf).inter he).mono fun _ h => h.2 h.1.1 h.1.2
  future hp ht := (ht.not_ge (((s.ok.shape.late.local_iff hp).self_of_nhds.mp hp).1)).elim
  cd _ hp := (s.ok.fits.future.vacuum hp).self_of_nhds.1.of_le (by norm_cast; omega)
  sliced _ hp := (s.ok.fits.future.vacuum hp).self_of_nhds.2.1

end

/-!
## The perturbed fold data

We need vacuum data everywhere near the old bottom and convergence
to the original bottom data there. On the inside use the stable
core readout through a fixed margin. Outside, fold data are exactly
launch data and we use stability from the quiet solution.
-/

section
open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star

private lemma clock_outer {z : V 3} (hz : 0.13 < rad z) : 1 / 4 < World.radClock z := by
  rw [← not_le, World.radClock_le_iff (by norm_num), not_le, World.radiusAt, World.rim]
  refine lt_of_le_of_lt ?_ hz
  exact (mul_le_mul_of_nonneg_left
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) (by norm_num)).trans
    (by norm_num)

namespace Scene

variable (s : Scene) {x : V 3}

/-- Outer continuation agrees with the quiet launch, actually
everywhere on the outer annulus (including beyond the cut). -/
lemma outer : ∀ᶠ i in atTop, ∀ y, 0.13 < rad y → s.D i y = (s.u i).data s.r y := by
  filter_upwards [s.replies] with i hi y hy
  rw [← hi.2.2.2]
  exact Data.scale_congr (hi.1.leg (clock_outer hy)) _

private lemma outer_local (h : 0.13 < rad x) :
    ∀ᶠ z in atTop ×ˢ 𝓝 x, s.D z.1 z.2 = (s.u z.1).data s.r z.2 := by
  filter_upwards [tendsto_fst.eventually s.outer,
    tendsto_snd.eventually (continuous_rad.continuousAt.eventually (lt_mem_nhds h))]
    with z hz h using hz _ h

lemma bottom_rad (hp : tx 0 x ∈ s.b.late.K) : s.c.sec x ≤ rad x :=
  ((s.ok.shape.bottom x).mp hp).2

lemma bottom_ne (hp : tx 0 x ∈ s.b.late.K) : x ≠ 0 :=
  rad_pos_iff.mp ((s.clean.sec_pos x).trans_le (s.bottom_rad hp))

private lemma ann_margin (hp : tx 0 x ∈ s.b.late.K) (h : rad x < 0.14) :
    (∀ᶠ y in 𝓝 x, y ∈ s.c.ann) ∧
    (∀ᶠ z in atTop ×ˢ 𝓝 x, z.2 ∈ (s.ci z.1).ann) := by
  have ht := s.tends.sec (s.bottom_ne hp)
  have hlo : s.c.sec x - s.c.b < rad x :=
    (sub_lt_self _ s.clean.b_pos).trans_le (s.bottom_rad hp)
  have hv := continuous_rad.continuousAt.eventually (gt_mem_nhds h)
  constructor
  · filter_upwards [
      (ht.contDiffAt.continuousAt.sub continuousAt_const).eventually_lt
        continuous_rad.continuousAt hlo, hv]
      with y hy hy' using ⟨hy.le, le_of_lt hy'⟩
  · have hb : Tendsto (fun z : ℕ × V 3 => (s.ci z.1).b)
        (atTop ×ˢ 𝓝 x) (𝓝 s.c.b) :=
      tendsto_const_nhds.congr' ((tendsto_fst.eventually s.tends.margin).mono fun _ h => h.symm)
    filter_upwards [tendsto_snd.eventually hv,
      (ht.tendsto.sub hb).eventually_lt
        ((continuous_rad.tendsto x).comp tendsto_snd) hlo]
      with z hz hz' using ⟨hz'.le, le_of_lt hz⟩

lemma initial [SurfaceAPI] [SecondAPI] : Evolve.Initial (s.k+100+12) s.b.late.K s.G s.D where
  vac {x} hp := by
    by_cases hx : 0.13 < rad x
    · filter_upwards [tendsto_fst.eventually s.hu, egerm (s.outer_local hx)]
        with z hz he using (hz.data_vac.vac _).congr he
    · have h : rad x < 0.14 := (le_of_not_gt hx).trans_lt (by norm_num)
      filter_upwards [tendsto_fst.eventually s.replies, (s.ann_margin hp h).2]
        with z hz ha
      have hv := (hz.1.vacuum ha).self_of_nhds
      rw [hz.2.2.1, Data.vacAtΛ_zero] at hv
      exact hv.scale (inv_pos_of_pos s.mass).ne'
  tends {x} hp := by
    by_cases hx : 0.13 < rad x
    · have he := s.ok.join.outer hp hx
      filter_upwards [he.symm.eventually_nhds, enear (s.outer_local hx)] with y hy hz
      exact ((s.conv.data s.rig s.hf s.hu y).of_le (nat_lt_smooth _).le).congr (hz.mono fun _ h => h.symm) hy
    · have h : rad x < 0.14 := (le_of_not_gt hx).trans_lt (by norm_num)
      filter_upwards [(s.ok.join.fold hp h).symm.eventually_nhds, (s.ann_margin hp h).1]
        with y hy ha
      have hj := s.hj
      exact ((Data.tendsCAt_scale (s.tends.fold ha)
        (tendsto_const_nhds (x := s.row.mass⁻¹))).of_le (by norm_cast; omega)).congr
        (.of_forall fun _ => rfl) hy

end Scene

end

/-!
## Fixed transition through the seam

Keep the map from late to past coordinates near the common seam
unchanged throughout the perturbation. It need not
fix how the AP chart itself is placed into either slab; that is
worked out only *after* evolving, and the common overlap obtained
here ensures we can do so.
-/

section
namespace Scene
variable (s : Scene)

/-- The triple seam in the AP coordinates. -/
def knot : Set (V 4) := s.b.lo ∩ s.b.hi

structure Link (T : V 4 → V 4) : Prop where
  cd {p} : p ∈ s.knot → ContDiffAt ℝ (s.k+500) T (s.b.late.χ p)
  eq {p} : p ∈ s.knot → T ∘ s.b.late.χ =ᶠ[𝓝 p] s.b.past.χ

lemma compact_knot : IsCompact s.knot :=
  s.ok.shape.cut.compact_lo.inter s.ok.shape.cut.compact_hi

lemma link : ∃ T, s.Link T := by
  have h := s.ok.shape
  obtain ⟨w, hw⟩ := fixed_left_inverse h.cut.compact_hi (by norm_cast; omega)
    h.late.cut.injOn (fun _ hp => (h.late.chart hp).1)
    (fun _ hp => fderiv_inv (h.late.chart hp).2)
  refine ⟨s.b.past.χ ∘ w, ?_, ?_⟩
  · intro p hp
    have hh := (hw _ hp.2)
    rw [show (s.k+500 : ℕ∞ω) = ((s.k+500 : ℕ) : ℕ∞ω) from by simp]
    refine ContDiffAt.comp _ ?_ hh.1
    rw [hh.2.self_of_nhds]
    exact (h.past.chart hp.1).1
  · intro p hp
    exact (hw _ hp.2).2.mono fun _ h => congrArg s.b.past.χ h

variable {p : V 4}

lemma knot_w (hp : p ∈ s.knot) : 0 < W p :=
  (s.ok.shape.cut.bounds (rad_N hp.1.1.2.1)).1.trans_le hp.2.2

lemma knot_bottom (hp : p ∈ s.knot) : s.b.late.χ p 0 = 0 :=
  (s.ok.shape.late.bottom_cut hp.2).mpr (le_antisymm hp.1.2 hp.2.2)

lemma knot_outer (hp : p ∈ s.knot) : 0.2 < rad (sp (s.b.late.χ p)) := by
  have e := (s.ok.shape.seam hp.1 hp.2).self_of_nhds.2 (s.knot_bottom hp)
  refine lt_of_not_ge fun h => ?_
  have hn := (s.ok.shape.past.disk h).2
  rw [e] at hn
  exact hn.ne (s.ok.shape.past.cut.mapsTo hp.1).2

lemma late_cd (hp : p ∈ s.b.hi) : ContDiffAt ℝ 1 s.b.late.χ p :=
  (s.ok.shape.late.chart hp).1.of_le (by norm_cast; omega)

lemma late_map (hp : p ∈ s.b.hi) : map s.b.late.χ (𝓝 p) = 𝓝 (s.b.late.χ p) :=
  map_of_inv (s.late_cd hp) (fderiv_inv (s.ok.shape.late.chart hp).2)

private lemma knot_k (hp : p ∈ s.knot) : s.b.past.χ p ∈ interior s.r.K := by
  rw [← (s.ok.shape.seam hp.1 hp.2).self_of_nhds.2 (s.knot_bottom hp)]
  exact s.rig.σ_interior _

private lemma knot_causal (hp : p ∈ s.knot) :
    (Cone.ofSlice (s.f.g (s.b.past.χ p))).causal
      (fderiv ℝ s.b.past.χ p (inward p)) := by
  have mk := s.knot_k hp
  have hs := s.hf.valid.sliced _ (s.hf.in_body mk).1
  have hw := s.ok.fits.early_time hp.1
  have hv := (s.ok.fits.early hp.1).self_of_nhds
  have null := (s.ok.fits.null hp.1.1).self_of_nhds (s.knot_w hp).le (inward p)
  rw [(hv.2.2 (s.knot_w hp).le).2, smul_bil, Coord.bil_pullback,
    jacmat_mulVec, show inward p 0 = 0 from rfl, neg_zero] at null
  have hn := (mul_eq_zero.mp null).resolve_left
    (pow_ne_zero _ (mul_pos s.he hv.2.1).ne')
  exact hs.causal_iff.mpr ⟨hn.le, hw.le⟩

lemma knot_neg (hp : p ∈ s.knot) :
    fderiv ℝ (s.r.F ∘ s.b.past.χ) p (inward p) < 0 := by
  have h := s.ok.shape
  have mk := interior_subset (s.knot_k hp)
  have e := ((s.ok.shape.seam hp.1 hp.2).self_of_nhds.1.mpr (s.knot_bottom hp))
  have hd := ((h.past.chart hp.1).1.of_le (m := 1) (by norm_cast; omega))
  rw [fderiv_comp p ((s.rig.cd_F _ (s.rig.sub mk)).differentiableAt (by decide))
    (hd.differentiableAt one_ne_zero), ContinuousLinearMap.comp_apply, d_dot]
  have ht := s.hf.temporal _ mk e.le
  have hw := s.ok.fits.early_time hp.1
  rw [← neg_pos, ← neg_dotProduct]
  exact ht _ (s.knot_causal hp) (fun he => hw.ne' (congrFun he 0))

lemma knot_tx (hp : p ∈ s.knot) : tx 0 (sp (s.b.late.χ p)) = s.b.late.χ p := by
  simpa only [s.knot_bottom hp] using tx_sp (s.b.late.χ p)

lemma tx_tendsto (hp : p ∈ s.knot) :
    Tendsto (tx 0) (𝓝 (sp (s.b.late.χ p))) (𝓝 (s.b.late.χ p)) :=
  s.knot_tx hp ▸ (show Continuous (tx 0 : V 3 → V 4) from
    continuous_const.tx continuous_id).tendsto _

namespace Link
variable {s} {T : V 4 → V 4} (h : s.Link T)
include h

lemma cd_one (hp : p ∈ s.knot) : ContDiffAt ℝ 1 T (s.b.late.χ p) :=
  (h.cd hp).of_le (by norm_cast; omega)

lemma det (hp : p ∈ s.knot) : (jacmat T (s.b.late.χ p)).det ≠ 0 := by
  have hne := (s.ok.shape.past.chart hp.1).2
  rw [← (h.eq hp).jacmat_eq, jacmat_comp
    ((h.cd_one hp).differentiableAt one_ne_zero)
    ((s.late_cd hp.2).differentiableAt one_ne_zero),
    Matrix.det_mul] at hne
  exact left_ne_zero_of_mul hne

lemma bottom (hp : p ∈ s.knot) :
    T ∘ tx 0 =ᶠ[𝓝 (sp (s.b.late.χ p))] s.r.σ := by
  have hv : ∀ᶠ y in 𝓝 (s.b.late.χ p), y 0 = 0 → T y = s.r.σ (sp y) := by
    rw [← s.late_map hp.2, eventually_map]
    filter_upwards [s.ok.shape.seam hp.1 hp.2, h.eq hp] with q eq e ht
    exact e.trans (eq.2 ht).symm
  exact ((s.tx_tendsto hp).eventually hv).mono fun _ e => by simpa using e rfl

lemma comp (hp : p ∈ s.knot) :
    ∀ᶠ q in 𝓝 p, ∀ g, Coord.pullback s.b.past.χ g q =
      Coord.pullback s.b.late.χ (Coord.pullback T g) q := by
  have hc := s.late_cd hp.2
  filter_upwards [hc.eventually (by decide),
    hc.continuousAt.eventually ((h.cd_one hp).eventually (by decide)),
    (h.eq hp).symm.eventually_nhds] with q hq hq' e g
  exact ((Coord.pullback_congr e g).self_of_nhds).trans (Coord.pullback_comp
    (hq'.differentiableAt one_ne_zero) (hq.differentiableAt one_ne_zero) g)

/-- Both slab fields at the original solution are related by the transition. -/
lemma isometry (hp : p ∈ s.knot) :
    Coord.pullback T s.f.physical =ᶠ[𝓝 (s.b.late.χ p)] s.G := by
  rw [← s.late_map hp.2, EventuallyEq, eventually_map]
  have hv := ((s.late_cd hp.2).jacmat (r := 0) (by simp)).continuousAt.matrix_det
  filter_upwards [s.ok.fits.early hp.1, s.ok.fits.later hp.2,
    continuous_W.continuousAt.eventually (lt_mem_nhds (s.knot_w hp)),
    hv.eventually_ne (s.ok.shape.late.chart hp.2).2, h.comp hp] with q a b w d e
  change 0 < W q at w
  apply (pull_eq_iff d).mp
  change Coord.pullback s.b.late.χ (Coord.pullback T s.f.physical) q =
    Coord.pullback s.b.late.χ s.G q
  rw [← e]
  apply smul_right_injective _ (pow_ne_zero 2 (mul_pos s.he w).ne')
  dsimp only [Sol.fields] at a b
  obtain ⟨eΩ, ea⟩ := a.2.2 w.le
  have hn := right_ne_zero_of_mul (eΩ.symm ▸ w.ne' :
    s.R q * s.f.Ω (s.b.past.χ q) ≠ 0)
  beta_reduce
  rw [← b, ea, Coord.pullback, Cartan.Cap.physical, smul_pull, smul_smul, ← mul_pow,
    ← eΩ, ← mul_assoc, mul_inv_cancel_right₀ hn]
  rfl

end Link
end Scene

end

/-!
## An explicit vacuum patch through the triple seam
-/

section
private lemma data_congr [SurfaceAPI] (g : Lor (flat 4))
    {a b : V 3 → V 4} {x} (e : a =ᶠ[𝓝 x] b) :
    g.data a x = g.data b x :=
  Prod.ext (Lor.first_congr .rfl e) (Lor.dataK_congr .rfl e)

namespace Scene
variable (s : Scene) {p : V 4}

def patch (T : V 4 → V 4) (i : ℕ) : V 4 → Mat 4 4 :=
  Coord.pullback T (s.u i).physical

namespace Link
open SmoothBranching.Cone.Extensions
variable {s} {T : V 4 → V 4} (h : s.Link T)
include h

private lemma hood (hp : p ∈ s.knot) :
    ∀ᶠ q in 𝓝 (s.b.late.χ p), ContDiffAt ℝ (s.k+500) T q ∧
      (jacmat T q).det ≠ 0 ∧ T q ∈ interior s.r.K := by
  have m := (h.eq hp).self_of_nhds.symm ▸ s.knot_k hp
  have d := h.cd_one hp
  refine ((h.cd hp).eventually ?_).and
    ((((d.jacmat (r := 0) (by simp)).continuousAt.matrix_det).eventually_ne
      (h.det hp)).and (d.continuousAt (isOpen_interior.mem_nhds m)))
  simpa using (nat_lt_smooth (s.k+500)).ne

lemma tends (hp : p ∈ s.knot) :
    ∀ᶠ q in 𝓝 (s.b.late.χ p), TendsCAt (s.k+100+12 : ℕ) atTop (s.patch T) s.G q := by
  filter_upwards [h.hood hp, (h.isometry hp).eventually_nhds]
    with q ⟨d, _, m⟩ e
  have t := s.conv.physical s.hf m
  exact ((t.of_le (nat_lt_smooth _).le).pullMetric
    (d.of_le (by norm_cast; omega)).tendsCAt).congr (.of_forall fun _ => rfl) e

lemma vac [CurvatureAPI] (hp : p ∈ s.knot) :
    ∀ᶠ z in atTop ×ˢ 𝓝 (s.b.late.χ p), (s.patch T z.1 z.2).IsSymm ∧
      Coord.ricci (s.patch T z.1) z.2 = 0 := by
  filter_upwards [tendsto_snd.eventually (h.hood hp), tendsto_fst.eventually s.hu]
    with z ⟨d, j, hm⟩ u
  obtain ⟨g, l⟩ := u.physical hm
  constructor
  · exact l.isSymm.pull _
  · have vac : Coord.ricci (s.u z.1).physical (T z.2) = 0 :=
      u.valid.vacuum _ (u.in_body hm)
    rw [patch, (g.of_le (by decide : 2 ≤ (∞ : ℕ∞ω))).ricci_pullback
      (d.of_le (by norm_cast; omega)) j, Coord.pullback, vac, zero_pull]

/-- The pulled-back patch is time-oriented as needed for reading
slice data. Check at the knot by testing both orientations on the
null generator of the cut; then use convergence. -/
private lemma temporal (hp : p ∈ s.knot) :
    ∀ᶠ z in atTop ×ˢ 𝓝 (s.b.late.χ p),
      (((s.u z.1).lor.cone (T z.2)).pull (jacmat T z.2)).temporal
        (Pi.single 0 1) := by
  let y := s.b.late.χ p
  let v := fderiv ℝ s.b.late.χ p (inward p)
  let c := (Cone.ofSlice (s.f.physical (T y))).pull (jacmat T y)
  obtain ⟨_, j, hm⟩ := (h.hood hp).self_of_nhds
  have hpast := (s.hf.physical hm).2
  have t := s.conv.physical s.hf hm
  have hlate : Sliced (s.G y) :=
    (s.ok.fits.future.vacuum (s.ok.shape.late.cut.mapsTo hp.2).1).self_of_nhds.2.1
  have hc : c.causal v := by
    apply Cone.causal_pull_of
    apply (s.hf.valid.causal_iff (s.hf.in_body hm) _).mpr
    rw [jacmat_mulVec]
    dsimp only [v, y]
    rw [← ContinuousLinearMap.comp_apply,
      ← fderiv_comp p ((h.cd_one hp).differentiableAt one_ne_zero)
        ((s.late_cd hp.2).differentiableAt one_ne_zero),
      (h.eq hp).fderiv_eq, show T _ = _ from (h.eq hp).self_of_nhds]
    exact s.knot_causal hp
  have he : c.g = s.G y := (h.isometry hp).self_of_nhds
  have hv : 0 < v 0 := s.ok.fits.later_time hp.2
  have eq : c = Cone.ofSlice (s.G y) :=
    (hpast.good.pull j).eq_of_causal hlate.good he hc
      (hlate.causal_iff.mpr ⟨he ▸ hc.1, hv.le⟩)
      (fun e => hv.ne' (congrFun e 0))
  have hd := h.cd_one hp
  have t' : Tendsto (fun z : ℕ × V 4 => (z.1, T z.2)) (atTop ×ˢ 𝓝 y)
      (atTop ×ˢ 𝓝 (T y)) :=
    tendsto_fst.prodMk (hd.continuousAt.tendsto.comp tendsto_snd)
  have ht := t.tendsto.comp t'
  refine ((ht.cone_ofSlice hpast ?_).cone_pull
      ((hd.jacmat (r := 0) (by simp)).continuousAt.tendsto.comp tendsto_snd)
      hpast.good j).eventually_temporal tendsto_const_nhds
      (show c.temporal _ by rw [eq]; exact hlate.temporal)
  filter_upwards [tendsto_snd.eventually (h.hood hp), tendsto_fst.eventually s.hu]
    with z h u using (u.physical h.2.2).2.isSymm

lemma data [SurfaceAPI] [SecondAPI] (hp : p ∈ s.knot) :
    ∀ᶠ z in atTop ×ˢ 𝓝 (sp (s.b.late.χ p)),
      Coord.sliceData (s.patch T z.1) 0 z.2 = s.D z.1 z.2 := by
  have r : 0.13 < rad (sp (s.b.late.χ p)) :=
    lt_trans (by norm_num) (s.knot_outer hp)
  filter_upwards [
    tendsto_snd.eventually ((s.tx_tendsto hp).eventually (h.hood hp)),
    evia (s.tx_tendsto hp) (h.temporal hp),
    tendsto_snd.eventually (h.bottom hp).eventually_nhds,
    tendsto_snd.eventually (continuous_rad.continuousAt.eventually (lt_mem_nhds r)),
    tendsto_fst.eventually s.hu, tendsto_fst.eventually s.outer]
      with z ⟨d, j, hm⟩ τ e r u o
  obtain ⟨g, l⟩ := u.physical hm
  rw [o _ r]
  refine Eq.trans ?_ (data_congr (s.u z.1).lor e)
  exact (NP.Leg.data_comp (g := (s.u z.1).lor) (g.of_le (by decide)) l.good
    (d.of_le (by norm_cast; omega)) j τ).symm

end Link
end Scene

end

/-!
## Future evolution through a fixed overlap

Send the vacuum patch to the solver by extending it to a comparison
field: paste the patch into the old exact solution. This entire
comparison need not be vacuum. It still fixes the solution near the
triple seam by local uniqueness in the solver.
-/

section
namespace Scene

private lemma cutoff {A : Set (V 4)} (h : IsCompact A) (P : V 4 → Prop)
    (hp : ∀ p ∈ A, ∀ᶠ q in 𝓝 p, P q) :
    ∃ t : V 4 → ℝ, ContDiff ℝ ∞ t ∧ (∀ p ∈ A, ∀ᶠ q in 𝓝 p, t q = 1) ∧
      ∀ p, P p ∨ ∀ᶠ q in 𝓝 p, t q = 0 := by
  have hv : A ⊆ interior {p | P p} :=
    fun _ hp' => mem_interior_iff_mem_nhds.mpr (hp _ hp')
  obtain ⟨t, d, _, a, b⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    h.isClosed isOpen_interior.isClosed_compl (disjoint_compl_right.mono_left hv)
  refine ⟨t, d, fun _ hx => a.filter_mono (nhds_le_nhdsSet hx), fun p => ?_⟩
  by_cases hp : p ∈ interior {p | P p}
  · exact .inl (interior_subset hp)
  · exact .inr (b.filter_mono (nhds_le_nhdsSet hp))

open Evolve
variable {s : Scene} {T : V 4 → V 4}

private def ExactPatch (s : Scene) (T : V 4 → V 4) (cmp : ℕ → Metric) : Prop :=
  ∀ p ∈ s.knot, ∀ᶠ q in 𝓝 (s.b.late.χ p), ∀ i, cmp i q = s.patch T i q

private lemma comparison [CurvatureAPI] (h : s.Link T) :
    ∃ cmp, Comparison (s.k+100+12) s.b.late.K s.G cmp ∧ ExactPatch s T cmp := by
  let k := s.k+100+12
  have ha := s.compact_knot.image_of_continuousOn
    (fun _ hp => (s.late_cd hp.2).continuousAt.continuousWithinAt)
  let P := fun q => TendsCAt k atTop (s.patch T) s.G q ∧
    ∀ᶠ z in atTop ×ˢ 𝓝 q, (s.patch T z.1 z.2).IsSymm
  have hp : ∀ q ∈ s.b.late.χ '' s.knot, ∀ᶠ y in 𝓝 q, P y := by
    rintro _ ⟨p, hp, rfl⟩
    exact (h.tends hp).and (enear ((h.vac hp).mono fun _ hz => hz.1))
  obtain ⟨t, d, one, o⟩ := cutoff ha P hp
  let cmp := fun i q => s.G q + t q • (s.patch T i q - s.G q)
  have e (i q) (h : t q = 0) : s.G q = cmp i q := by simp [cmp, h]
  have hv := @s.ok.fits.future.vacuum
  refine ⟨cmp, ⟨fun _ hp => (hv hp).mono (fun _ h => h.2), ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases o p with h | h
    · filter_upwards [tendsto_snd.eventually (hv hp), h.2] with z hv hz
      have hg := hv.2.1.isSymm
      exact hg.add ((hz.sub hg).smul _)
    · filter_upwards [tendsto_snd.eventually ((hv hp).and h)] with z hz
      rw [← e _ _ hz.2]
      exact hz.1.2.1.isSymm
  · intro p hp
    filter_upwards [hv hp] with q hq
    have tg : TendsCAt k atTop (fun _ : ℕ => s.G) s.G q :=
      (hq.1.of_le (by dsimp [k]; norm_cast; omega)).tendsCAt
    rcases o q with h | h
    · refine (tg.add (((d.of_le (nat_lt_smooth k).le).contDiffAt.tendsCAt).smul
        (h.1.sub tg))).congr (.of_forall fun _ => rfl) ?_
      exact .of_forall fun _ => by simp
    · exact tg.congr ((tendsto_snd.eventually h).mono fun _ h => e _ _ h) .rfl
  · intro p hp
    filter_upwards [one _ (mem_image_of_mem _ hp)] with q h i
    simp [cmp, h]

variable [CurvatureAPI] [SecondAPI] [SurfaceAPI]

private lemma agreed {cmp G : ℕ → Metric} (h : s.Link T) (hc : ExactPatch s T cmp)
    (r : Result (s.k+100) s.b.late.K s.G cmp s.D G)
    {p} (hp : p ∈ s.knot) :
    ∀ᶠ z in atTop ×ˢ 𝓝 (s.b.late.χ p), G z.1 z.2 = s.patch T z.1 z.2 := by
  have e : ∀ᶠ z in atTop ×ˢ 𝓝 (s.b.late.χ p), cmp z.1 z.2 = s.patch T z.1 z.2 :=
    (tendsto_snd.eventually (hc p hp)).mono fun _ h => h _
  suffices ∀ᶠ z in atTop ×ˢ 𝓝 (s.b.late.χ p), G z.1 z.2 = cmp z.1 z.2 from
    (this.and e).mono fun _ h => h.1.trans h.2
  rw [← s.knot_tx hp]
  apply r.agree
  · rw [s.knot_tx hp]; exact (s.ok.shape.late.cut.mapsTo hp.2).1
  · rw [s.knot_tx hp]
    filter_upwards [h.vac hp, egerm e] with z hz he
    exact (Coord.ricci_congr he).trans hz.2
  · filter_upwards [h.data hp, evia (s.tx_tendsto hp) (egerm e)] with z hz he
    exact (Coord.sliceData_congr he).trans hz

open SmoothBranching.PDE.Ein in
theorem future_step [PDE.Ein.Evolution] [CauchyAPI] [Reduction] (s : Scene) :
    ∃ G, s.Future G := by
  obtain ⟨T, h⟩ := s.link
  obtain ⟨cmp, hcmp, hc⟩ := comparison h
  obtain ⟨G, r⟩ := Evolve.solve (by omega) s.base hcmp s.initial
  refine ⟨G, ⟨fun hp => r.vac _ hp, fun hp => r.tends _ hp, ?_⟩, fun hp => r.data hp⟩
  intro p hlo hhi
  have hp : p ∈ s.knot := ⟨hlo, hhi⟩
  filter_upwards [evia (s.late_cd hhi).continuousAt.tendsto (agreed h hc r hp),
    tendsto_snd.eventually (h.comp hp)] with z hz e
  rw [e, Coord.pullback, hz]
  rfl

end Scene

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

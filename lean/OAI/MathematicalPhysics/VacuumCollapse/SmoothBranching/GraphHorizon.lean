module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphRadial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath

/-!
# Interface for the expanding-annulus horizon

See Ai (post-calibration construction), Aj (cap smoothness) and Al (repair).

Chamber coordinates `p : V 4` split as expansion time t and spatial Cartesian
point x. The chamber of interest is t ≤ 0, rim ≤ |x| ≤ stop; there is some
positive time margin in the auxiliary problem.

A horizon, here, is only a *profile*: a radial graph and a proposed labeling
of it by time and generator. We obtain it for an auxiliary metric, then keep
the same profile as the metric is repaired through the face. The identification
as actual Cauchy horizon is a global issue for later.

Arguments denoted `x` in profiles are angles (unit vectors in `V 3`), not chart
coordinates. The maps and their smoothness are ambient; only values on the sphere
matter for geometric claims. `Reg` and `Basic` require regularity at points on
the sphere, as ambient claims; no fixed off-sphere radius of regularity.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set World
open scoped ContDiff

namespace Graph

/-- The annular chamber over times `I`. -/
def chamber (I : Set ℝ) : Set (V 4) := {p | p 0 ∈ I ∧ sp p ∈ annulus}

structure Horizon extends RadGraph where
  /-- Angular point at time t of the generator with given label. -/
  flow : ℝ × V 3 → V 3
  label : ℝ × V 3 → V 3
  star : V 3

namespace Horizon

variable (h : Horizon)

/-- Parametrization by time and label. -/
def cyl (q : ℝ × V 3) : V 4 := h.pt (q.1, h.flow q)

/-- Recover the label from the spacetime point (using only time and angle). -/
def mark (p : V 4) : V 3 := h.label (p 0, angle (sp p))

structure Basic (k : ℕ∞ω) (I : Set ℝ) : Prop where
  reg : h.Reg k I
  lower {t x} : t ∈ I → rad x = 1 → rim < h.r (t, x)
  upper {t x} : t ∈ I → rad x = 1 → h.r (t, x) < stop
  rad_star : rad h.star = 1
  cd_flow {t x} : t ∈ I → rad x = 1 → ContDiffAt ℝ k h.flow (t, x)
  cd_label {t x} : t ∈ I → rad x = 1 → ContDiffAt ℝ k h.label (t, x)
  rad_flow {t x} : t ∈ I → rad x = 1 → rad (h.flow (t, x)) = 1
  rad_label {t x} : t ∈ I → rad x = 1 → rad (h.label (t, x)) = 1
  label_flow {t x} : t ∈ I → rad x = 1 → h.label (t, h.flow (t, x)) = x
  flow_label {t x} : t ∈ I → rad x = 1 → h.flow (t, h.label (t, x)) = x
  zero {x} : rad x = 1 → h.flow (0, x) = x

structure Smooth (I : Set ℝ) : Prop where
  cd_flow {t x} : t ∈ I → rad x = 1 → x ≠ h.star →
    ContDiffAt ℝ ∞ h.flow (t, x)
  cd_label {t x} : t ∈ I → rad x = 1 → h.label (t, x) ≠ h.star →
    ContDiffAt ℝ ∞ h.label (t, x)
  cd_r {t x} : t ∈ I → rad x = 1 → h.label (t, x) ≠ h.star →
    ContDiffAt ℝ ∞ h.r (t, x)

/-- Every nonexceptional ruling visits the strict gate arbitrarily far back.
This enables persistence from the smooth cap. -/
def Turn (gate : RadGraph) (I : Set ℝ) : Prop :=
  ∀ x, rad x = 1 → x ≠ h.star → ∀ T, ∃ t ∈ I, t < T ∧ gate.gap (h.cyl (t, x)) < 0

variable (g : V 4 → Mat 4 4)

/-- On a nondegenerate time interval, with C¹ `Basic` and temporal metric: gap differential
nonnegative on causal directions at the graph, and the rulings attain equality there with
nonvanishing causal tangent.
In particular the graph is null. Depends only on metric values on the graph. -/
structure Null (I : Set ℝ) : Prop where
  outflow : h.Outflow g I
  causal {t x} : t ∈ I → rad x = 1 →
    (Cone.ofSlice (g (h.cyl (t, x)))).causal (deriv (fun s => h.cyl (s, x)) t)

@[simp] lemma cyl_time (q : ℝ × V 3) : h.cyl q 0 = q.1 := rfl

variable {h g}
variable {k j : ℕ∞ω} {I I' : Set ℝ} {x : V 3} {t : ℝ} {p : V 4}

namespace Basic

variable (b : h.Basic k I)
include b

lemma of_le (hk : j ≤ k) : h.Basic j I := { b with
  reg := b.reg.of_le hk
  cd_flow ht hx := (b.cd_flow ht hx).of_le hk
  cd_label ht hx := (b.cd_label ht hx).of_le hk }

lemma mono (hI : I' ⊆ I) : h.Basic k I' := { b with
  reg := b.reg.mono hI
  lower ht := b.lower (hI ht)
  upper ht := b.upper (hI ht)
  cd_flow ht := b.cd_flow (hI ht)
  cd_label ht := b.cd_label (hI ht)
  rad_flow ht := b.rad_flow (hI ht)
  rad_label ht := b.rad_label (hI ht)
  label_flow ht := b.label_flow (hI ht)
  flow_label ht := b.flow_label (hI ht) }

lemma label_zero (h0 : 0 ∈ I) (hx : rad x = 1) : h.label (0, x) = x := by
  simpa only [b.zero hx] using b.label_flow h0 hx

lemma rad_mark (ht : p 0 ∈ I) : rad (h.mark p) = 1 := b.rad_label ht (rad_angle _)

lemma cyl_mark_proj (ht : p 0 ∈ I) : h.cyl (p 0, h.mark p) = h.proj p := by
  unfold cyl mark
  rw [b.flow_label ht (rad_angle _)]
  rfl

lemma cyl_mark (ht : p 0 ∈ I) (hz : h.gap p = 0) : h.cyl (p 0, h.mark p) = p :=
  (b.cyl_mark_proj ht).trans (RadGraph.proj_eq hz)

lemma mark_pt (ht : t ∈ I) (hx : rad x = 1) : h.mark (h.pt (t, x)) = h.label (t, x) := by
  unfold mark
  rw [b.reg.angle_pt ht hx]
  rfl

lemma mark_cyl (ht : t ∈ I) (hx : rad x = 1) : h.mark (h.cyl (t, x)) = x :=
  (b.mark_pt ht (b.rad_flow ht hx)).trans (b.label_flow ht hx)

lemma gap_cyl (ht : t ∈ I) (hx : rad x = 1) : h.gap (h.cyl (t, x)) = 0 :=
  b.reg.gap_pt ht (b.rad_flow ht hx)

lemma angle_cyl (ht : t ∈ I) (hx : rad x = 1) : angle (sp (h.cyl (t, x))) = h.flow (t, x) :=
  b.reg.angle_pt ht (b.rad_flow ht hx)

lemma gap_neg_of_rim (ht : p 0 ∈ I) (hr : rad (sp p) ≤ rim) : h.gap p < 0 :=
  sub_neg.mpr <| hr.trans_lt <| b.lower ht (rad_angle _)

lemma gap_pos_of_stop (ht : p 0 ∈ I) (hr : stop ≤ rad (sp p)) : 0 < h.gap p :=
  sub_pos.mpr <| (b.upper ht (rad_angle _)).trans_le hr

lemma inside (ht : p 0 ∈ I) (hz : h.gap p = 0) : rad (sp p) ∈ Ioo rim stop := by
  rw [sub_eq_zero.mp hz]
  exact ⟨b.lower ht (rad_angle _), b.upper ht (rad_angle _)⟩

lemma mem_chamber (ht : p 0 ∈ I) (hz : h.gap p = 0) : p ∈ chamber I :=
  ⟨ht, (b.inside ht hz).1.le, (b.inside ht hz).2.le⟩

lemma cyl_mem (ht : t ∈ I) (hx : rad x = 1) : h.cyl (t, x) ∈ chamber I :=
  b.mem_chamber ht (b.gap_cyl ht hx)

lemma pt_mem (ht : t ∈ I) (hx : rad x = 1) : h.pt (t, x) ∈ chamber I :=
  b.mem_chamber ht (b.reg.gap_pt ht hx)

lemma cd_cyl (ht : t ∈ I) (hx : rad x = 1) : ContDiffAt ℝ k h.cyl (t, x) :=
  (b.reg.cd_pt ht (b.rad_flow ht hx)).comp (t, x) (contDiffAt_fst.prodMk (b.cd_flow ht hx))

lemma cd_mark (ht : p 0 ∈ I) (hp : sp p ≠ 0) : ContDiffAt ℝ k h.mark p :=
  (b.cd_label ht (rad_angle _)).comp p (RadGraph.cd_base hp)

lemma diff_cyl (hk : k ≠ 0) (ht : t ∈ I) (hx : rad x = 1) :
    DifferentiableAt ℝ (fun s => h.cyl (s, x)) t :=
  ((b.cd_cyl ht hx).differentiableAt hk).comp t (f := fun s => (s, x))
    (differentiableAt_id.prodMk (differentiableAt_const x))

lemma deriv_cyl_time (hk : k ≠ 0) (ht : t ∈ I) (hx : rad x = 1) :
    deriv (fun s => h.cyl (s, x)) t 0 = 1 := by
  let π : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  exact (π.hasFDerivAt.comp_hasDerivAt t (b.diff_cyl hk ht hx).hasDerivAt).unique
    (hasDerivAt_id t)

lemma deriv_gap_cyl (hk : k ≠ 0) (hu : UniqueDiffOn ℝ I)
    (ht : t ∈ I) (hx : rad x = 1) :
    fderiv ℝ h.gap (h.cyl (t, x)) (deriv (fun s => h.cyl (s, x)) t) = 0 := by
  have hg := (b.reg.cd_gap_zero ht (b.gap_cyl ht hx)).differentiableAt hk
  have hd := hg.hasFDerivAt.comp_hasDerivAt t (b.diff_cyl hk ht hx).hasDerivAt
  exact (hu t ht).eq_deriv _ hd.hasDerivWithinAt
    ((hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr
      (fun s hs => b.gap_cyl hs hx) (b.gap_cyl ht hx))

lemma deriv_mark_cyl (hk : k ≠ 0) (hu : UniqueDiffOn ℝ I)
    (ht : t ∈ I) (hx : rad x = 1) :
    fderiv ℝ h.mark (h.cyl (t, x)) (deriv (fun s => h.cyl (s, x)) t) = 0 := by
  have hg := (b.cd_mark ht (b.reg.sp_ne ht (b.gap_cyl ht hx))).differentiableAt hk
  have hd := hg.hasFDerivAt.comp_hasDerivAt t (b.diff_cyl hk ht hx).hasDerivAt
  exact (hu t ht).eq_deriv _ hd.hasDerivWithinAt
    ((hasDerivAt_const t x).hasDerivWithinAt.congr
      (fun s hs => b.mark_cyl hs hx) (b.mark_cyl ht hx))

end Basic

namespace Smooth

variable (s : h.Smooth I)
include s

lemma mono (hI : I' ⊆ I) : h.Smooth I' where
  cd_flow ht := s.cd_flow (hI ht)
  cd_label ht := s.cd_label (hI ht)
  cd_r ht := s.cd_r (hI ht)

lemma cd_mark (ht : p 0 ∈ I) (hp : sp p ≠ 0) (hne : h.mark p ≠ h.star) :
    ContDiffAt ℝ ∞ h.mark p :=
  (s.cd_label ht (rad_angle _) hne).comp p (RadGraph.cd_base hp)

lemma cd_gap (ht : p 0 ∈ I) (hp : sp p ≠ 0) (hne : h.mark p ≠ h.star) :
    ContDiffAt ℝ ∞ h.gap p := by
  have hr := (s.cd_r ht (rad_angle _) hne).comp p (RadGraph.cd_base hp)
  have hs : ContDiffAt ℝ ∞ sp p := (txCLE 3).symm.contDiff.contDiffAt.snd
  exact ((contDiffAt_rad hp).comp p hs).sub hr

lemma cd_pt (ht : t ∈ I) (hx : rad x = 1) (hne : h.label (t, x) ≠ h.star) :
    ContDiffAt ℝ ∞ h.pt (t, x) :=
  (txCLE 3).contDiff.contDiffAt.comp _ <|
    contDiffAt_fst.prodMk ((s.cd_r ht hx hne).smul contDiffAt_snd)

lemma cd_cyl (b : h.Basic k I) (ht : t ∈ I) (hx : rad x = 1) (hne : x ≠ h.star) :
    ContDiffAt ℝ ∞ h.cyl (t, x) := by
  have hl : h.label (t, h.flow (t, x)) ≠ h.star := by rw [b.label_flow ht hx]; exact hne
  exact (s.cd_pt ht (b.rad_flow ht hx) hl).comp (t, x)
    (contDiffAt_fst.prodMk (s.cd_flow ht hx hne))

end Smooth

lemma Turn.restrict {gate : RadGraph} (hturn : h.Turn gate I) {T : ℝ}
    (hI : Iio T ⊆ I') : h.Turn gate I' := by
  intro x hx hne S
  obtain ⟨t, _, hts, hgap⟩ := hturn x hx hne (min T S)
  exact ⟨t, hI (lt_min_iff.mp hts).1, (lt_min_iff.mp hts).2, hgap⟩

lemma Null.mono (hn : h.Null g I) (hI : I' ⊆ I) : h.Null g I' :=
  ⟨hn.outflow.mono hI, fun ht => hn.causal (hI ht)⟩

lemma Null.transfer (hn : h.Null g I) (b : h.Basic k I) {g' : V 4 → Mat 4 4}
    (hs : ∀ p : V 4, p 0 ∈ I → h.gap p = 0 → g' p = g p) : h.Null g' I where
  outflow := hn.outflow.transfer hs
  causal ht hx := by rw [hs _ ht (b.gap_cyl ht hx)]; exact hn.causal ht hx

end Horizon

lemma chamber_mono {I J : Set ℝ} (h : I ⊆ J) : chamber I ⊆ chamber J :=
  fun _ hp => ⟨h hp.1, hp.2⟩

/-- Limiting horizon profile and angular generator field used to describe asymptotics.
On a stroboscopic section, the angular dynamics have a source and sink with
`radius` marking a small source disk. -/
structure NSModel where
  r : RadGraph
  B : ℝ × V 3 → V 3
  src : V 3
  sink : V 3
  radius : ℝ

end Graph

namespace RadGraph
open Graph

variable (h : RadGraph) (g : V 4 → Mat 4 4)

/-- Finite past on the open pre side (gap < 0). -/
def FinitePast (I : Set ℝ) : Prop :=
  ∀ p ∈ chamber I, h.gap p < 0 → ∃ T, ∀ q, (Lor.ofSlice g).Causal (chamber I) q p → T ≤ q 0

/-- Uniform duration version away from gap zero. For the emitter law. -/
def BriefPast (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ ε > 0, ∃ D, ∀ p q : V 4, (Lor.ofSlice g).Causal (chamber I) q p →
    p 0 ≤ t → h.gap p ≤ -ε → p 0 - q 0 ≤ D

variable {h g} {I J : Set ℝ}

lemma FinitePast.mono (hpast : h.FinitePast g I) (hI : J ⊆ I) : h.FinitePast g J := by
  intro p hp hg
  obtain ⟨T, hT⟩ := hpast p (chamber_mono hI hp) hg
  exact ⟨T, fun q hc => hT q (hc.mono (chamber_mono hI))⟩

lemma BriefPast.mono (hpast : h.BriefPast g I) (hI : J ⊆ I) : h.BriefPast g J := by
  intro t ht ε hε
  obtain ⟨D, hD⟩ := hpast t (hI ht) ε hε
  exact ⟨D, fun p q hc => hD p q (hc.mono (chamber_mono hI))⟩

lemma BriefPast.finitePast (hpast : h.BriefPast g I) : h.FinitePast g I := by
  intro p hp hg
  obtain ⟨D, hD⟩ := hpast (p 0) hp.1 _ (neg_pos.mpr hg)
  exact ⟨p 0 - D, fun q hc => sub_le_comm.mp (hD p q hc le_rfl (neg_neg _).symm.le)⟩

end RadGraph

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

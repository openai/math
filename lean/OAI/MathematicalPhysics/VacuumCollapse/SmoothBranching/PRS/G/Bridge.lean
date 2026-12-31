module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.DeckBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AttachReseat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.AdjScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge

/-!
# The bridge proof

Compare PRS V.C, V.E.1 (bend into two spacelike
seams to use the shell hypothesis) and V.B (constraint retraction to
supply suitable exterior data). We already have the families of core
variations before doing this surgery. Rather than asking for exterior
launch data, we build exterior data jointly for the two seams, using
the bounded-region supported repair machinery of SB Zd1. Our anchor
already comes with quiet cuts, with an *exact* static exterior. As in
Lc1.3 the splice is performed only once, on the common leg after merger.

Arguments (`BridgeAPI.build`, proof in `Start.done`):

* We have shell convergence of the core metric through the seam disks
  (including their centers; the seams avoid the origin). We get good
  metric germs, vacuum data, uprightness, and preservation of the label
  equalities on these disks. See `Start.lips`, `Lips.plates`.
* On the horizontal part, disk data agree across the two seams up to
  time reversal. For labeled cores they are therefore independent of both
  labels there (`Plates.common`). On the anchor's horizontal band the
  adjoint witness needed for the splice is available (`anchor_clear`).
* Obtain a continuous correction operator for the constraints (`Solver`).
* Abstract the surgical task (`Task.extension`): extend vacuum data
  toward an exact end, continuously. While the correction is supported
  in an annulus, its calculation could use the whole disk. To keep
  exterior independence, work over a dummy interior; paste back to the
  given core finally. Also smooth the limiting background between disk
  and static end to get smooth data throughout.
* More precisely the surgery, with support for correction between
  `4.5 B` and `0.7 R`, yields data usable on the entire exterior to
  `4 B`. Paste to the disks at that radius (vacuum overlap through the
  paste) for the actual seam data `Plates.adm`.

Picture in spatial radius:
```
                                     base witness
                                          v
                  0    2.5B   4B   4.5B   5B    6B       R/2    0.7R

base d            [-------- anchor seam --------]         [----- static ------>
trial
  uses disk             [-----------------]
  = disk                      [-----]
  = base                                                         [------------>
repair allowed                      [----------------------------]
paste
  = disk          [-----------------)
  = repaired                  [----------------------------------------------->
```

Here d is on each wing, trial and repaired data on the plus wing, pasted
data on both wings (exterior equality up to flip on minus). Disk data
mean those from the new cores; "uses disk" gives where the trial may
depend on these data (see `Task`, `Trial`, `Outer`, `Plates.adm`).

Smooth topology continuity is within each successful family; closeness to
base as the family index goes to infinity is through a lower finite order.
Only this continuity is needed from the surgery, even though some later
steps also concern divided differences on the label set. Indeed on that
set the exterior part is *constant* by design.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Bridge

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set Coord
open Attach.Door (Pattern Legs Common)
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

sb_fix_matrix

/-! ## Starting data

We have a sequence of raw families indexed within each family by `x : X n`.
Use `i : Sigma X` and tail convergence, i.e., uniform in `x` for `n` sufficiently
large. Also need continuity within each `X n` eventually.
-/

section Seams

abbrev Metric4 := V 4 → Mat 4 4

abbrev sampled {X : ℕ → Type} (r : ∀ n, Raw (X n)) (i : Sigma X) : Metric4 :=
  (r i.1).g i.2

def shell (P : Pattern) : Set (V 4) :=
  rad ⁻¹' Ioo (P.u / 2) (8 * P.B)

structure Start (g : Metric4) (P : Pattern) (d : Legs)
    {X : ℕ → Type} [∀ n, TopologicalSpace (X n)] (r : ∀ n, Raw (X n)) : Prop where
  anchor : Anchor g
  leg : TwinLeg order g P d
  ready (n) : (r n).Ready (10 * P.B)
  tends : TendsCOn order (tail X) (sampled r) g (shell P)

variable {X : ℕ → Type}

lemma tail_iff {p : Sigma X → Prop} :
    (∀ᶠ i in tail X, p i) ↔ ∀ᶠ n in atTop, ∀ x, p ⟨n, x⟩ := by
  rw [tail, eventually_comap]
  apply eventually_congr
  refine Eventually.of_forall fun n => ⟨fun h x => h _ rfl, ?_⟩
  rintro h ⟨m, x⟩ rfl
  exact h x

variable {P : Pattern} {z : V 4} {y : V 3}

lemma open_shell : IsOpen (shell P) := isOpen_Ioo.preimage continuous_rad

lemma shell_ok (h : P.Good) (hz : z ∈ shell P) : rad z < 10 * P.B ∧ z ≠ 0 :=
  ⟨hz.2.trans (mul_lt_mul_of_pos_right (by norm_num) h.B_pos),
    rad_eq_zero.not.mp ((half_pos h.pos).trans hz.1).ne'⟩

variable [∀ n, TopologicalSpace (X n)] {r : ∀ n, Raw (X n)}
variable {g : Metric4} {d : Legs}

lemma start (anchor : Anchor g) (leg : TwinLeg order g P d)
    (ready : ∀ n, (r n).Ready (10 * P.B)) {ε : ℕ → ℝ} (small : Tendsto ε atTop (𝓝 0))
    (near : ∀ n, (r n).Near g (P.u / 2) (8 * P.B) (ε n)) :
    Start g P d r := by
  refine ⟨anchor, leg, ready, fun z hz => ?_⟩
  have cd := anchor.smooth z (shell_ok leg.good hz).2
  refine ⟨cd, ?_, fun j hj => ?_⟩
  · intro k hk _
    filter_upwards [tendsto_snd.eventually (open_shell.eventually_mem hz)] with t ht
    obtain ⟨h₁, h₂⟩ := shell_ok leg.good ht
    exact ((ready _).smooth _ _ h₁ (.inl h₂)).of_le (hk.trans (WithTop.coe_le_coe.mpr le_top))
  · apply ((cd.continuousAt_iteratedFDeriv hj).tendsto.comp tendsto_snd).congr_dist
    have hs : Tendsto (fun t => ε t.1.1) (tail X ×ˢ 𝓝 z) (𝓝 0) :=
      small.comp (tendsto_comap.comp tendsto_fst)
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hs
    filter_upwards [tendsto_snd.eventually (open_shell.eventually_mem hz)] with t ht
    rw [dist_comm]
    exact (near _ _ _ ⟨ht.1.le, ht.2.le⟩ _ (Nat.cast_le.mp hj)).le

/-! ## Upright on a fixed neighborhood of the seams -/

def plate (P : Pattern) : Set (V 4) :=
  P.slab ∩ rad ⁻¹' Icc (0.75 * P.u) (6 * P.B)

def Up (P : Pattern) (g : Metric4) (z : V 4) : Prop := P.UprightAt (g z) z

lemma plate_sub (h : P.Good) : plate P ⊆ shell P := fun _ hz =>
  ⟨lt_of_lt_of_le (by linarith only [h.pos]) hz.2.1,
    hz.2.2.trans_lt (mul_lt_mul_of_pos_right (by norm_num) h.B_pos)⟩

/-- Keep upright on a neighborhood of the plate using a compact buffer. -/
lemma Start.zone (h : Start g P d r) :
    ∃ S, IsOpen S ∧ plate P ⊆ S ∧ S ⊆ shell P ∧ (∀ z ∈ S, Up P g z) ∧
      ∀ᶠ i in tail X, ∀ z ∈ S, Up P (sampled r i) z := by
  have hp := h.leg.good
  have compact : IsCompact (plate P) :=
    (isCompact_rad_le _).of_isClosed_subset
      (hp.closed_slab.inter (isClosed_Icc.preimage continuous_rad))
      (fun _ hz => hz.2.2)
  have sub : plate P ⊆ shell P ∩ interior {z | Up P g z} := by
    intro z hz
    have hs := plate_sub hp hz
    refine ⟨hs, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact (h.leg.upright.near hp h.anchor.sliced
      (fun _ hx => (h.anchor.smooth _ hx).continuousAt) (shell_ok hp hs).2 hz.1).mono
      fun _ hx => hx.2
  obtain ⟨K, hc, hin, hout⟩ :=
    exists_compact_between compact (open_shell.inter isOpen_interior) sub
  have old (z) (hz : z ∈ K) : P.UprightAt (g z) z := by
    exact (show z ∈ {z | Up P g z} from interior_subset (hout hz).2)
  have later : ∀ᶠ i in tail X, ∀ z ∈ K, Up P (sampled r i) z := by
    refine hc.eventually_all fun z hz => ?_
    have hs := (hout hz).1
    refine (old z hz).eventually hp (h.anchor.sliced _ (shell_ok hp hs).2) ?_
      (h.tends _ hs).tendsto tendsto_snd
    filter_upwards [tendsto_snd.eventually (open_shell.eventually_mem hs)] with t ht
    obtain ⟨h₁, h₂⟩ := shell_ok hp ht
    exact (h.ready _).sliced _ _ h₁ (.inl h₂)
  exact ⟨_, isOpen_interior, hin, fun _ hz => (hout (interior_subset hz)).1,
    fun _ hz => old _ (interior_subset hz),
    later.mono fun _ hi _ hz => hi _ (interior_subset hz)⟩

lemma rad_sp_le (z : V 4) : rad (sp z) ≤ rad z := by
  calc
    _ ≤ rad (tx (z 0) (sp z)) := by
      rw [Cyl.rad_tx, Real.le_sqrt (rad_nonneg _) (by positivity)]
      exact le_add_of_nonneg_left (sq_nonneg _)
    _ = _ := by rw [tx_sp]

lemma inner_up (h : P.Good) (s : Sliced (g z)) (hz : rad (sp z) < P.B) : Up P g z := by
  have ev := (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hz)
  have aux (f : V 3 → ℝ) (c : ℝ) (hf : ∀ y, rad y ≤ P.B → f y = c) :
      grad (fun p => p 0 - f (sp p)) z = Pi.single 0 1 := by
    let t : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have he : (fun p : V 4 => p 0 - f (sp p)) =ᶠ[𝓝 z] fun p => t p - c :=
      ev.mono fun _ hx => congrArg (_ - ·) (hf _ hx.le)
    rw [grad_congr he]
    funext i
    rw [grad, pd, (t.hasFDerivAt.sub_const c).fderiv]
    change (Pi.single i 1 : V 4) 0 = _
    simp only [Pi.single_apply, eq_comm]
  rw [Up, Pattern.UprightAt, aux _ _ (fun _ => h.plus_inner), aux _ _ (fun _ => h.minus_inner)]
  exact ⟨s.temporal, s.temporal⟩

lemma plate_low (h : P.Good) : 0.75 * P.u < P.B :=
  lt_trans (mul_lt_mul_of_pos_right (by norm_num) h.pos) h.large

-- In the remaining small part of the slab we need no convergence:
-- upright is automatic due to horizontal slices.

lemma on_slab (h : P.Good) {Y : Type} [TopologicalSpace Y] {s : Raw Y}
    (hs : s.Ready (10 * P.B)) (x : Y) (hu : ∀ z ∈ plate P, Up P (s.g x) z)
    (hz : rad (sp z) ≤ 3 * P.B) (hm : z ∈ P.slab) (hx : z ≠ 0 ∨ x ∈ s.regular) :
    Up P (s.g x) z := by
  have hr := h.slab_rad hm
  rcases le_or_gt (0.75 * P.u) (rad z) with ha | ha
  · exact hu z ⟨hm, ha, by linarith only [hr, hz, h.B_pos]⟩
  exact inner_up h (hs.sliced _ _ (by linarith only [hr, hz, h.B_pos]) hx)
    ((rad_sp_le _).trans_lt (ha.trans (plate_low h)))

/-! ## The lips -/

def chart (P : Pattern) (b : Bool) := if b then P.plusChart else P.minusChart

lemma seam_chart (P : Pattern) (b : Bool) (g : Metric4) :
    seam P b g = pullback (chart P b) g := by cases b <;> rfl

-- Region of label independence from the opposite wing.

def flank (b : Bool) : Set (V 4) :=
  {z | 0 < sign b * z 0} ∪ {z | |z 0| < rad (sp z)}

lemma open_flank (b) : IsOpen (flank b) :=
  (isOpen_lt continuous_const (continuous_const.mul (continuous_apply _))).union
    (isOpen_lt (continuous_apply _).abs (continuous_rad.comp continuous_sp))

lemma chart_cd (h : P.Good) (b) : ContDiff ℝ ∞ (chart P b) := by
  cases b
  · exact h.cd_minusChart
  · exact h.cd_plusChart

lemma chart_det (h : P.Good) (b z) : (jacmat (chart P b) z).det ≠ 0 := by
  cases b
  · exact h.det_minus z
  · exact h.det_plus z

lemma chart_plate (h : P.Good) (b) (hy : rad y ≤ 5 * P.B) :
    chart P b (tx 0 y) ∈ plate P ∩ flank b := by
  let z := chart P b (tx 0 y)
  have sp' : sp z = y := by cases b <;> simp [z, chart, P.minus_bottom, P.plus_bottom]
  have hz : z ∈ P.slab := by
    cases b <;> simp [z, chart, P.minus_bottom, P.plus_bottom, Pattern.slab, h.minus_le_plus]
  have hu : rad z ≤ 6 * P.B := (h.slab_rad hz).trans (by rw [sp']; linarith only [hy])
  rcases le_or_gt (rad y) P.B with ha | ha
  · have ht : 0.75 * P.u ≤ sign b * z 0 := by
      cases b <;>
        simp [z, chart, sign, P.minus_bottom, P.plus_bottom,
          h.minus_inner ha, h.plus_inner ha, Pattern.Q] <;>
        linarith only [(abs_lt.mp h.small).1, (abs_lt.mp h.small).2]
    have hlo : sign b * z 0 ≤ |z 0| := by
      cases b <;> simp [sign, neg_le_abs, le_abs_self]
    refine ⟨⟨hz, ht.trans (hlo.trans ((norm_le_pi_norm z 0).trans (norm_le_rad z))), hu⟩,
      Or.inl (lt_of_lt_of_le ?_ ht)⟩
    exact mul_pos (by norm_num) h.pos
  rw [← sp'] at ha
  exact ⟨⟨hz, le_trans ((plate_low h).trans ha).le (rad_sp_le z), hu⟩,
    Or.inr ((h.abs_le hz).trans_lt ha)⟩

variable {k : ℕ∞ω} {S : Set (V 4)} {b : Bool}

def lip (P : Pattern) (S : Set (V 4)) (b : Bool) : Set (V 4) :=
  (chart P b) ⁻¹' (S ∩ flank b)

lemma succ_le (hk : k ≤ ∞) : k + 1 ≤ ∞ := by
  calc
    _ ≤ ∞ + 1 := add_le_add hk le_rfl
    _ = _ := by simp

lemma MetricOn.metric (hm : MetricOn k g S) (ho : IsOpen S) (hz : z ∈ S) :
    IsMetricAt k g z :=
  ⟨hm.smooth _ hz, (ho.eventually_mem hz).mono fun _ hx => (hm.sliced _ hx).isSymm,
    (hm.sliced _ hz).det_ne⟩

lemma seam_law [CurvatureAPI] (h : P.Good) (hm : MetricOn k g S)
    (ho : IsOpen S) (hu : ∀ z ∈ S, Up P g z) (hk : 2 ≤ k) (hk' : k ≤ ∞) :
    MetricOn k (seam P b g) (lip P S b) where
  sliced z hz := by
    have u := hu _ hz.1
    cases b
    · exact (h.cone_minus (hm.sliced _ hz.1) u.2).1
    · exact (h.cone_plus (hm.sliced _ hz.1) u.1).1
  smooth z hz := by
    rw [seam_chart]
    exact contDiffAt_pullback (hm.smooth _ hz.1)
      ((chart_cd h _).of_le (succ_le hk')).contDiffAt
  ricci z hz := by
    rw [seam_chart, ((hm.metric ho hz.1).of_le hk).ricci_pullback
      ((chart_cd h _).of_le (by decide)).contDiffAt (chart_det h _ _),
      pullback, hm.ricci _ hz.1, zero_pull]

lemma seam_tends (h : P.Good) {ι : Type} {l : Filter ι} {v : ι → Metric4}
    (hv : TendsCAt k l v g (chart P b z)) (hk : k ≤ ∞) :
    TendsCAt k l (fun i => seam P b (v i)) (seam P b g) z := by
  simp only [seam_chart]
  have cf := (chart_cd h b).contDiffAt (x := z)
  have u := (cf.of_le hk).tendsCAt.andThen hv
  exact (u.prodMk (cf.jacmat (succ_le hk)).tendsCAt).post (contDiffAt_fst.pull contDiffAt_snd)

lemma core_metric (h : P.Good) {Y : Type} [TopologicalSpace Y] {s : Raw Y}
    (hs : s.Ready (10 * P.B)) (hout : S ⊆ shell P) (x : Y) :
    MetricOn ∞ (s.g x) S := by
  have ok {z} (hz : z ∈ S) := shell_ok h (hout hz)
  exact ⟨fun _ hz => hs.sliced x _ (ok hz).1 (.inl (ok hz).2),
    fun _ hz => hs.smooth x _ (ok hz).1 (.inl (ok hz).2),
    fun _ hz => hs.ricci x _ (ok hz).1 (.inl (ok hz).2)⟩

lemma family_lip [CurvatureAPI] (h : P.Good) {Y : Type} [TopologicalSpace Y] {s : Raw Y}
    (hs : s.Ready (10 * P.B)) (ho : IsOpen S) (hout : S ⊆ shell P)
    (hu : ∀ x z, z ∈ S → Up P (s.g x) z) :
    Lip s P b (lip P S b) := by
  have ok {z} (hz : z ∈ S) := shell_ok h (hout hz)
  refine ⟨fun x => seam_law h (core_metric h hs hout x) ho (hu x) (by decide) le_rfl,
    fun _ _ hz => seam_tends h (hs.tends _ _ (ok hz.1).1 (ok hz.1).2) le_rfl,
    fun p q e z hz => ?_⟩
  rw [seam_chart, seam_chart, pullback, pullback]
  rcases hz.2 with side | broad
  · rw [hs.wing p q b e _ (ok hz.1).1 side]
  · rw [hs.broad p q _ (ok hz.1).1 broad]

def Upright {Y : Type} (P : Pattern) (s : Raw Y) : Prop :=
  ∀ x z, rad (sp z) ≤ 3 * P.B → z ∈ P.slab → (z ≠ 0 ∨ x ∈ s.regular) →
    P.UprightAt (s.g x z) z

structure Lips (g : Metric4) (P : Pattern) (r : ∀ n, Raw (X n))
    (U : Bool → Set (V 4)) : Prop where
  isOpen (b : Bool) : IsOpen (U b)
  bottom (b : Bool) (y : V 3) : rad y ≤ 5 * P.B → tx 0 y ∈ U b
  old (b : Bool) : MetricOn (100 : ℕ) (seam P b g) (U b)
  family : ∀ᶠ n in atTop, ∀ b, Lip (r n) P b (U b)
  conv (b : Bool) : TendsCOn (100 : ℕ) (tail X)
    (fun i => seam P b (sampled r i)) (seam P b g) (U b)
  upright : ∀ᶠ n in atTop, Upright P (r n)

lemma low : ((100 : ℕ) : ℕ∞ω) ≤ order := by exact_mod_cast (by decide : 100 ≤ order)

lemma Start.lips [CurvatureAPI] (h : Start g P d r) : ∃ U, Lips g P r U := by
  obtain ⟨S, ho, hin, hout, old, later⟩ := h.zone
  rw [tail_iff] at later
  have hp := h.leg.good
  have ok {z} (hz : z ∈ S) := (shell_ok hp (hout hz)).2
  have metric : MetricOn (100 : ℕ) g S :=
    ⟨fun _ hz => h.anchor.sliced _ (ok hz),
      fun _ hz => (h.anchor.smooth _ (ok hz)).of_le low,
      fun _ hz => h.anchor.ricci _ (ok hz)⟩
  refine ⟨lip P S, fun _ => (ho.inter (open_flank _)).preimage (chart_cd hp _).continuous,
    fun _ _ hy => ⟨hin (chart_plate hp _ hy).1, (chart_plate hp _ hy).2⟩,
    fun _ => seam_law hp metric ho old (by decide) (by decide),
    later.mono (fun _ hn _ => family_lip hp (h.ready _) ho hout hn),
    fun _ _ hz => seam_tends hp ((h.tends _ (hout hz.1)).of_le low) (by decide),
    later.mono fun _ hn x _ => on_slab hp (h.ready _) x (fun _ hz => hn x _ (hin hz))⟩

/-! ## Disk data -/

def diskData (P : Pattern) (b : Bool) (g : Metric4) : Data :=
  sliceData (seam P b g) 0

lemma outer_lt (h : P.Good) (hy : 2.5 * P.B ≤ rad y) : 2 * P.B < rad y :=
  lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num) h.B_pos) hy

/- As in `Attach.Door.Seam.overlap`, but all hypotheses here are local. -/

lemma horizontal [SecondAPI] (h : P.Good) (hy : 2.5 * P.B ≤ rad y)
    (hm : IsMetricAt 1 g (tx P.ℓ y)) (hs : Sliced (g (tx P.ℓ y))) :
    (diskData P false g).flipK y = sliceData g P.ℓ y ∧
      diskData P true g y = sliceData g P.ℓ y := by
  have ho := outer_lt h hy
  have ev := continuous_rad.continuousAt.eventually (lt_mem_nhds ho)
  constructor
  · have he : P.minusChart ∘ tx 0 =ᶠ[𝓝 y] tx P.ℓ ∘ id := ev.mono fun _ hz => by
      rw [Function.comp_apply, P.minus_bottom, h.minus_outer hz.le]; rfl
    have eq := sliceData_pullback_neg hm hs
      (h.cd_minusChart.of_le (by decide)).contDiffAt he (h.det_minus _)
      (by rw [h.minus_time_entry]; norm_num)
    rw [Data.pullback_id] at eq
    simpa only [Data.flipK_flipK] using! Data.flipK_congr eq
  · have he : P.plusChart ∘ tx 0 =ᶠ[𝓝 y] tx P.ℓ ∘ id := ev.mono fun _ hz => by
      rw [Function.comp_apply, P.plus_bottom, h.plus_outer hz.le]; rfl
    simpa only [Data.pullback_id] using!
      sliceData_pullback' hm hs
        (h.cd_plusChart.of_le (by decide)).contDiffAt he (h.det_plus _)
        (by rw [h.plus_time_entry]; norm_num)

abbrev disks {Y : Type} (P : Pattern) (s : Raw Y) (b : Bool) (x : Y) :=
  diskData P b (s.g x)

abbrev inputs (P : Pattern) {Y : ℕ → Type} (s : ∀ n, Raw (Y n)) (b : Bool)
    (i : Sigma Y) : Data := diskData P b (sampled s i)

section disk
variable {Y : Type} [TopologicalSpace Y] {s : Raw Y}

structure Plates (P : Pattern) (s : Raw Y) : Prop where
  upright : Upright P s
  vac : ∀ b x y, rad y ≤ 5 * P.B → (disks P s b x).VacAt y
  tends : ∀ b x y, rad y ≤ 5 * P.B →
    TendsCAt ∞ (𝓝 x) (disks P s b) (disks P s b x) y
  pair : ∀ (b : Bool) (p q : Pair), p b = q b → ∀ y, rad y ≤ 5 * P.B →
    disks P s b (s.label p) y = disks P s b (s.label q) y
  join : ∀ x y, 2.5 * P.B ≤ rad y → rad y ≤ 5 * P.B →
    disks P s true x y = (disks P s false x).flipK y

-- Both wings agree here (up to flip); cross the two labels
-- to deduce exterior independence.

lemma Plates.common (hp : Plates P s) (p q : Pair)
    (lo : 2.5 * P.B ≤ rad y) (hi : rad y ≤ 5 * P.B) :
    disks P s true (s.label p) y = disks P s true (s.label q) y := by
  let r : Pair := fun b => if b then p b else q b
  rw [hp.pair true p r rfl y hi, hp.join _ _ lo hi, hp.join _ _ lo hi]
  exact Data.flipK_congr (hp.pair false r q rfl y hi)

lemma disks_join [SecondAPI] (h : P.Good) (hs : s.Ready (10 * P.B)) (x : Y)
    (lo : 2.5 * P.B ≤ rad y) (hi : rad y ≤ 5 * P.B) :
    disks P s true x y = (disks P s false x).flipK y := by
  have hz : tx P.ℓ y ∈ shell P := by
    rw [← h.plus_outer (outer_lt h lo).le, ← P.plus_bottom]
    exact plate_sub h (chart_plate h true hi).1
  have m := core_metric h hs (Subset.refl _) x
  have e := horizontal h lo ((m.metric open_shell hz).of_le (by decide)) (m.sliced _ hz)
  exact e.2.trans e.1.symm

end disk

variable {U : Bool → Set (V 4)}

lemma Lips.plates [SecondAPI] (l : Lips g P r U) (h : Start g P d r) :
    ∀ᶠ n in atTop, Plates P (r n) := by
  filter_upwards [l.family, l.upright] with n hf hu
  refine ⟨hu, ?_, ?_, ?_, fun x _ => disks_join h.leg.good (h.ready n) x⟩
  · intro b x y hy
    have m := (hf b).metric x
    have hb := l.bottom b y hy
    exact vacAt_sliceData ((m.metric (l.isOpen b) hb).of_le (by decide))
      (m.sliced _ hb) (m.ricci _ hb)
  · intro b x y hy
    have hb := l.bottom b y hy
    exact (((hf b).tends x _ hb).of_le (succ_le le_rfl)).sliceData tendsto_const_nhds
      (((hf b).metric x).sliced _ hb)
  · intro b p q e y hy
    exact sliceData_congr (((l.isOpen b).eventually_mem (l.bottom b y hy)).mono
      fun _ hz => (hf b).pair p q e hz)

lemma Lips.tends (l : Lips g P r U) (h : Start g P d r)
    (b) (y : V 3) (hy : rad y ≤ 5 * P.B) :
    TendsCAt (90 : ℕ) (tail X) (inputs P r b) (wing d b) y := by
  have hb := l.bottom b y hy
  have ht := l.conv b _ hb
  refine ((ht.of_le ?_).sliceData tendsto_const_nhds ((l.old b).sliced _ hb)).congr
    (Eventually.of_forall fun _ => rfl) (h.leg.seam b y ?_).symm
  · decide
  · rw [Pattern.D]
    linarith only [hy, h.leg.good.B_pos]

/-! ## Limit data on the plus plane -/

lemma static_plus (leg : TwinLeg order g P d) :
    d.plus.StaticEnd d.m (d.R / 2) := by
  intro y hy
  have hlo : 0.7 * P.D ≤ rad y := by
    linarith only [leg.room, hy, leg.good.D_pos]
  rw [leg.join _ hlo]
  simp only [Data.flipK, Data.h, Data.k, leg.static _ hy, Data.schwarzschild, neg_zero]

section
variable [SecondAPI] [Static.API]

lemma static_tail (leg : TwinLeg order g P d) (hy : d.R / 2 < rad y) :
    ContDiffAt ℝ ∞ d.plus y ∧ d.plus.VacAt y := by
  obtain ⟨_, _, _, l, _⟩ := leg.past true
  have facts {y} (hy : d.R / 2 < rad y) : Static.IsoFacts d.m (tx 0 y) :=
    Static.API.isoFacts (by
      rw [sp_tx, abs_of_pos leg.mass]
      linarith only [hy, l.radius, leg.mass])
  have he : d.plus =ᶠ[𝓝 y] sliceData (Static.iso d.m) 0 := by
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hy)] with x hx
    rw [static_plus leg x hx.le]
    simpa only [tx_zero, sp_tx] using (facts hx).sliceData.symm
  have f := facts hy
  exact ⟨(contDiffAt_sliceData (f.metric.of_le (succ_le le_rfl)) f.sliced).congr_of_eventuallyEq he,
    (vacAt_sliceData (f.metric.of_le (by decide)) f.sliced f.ricci).congr he⟩

lemma old_plus (leg : TwinLeg order g P d) (y : V 3) :
    ContDiffAt ℝ (90 : ℕ) d.plus y ∧ d.plus.VacAt y := by
  -- As in Attach.Door.Weak.minus_info
  obtain ⟨c, K, v, l, _⟩ := leg.past true
  have pos := l.toLeg.radius_pos
  rcases le_or_gt (rad y) d.R with hy | hy
  · have hm : tx 0 y ∈ K := l.bottom.mpr (by linarith only [pos, hy])
    have he := l.inner hm hy
    apply (Attach.Door.Law.cap ((l.vacuum hm).self_of_nhds)
      (by rw [he.self_of_nhds.1]; exact one_ne_zero)).transfer (by decide) (by decide)
    exact he.mono fun _ hz => hz.2.symm
  · obtain ⟨cd, hv⟩ := static_tail leg ((half_lt_self pos).trans hy)
    exact ⟨cd.of_le (by decide), hv⟩

end

/-! ## Witness -/

open Constraint Constraint.Repair

lemma zoom_congr {w w' : Data} {c : ℝ} (he : w (c • y) = w' (c • y)) :
    w.zoom c y = w'.zoom c y :=
  congrArg (fun d => (d.1, c • d.2)) he

lemma zoom_inv (w : Data) {c : ℝ} (hc : 0 < c) : (w.zoom c).zoom c⁻¹ = w := by
  change dilatePair c⁻¹ (dilatePair c w) = w
  rw [← dilate_mul, inv_mul_cancel₀ hc.ne', dilate_one]

lemma clear_zoom {w : Data} {a b c : ℝ} (hw : Clear a b w) (hc : 0 < c) :
    Clear (a / c) (b / c) (w.zoom c) := by
  obtain ⟨U, ⟨x, hx⟩, ho, hs, hk⟩ := hw
  let V' := (c • ·) ⁻¹' U
  refine ⟨V', ⟨c⁻¹ • x, ?_⟩, ho.preimage (continuous_const_smul _), ?_, ?_⟩
  · exact show c • (c⁻¹ • x) ∈ U by rwa [smul_inv_smul₀ hc.ne']
  · intro y hy
    have h : rad (c • y) ∈ Ioo a b := hs hy
    rw [rad_smul, abs_of_pos hc, mul_comm] at h
    exact ⟨(div_lt_iff₀ hc).mpr h.1, (lt_div_iff₀ hc).mpr h.2⟩
  intro z hz y hy
  have he : (c⁻¹ • ·) ⁻¹' V' = U := Set.ext fun _ => by
    simp only [V', mem_preimage, smul_inv_smul₀ hc.ne']
  have h := hz.dilate (inv_ne_zero hc.ne')
  rw [mul_zero, he, show dilatePair c⁻¹ (w.zoom c) = w from zoom_inv w hc] at h
  have h0 : z (c⁻¹ • c • y) = 0 := hk _ h hy
  rwa [inv_smul_smul₀ hc.ne'] at h0

lemma clear_of_zoom {w : Data} {a b c : ℝ} (hc : 0 < c)
    (hw : Clear (a / c) (b / c) (w.zoom c)) : Clear a b w := by
  have h := clear_zoom hw (inv_pos.mpr hc)
  rwa [zoom_inv w hc, div_inv_eq_mul, div_inv_eq_mul,
    div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ hc.ne'] at h

lemma witness_ball {x : V 3} (hx : rad x = 0.125) (hy : y ∈ Metric.ball x 0.001) :
    rad y ∈ Ioo 0.12 0.13 := by
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hr := (abs_rad_sub_rad_le y x).trans (rad_le _)
  have hs : Real.sqrt (↑(3 : ℕ)) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have h := abs_le.mp (hr.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
  constructor <;> linarith only [hx, hy, h.1, h.2]

-- In the scaled coordinates the witness test `WBall` applies in
-- a whole spacetime ball off the origin.

lemma anchor_witness [KID_API] (h : Anchor g) {x : V 3} (hx : rad x = 0.125)
    {c q : ℝ} (hc : 0 < c) (hq : |q| ≤ 0.001) :
    ∀ z, AdjKernel 0 (sliceData (fun p => g (c • p)) q) z (Metric.ball x 0.001) →
      EqOn z 0 (Metric.ball x 0.001) := by
  have nz (p) (hp : p ∈ Metric.ball (tx q x) 0.001) : c • p ≠ 0 := by
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have hd := (norm_sp_le _).trans_lt hp
    rw [sp_sub, sp_tx, ← dist_eq_norm] at hd
    refine smul_ne_zero hc.ne' fun he => ?_
    have hrad := (witness_ball hx hd).1
    norm_num [he] at hrad
  have m : MetricOn 40 (fun p => g (c • p)) (Metric.ball (tx q x) 0.001) := by
    refine ⟨fun p hp => h.sliced _ (nz p hp),
      fun p hp => ((h.smooth _ (nz p hp)).of_le (by decide)).comp p
        (contDiffAt_id.const_smul c), ?_⟩
    intro p hp
    rw [ricci_comp_smul, h.ricci _ (nz p hp), smul_zero]
  exact KID_API.witness_of_wBall ⟨by norm_num, by norm_num⟩
    (fun _ => m.metric Metric.isOpen_ball) m.sliced
    (fun p hp => (m.ricci p hp).trans (zero_smul ..).symm)
    (h.rim c q x hc hq hx)

lemma anchor_overlap [SecondAPI] (h : Anchor g) (leg : TwinLeg order g P d)
    (lo : 2.5 * P.B ≤ rad y) (hi : rad y ≤ 6 * P.B) :
    d.plus y = sliceData g P.ℓ y := by
  have m : MetricOn order g {0}ᶜ := ⟨h.sliced, h.smooth, h.ricci⟩
  have nz : tx P.ℓ y ≠ 0 := by
    rw [← leg.good.plus_outer (outer_lt leg.good lo).le]
    exact leg.good.plus_ne y
  have hm := m.metric isClosed_singleton.isOpen_compl (show tx P.ℓ y ∈ {0}ᶜ from nz)
  exact (leg.seam true y (by rw [Pattern.D]; linarith only [hi])).eq_of_nhds.trans
    (horizontal leg.good lo (hm.of_le (by decide)) (h.sliced _ nz)).2

-- Place this clear ball on the horizontal slice at spatial radius 5 B.
-- The spatial data there are also plus-leg data.

lemma anchor_clear [SecondAPI] [KID_API] (h : Anchor g) (leg : TwinLeg order g P d) :
    Clear (4.5 * P.B) (0.7 * d.R) d.plus := by
  let c := 40 * P.B
  have hp := leg.good
  have hc : 0 < c := mul_pos (by norm_num) hp.B_pos
  obtain ⟨x, hx⟩ : ∃ x : V 3, rad x = 0.125 :=
    ⟨(0.125 : ℝ) • angle 0, by rw [rad_smul, rad_angle]; norm_num⟩
  have room := leg.room
  rw [Pattern.D] at room
  have band y (hy : y ∈ Metric.ball x 0.001) :
      rad y * c ∈ Ioo (4.5 * P.B) (6 * P.B) := by
    have hb := witness_ball hx hy
    constructor
    · exact lt_trans (by unfold c; linarith only [hp.B_pos])
        (mul_lt_mul_of_pos_right hb.1 hc)
    · exact lt_trans (mul_lt_mul_of_pos_right hb.2 hc)
        (by unfold c; linarith only [hp.B_pos])
  refine clear_of_zoom hc ⟨Metric.ball x 0.001, ⟨x, Metric.mem_ball_self (by norm_num)⟩,
    Metric.isOpen_ball,
    fun y hy => ⟨(div_lt_iff₀ hc).mpr (band y hy).1, (lt_div_iff₀ hc).mpr
      ((band y hy).2.trans (by linarith only [room, hp.B_pos]))⟩, ?_⟩
  have hq : |P.ℓ / c| ≤ 0.001 := by
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    unfold c
    linarith only [hp.large, hp.small, hp.pos]
  intro z hz
  refine anchor_witness h hx hc hq z (hz.congr Metric.isOpen_ball ?_)
  rw [sliceData_comp_smul, mul_div_cancel₀ _ hc.ne']
  intro y hy
  have hb := band y hy
  rw [mul_comm (rad y), ← abs_of_pos hc, ← rad_smul] at hb
  have hlo : 2.5 * P.B < 4.5 * P.B := mul_lt_mul_of_pos_right (by norm_num) hp.B_pos
  exact zoom_congr (anchor_overlap h leg (hlo.trans hb.1).le hb.2.le)

end Seams

open Constraint Constraint.Repair PDE

/-! ## Exterior extension

Abstract the gluing problem on a single wing. The base data `w` are
vacuum everywhere but need not be smooth. We have new vacuum disk data
`v` through radius `s`. Radii in order:

* `[e,c]` : dummy layer, where we set up the raw input for the
  constraint solver without using `v` on the central disk.
* `[c,a]` : vacuum overlap, raw input equals `v`.
* `[a,b]` : repair region (adjoint witness here for `w`); raw input
  transitions over `[a,s]` from `v` to a smooth approximant to `w`.
* `t` between `s` and `b`: beyond this `w` is smooth and the
  approximant can itself transition to `w`.

We build the exterior extension, valid from `c` outwards, matching
`v` through the overlap (except we needn't match at `a`). The only
dependence on `v` is via `[e,s]`.
-/

section Extension

variable {X : ℕ → Type}

abbrev row (v : Sigma X → Data) (n) (x : X n) := v ⟨n, x⟩

def Congr (e s : ℝ) (v z : Sigma X → Data) : Prop :=
  ∀ n (x y : X n), EqOn (row v n x) (row v n y) (ring e s) → row z n x = row z n y

variable [∀ n, TopologicalSpace (X n)]

def Families (U : Set (V 3)) (v : Sigma X → Data) : Prop :=
  ∀ᶠ n in atTop, ∀ x, TendsCOn ∞ (𝓝 x) (row v n) (row v n x) U

structure Radii (e c a s t b : ℝ) : Prop where
  pos : 0 < e
  ec : e < c
  ca : c < a
  range : a < s
  st : s < t
  tb : t < b

structure Task (e c a s t b : ℝ) (w : Data) (v : Sigma X → Data) : Prop
    extends Radii e c a s t b where
  cd : ContDiff ℝ (90 : ℕ) w
  vac : ∀ y, w.VacAt y
  smooth : ∀ y, t < rad y → ContDiffAt ℝ ∞ w y
  clear : Clear a b w
  tends : TendsCOn (88 : ℕ) (tail X) v w (disk s)
  families : Families (disk s) v
  disks : ∀ᶠ i in tail X, ∀ y ∈ disk s, (v i).VacAt y

structure Outer (c a b : ℝ) (w v z : Data) : Prop where
  vac : ∀ y, c ≤ rad y → z.VacAt y
  overlap : ∀ y, c ≤ rad y → rad y < a → z y = v y
  end_eq : ∀ y, b < rad y → z y = w y

structure Extension (e c a s b : ℝ) (w : Data) (v z : Sigma X → Data) : Prop where
  tends : TendsCOn (80 : ℕ) (tail X) z w univ
  families : Families univ z
  congr : Congr e s v z
  outer : ∀ᶠ i in tail X, Outer c a b w (v i) (z i)

variable {e c a s t b r : ℝ} {w : Data} {v : Sigma X → Data}

/-! ### The trial family -/

structure Trial (e c a s b : ℝ) (w : Data) (v u : Sigma X → Data) : Prop where
  tends : TendsCOn (88 : ℕ) (tail X) u w univ
  families : Families univ u
  congr : Congr e s v u
  overlap : ∀ i y, c ≤ rad y → rad y ≤ a → u i =ᶠ[𝓝 y] v i
  end_eq : ∀ i y, b ≤ rad y → u i =ᶠ[𝓝 y] w
  symm : ∀ᶠ i in tail X, IsSymm (u i)

variable {ι : Type} {l : Filter ι} {k m : ℕ∞ω} {χ : V 3 → ℝ}

lemma blend_tends (h : DiskCutoff a b χ) (hk : k ≤ ∞)
    {u v : ι → Data} {u₀ v₀}
    (hu : TendsCOn k l u u₀ (disk b)) (hv : TendsCOn k l v v₀ univ) :
    TendsCOn k l (fun i => blend χ (u i) (v i)) (blend χ u₀ v₀) univ := by
  intro x hx
  rcases le_total (rad x) b with hb | hb
  · exact (hv x hx).add ((h.cd.of_le hk).contDiffAt.tendsCAt.smul
      ((hu x hb).sub (hv x hx)))
  exact (hv x hx).congr
    ((tendsto_snd.eventually (h.zero x hb)).mono (fun _ hy => (blend_zero hy _ _).symm))
    ((h.zero x hb).mono (fun _ hy => (blend_zero hy _ _).symm))

lemma blend_same (h : DiskCutoff a b χ) (hk : k ≤ ∞) {u v : ι → Data}
    (hu : TendsCOn k l u w (disk b)) (hv : TendsCOn k l v w univ) :
    TendsCOn k l (fun i => blend χ (u i) (v i)) w univ := by
  simpa only [blend, sub_self, smul_zero, add_zero] using blend_tends h hk hu hv

-- Smooth approximation to w that is w beyond b.

lemma Task.base (T : Task e c a s t b w v) (L : Layout a b r) :
    ∃ f : ℕ → Data, (∀ n, IsSymm (f n)) ∧ (∀ n, ContDiff ℝ ∞ (f n)) ∧
      TendsCOn (88 : ℕ) atTop f w univ ∧
      ∀ n y, b ≤ rad y → f n =ᶠ[𝓝 y] w := by
  have sym := (valid_iff.mpr (fun y => (T.vac y).toValidAt)).1
  obtain ⟨f, fs, fc, ft⟩ := approx (k := 88) L T.cd sym
  obtain ⟨χ, h⟩ := exists_diskCutoff T.tb
  refine ⟨fun n => blend χ (f n) w,
    fun n => blend_symm h (fun _ _ => fs n _) sym,
    fun n => blend_smooth h (fun _ _ => (fc n).contDiffAt) T.smooth T.tb,
    blend_same h (by decide) ft
      (fun _ _ => (T.cd.of_le (by decide)).contDiffAt.tendsCAt),
    fun n y hy => (h.zero y hy).mono (fun _ he => blend_zero he _ _)⟩

lemma blend_congr {u u' v v' : Data} {z : V 3} (hu : u z = u' z) (hv : v z = v' z) :
    blend χ u v z = blend χ u' v' z := by
  simp only [blend, Pi.add_apply, Pi.sub_apply, Pi.smul_apply', hu, hv]

lemma Task.trial (T : Task e c a s t b w v) (L : Layout a b r) :
    ∃ u, Trial e c a s b w v u := by
  obtain ⟨f, fs, fc, ft, fe⟩ := T.base L
  obtain ⟨α, hα⟩ := exists_diskCutoff T.ec
  obtain ⟨β, hβ⟩ := exists_diskCutoff T.range
  have ht : Tendsto Sigma.fst (tail X) atTop := tendsto_comap
  -- Crossing [e, c] we go from f to v; crossing [a, s] from v to f.
  refine ⟨fun i => blend α (f i.1) (blend β (v i) (f i.1)),
    blend_same hα (by decide) ((ft.reindex ht).mono (subset_univ _))
      (blend_same hβ (by decide) T.tends (ft.reindex ht)), ?_, ?_, ?_, ?_, ?_⟩
  · refine T.families.mono fun n hn x =>
      blend_tends hα le_rfl (fun _ _ => (fc n).contDiffAt.tendsCAt)
        (blend_tends hβ le_rfl (hn x) (fun _ _ => (fc n).contDiffAt.tendsCAt))
  · intro n x y he
    funext z
    simp only [row]
    rcases le_total (rad z) e with lo | lo
    · simp only [blend_one ((hα.one z lo).self_of_nhds)]
    apply blend_congr rfl
    rcases le_total s (rad z) with hi | hi
    · simp only [blend_zero ((hβ.zero z hi).self_of_nhds)]
    exact blend_congr (he ⟨lo, hi⟩) rfl
  · intro i y lo hi
    filter_upwards [hα.zero y lo, hβ.one y hi] with z h g
    rw [blend_zero h, blend_one g]
  · intro i y hy
    have hi := (T.st.trans T.tb).le.trans hy
    filter_upwards [hα.zero y ((T.ca.trans T.range).le.trans hi), hβ.zero y hi, fe i.1 y hy]
      with z h g hz
    rw [blend_zero h, blend_zero g, hz]
  · exact T.disks.mono fun i hi => blend_symm hα (fun _ _ => fs i.1 _)
      (blend_symm hβ (fun _ hx => ⟨(hi _ hx).pos.1, (hi _ hx).symm⟩) (fs i.1))

lemma Trial.valid {u} (U : Trial e c a s b w v u) (T : Task e c a s t b w v) :
    ∀ᶠ i in tail X, ∀ y, (u i).ValidAt y := by
  have inner : ∀ᶠ i in tail X, ∀ y ∈ disk b, (u i).ValidAt y := by
    refine (compact_disk b).eventually_all fun y _ => ?_
    have h := (U.tends y trivial).fst.tendsto.eventually (T.vac y).pos.eventually_symm
    filter_upwards [h, tendsto_fst.eventually U.symm] with z hp hs
    exact ⟨hp (hs _).1, (hs _).2⟩
  refine inner.mono fun i hi y => ?_
  rcases le_total (rad y) b with hy | hy
  · exact hi y hy
  exact (T.vac y).toValidAt.congr (U.end_eq i y hy).self_of_nhds

/-! ### The source and the correction -/

-- Turn on the source in [c, a], where the residual is zero anyway.
-- `Fit` ensures source support and thus exact vacuum after correction.

def src (χ : V 3 → ℝ) (u : Data) : Source :=
  (χ - (fun _ => 1)) • Res 0 u

lemma src_tends (h : DiskCutoff c a χ) (hk : k ≤ ∞)
    {u : ι → Data} {y : Data} (hu : TendsCOn m l u y univ) (hm : k + 2 ≤ m)
    (hy : ∀ x, y.ValidAt x) :
    TendsCOn k l (fun i => src χ (u i)) (src χ y) univ := by
  intro x hx
  exact (((h.cd.of_le hk).sub contDiff_const).contDiffAt.tendsCAt).smul
    ((hu x hx).constraintResidual hm
      ((Matrix.isUnit_iff_isUnit_det _).mp (hy x).pos.isUnit).ne_zero 0)

/-- Properties for a single input. -/
structure Fit (c a b : ℝ) (w v u : Data) : Prop where
  valid : ∀ y, u.ValidAt y
  overlap : ∀ y, c ≤ rad y → rad y ≤ a → u y = v y ∧ u.VacAt y
  end_eq : ∀ y, b ≤ rad y → u y = w y ∧ u.VacAt y

lemma Trial.fit [SecondAPI] {u} (U : Trial e c a s b w v u) (T : Task e c a s t b w v) :
    ∀ᶠ i in tail X, Fit c a b w (v i) (u i) := by
  filter_upwards [T.disks, U.valid T] with i hi hv
  exact ⟨hv,
    fun y lo hi' =>
      let h := U.overlap i y lo hi'
      ⟨h.self_of_nhds, (hi y (hi'.trans T.range.le)).congr h⟩,
    fun y hy =>
      let h := U.end_eq i y hy
      ⟨h.self_of_nhds, (T.vac y).congr h⟩⟩

lemma Fit.support {d u} (H : Fit c a b w d u) (h : DiskCutoff c a χ) :
    Function.support (src χ u) ⊆ ring a b := by
  intro y hy
  change (χ y - 1) • Res 0 u y ≠ 0 at hy
  have hv (g : u.VacAt y) : False := hy (by rw [res_zero_of g, smul_zero])
  rcases le_total (rad y) c with lo | lo
  · exact (hy (by rw [(h.one y lo).self_of_nhds, sub_self, zero_smul])).elim
  exact ⟨le_of_not_gt fun hi => hv (H.overlap y lo hi.le).2,
    le_of_not_gt fun hi => hv (H.end_eq y hi.le).2⟩

lemma Fit.outer {d u f R} (H : Fit c a b w d u) (h : DiskCutoff c a χ)
    (L : Layout a b r) (hf : Corrects a b r u (src χ u) f R) :
    Outer c a b w d (u + f) := by
  have off {y} (hy : y ∉ ring a b) : (u + f) y = u y :=
    add_eq_left.mpr (germ_zero closed_ring hf.support hy).self_of_nhds
  refine ⟨?_,
    fun y lo hi => (off (fun h => hi.not_ge h.1)).trans (H.overlap y lo hi.le).1,
    fun y hi => (off (fun h => hi.not_ge h.2)).trans (H.end_eq y hi.le).1⟩
  intro y lo
  have hv : (u + f).ValidAt y := by
    by_cases hy : y ∈ ring a b
    · exact hf.valid y (L.sub hy)
    exact (H.valid y).congr (off hy)
  rw [← res_zero_iff hv, hf.res]
  change Res 0 u y + (χ y - 1) • Res 0 u y = 0
  rcases le_total (rad y) a with hi | hi
  · rw [res_zero_of (H.overlap y lo hi).2, smul_zero, add_zero]
  · rw [(h.zero y hi).self_of_nhds, zero_sub, neg_one_smul, add_neg_cancel]

lemma solver_families {δ R F} (S : Solver a b r w δ R F) (h : DiskCutoff c a χ)
    {u : Sigma X → Data} (hu : Families univ u)
    (hv : ∀ᶠ i in tail X, ∀ y, (u i).ValidAt y)
    (hi : ∀ᶠ i in tail X, Ready a b r w δ (u i) (src χ (u i))) :
    Families univ (fun i => u i + F (u i) (src χ (u i))) := by
  unfold Families
  filter_upwards [hu, tail_iff.mp hv, tail_iff.mp hi] with n ht hv hr
  intro x y hy
  have hs := src_tends h le_rfl (ht x) (by decide) (hv x)
  have low (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  exact (ht x y hy).add (TendsCAt.infty fun k => S.tends (hr x) (.of_forall hr)
    (((ht x).mono (subset_univ _)).of_le (low _))
    ((hs.mono (subset_univ _)).of_le (low _)) y hy)

-- Solve the task, assuming already scaled to fit the repair disk.

lemma Task.normalized [API] [Adj.API] [SecondAPI] (T : Task e c a s t b w v)
    (L : Layout a b r) :
    ∃ z, Extension e c a s b w v z := by
  obtain ⟨u, U⟩ := T.trial L
  obtain ⟨χ, h⟩ := exists_diskCutoff T.ca
  have fit := U.fit T
  have hv := fun y => (T.vac y).toValidAt
  have patch : Patch a b r w := ⟨fun y _ => hv y,
    fun _ _ => (T.cd.of_le (by decide)).contDiffAt, T.clear⟩
  obtain ⟨δ, R, F, S⟩ := solve L patch
  let f i := src χ (u i)
  have hf : TendsCOn (86 : ℕ) (tail X) f 0 (disk r) := by
    have hz : src χ w = 0 := funext fun y => by
      change (χ y - 1) • Res 0 w y = 0
      rw [res_zero_of (T.vac y), smul_zero]
    rw [← hz]
    exact (src_tends h (by decide) U.tends (by decide) hv).mono (subset_univ _)
  have hu := U.tends.mono (subset_univ (disk r))
  have hi : ∀ᶠ i in tail X, Ready a b r w δ (u i) (f i) := by
    filter_upwards [fit, hu.shrinks_cBall_sub (k := 8) (by decide) (compact_disk r) δ S.pos,
      hf.shrinks_cBall (k := 6) (by decide) (compact_disk r) δ S.pos] with i H du df
    exact ⟨fun y _ => H.valid y, du, H.support h, df⟩
  refine ⟨fun i => u i + F (u i) (f i), ?_,
    solver_families S h U.families (U.valid T) hi,
    fun n x y he => congrArg (fun d => d + F d (src χ d)) (U.congr n x y he), ?_⟩
  · obtain ⟨hw, hz⟩ := S.center patch
    have ht := S.tends (k := 80) hw hi hu hf
    simpa only [hz, Pi.zero_apply, add_zero] using! (U.tends.of_le (by decide)).add ht
  · filter_upwards [fit, hi] with i H hi
    exact H.outer h L (S.correct hi)

/-! ### Removing normalization -/

variable {q : ℝ}

lemma le_zoom (hq : 0 < q) {x : V 3} : a / q ≤ rad x ↔ a ≤ rad (q • x) := by
  rw [div_le_iff₀ hq, rad_smul, abs_of_pos hq, mul_comm]

lemma zoom_le (hq : 0 < q) {x : V 3} : rad x ≤ a / q ↔ rad (q • x) ≤ a := by
  rw [le_div_iff₀ hq, rad_smul, abs_of_pos hq, mul_comm]

lemma zoom_tends {u : ι → Data} {x} (hu : TendsCAt k l u w (q • x)) :
    TendsCAt k l (fun i => (u i).zoom q) (w.zoom q) x := by
  have h := (contDiffAt_id.const_smul q).tendsCAt.andThen hu
  exact h.fst.prodMk (tendsCAt_fixed.smul h.snd)

lemma Task.zoom (T : Task e c a s t b w v) (hq : 0 < q) :
    Task (e / q) (c / q) (a / q) (s / q) (t / q) (b / q)
      (w.zoom q) (fun i => (v i).zoom q) := by
  have mono {x y : ℝ} (h : x < y) := (div_lt_div_iff_of_pos_right hq).mpr h
  have disk' {x} (hx : x ∈ disk (s / q)) := (zoom_le hq).mp hx
  refine ⟨⟨div_pos T.pos hq, mono T.ec, mono T.ca, mono T.range, mono T.st, mono T.tb⟩,
    contDiff_iff_contDiffAt.mpr (fun y => Data.contDiffAt_zoom T.cd.contDiffAt),
    fun y => (T.vac _).zoom, ?_, clear_zoom T.clear hq,
    fun y hy => zoom_tends (T.tends _ (disk' hy)),
    T.families.mono (fun n hn x y hy => zoom_tends (hn x _ (disk' hy))),
    T.disks.mono (fun i hi y hy => (hi _ (disk' hy)).zoom)⟩
  intro y hy
  rw [← not_le, zoom_le hq, not_le] at hy
  exact Data.contDiffAt_zoom (T.smooth _ hy)

lemma Outer.unzoom {d z} (hq : 0 < q)
    (h : Outer (c / q) (a / q) (b / q) (w.zoom q) (d.zoom q) z) :
    Outer c a b w d (z.zoom q⁻¹) := by
  have lo' {c : ℝ} {y : V 3} : c / q ≤ rad (q⁻¹ • y) ↔ c ≤ rad y := by
    rw [le_zoom hq, smul_inv_smul₀ hq.ne']
  refine ⟨fun _ lo => (h.vac _ (lo'.mpr lo)).zoom, ?_, ?_⟩
  · intro y lo hi
    rw [← zoom_inv d hq]
    exact zoom_congr (h.overlap _ (lo'.mpr lo) (by rwa [← not_le, lo', not_le]))
  · intro y hy
    rw [← zoom_inv w hq]
    exact zoom_congr (h.end_eq _
      (by rwa [← not_le, zoom_le hq, not_le, smul_inv_smul₀ hq.ne']))

lemma Task.extension [API] [Adj.API] [SecondAPI] (T : Task e c a s t b w v) :
    ∃ z, Extension e c a s b w v z := by
  have ha := (T.pos.trans T.ec).trans T.ca
  have hab := (T.range.trans T.st).trans T.tb
  have hb := ha.trans hab
  let q := 4 * b
  have hq : 0 < q := by unfold q; positivity
  have L : Layout (a / q) (b / q) (1 / 3) :=
    ⟨(div_pos ha hq).ne', div_pos hb hq, (div_lt_div_iff_of_pos_right hq).mpr hab,
      (div_lt_iff₀ hq).mpr (by unfold q; linarith only [hb]), by norm_num⟩
  obtain ⟨z, E⟩ := (T.zoom hq).normalized L
  refine ⟨fun i => (z i).zoom q⁻¹, ?_,
    E.families.mono (fun n hn x _ _ => zoom_tends (hn x _ trivial)),
    ?_, E.outer.mono (fun i hi => hi.unzoom hq)⟩
  · rw [← zoom_inv w hq]
    exact fun _ _ => zoom_tends (E.tends _ trivial)
  intro n x y he
  exact congrArg (Data.zoom · q⁻¹) (E.congr n x y fun _ hy =>
    zoom_congr (he ⟨(le_zoom hq).mp hy.1, (zoom_le hq).mp hy.2⟩))

end Extension

/-! ## Sew both wings -/

def face (b : Bool) (z : Data) : Data := if b then z else z.flipK

variable {g : Metric4} {P : Pattern} {d : Legs} {χ : V 3 → ℝ} {y : V 3}

lemma face_congr (b) {v z : Data} (h : v y = z y) :
    face b v y = face b z y := by
  cases b
  · exact Data.flipK_congr h
  · exact h

lemma face_vac (b) {z : Data} (h : z.VacAt y) : (face b z).VacAt y := by
  cases b
  · exact h.flipK
  · exact h

lemma face_tends {ι : Type} {l : Filter ι} {k : ℕ∞ω} {z : ι → Data} {w}
    (b) (h : TendsCOn k l z w univ) :
    TendsCOn k l (fun i => face b (z i)) (face b w) univ := by
  cases b
  · exact fun y hy => (h y hy).data_flipK
  · exact h

lemma face_join {v : Bool → Data} (b) (h : v true y = (v false).flipK y) :
    face b (v true) y = v b y := by
  cases b
  · exact (Data.flipK_congr h).trans (by rw [Data.flipK_flipK])
  · rfl

lemma blend_eq {u v : Data} (h : v y = u y) : blend χ u v y = v y := by simp [blend, h]

lemma limit_eq (leg : TwinLeg order g P d)
    {a : ℝ} (h : DiskCutoff (4 * P.B) a χ) (b) :
    blend χ (wing d b) (face b d.plus) = wing d b := by
  funext y
  rcases le_total (rad y) (4 * P.B) with hy | hy
  · exact blend_one (h.one y hy).self_of_nhds _ _
  have e := face_join (v := wing d) b (leg.join y (by
    rw [Pattern.D]; linarith only [hy, leg.good.B_pos]))
  exact (blend_eq e).trans e

-- One family: combine with such an exterior to get full ADM data.
-- `face b` sets orientation for looking at the common exterior as wing b.

lemma Plates.adm [SecondAPI] {Y : Type} [TopologicalSpace Y] {s : Raw Y} (A : Plates P s)
    (leg : TwinLeg order g P d) {a : ℝ}
    (T : Radii (2.5 * P.B) (4 * P.B) a (5 * P.B) (d.R / 2) (0.7 * d.R))
    (h : DiskCutoff (4 * P.B) a χ) {z : Y → Data}
    (hz : ∀ x, Outer (4 * P.B) a (0.7 * d.R) d.plus (disks P s true x) (z x))
    (ht : ∀ x, TendsCOn ∞ (𝓝 x) z (z x) univ)
    (hp : ∀ p q, z (s.label p) = z (s.label q)) :
    FamilyADM s P d.m d.R (fun b x => blend χ (disks P s b x) (face b (z x))) := by
  let f b x := blend χ (disks P s b x) (face b (z x))
  change FamilyADM _ _ _ _ f
  have in4 := (T.ca.trans T.range).le
  have tends b x : TendsCOn ∞ (𝓝 x) (f b) (f b x) univ :=
    blend_tends h le_rfl (fun y hy => A.tends b x y (le_trans hy T.range.le)) (face_tends b (ht x))
  have inn b x y (hy : rad y ≤ 4 * P.B) : f b x =ᶠ[𝓝 y] disks P s b x :=
    (h.one y hy).mono fun _ he => blend_one he _ _
  have core := fun b x y hy => (inn b x y hy).self_of_nhds
  have out b x y (hy : 4 * P.B < rad y) : f b x y = face b (z x) y := by
    rcases le_or_gt a (rad y) with hi | hi
    · exact blend_zero (h.zero y hi).self_of_nhds _ _
    exact blend_eq ((face_congr b ((hz x).overlap y hy.le hi)).trans
      (face_join (v := fun b => disks P s b x) b
        (A.join x y (T.ec.trans hy).le (hi.trans T.range).le)))
  refine ⟨A.upright, ?_, ?_, ?_, ?_, ?_, fun b x y => tends b x y trivial, core⟩
  · intro x y lo
    rcases le_or_gt (rad y) (4 * P.B) with hy | hy
    · rw [core _ _ _ hy, Data.flipK_congr (core _ _ _ hy)]
      exact A.join x y lo (hy.trans in4)
    · rw [out _ _ _ hy, Data.flipK_congr (out _ _ _ hy)]
      simp [face]
  · intro b p q y lo
    rcases le_or_gt (rad y) (4 * P.B) with hy | hy
    · rw [core _ _ _ hy, core _ _ _ hy]
      have e x := face_join (v := fun b => disks P s b x) b (A.join x y lo (hy.trans in4))
      rw [← e, ← e (s.label q)]
      exact face_congr b (A.common p q lo (hy.trans in4))
    · rw [out _ _ _ hy, out _ _ _ hy, hp p q]
  · intro b x y hy
    have hb : 0.7 * d.R < rad y := by linarith only [hy, T.tb]
    have ht := T.tb.trans hb
    rw [out _ _ _ (in4.trans_lt (T.st.trans ht)),
      face_congr b (((hz x).end_eq y hb).trans (static_plus leg y ht.le))]
    cases b
    · simp [face, Data.flipK, Data.h, Data.k, Data.schwarzschild]
    · rfl
  · intro b p q e
    funext y
    rcases le_or_gt (rad y) (4 * P.B) with hy | hy
    · rw [core _ _ _ hy, core _ _ _ hy]
      exact A.pair b p q e y (hy.trans in4)
    · rw [out _ _ _ hy, out _ _ _ hy, hp p q]
  · intro b x
    refine ⟨contDiff_iff_contDiffAt.mpr (fun y => (tends b x y trivial).contDiffAt), fun y => ?_⟩
    rcases le_or_gt (rad y) (4 * P.B) with hy | hy
    · exact (A.vac b x y (hy.trans in4)).congr (inn b x y hy)
    · exact (face_vac b ((hz x).vac y hy.le)).congr
        ((continuous_rad.continuousAt.eventually (lt_mem_nhds hy)).mono fun _ ha => out b x _ ha)

lemma Start.done [API] [Adj.API] [KID_API] [CurvatureAPI] [SecondAPI] [Static.API]
    {X : ℕ → Type} [∀ n, TopologicalSpace (X n)] {r : ∀ n, Raw (X n)}
    (h : Start g P d r) :
    ∃ U f, Done g P d r U f := by
  obtain ⟨U, l⟩ := h.lips
  have A := l.plates h
  have leg := h.leg
  have pos := leg.good.B_pos
  have room := leg.room
  rw [Pattern.D] at room
  have T : Task (2.5 * P.B) (4 * P.B) (4.5 * P.B) (5 * P.B) (d.R / 2) (0.7 * d.R)
      d.plus (inputs P r true) := by
    refine ⟨?_,
      contDiff_iff_contDiffAt.mpr (fun y => (old_plus leg y).1),
      fun y => (old_plus leg y).2,
      fun _ hy => (static_tail leg hy).1,
      anchor_clear h.anchor leg,
      fun y hy => (l.tends h true y hy).of_le (by decide),
      A.mono (fun n hn x y => hn.tends true x y),
      tail_iff.mpr (A.mono fun n hn x y => hn.vac true x y)⟩
    have hlt {a b} (hlt : a < b) := mul_lt_mul_of_pos_right hlt pos
    refine ⟨mul_pos (by norm_num) pos, hlt (by norm_num), hlt (by norm_num), hlt (by norm_num),
      ?_, ?_⟩ <;> linarith only [pos, room]
  obtain ⟨z, E⟩ := T.extension
  obtain ⟨χ, hc⟩ := exists_diskCutoff T.ca
  refine ⟨U, fun b i => blend χ (inputs P r b i) (face b (z i)),
    l.isOpen, l.bottom, l.old, l.family, l.conv, ?_, ?_⟩
  · filter_upwards [A, E.families, tail_iff.mp E.outer] with n hn ht ho
    exact hn.adm leg T.toRadii hc ho ht fun p q =>
      E.congr n _ _ (fun _ hy => hn.common p q hy.1 hy.2)
  · intro b
    rw [← limit_eq leg hc b]
    exact blend_tends hc (by decide)
      (fun y hy => (l.tends h b y (le_trans hy T.range.le)).of_le (by decide))
      (face_tends b E.tends)

public theorem providesAPI
    [Constraint.API] [Adj.API] [KID_API] [CurvatureAPI] [SecondAPI] [Static.API] :
    BridgeAPI where
  build anchor leg _ _ _ ready _ small near := (start anchor leg ready small near).done

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Bridge.providesAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Bridge

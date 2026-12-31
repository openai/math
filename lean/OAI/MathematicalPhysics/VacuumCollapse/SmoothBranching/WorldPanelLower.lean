module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldPanelFoldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Under
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.BoxMatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.TubeDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Assembly through the rounded cut

Layout for the past piece, central panel (both chambers and the rounding)
and their seam. Gives Cauchy data to be used at the rounded cut. The
layout can be copied into the final assembly; we also provide for
smoothing its chart there.

Together with `Glue.Tab`, this lets us work downstream directly in a
single atlas without any repeated transporting of statements between
spaces. See Za5, Am.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

namespace Glue

open World World.Panel

set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix RealArith
open Set Filter
open scoped Topology ContDiff

open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-! ## Panel with its data -/

section

/-- Panel coordinates, metric, trivial conformal factor. -/
def bed (gi ge : Metric) : Tab where
  N := flat 4
  h := fabric gi ge
  Ω _ := 1

theorem bed_g (gi ge : Metric) : (bed gi ge).g = fabric gi ge :=
  Tab.g_eq_of_one (X := bed gi ge) fun _ => rfl

/-- The metric meets the panel specifications, and also gives a tab
through a margin of the core. -/
structure BedOk (Λ : ℝ) (k : ℕ∞ω) (gi ge : Metric) (s : Trim) : Prop extends Wear gi ge s where
  margin : (bed gi ge).Margin Λ k (core s.ann)

/-- Label disk where the panel meets the past piece. -/
def baseDisk : Set (V 3) :=
  {z | radClock z ≤ 1 / 2}

/-- The central slice and rounded fold carry respectively d and f
through the label sets where they touch the panel. On outlying parts
of the leg we ask only that f is defined to equal d. -/
structure Payload (Λ : ℝ) (k : ℕ∞ω) (gi ge : Metric) (s : Trim) (d f : Data) : Prop
    extends BedOk Λ k gi ge s where
  bottom : ∀ z ∈ baseDisk, (bed gi ge).DataAt (tx 0) d z
  top : ∀ z ∈ labels s.ann, z ∈ baseDisk → (bed gi ge).DataAt mark f z
  leg : ∀ z, 1 / 4 < radClock z → f z = d z

/-- Actual chamber geometry and both sets of data matched through
the wide trim. Used for the asymptotically flat constructions. -/
class WidePayload [Run] [Chambers] [Rear] [Folds] [WideTrims] : Prop where
  event : ∀ᶠ n in atTop, ∀ k : ℕ∞ω, 30 ≤ k → k ≤ Run.foldOrder →
    Payload 0 k (Chambers.gi n) (Rear.g n) (WideTrims.wide n) (Run.d n) (Folds.data n)

variable {Λ : ℝ} {k : ℕ∞ω} {gi ge : Metric} {s : Trim} {d f : Data}
  {z : V 3} {q p : V 4}

theorem compact_baseDisk : IsCompact baseDisk :=
  compact_radClock_le (by norm_num)

theorem zero_baseDisk : 0 ∈ baseDisk :=
  have h := radClock_nonpos.mpr (rad_zero.trans_le rim_pos.le)
  show radClock 0 ≤ _ from h.trans (by norm_num)

theorem Payload.eventually_leg (h : Payload Λ k gi ge s d f) (hz : 1 / 4 < radClock z) :
    f =ᶠ[𝓝 z] d :=
  (continuous_radClock.continuousAt.eventually (lt_mem_nhds hz)).mono h.leg

theorem BedOk.narrow (h : BedOk Λ k gi ge s) {s' : Trim} (ht : s'.Good)
    (hsub : s'.ann ⊆ s.ann) : BedOk Λ k gi ge s' where
  toWear := ⟨h.toOverlap, ht, fun _ hp => h.sliced_e _ (hsub hp)⟩
  margin := by
    obtain ⟨U, hu, hs, -⟩ := h.margin
    exact hu.margin ((core_mono hsub).trans hs) ht.closed_core

theorem Payload.narrow (h : Payload Λ k gi ge s d f) {s' : Trim} (ht : s'.Good)
    (hsub : s'.ann ⊆ s.ann) : Payload Λ k gi ge s' d f :=
  ⟨h.toBedOk.narrow ht hsub, h.bottom, fun _ hz => h.top _ (labels_mono hsub hz), h.leg⟩

theorem Payload.congr (h : Payload Λ k gi ge s d f) {d' f' : Data}
    (hd : ∀ z ∈ baseDisk, d' =ᶠ[𝓝 z] d)
    (hf : ∀ z ∈ labels s.ann, z ∈ baseDisk → f' =ᶠ[𝓝 z] f)
    (hl : ∀ z, 1 / 4 < radClock z → f' z = d' z) :
    Payload Λ k gi ge s d' f' where
  toBedOk := h.toBedOk
  bottom z hz :=
    let hb := h.bottom z hz
    { hb with eq := hb.eq.trans (hd z hz).symm }
  top z hz hd :=
    let ht := h.top z hz hd
    { ht with eq := ht.eq.trans (hf z hz hd).symm }
  leg := hl

/-! ## Smoothness exceptions -/

def IsFineE (ge : Metric) (p : V 4) : Prop :=
  ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ ge y

/-- In the creased case the whole rear is smooth. -/
class ClearRear [Rear] : Prop where
  fine : ∀ᶠ n in atTop, ∀ p ∈ eCoords, IsFineE (Rear.g n) p

/-- An exception set for smoothing in this chart, confined to E
and away from I, the bump and the slice. -/
def blemish (ge : Metric) (s : Trim) : Set (V 4) :=
  {q | switch q ∈ s.ann ∧ 5 / 8 ≤ radius q ∧ ¬ IsFineE ge (switch q)}

theorem blemish_subset : blemish ge s ⊆ core s.ann :=
  fun _ h => core_of_switch h.1

theorem closed_blemish (hs : s.Good) : IsClosed (blemish ge s) :=
  have ho : IsOpen {p | IsFineE ge p} :=
    isOpen_iff_mem_nhds.mpr fun _ hp => Eventually.eventually_nhds hp
  (hs.closed_ann.preimage continuous_switch).inter
    ((isClosed_le continuous_const contDiff_radius.continuous).inter
      (ho.isClosed_compl.preimage continuous_switch))

theorem not_blemish (hr : radius q ≤ 1 / 2) : q ∉ blemish ge s :=
  fun hb => (show ¬ (5 / 8 : ℝ) ≤ 1 / 2 by norm_num) (hb.2.1.trans hr)

theorem IsFineE.not_blemish (h : IsFineE ge p) : switch p ∉ blemish ge s :=
  fun hb => hb.2.2 (by rwa [switch_switch])

/-! ## Tiles -/

def bedI : Tile (flat 4) :=
  Tile.fill iCoords
    {q ∈ iCoords | tau q = 0}
    {q ∈ iCoords | radius q = 0}

def bedE (s : Trim) : Tile (flat 4) where
  W := switch ⁻¹' s.ann
  D := switch ⁻¹' s.phys
  P := switch ⁻¹' s.phys
  entry := {q ∈ switch ⁻¹' s.ann | radius q = 0}
  exit := {q ∈ switch ⁻¹' s.ann | time q = 0}

def bedB : Tile (flat 4) :=
  Tile.fill bump
    {q ∈ bump | tau q = 0 ∨ time q = 0}
    {q ∈ bump | roof q = 0}

/-! ## Layout in a tab -/

/-- Through the rounded cut. -/
structure Lower (u : Under) (Y : Tab) where
  e : OpenPartialHomeomorph u.X.N Y.N
  b : OpenPartialHomeomorph (V 4) Y.N

/-- Labels to use on the upper cut. The second condition only
matters out along the leg. -/
def topics (u : Under) (ann : Set (V 4)) : Set (V 3) :=
  labels ann ∩ u.Z

variable {u : Under} {Y Z : Tab}

theorem topics_mono : Monotone (topics u) :=
  fun _ _ h => inter_subset_inter_left _ (labels_mono h)

theorem Under.Ok.topic (hu : u.Ok Λ k) {ann} (hz : z ∈ labels ann) (hd : z ∈ baseDisk) :
    z ∈ topics u ann :=
  ⟨hz, hu.mem hd⟩

theorem topic_leg {ann} (hz : z ∈ u.Z) (hr : 0 ≤ radClock z) : z ∈ topics u ann :=
  ⟨mem_labels_of_leg hr, hz⟩

theorem Under.Ok.closed_topics (hu : u.Ok Λ k) (hs : s.Good) :
    IsClosed (topics u s.ann) :=
  (closed_labels s.ann_subset hs.closed_ann).inter hu.closed

theorem Under.Ok.nonempty_topics (hu : u.Ok Λ k) (ann) : (topics u ann).Nonempty := by
  let z := rim • angle 0
  have hr : radClock z = 0 := by
    rw [radClock_eq_zero, rad_smul, abs_of_pos rim_pos, rad_angle, mul_one]
  exact ⟨z, hu.topic (mem_labels_of_leg hr.ge) (hr.le.trans (by norm_num))⟩

theorem Under.Good.topics (hu : u.Good d) (ann) : topics u ann = labels ann := by
  rw [Glue.topics, hu.all, inter_univ]

namespace Lower

variable (l : Lower u Y)

def past : Set Y.N :=
  l.e '' u.K

def kernel (s : Trim) : Set Y.N :=
  l.past ∪ l.b '' core s.ann

def σ : V 3 → Y.N :=
  l.e ∘ u.σ

/-- The upper cut. -/
def mark (z : V 3) : Y.N :=
  if radClock z ≤ 1 / 4 then l.b (Panel.mark z) else l.σ z

def iTile : Tile Y.N :=
  bedI.image l.b

def eTile (s : Trim) : Tile Y.N :=
  (bedE s).image l.b

def bTile : Tile Y.N :=
  bedB.image l.b

structure Ok (Λ : ℝ) (k : ℕ∞ω) (gi ge : Metric) (s : Trim) : Prop
    extends BedOk Λ k gi ge s where
  under : u.Ok Λ k
  ok : Y.Ok Λ k univ
  splice : Splice u.X (bed gi ge) Y k u.K (core s.ann) u.σ (tx 0) baseDisk l.e l.b

def copy (a : OpenPartialHomeomorph Y.N Z.N) : Lower u Z where
  e := l.e.trans a
  b := l.b.trans a

theorem kernel_copy (a : OpenPartialHomeomorph Y.N Z.N) (s : Trim) :
    (l.copy a).kernel s = a '' l.kernel s := by
  unfold kernel past
  rw [image_union, ← image_comp, ← image_comp]
  rfl

theorem mark_copy (a : OpenPartialHomeomorph Y.N Z.N) :
    (l.copy a).mark = a ∘ l.mark := by
  funext z
  dsimp only [mark, Function.comp_apply]
  split <;> rfl

theorem mark_leg (hz : 1 / 4 < radClock z) : l.mark z = l.σ z :=
  ite_eq_right hz.not_ge

theorem eventually_mark_leg (hz : 1 / 4 < radClock z) : l.mark =ᶠ[𝓝 z] l.σ :=
  (continuous_radClock.continuousAt.eventually (lt_mem_nhds hz)).mono fun _ => l.mark_leg

/-! ### Basic consequences -/

namespace Ok

variable {l} (h : l.Ok Λ k gi ge s)
include h

theorem copy {a : OpenPartialHomeomorph Y.N Z.N}
    (hok : Z.Ok Λ k univ) (ha : Y.Patch Z k (l.kernel s) a) :
    (l.copy a).Ok Λ k gi ge s :=
  ⟨h.toBedOk, h.under, hok, h.splice.trans ha Subset.rfl⟩

theorem closed_past : IsClosed l.past :=
  h.splice.left.closed

theorem closed_panel : IsClosed (l.b '' core s.ann) :=
  h.splice.right.closed

theorem closed_kernel : IsClosed (l.kernel s) :=
  h.closed_past.union h.closed_panel

theorem margin_kernel : Y.Margin Λ k (l.kernel s) :=
  h.ok.margin (subset_univ _) h.closed_kernel

theorem closed_image {S : Set (V 4)} (hs : S ⊆ core s.ann) (hc : IsClosed S) :
    IsClosed (l.b '' S) :=
  h.splice.right.closed_of hs (inter_subset_left.trans hc.closure_subset)

theorem source : core s.ann ⊆ l.b.source :=
  h.splice.right.source

theorem inj : InjOn l.b (core s.ann) :=
  l.b.injOn.mono h.source

theorem omega (hq : q ∈ core s.ann) : Y.Ω (l.b q) = 1 :=
  h.splice.right.omega q (h.source hq)

theorem omega_target {x} (hx : x ∈ l.b.target) : Y.Ω x = 1 := by
  rw [← l.b.right_inv hx]
  exact h.splice.right.omega _ (l.b.map_target hx)

theorem omega_one {x} (hx : x ∈ l.b '' core s.ann) : Y.Ω x = 1 := by
  obtain ⟨q, hq, rfl⟩ := hx
  exact h.omega hq

theorem σ_past (hz : z ∈ u.Z) : l.σ z ∈ l.past :=
  mem_image_of_mem _ (h.under.below.maps hz)

theorem σ_inj : InjOn l.σ u.Z :=
  l.e.injOn.comp h.under.below.inj
    (h.under.below.maps.mono_right h.splice.left.source)

/-! ### Seams -/

theorem σ_germ (hz : z ∈ baseDisk) :
    l.σ =ᶠ[𝓝 z] l.b ∘ tx 0 :=
  h.splice.match_germ z hz

theorem σ_disk (hz : z ∈ baseDisk) :
    l.σ z = l.b (tx 0 z) :=
  (h.σ_germ hz).eq_of_nhds

theorem past_inter : l.past ∩ l.b '' core s.ann = l.σ '' baseDisk :=
  h.splice.inter

theorem σ_panel (hz : z ∈ u.Z) :
    l.σ z ∈ l.b '' core s.ann ↔ z ∈ baseDisk := by
  refine (and_iff_right (h.σ_past hz)).symm.trans ?_
  rw [← mem_inter_iff, h.past_inter]
  exact h.σ_inj.mem_image_iff (fun _ => h.under.mem) hz

theorem past_iff (hq : q ∈ core s.ann) :
    l.b q ∈ l.past ↔ tau q = 0 := by
  refine (and_iff_left (mem_image_of_mem l.b hq)).symm.trans ?_
  rw [← mem_inter_iff, h.past_inter]
  constructor
  · rintro ⟨z, hz, he⟩
    rw [h.σ_disk hz] at he
    rw [← h.inj (h.trim.extent.slice_mem.mpr hz) hq he, tau_tx]
  · intro ht
    obtain ⟨z, hz, rfl⟩ := h.trim.extent.slice_label hq ht
    exact ⟨_, hz, h.σ_disk hz⟩

theorem mark_germ (hz : z ∈ baseDisk) :
    l.mark =ᶠ[𝓝 z] l.b ∘ Panel.mark := by
  filter_upwards [h.σ_germ hz] with w he
  by_cases hr : radClock w ≤ 1 / 4
  · exact ite_eq_left hr
  have hr' := lt_of_not_ge hr
  rw [l.mark_leg hr', he]
  exact congrArg l.b (Panel.mark_leg (by rarith [hr'])).symm

theorem mark_disk (hz : z ∈ baseDisk) :
    l.mark z = l.b (Panel.mark z) :=
  (h.mark_germ hz).eq_of_nhds

theorem mark_panel (hz : z ∈ topics u s.ann) :
    l.mark z ∈ l.b '' core s.ann ↔ z ∈ baseDisk := by
  rcases le_or_gt (radClock z) (1 / 2) with hr | hr
  · rw [h.mark_disk hr]
    exact iff_of_true (mem_image_of_mem _ (h.trim.extent.mark_core hz.1 hr)) hr
  rw [l.mark_leg (by rarith [hr]), h.σ_panel hz.2]

theorem fold_iff (hq : q ∈ core s.ann) :
    l.b q ∈ l.mark '' topics u s.ann ↔ roof q = 0 := by
  constructor
  · rintro ⟨z, hz, he⟩
    have hd : z ∈ baseDisk := (h.mark_panel hz).mp ⟨_, hq, he.symm⟩
    rw [h.mark_disk hd] at he
    rw [← h.inj (h.trim.extent.mark_core hz.1 hd) hq he]
    exact roof_mark (radClock_of_mem_labels s.ann_subset hz.1).le
  · intro ht
    obtain ⟨z, hz, hd, rfl⟩ := h.trim.extent.roof_label hq ht
    exact ⟨_, h.under.topic hz hd, h.mark_disk hd⟩

/-! ### Smoothness exceptions -/

theorem closed_fault : IsClosed (l.b '' blemish ge s) :=
  h.closed_image blemish_subset (closed_blemish h.trim)

theorem fault_iff (hq : q ∈ core s.ann) :
    l.b q ∈ l.b '' blemish ge s ↔ q ∈ blemish ge s :=
  h.inj.mem_image_iff blemish_subset hq

theorem not_fault_past {x} (hx : x ∈ l.past) :
    x ∉ l.b '' blemish ge s := by
  rintro ⟨q, hb, rfl⟩
  have hq := blemish_subset hb
  obtain ⟨z, hd, rfl⟩ := h.trim.extent.slice_label hq ((h.past_iff hq).mp hx)
  exact not_blemish (by rwa [radius_tx]) hb

theorem not_fault_i {x} (hx : x ∈ l.iTile.W) :
    x ∉ l.b '' blemish ge s := by
  obtain ⟨q, hq, rfl⟩ := hx
  rw [h.fault_iff (i_core _ hq)]
  exact not_blemish ((i_iff.mp hq).2.trans (by norm_num))

theorem not_fault_b {x} (hx : x ∈ l.bTile.W) :
    x ∉ l.b '' blemish ge s := by
  obtain ⟨q, hq, rfl⟩ := hx
  rw [h.fault_iff (bump_core _ hq)]
  exact not_blemish hq.2.2.2

/-! ### Tiles -/

theorem closed_i : IsClosed l.iTile.W :=
  h.closed_image (i_core _) closed_iCoords

theorem closed_e : IsClosed (l.eTile s).W :=
  h.closed_image (fun _ h => core_of_switch h) (h.trim.closed_ann.preimage continuous_switch)

theorem compact_b : IsCompact l.bTile.W :=
  compact_bump.image_of_continuousOn
    (l.b.continuousOn.mono ((bump_core _).trans h.source))

theorem closed_b : IsClosed l.bTile.W :=
  h.compact_b.isClosed

end Ok

structure Tiles (ge : Metric) (s : Trim) : Prop where
  i_ok : l.iTile.Ok Y.h
  e_ok : (l.eTile s).Ok Y.h
  b_ok : l.bTile.Ok Y.h
  i_reach : l.iTile.Reach
  e_reach : (l.eTile s).Reach
  b_reach : l.bTile.Reach
  b_sweep : l.bTile.StrongSweep Y.h
  e_full : s = Trim.full → Geometry.Radial ge stop → (l.eTile s).Full Y.h

variable {l}

theorem Tiles.i_full (h : l.Tiles ge s) : l.iTile.Full Y.h :=
  Tile.Ok.full_fill h.i_ok

theorem Tiles.b_full (h : l.Tiles ge s) : l.bTile.Full Y.h :=
  Tile.Ok.full_fill h.b_ok

theorem e_block (l : Lower u Y) (s : Trim) : (l.eTile s).Block Y.h :=
  fun _ hx => (hx.2 hx.1).elim

end Lower

/-! ## Final charts

At this stage we also require smooth atlas and smoothness of the
physical metric where applicable, in particular on the panel away from
possible exceptions. Metric representations in the chamber charts:
pointwise matching on the entire chamber; also matching germs as
soon as the chamber metric has smooth germ.
-/

/-- Through the rounded cut, with a chart for both chambers. -/
structure BaseLayout (u : Under) (Y : Tab) extends Lower u Y where
  ic : OpenPartialHomeomorph Y.N (V 4)

namespace BaseLayout

variable (L : BaseLayout u Y)

def ec : OpenPartialHomeomorph Y.N (V 4) :=
  L.ic.trans switchHomeomorph.toOpenPartialHomeomorph

theorem ec_apply (x) : L.ec x = switch (L.ic x) := rfl

theorem switch_germ {x} (hx : x ∈ L.ic.source) :
    L.ec ∘ L.ic.symm =ᶠ[𝓝 (L.ic x)] switch := by
  filter_upwards [L.ic.open_target.mem_nhds (L.ic.map_source hx)] with p hp
  exact congrArg switch (L.ic.right_inv hp)

/-- Specifications of the final charts. -/
structure Ok (Λ : ℝ) (k : ℕ∞ω) (gi ge : Metric) (s : Trim) : Prop
    extends L.toLower.Ok Λ k gi ge s where
  reg : Reg Y.N ∞
  lift : ∀ x, 0 < Y.Ω x → Y.g.TrueSmooth x → x ∉ L.b '' blemish ge s →
    ∃ U, x ∈ U ∧ Y.g.Regular ∞ U
  smooth_panel : ∀ q ∈ core s.ann \ blemish ge s,
    ∃ U, L.b q ∈ U ∧ Y.g.Regular ∞ U
  chart_wall : ∀ a, IsChart Y.N (k + 1) a → (Y.h.inChart a).Regular ∞ a.target →
    CdOn (flat 4) line ∞ (Y.Ω ∘ a.symm) a.target →
    Disjoint a.source (L.b '' blemish ge s) → IsChart Y.N ∞ a
  dom : L.ic.source = L.b.target
  eq : LeftInvOn L.ic L.b (core s.ann)
  germ : ∀ q ∈ core s.ann \ blemish ge s, L.ic ∘ L.b =ᶠ[𝓝 q] id
  ibox : IsBox L.iTile.W iCoords L.ic
  ebox : IsBox (L.eTile s).W s.ann L.ec
  match_i : BoxMatchGerm Y.g L.ic iCoords gi
  match_e : BoxMatch Y.g L.ec s.ann ge
  match_e_germ : BoxMatchGerm Y.g L.ec {p ∈ s.ann | IsFineE ge p} ge

private theorem temporal_box [Lor.PathCalc] {S : Set Y.N} {C : Set (V 4)}
    {a : OpenPartialHomeomorph Y.N (V 4)} {g : Metric}
    (hb : IsBox S C a) (hm : BoxMatch Y.g a C g) (hs : ∀ p ∈ C, Sliced (g p)) :
    Y.h.TemporalOn (fun x => a x 0) S := by
  intro x hx
  have hp := hb.mapsTo hx
  have ht := (Y.g.isoEmb_chart₁ (hb.chart.of_le (by decide))).pull_temporalAt
    (hb.source hx) (temporalAt_congr (temporal_tau_of_slice (hs _ hp)) (hm hp))
  exact ⟨ht.cdAt, by rw [← Y.same.causal]; exact ht.pos⟩

namespace Ok

variable {L} (h : L.Ok Λ k gi ge s)
include h

theorem temporal_τ [Lor.PathCalc] : Y.h.TemporalOn (fun x => L.ic x 0) L.iTile.W :=
  temporal_box h.ibox h.match_i.boxMatch fun _ hq =>
    h.sliced _ hq.1 ((i_iff.mp hq).2.trans zero_le_one)

theorem temporal_t [Lor.PathCalc] : Y.h.TemporalOn (fun x => L.ec x 0) (L.eTile s).W :=
  temporal_box h.ebox h.match_e h.sliced_e

theorem ec_eq (hq : q ∈ core s.ann) : L.ec (L.b q) = switch q :=
  congrArg switch (h.eq hq)

theorem ic_symm (hq : q ∈ core s.ann) : L.ic.symm q = L.b q :=
  have hs : L.b q ∈ L.ic.source := h.dom.symm ▸ L.b.map_source (h.source hq)
  (congrArg L.ic.symm (h.eq hq)).symm.trans (L.ic.left_inv hs)

theorem ec_symm (hp : p ∈ s.ann) : L.ec.symm p = L.b (switch p) :=
  h.ic_symm (switch_core hp)

theorem rim_eq {t : ℝ} {z : V 3} (ht : 0 ≤ t) (hr : rad z = rim) :
    tx (-t) z ∈ s.ann ∧ L.ic.symm (tx t z) = L.ec.symm (tx (-t) z) := by
  have hp : tx (-t) z ∈ s.ann :=
    s.phys_subset (h.trim.phys_at_rim (by simpa using ht) (by rwa [sp_tx]))
  refine ⟨hp, ?_⟩
  change _ = L.ic.symm (switch (tx (-t) z))
  rw [switch_tx, radClock_eq_zero.mpr hr, zero_sub, neg_neg]

theorem smooth_i {x} (hx : x ∈ L.iTile.W) :
    ∃ U, x ∈ U ∧ Y.g.Regular ∞ U := by
  obtain ⟨q, hq, rfl⟩ := hx
  exact h.smooth_panel _ ⟨i_core _ hq, not_blemish ((i_iff.mp hq).2.trans (by norm_num))⟩

theorem smooth_e (hp : p ∈ s.ann) (hfine : IsFineE ge p) :
    ∃ U, L.ec.symm p ∈ U ∧ Y.g.Regular ∞ U := by
  rw [h.ec_symm hp]
  exact h.smooth_panel _ ⟨switch_core hp, hfine.not_blemish⟩

theorem smooth_b {x} (hx : x ∈ L.bTile.W) :
    ∃ U, x ∈ U ∧ Y.g.Regular ∞ U := by
  obtain ⟨q, hq, rfl⟩ := hx
  exact h.smooth_panel _ ⟨bump_core _ hq, not_blemish hq.2.2.2⟩

theorem smooth_past (hu : u.Good d) {x} (hx : x ∈ L.past) :
    ∃ U, x ∈ U ∧ Y.g.Regular ∞ U := by
  have hn := h.not_fault_past hx
  obtain ⟨x, hx, rfl⟩ := hx
  have hs := h.splice.left.source hx
  have hp : 0 < Y.Ω (L.e x) := by rw [h.splice.left.omega _ hs, hu.omega_one]; exact one_pos
  apply h.lift _ hp _ hn
  have hk : 1 ≤ k := (show (1 : ℕ∞ω) ≤ 30 by decide).trans h.ok.min
  apply (h.splice.left.phys.trueSmooth_iff hk hs).mpr
  rw [hu.phys]
  exact hu.mg.trueSmooth (mem_univ _)

end Ok
end BaseLayout

end

/-! ## Construction API -/

class LowerAPI : Prop where
  payload {Λ k gi ge s d t}
      (h : Fills Λ k gi ge s d t) (hmin : 30 ≤ k) (hmax : k ≤ ∞) :
      Payload Λ k gi ge s d (foldData d gi t)

  smooth_top {Λ k gi ge s d f z}
      (h : Payload Λ k gi ge s d f) (hz : z ∈ labels s.ann) (hd : z ∈ baseDisk)
      (hn : mark z ∉ blemish ge s) :
      ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y

  lower {Λ k gi ge s d f} {u : Under}
      (h : Payload Λ k gi ge s d f) (hu : u.Ok Λ k)
      (data : ∀ z ∈ baseDisk, u.X.DataAt u.σ d z) :
      ∃ (Y : Tab) (l : Lower u Y), l.Ok Λ k gi ge s

  below {Λ k gi ge s} {u : Under} {Y} {l : Lower u Y}
      (h : l.Ok Λ k gi ge s) :
      Y.Below (l.kernel s) l.mark (topics u s.ann)

  tiles {Λ k gi ge s} {u : Under} {Y} {l : Lower u Y}
      (h : l.Ok Λ k gi ge s) :
      l.Tiles ge s

  correct {Λ k gi ge s} {u : Under} {Y} {l : Lower u Y}
      (h : l.Ok Λ k gi ge s) :
      ∃ (Z : Tab) (a : OpenPartialHomeomorph Y.N Z.N) (ic : OpenPartialHomeomorph Z.N (V 4)),
        Y.Patch Z k univ a ∧ a.target = univ ∧
        (BaseLayout.mk (l.copy a) ic).Ok Λ k gi ge s

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel.Fills.narrow {Λ k gi ge s d t}
    (h : Fills Λ k gi ge s d t) {k' : ℕ∞ω} (hle : k' ≤ k)
    {s' : Trim} (hs : s'.Good) (hsub : s'.ann ⊆ s.ann) :
    Fills Λ k' gi ge s' d t where
  toOverlap := h.toOverlap
  ric := h.ric
  bottom := h.bottom
  trim := hs
  region _ hp := (h.region _ (hsub hp)).mono fun _ hy => ⟨hy.1.of_le hle, hy.2⟩
  top_through _ hp := h.top_through _ (hsub hp)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel.Fills.payload [LowerAPI] {Λ k gi ge s d t}
    (h : Fills Λ k gi ge s d t) (hmin : 30 ≤ k) (hmax : k ≤ ∞) :
    Payload Λ k gi ge s d (foldData d gi t) :=
  LowerAPI.payload h hmin hmax

namespace Payload

export LowerAPI (lower smooth_top)

end Payload

namespace Lower.Ok

export LowerAPI (below tiles correct)

variable [SurfaceAPI]
variable {u : Under} {Y : Tab} {l : Lower u Y}
  {Λ : ℝ} {k : ℕ∞ω} {gi ge : Metric} {s : Trim} {d f : Data}
  {z : V 3}

theorem dataAt_σ (h : l.Ok Λ k gi ge s)
    (hz : z ∈ u.Z) (ha : u.X.DataAt u.σ d z) :
    Y.DataAt l.σ d z := by
  obtain ⟨U, hu, hs, -⟩ := h.under.margin
  have hx := h.under.below.maps hz
  exact ha.map h.splice.left.toCopy (h.splice.left.source hx) hu (hs hx)

/-- Data at the rounded cut. The hypothesis about past data at this
label is used only if it is far enough out along the leg; one need
not use the statement right out to a wall. -/
theorem dataAt (h : l.Ok Λ k gi ge s)
    (hp : Payload Λ k gi ge s d f)
    (hz : z ∈ topics u s.ann) (ha : z ∉ baseDisk → u.X.DataAt u.σ d z) :
    Y.DataAt l.mark f z := by
  rcases le_or_gt (radClock z) (1 / 2) with hr | hr
  · obtain ⟨U, hu, hs, -⟩ := h.margin
    have hx := h.trim.extent.mark_core hz.1 hr
    exact ((hp.top _ hz.1 hr).map h.splice.right.toCopy
      (h.source hx) hu (hs hx)).congr (h.mark_germ hr) (.refl _ _)
  · have hz' : 1 / 4 < radClock z := by rarith [hr]
    exact (h.dataAt_σ hz.2 (ha hr.not_ge)).congr
      (l.eventually_mark_leg hz') (hp.eventually_leg hz')

end Lower.Ok

end
end Glue

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build.Cert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldPanelLower
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace

/-!
# Gluing the three pieces

We work in core units with `Tab`, converting at input and output.
Besides bundling the ingredients, we specify a normalized setup: in it we
ask for literal agreement (in a collar identification) of compact fields,
even through the wall. We'll reduce to such inputs and then carry out
the gluing as for the ordinary passage. Cf. ADm1, Am, Za5.

* `Setup.Ready`: normalization to be used in the construction.
* `Setup.Plan`: matching trims for chamber and upper box.
* `Setup.Pieces`: properties to be checked in each piece separately.
* `Setup.Pieces.layout`: the gluing proper. Construction in the final smooth
  ambient atlas, by preparation of the rounded fold,
  adhesion (with the explicit collar match near the wall),
  and smooth atlas correction.
* `Layout.Ok`: marking and fullness at the wall; compatibility of smooth
  germs with the corrected atlas; lifting smoothness away from faults.

After gluing we'll finish with workspace structure, strip and smoothness
arguments in this layout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open ADS.Star Set Filter Glue
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

sb_fix_matrix
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-- Parameters for a gluing problem. -/
structure Setup where
  r : ℕ
  c : Core
  ℓ : ℝ
  b : sph 2 → ℝ
  d : sph 2 → ℝ
  L : Universe
  μ : V 3 → L.M
  A : Upper

/-- Core information to the requested order. -/
structure HasCore (r : ℕ) (c : Core) : Prop extends Clean r c, Cert r c

/-- Turning a wall into gluing tab fields in core units. -/
abbrev tab {N : Mfd 4} (W : Wall N) (ℓ : ℝ) : Tab :=
  ⟨N, W.h, fun x => ℓ * W.Ω x⟩

namespace Setup

variable (j : Setup)

/-- Metric order; gluing atlas changes are done at order one higher. -/
abbrev k : ℕ∞ω := (j.r : ℕ∞ω) + 1

structure Valid : Prop where
  hr : 30 ≤ j.r
  core : HasCore j.r j.c
  lower : IsLower j.c j.ℓ j.L j.μ j.b
  upper : IsUpper j.r j.c j.ℓ j.b j.A j.d
  ring : ∀ θ : sph 2, j.L.mark (j.μ θ.val) = j.A.W.mark (tx 0 θ.val)

/-- Output required in the gluing theorem. -/
def Solved : Prop :=
  ∃ (M : Model) (e : j.L.M → M.w.N),
    M.Correct j.r j.c j.ℓ j.d ∧ M.EmbedsLower j.c j.ℓ j.L j.μ j.b j.d e ∧
    M.EmbedsUpper j.r j.ℓ j.A

abbrev left : Tab := tab j.L.W j.ℓ
abbrev right : Tab := tab j.A.W j.ℓ

/-- A collar identification: the pieces literally agree near-wall,
including the markings. Mutually with this we ask for trivial defining
functions elsewhere on the seam, as well as through the inner region of
the lower disk (for attaching the chamber). -/
structure Bridge (S : Set (V 3)) (f : OpenPartialHomeomorph (V 4) j.L.M) : Prop where
  sub : S ⊆ disk
  far : ∀ z ∈ S, 1 / 2 < rad z
  edge : ∀ θ : sph 2, θ.val ∈ S
  copy : j.right.Copy j.left j.k f
  source : ∀ z ∈ S, tx 0 z ∈ f.source
  seam : ∀ z ∈ S, f ∘ tx 0 =ᶠ[𝓝 z] j.μ
  mark : EqOn (j.L.mark ∘ f) j.A.W.mark (f.source ∩ j.A.W.face j.A.U)
  left_one : ∀ z ∈ disk \ S, ∀ᶠ x in 𝓝 (j.μ z), j.left.Ω x = 1
  right_one : ∀ z ∈ disk \ S, tx 0 z ∈ j.A.K → ∀ᶠ x in 𝓝 (tx 0 z), j.right.Ω x = 1

/-- Normalized setup. -/
structure Ready : Prop extends j.Valid where
  left_reg : Reg j.L.M ∞
  bridge : ∃ S f, j.Bridge S f

end Setup

/-! ## Properties of the core -/

open World (rim eCoords)
open World.Panel

section

variable {r s : ℕ} {c : Core} {T : Trim} {j : Setup}

theorem HasCore.of_le (h : HasCore s c) (hrs : r ≤ s) : HasCore r c := by
  refine { h with
    horizon := h.horizon.of_le (Nat.cast_le.mpr (Nat.succ_le_succ hrs))
    regular := fun hz => (h.regular hz).of_le (Nat.cast_le.mpr hrs)
    fills := ?_ }
  obtain ⟨T, top, hF, eq, hw⟩ := h.fills
  have hk : (r : ℕ∞ω) + 1 ≤ s + 1 := by exact_mod_cast Nat.succ_le_succ hrs
  refine ⟨T, top, { hF with region := ?_ }, eq, hw⟩
  exact fun p hp => (hF.region p hp).mono fun _ hy => ⟨hy.1.of_le hk, hy.2⟩

theorem HasCore.basic (h : HasCore r c) :
    c.h.Basic ((r : ℕ∞ω) + 1) (Iic 0) := by
  simpa only [Nat.cast_add, Nat.cast_one] using h.horizon

theorem Wide.full {p} (hw : Wide c T) (hp : p ∈ eCoords) (h : c.h.gap p ≤ 0) :
    p ∈ T.phys :=
  ⟨hp, sub_neg.mpr ((sub_nonpos.mp h).trans_lt (hw _ hp.1 _ (rad_angle _)).2)⟩

theorem HasCore.null (h : HasCore r c) : c.h.Null c.repaired (Iic 0) :=
  h.null_ge.transfer h.basic (fun _ ht hz => h.agrees (h.basic.mem_chamber ht hz) hz.le)

theorem HasCore.reg_repaired (h : HasCore r c) (p : V 4) (ht : p 0 ≤ 0) (hz : c.h.gap p = 0) :
    ContDiffAt ℝ 1 c.repaired p ∧ ∀ᶠ q in 𝓝 p, Sliced (c.repaired q) := by
  obtain ⟨T, _, hF, _, hw⟩ := h.fills
  have hr := hF.region p (T.phys_subset (hw.full (h.basic.mem_chamber ht hz) hz.le))
  exact ⟨hr.self_of_nhds.1.of_le le_add_self, hr.mono fun _ => And.left ∘ And.right⟩

theorem Setup.Valid.low (h : j.Valid) : 30 ≤ j.k :=
  le_trans (by exact_mod_cast h.hr : (30 : ℕ∞ω) ≤ j.r) le_self_add

theorem Setup.high (j : Setup) : j.k ≤ ∞ := by
  simpa only [Nat.cast_add, Nat.cast_one, k] using
    (show (↑(j.r + 1 : ℕ) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)

/-! ## Trimming the upper box -/

/-- Range through optical level `a`. -/
def Upper.box (A : Upper) (a : ℝ) : Set (V 4) := {x ∈ A.K | A.u x ≤ a}

variable {ℓ : ℝ} {b d : sph 2 → ℝ} {A : Upper} {a : ℝ}

namespace IsUpper

variable (h : IsUpper r c ℓ b A d) {x y : V 4}
include h

theorem mem (hx : x ∈ A.K) : x ∈ tube ∧ 0 ≤ x 0 ∧ A.u x ≤ A.δ :=
  (h.local_mem _ hx).self_of_nhds.mp hx

theorem compact_box (a : ℝ) : IsCompact (A.box a) := by
  have hc : ContinuousOn A.u A.K := fun _ hx => (h.cont _ hx).continuousWithinAt
  exact h.compact.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed h.compact.isClosed isClosed_Iic) (fun _ hx => hx.1)

theorem goodOn : A.W.h.GoodOn A.K := by
  obtain ⟨_, hU, hg⟩ := h.good.regularNear
  exact hg.toGoodOn.mono (h.sub.trans hU)

theorem wTime (hx : x ∈ A.K) (hu : -A.δ < A.u x) :
    A.W.h.WTimeAt A.u x := by
  obtain ⟨cd, ho⟩ := h.optical _ hx hu
  exact ⟨cd.of_le (by decide), (h.goodOn.good _ hx).mono_iff.mpr ho.self_of_nhds.1⟩

theorem u_mono (ha : -A.δ < a) (hxy : A.W.h.Causal A.K x y) :
    max a (A.u x) ≤ max a (A.u y) := by
  refine hxy.of_local (fun x y => max a (A.u x) ≤ max a (A.u y)) (fun h => le_trans h) ?_
  intro z hz
  rcases lt_or_ge (A.u z) a with hu | hu
  · exact ⟨_, h.cont _ hz (Iio_mem_nhds hu), fun _ _ hc =>
      (max_eq_left (le_of_lt hc.left_mem.2)).trans_le (le_max_left ..)⟩
  · exact ⟨_, h.cont _ hz (Ioi_mem_nhds (ha.trans_le hu)),
      fun _ _ hc => max_le_max le_rfl (hc.test_le fun _ ht => h.wTime ht.1 ht.2)⟩

theorem past_box (ha : -A.δ < a) : A.W.h.PastSet A.K (A.box a) :=
  fun _ _ hc hy => ⟨hc.left_mem, (le_max_right ..).trans
    ((h.u_mono ha hc).trans_eq (max_eq_left hy.2))⟩

theorem causal_box (ha : -A.δ < a) (hxy : A.W.h.Causal A.K x y) (hy : y ∈ A.box a) :
    A.W.h.Causal (A.box a) x y := by
  have hp := h.past_box ha
  have hc : A.W.h.CausallyConvex A.K (A.box a) := fun _ _ _ _ hy _ => hp hy
  exact hc.causal hxy (hp hxy hy) hy

variable {z : V 3}

theorem label_le (ha : -A.δ ≤ a) (hz : tx 0 z ∈ A.K) :
    A.u (tx 0 z) ≤ a ↔ c.sec z - rad z ≤ a := by
  refine (and_iff_right ha).symm.trans ?_
  rw [← max_le_iff, h.label z hz, max_le_iff, and_iff_right ha]

theorem bottom_box (ha : a ∈ Icc (-A.δ) A.δ) :
    tx 0 z ∈ A.box a ↔ z ∈ disk ∧ c.sec z - rad z ≤ a := by
  refine ⟨fun hz => ⟨((h.bottom _).mp hz.1).1, (h.label_le ha.1 hz.1).mp hz.2⟩, fun hz => ?_⟩
  have hx := (h.bottom _).mpr ⟨hz.1, hz.2.trans ha.2⟩
  exact ⟨hx, (h.label_le ha.1 hx).mpr hz.2⟩

theorem label_trim (ha : a ≤ A.δ) (hz : tx 0 z ∈ A.K) :
    max (-a) (A.u (tx 0 z)) = max (-a) (c.sec z - rad z) := by
  simpa only [← max_assoc, max_eq_left (neg_le_neg ha)] using
    congrArg (max (-a)) (h.label z hz)

end IsUpper

end

/-! ## Pieces for attachment -/

namespace Setup

variable (j : Setup)

/-- Lower piece for gluing. -/
abbrev under : Under :=
  ⟨j.left, past j.L j.μ, j.μ, disk⟩

/-- Upper piece; `a` is the level at which we'll trim. -/
def cap (a : ℝ) : Tile (flat 4) :=
  let D := {x ∈ j.A.K | j.A.u x < a}
  ⟨j.A.box a, D, j.right.Region D, {x ∈ j.A.box a | x 0 = 0}, ∅⟩

/-- Labels of the seam below the cap. -/
def joint (s : Trim) : Set (V 3) :=
  topics j.under s.ann

/-- Choice of matching trims for cap and chamber. -/
structure Plan (a : ℝ) (s : Trim) : Prop extends j.Ready where
  apos : 0 < a
  alt : a < j.A.δ
  asmall : a < 1 / 1000
  wide : Wide j.c s
  payload : Payload j.c.lam j.k j.c.gi j.c.repaired s j.c.d j.c.fold
  labels_ann : labels s.ann = {z | j.c.sec z - rad z ≤ a}
  labels_phys : labels s.phys = {z | j.c.sec z - rad z < a}

/-- Properties of the lower piece needed for assembly.
Besides standard workspace tile properties, we record local fullness,
a bound on the wall, data matching, and smoothness of data on the leg. -/
structure UnderOk : Prop extends j.under.Ok j.c.lam j.k where
  local_before : ∀ x ∈ past j.L j.μ, x ∉ j.μ '' disk →
    ∀ᶠ y in 𝓝 x, 0 ≤ j.L.W.Ω y → y ∈ past j.L j.μ
  local_slice : ∀ z ∈ disk, ∀ t, j.left.Clock j.μ z t →
    ∀ᶠ y in 𝓝 (j.μ z), 0 ≤ j.L.W.Ω y → t y ≤ 0 → y ∈ past j.L j.μ
  face : ∀ z ∈ disk, j.L.W.Ω (j.μ z) = 0 → ∃ θ : sph 2, θ.val = z
  wall : j.L.W.dom (past j.L j.μ) ⊆ {q | q.1 ≤ j.b q.2}
  dataAt : ∀ z ∈ disk, (∀ᶠ x in 𝓝 (j.μ z), j.left.Ω x = 1) → j.left.DataAt j.μ j.c.d z
  smooth : ∀ z ∈ interior disk \ baseDisk, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ j.c.fold y

/-- Similarly for the cap piece. -/
structure CapOk (a : ℝ) (s : Trim) : Prop extends (j.cap a).Ok j.right.h where
  sweep : (j.cap a).StrongSweep j.right.h
  reach : (j.cap a).Reach
  margin : j.right.Margin j.c.lam j.k (j.A.box a)
  above : j.right.Above (j.A.box a) (tx 0) (j.joint s)
  dataAt : ∀ z ∈ j.joint s, (∀ᶠ x in 𝓝 (tx 0 z), j.right.Ω x = 1) →
    j.right.DataAt (tx 0) j.c.fold z
  face : ∀ z ∈ j.joint s, j.A.W.Ω (tx 0 z) = 0 → ∃ θ : sph 2, θ.val = z

structure Pieces (a : ℝ) (s : Trim) : Prop extends j.Plan a s where
  bot : j.UnderOk
  top : j.CapOk a s

end Setup

variable {j : Setup} {a : ℝ} {s : Trim} {z : V 3}

/-! ### Seam labels -/

namespace Setup

variable {x : V 4}

theorem box_of_D (hx : x ∈ (j.cap a).D) : x ∈ j.A.box a := ⟨hx.1, hx.2.le⟩

theorem D_of_zero (ha : 0 < a) (hx : x ∈ j.A.box 0) : x ∈ (j.cap a).D :=
  ⟨hx.1, hx.2.trans_lt ha⟩

namespace Plan

variable (h : j.Plan a s)
include h

theorem acut : -j.A.δ < a := (neg_neg_of_pos h.upper.pos).trans h.apos

theorem bottom : tx 0 z ∈ j.A.box a ↔ z ∈ j.joint s := by
  rw [h.upper.bottom_box ⟨h.acut.le, h.alt.le⟩, joint, topics, h.labels_ann]
  exact and_comm

theorem entry :
    (j.cap a).entry = tx 0 '' j.joint s := by
  ext x
  constructor
  · rintro ⟨hx, ht⟩
    have he : tx 0 (sp x) = x := by rw [← ht, tx_sp]
    exact ⟨_, h.bottom.mp (he.symm ▸ hx), he⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨h.bottom.mpr hz, tx_zero ..⟩

theorem entry_D (hz : z ∈ j.joint s) :
    tx 0 z ∈ (j.cap a).D ↔ z ∈ labels s.phys := by
  have hx := (h.bottom.mpr hz).1
  rw [h.labels_phys]
  change tx 0 z ∈ j.A.K ∧ _ ↔ _ < a
  rw [and_iff_right hx]
  refine (and_iff_right h.acut).symm.trans ?_
  rw [← max_lt_iff,
    h.upper.label z hx, max_lt_iff, and_iff_right h.acut]

theorem K_bottom (hz : z ∈ j.joint s) :
    z ∈ disk ∧ j.c.sec z - rad z ≤ a := by
  rw [joint, topics, h.labels_ann] at hz
  exact ⟨hz.2, hz.1⟩

/-- We have room even at labels on the temporary side. -/
theorem through (hz : z ∈ j.joint s) :
    ∀ᶠ y in 𝓝 z, j.c.sec y - rad y < j.A.δ := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    have hr := (h.K_bottom hz).2
    rw [rad_zero, sub_zero] at hr
    have hs := h.core.section_lb 0
    have hs' : (1 : ℝ) / 1000 < 0.08 := by norm_num
    exact hs.not_ge ((sub_le_self _ h.core.b_pos.le).trans (hr.trans (h.asmall.trans hs').le))
  exact ((h.core.sec_cd hz0).continuousAt.sub (continuous_rad.continuousAt)).eventually
    (gt_mem_nhds ((h.K_bottom hz).2.trans_lt h.alt))

end Plan

theorem small_baseDisk (hz : z ∈ baseDisk) : rad z < 1 / 2 :=
  ((World.radClock_le_iff (by norm_num)).mp (show World.radClock z ≤ 1 from
    le_trans hz (by norm_num))).trans_lt
      (radius_one_lt_stop.trans (by unfold World.stop; norm_num))

namespace Bridge
open scoped RealArith

variable {S : Set (V 3)} {f} (hf : j.Bridge S f)
include hf

theorem not_baseDisk (hz : z ∈ S) : z ∉ baseDisk :=
  fun hb => (hf.far _ hz).not_ge (small_baseDisk hb).le

theorem leg (hz : z ∈ S) : 1 / 4 < World.radClock z :=
  lt_trans (by norm_num) (lt_of_not_ge (hf.not_baseDisk hz))

theorem joint (hz : z ∈ S) (s : Trim) : z ∈ j.joint s :=
  topic_leg (hf.sub hz) (by rarith [hf.leg hz])

theorem seam_eq (hz : z ∈ S) : f (tx 0 z) = j.μ z :=
  (hf.seam _ hz).eq_of_nhds

/-- Tendency of the collar map near a label, with both formulas. -/
theorem tendsto (hz : z ∈ S) : Tendsto f (𝓝 (tx 0 z)) (𝓝 (j.μ z)) :=
  hf.seam_eq hz ▸ f.continuousAt (hf.source _ hz)

end Bridge

theorem Ready.edge (h : j.Ready) (θ : sph 2) (s : Trim) : θ.val ∈ j.joint s := by
  obtain ⟨_, _, hf⟩ := h.bridge
  exact hf.joint (hf.edge θ) s

end Setup

/-! ## Attachment in a single ambient space -/

/-- Layout, including the past and cap patches and a compatible collar bridge. -/
structure Layout (j : Setup) (Y : Tab) extends BaseLayout j.under Y where
  q : OpenPartialHomeomorph (V 4) Y.N
  S : Set (V 3)
  f : OpenPartialHomeomorph (V 4) j.L.M

variable {Y : Tab}

/-- Layout after atlas correction. -/
structure Layout.Ok (L : Layout j Y) (a : ℝ) (s : Trim) : Prop
    extends j.Pieces a s, base : L.toBaseLayout.Ok j.c.lam j.k j.c.gi j.c.repaired s where
  patch : j.right.Patch Y j.k (j.A.box a) L.q
  bottom_match : ∀ z ∈ j.joint s, L.q (tx 0 z) = L.mark z
  seam : L.kernel s ∩ L.q '' j.A.box a = L.mark '' j.joint s
  collar : j.Bridge L.S L.f
  germ_edge : ∀ z ∈ L.S, L.e ∘ L.f =ᶠ[𝓝 (tx 0 z)] L.q

namespace Setup.Pieces

/-- First gluing: past to chamber. -/
private theorem first [LowerAPI] (h : j.Pieces a s) :
    ∃ Y, ∃ l : Lower j.under Y, l.Ok j.c.lam j.k j.c.gi j.c.repaired s := by
  obtain ⟨_, _, hf⟩ := h.bridge
  apply LowerAPI.lower h.payload h.bot.toOk
  intro z hz
  have hd := h.bot.mem hz
  exact h.bot.dataAt _ hd (hf.left_one _ ⟨hd, fun hz' => hf.not_baseDisk hz' hz⟩)

variable {l : Lower j.under Y} {S f}

/-- Collar for adhering the cap at outer labels. -/
private theorem collar
    (hl : l.Ok j.c.lam j.k j.c.gi j.c.repaired s) (hf : j.Bridge S f) (hz : z ∈ S) :
    tx 0 z ∈ (f.trans l.e).source ∧ (f.trans l.e) ∘ tx 0 =ᶠ[𝓝 z] l.mark := by
  have hs := hl.splice.left.source (hl.under.below.maps (hf.sub hz))
  have hs' : f (tx 0 z) ∈ l.e.source := by rw [hf.seam_eq hz]; exact hs
  exact ⟨⟨hf.source z hz, hs'⟩,
    ((hf.seam z hz).fun_comp _).trans (l.eventually_mark_leg (hf.leg hz)).symm⟩

variable [LowerAPI] [SpliceAPI] [SurfaceAPI] (h : j.Pieces a s)
include h

/-- Second gluing: lower panel to cap. -/
private theorem second (hl : l.Ok j.c.lam j.k j.c.gi j.c.repaired s) (hf : j.Bridge S f) :
    ∃ Z p q, Z.Ok j.c.lam j.k univ ∧
      Splice Y j.right Z j.k (l.kernel s) (j.A.box a) l.mark (tx 0) (j.joint s) p q ∧
      ∀ z ∈ S, p ∘ (f.trans l.e) =ᶠ[𝓝 (tx 0 z)] q := by
  have hc := hf.copy.trans hl.splice.left.toCopy
  have he : ∀ z ∈ j.joint s ∩ S, l.mark z ∈ (f.trans l.e).symm.source ∧
      (f.trans l.e).symm ∘ l.mark =ᶠ[𝓝 z] tx 0 := by
    intro z hz
    obtain ⟨hs, hm⟩ := collar hl hf hz.2
    have ht : ContinuousAt (tx 0) z := ((txCLE 3).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousAt
    refine ⟨hm.eq_of_nhds ▸ (f.trans l.e).map_source hs, (hm.symm.fun_comp _).trans ?_⟩
    exact ht.eventually ((f.trans l.e).eventually_left_inverse hs)
  have hd : ∀ z ∈ j.joint s \ S, ∃ d, Y.DataAt l.mark d z ∧ j.right.DataAt (tx 0) d z := by
    rintro z ⟨hz, hn⟩
    have hb := h.bot.dataAt _ hz.2 (hf.left_one _ ⟨hz.2, hn⟩)
    have ht := h.top.dataAt _ hz (hf.right_one _ ⟨hz.2, hn⟩ (h.bottom.mpr hz).1)
    exact ⟨_, hl.dataAt h.payload hz (fun _ => hb), ht⟩
  obtain ⟨Z, p, q, hok, hg, hgerm⟩ :=
    SpliceAPI.splice_with hl.margin_kernel h.top.margin hl.below h.top.above
      (h.bot.nonempty_topics _) hc.symm S he hd
  refine ⟨Z, p, q, hok, hg, ?_⟩
  intro z hz
  obtain ⟨hs, hm⟩ := collar hl hf hz
  have ht : Tendsto (f.trans l.e) (𝓝 (tx 0 z)) (𝓝 (l.mark z)) :=
    hm.eq_of_nhds ▸ (f.trans l.e).continuousAt hs
  refine ((hgerm _ ⟨hf.joint hz _, hz⟩).comp_tendsto ht).trans ?_
  filter_upwards [(f.trans l.e).eventually_left_inverse hs] with _ he
  exact congrArg q he

/-- Adhesion and atlas correction. -/
theorem layout :
    ∃ Y, ∃ L : Layout j Y, L.Ok a s := by
  obtain ⟨S, f, hf⟩ := h.bridge
  obtain ⟨Y, l, hl⟩ := h.first
  obtain ⟨Z, p, q, hok, hg, hgerm⟩ := h.second hl hf
  obtain ⟨Z', w, ic, hw, -, hb⟩ := (hl.copy hok hg.left).correct
  have hh := hg.trans hw (subset_univ _)
  let L : Layout j Z' := ⟨⟨(l.copy p).copy w, ic⟩, q.trans w, S, f⟩
  have hk : L.kernel s = (p.trans w) '' (l.kernel s) := by
    change ((l.copy p).copy w).kernel s = _
    rw [Lower.kernel_copy, Lower.kernel_copy, ← image_comp]
    rfl
  have hm : L.mark = p.trans w ∘ l.mark := by
    change ((l.copy p).copy w).mark = _
    rw [Lower.mark_copy, Lower.mark_copy]
    rfl
  refine ⟨Z', L, h, hb, hh.right, ?_, ?_, hf, ?_⟩
  · intro z hz
    rw [hm]
    exact (hh.match_germ z hz).eq_of_nhds.symm
  · rw [hk, hm]
    exact hh.inter
  · intro z hz
    exact (hgerm z hz).fun_comp w

end Setup.Pieces

/-! ## The wall in the layout

On shared labels on the wall, the patches intertwine with the collar as
*germs*. This lets us set a single marking, agreeing as a germ with the
marking of each piece along its entire core. It also gives the local
half-space property at the wall on the seam, away from the temporary side.
-/

section
variable {M : Mfd 4} {W : Wall M} {U : Set M}

theorem wall_local_mem (ho : W.Open U) {x} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, 0 ≤ W.Ω y → y ∈ U :=
  eventually_nhdsWithin_iff.mp (ho.mem x hx)

theorem wall_continuous {k} (h : W.Basic k U) {x} (hx : x ∈ U) :
    ContinuousAt W.Ω x := by
  obtain ⟨_, ho, hu, hc⟩ := h.cdNear
  exact (hc.cdAt (ho.mem_nhds (hu hx))).continuousAt
end

theorem Setup.Plan.edge_cap (h : j.Plan a s) (θ : sph 2) :
    tx 0 θ.val ∈ (j.cap a).D := by
  obtain ⟨_, _, hf⟩ := h.bridge
  exact (h.entry_D (h.edge θ _)).mpr
    (mem_labels_of_leg (le_trans (by norm_num) (hf.leg (hf.edge θ)).le))

theorem Setup.Plan.local_cap (h : j.Plan a s) {p} (hp : p ∈ (j.cap a).D) :
    ∀ᶠ q in 𝓝 p, 0 ≤ j.A.W.Ω q → 0 ≤ q 0 → q ∈ (j.cap a).D := by
  filter_upwards [wall_local_mem h.upper.good.isOpen (h.upper.sub hp.1),
    h.upper.local_mem _ hp.1, h.upper.cont _ hp.1 (Iio_mem_nhds hp.2)]
    with _ hU he hu hω ht
  exact ⟨he.mpr ⟨h.upper.relOpen.subset (hU hω), ht, (le_of_lt hu).trans h.alt.le⟩, hu⟩

namespace Layout

variable (L : Layout j Y)

open Classical in
/-- Return the wall to the original scale; mark by either piece. -/
def wall : Wall Y.N :=
  ⟨Y.h, fun y => Y.Ω y / j.ℓ, fun y => if y ∈ L.past then j.L.mark (L.e.symm y)
    else j.A.W.mark (L.q.symm y)⟩

/-- Possible smoothness exceptions on the chamber panel. -/
def fault (s : Trim) : Set Y.N := L.b '' blemish j.c.repaired s

namespace Ok

variable {L} {x : j.L.M} {p : V 4} {y : Y.N} (h : L.Ok a s)
include h

theorem ω_pos : 0 < L.wall.Ω y ↔ 0 < Y.Ω y :=
  div_pos_iff_of_pos_right h.lower.pos

theorem ω_nonneg : 0 ≤ L.wall.Ω y ↔ 0 ≤ Y.Ω y :=
  (le_div_iff₀ h.lower.pos).trans (by rw [zero_mul])

theorem ω_e (hx : x ∈ L.e.source) : L.wall.Ω (L.e x) = j.L.W.Ω x := by
  change Y.Ω (L.e x) / _ = _
  rw [h.splice.left.omega x hx]
  exact mul_div_cancel_left₀ _ h.lower.pos.ne'

theorem ω_q (hp : p ∈ L.q.source) : L.wall.Ω (L.q p) = j.A.W.Ω p := by
  change Y.Ω (L.q p) / _ = _
  rw [h.patch.omega p hp]
  exact mul_div_cancel_left₀ _ h.lower.pos.ne'

theorem ω_f (hp : p ∈ L.f.source) : j.L.W.Ω (L.f p) = j.A.W.Ω p :=
  mul_left_cancel₀ h.lower.pos.ne' (h.collar.copy.omega p hp)

theorem source_e (hx : x ∈ past j.L j.μ) : x ∈ L.e.source := h.splice.left.source hx

theorem mark_past (hx : x ∈ past j.L j.μ) :
    L.wall.mark (L.e x) = j.L.mark x :=
  Eq.trans (ite_eq_left (mem_image_of_mem _ hx)) (congrArg _ (L.e.left_inv (h.source_e hx)))

theorem nonneg_past (hy : y ∈ L.past) : 0 ≤ L.wall.Ω y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [h.ω_e (h.source_e hx)]
  obtain ⟨_, -, hc⟩ := hx
  exact h.lower.mg.isOpen.subset hc.left_mem

theorem nonneg_top (hp : p ∈ j.A.box a) : 0 ≤ L.wall.Ω (L.q p) := by
  rw [h.ω_q (h.patch.source hp)]
  exact h.upper.good.isOpen.subset (h.upper.sub hp.1)

theorem edge_f (θ : sph 2) : tx 0 θ.val ∈ L.f.source :=
  h.collar.source _ (h.collar.edge θ)

theorem edge_μ (θ : sph 2) : j.μ θ.val ∈ past j.L j.μ :=
  h.under.below.maps (h.collar.sub (h.collar.edge θ))

theorem edge_match (θ : sph 2) :
    L.e (j.μ θ.val) = L.q (tx 0 θ.val) := by
  rw [← h.collar.seam_eq (h.collar.edge θ)]
  exact (h.germ_edge _ (h.collar.edge θ)).eq_of_nhds

theorem in_kernel (hp : p ∈ j.A.box a) (hk : L.q p ∈ L.kernel s) :
    ∃ z ∈ j.joint s, tx 0 z = p := by
  obtain ⟨z, hz, he⟩ := h.seam.subset ⟨hk, mem_image_of_mem _ hp⟩
  exact ⟨_, hz, L.q.injOn (h.patch.source (h.bottom.mpr hz)) (h.patch.source hp)
    ((h.bottom_match z hz).trans he)⟩

/-! ### Compatibility of markings -/

theorem q_germ (hp : p ∈ j.A.box a) :
    ∀ᶠ p' in 𝓝 p, j.A.W.Ω p' = 0 → L.wall.mark (L.q p') = j.A.W.mark p' := by
  have hu := h.upper.sub hp.1
  by_cases hω : j.A.W.Ω p = 0
  swap
  · exact ((wall_continuous h.upper.good.toBasic hu).eventually_ne hω).mono
      (fun _ hn hz => (hn hz).elim)
  have hout : ∀ᶠ p' in 𝓝 p, L.q p' ∉ L.past →
      L.wall.mark (L.q p') = j.A.W.mark p' := by
    filter_upwards [L.q.eventually_left_inverse (h.patch.source hp)] with _ he hn
    exact Eq.trans (ite_eq_right hn) (congrArg _ he)
  by_cases hk : L.q p ∈ L.past
  swap
  · have hc := L.q.continuousAt (h.patch.source hp)
    filter_upwards [hout, hc (h.closed_past.isOpen_compl.mem_nhds hk)] with _ ho hn _
    exact ho hn
  obtain ⟨z, hz, rfl⟩ := h.in_kernel hp (.inl hk)
  obtain ⟨θ, rfl⟩ := h.top.face z hz hω
  have hs := h.collar.edge θ
  filter_upwards [hout, wall_local_mem h.upper.good.isOpen hu,
    L.f.open_source.mem_nhds (h.edge_f θ),
    h.germ_edge _ hs,
    h.collar.tendsto hs (L.e.open_source.mem_nhds (h.source_e (h.edge_μ θ)))]
    with p ho hu' hf hg he hω
  by_cases hk : L.q p ∈ L.past
  swap
  · exact ho hk
  rw [← hg] at hk ⊢
  exact Eq.trans (ite_eq_left hk) ((congrArg _ (L.e.left_inv he)).trans
    (h.collar.mark ⟨hf, hu' hω.ge, hω⟩))

theorem e_germ (hx : x ∈ past j.L j.μ) :
    ∀ᶠ x' in 𝓝 x, j.L.W.Ω x' = 0 → L.wall.mark (L.e x') = j.L.mark x' := by
  by_cases hd : x ∈ j.μ '' disk
  swap
  · exact (h.bot.local_before _ hx hd).mono fun _ h' hω => h.mark_past (h' hω.ge)
  obtain ⟨z, hz, rfl⟩ := hd
  by_cases hω : j.L.W.Ω (j.μ z) = 0
  swap
  · have hc := wall_continuous h.lower.mg.toBasic (h.lower.maps hz)
    exact (hc.eventually_ne hω).mono fun _ hn hz => (hn hz).elim
  obtain ⟨θ, rfl⟩ := h.bot.face z hz hω
  have hp := Setup.box_of_D (h.edge_cap θ)
  have hu := h.upper.sub hp.1
  have hs := h.collar.edge θ
  rw [← h.collar.seam_eq hs, ← L.f.map_nhds_eq (h.edge_f θ), eventually_map]
  filter_upwards [h.q_germ hp, h.germ_edge _ hs,
    L.f.open_source.mem_nhds (h.edge_f θ), wall_local_mem h.upper.good.isOpen hu]
    with p hq he hf hm hω
  rw [h.ω_f hf] at hω
  exact (congrArg L.wall.mark he).trans
    ((hq hω).trans (h.collar.mark ⟨hf, hm hω.ge, hω⟩).symm)

/-! ### Injectivity -/

theorem face_past (hy : y ∈ L.wall.face L.past) :
    ∃ x ∈ j.L.W.face (past j.L j.μ), L.e x = y ∧ j.L.mark x = L.wall.mark y := by
  obtain ⟨⟨x, hx, rfl⟩, hω⟩ := hy
  rw [h.ω_e (h.source_e hx)] at hω
  exact ⟨x, ⟨hx, hω⟩, rfl, (h.mark_past hx).symm⟩

theorem face_top (hy : y ∈ L.wall.face (L.q '' j.A.box a)) :
    ∃ p ∈ j.A.W.face (j.A.box a), L.q p = y ∧ j.A.W.mark p = L.wall.mark y := by
  obtain ⟨⟨p, hp, rfl⟩, hω⟩ := hy
  rw [h.ω_q (h.patch.source hp)] at hω
  exact ⟨p, ⟨hp, hω⟩, rfl, ((h.q_germ hp).self_of_nhds hω).symm⟩

theorem inj_past : InjOn L.wall.mark (L.wall.face L.past) := by
  have hf : j.L.W.face (past j.L j.μ) ⊆ j.L.face :=
    fun _ ⟨⟨_, _, hc⟩, hω⟩ => ⟨hc.left_mem, hω⟩
  intro v hv w hw he
  obtain ⟨x, hx, rfl, hx'⟩ := h.face_past hv
  obtain ⟨y, hy, rfl, hy'⟩ := h.face_past hw
  exact congrArg _ (h.lower.mg.injOn (hf hx) (hf hy) (hx'.trans (he.trans hy'.symm)))

theorem inj_top : InjOn L.wall.mark (L.wall.face (L.q '' j.A.box a)) := by
  have hf : j.A.W.face (j.A.box a) ⊆ j.A.W.face j.A.U :=
    fun _ hp => ⟨h.upper.sub hp.1.1, hp.2⟩
  intro v hv w hw he
  obtain ⟨x, hx, rfl, hx'⟩ := h.face_top hv
  obtain ⟨y, hy, rfl, hy'⟩ := h.face_top hw
  exact congrArg _ (h.upper.good.injOn (hf hx) (hf hy) (hx'.trans (he.trans hy'.symm)))

theorem inj_mixed {v w : Y.N} (hv : v ∈ L.wall.face L.past)
    (hw : w ∈ L.wall.face (L.q '' j.A.box a))
    (he : L.wall.mark v = L.wall.mark w) : v = w := by
  obtain ⟨x, hx, -, hx'⟩ := h.face_past hv
  obtain ⟨p, hp, -, hp'⟩ := h.face_top hw
  have hle := h.bot.wall ⟨x, hx, hx'⟩
  have hge := h.upper.dom_subset ⟨p, ⟨hp.1.1, hp.2⟩, hp'.trans he.symm⟩
  obtain ⟨θ, ht⟩ := h.lower.mark.symm.subset (le_antisymm hle hge)
  have hm := h.edge_μ θ
  have hz := (h.mark_past hm).trans ht
  have hω := (h.ω_e (h.source_e hm)).trans (h.lower.boundary θ).2
  refine (h.inj_past hv ⟨mem_image_of_mem _ hm, hω⟩ hz.symm).trans
    (h.inj_top ⟨?_, hω⟩ hw (hz.trans he))
  exact ⟨_, Setup.box_of_D (h.edge_cap θ), (h.edge_match θ).symm⟩

theorem inj_wall :
    InjOn L.wall.mark (L.wall.face L.past ∪ L.wall.face (L.q '' j.A.box a)) := by
  rintro _ (hv | hv) _ (hw | hw) he
  · exact h.inj_past hv hw he
  · exact h.inj_mixed hv hw he
  · exact (h.inj_mixed hw hv he.symm).symm
  · exact h.inj_top hv hw he

/-! ### Local fullness at the wall -/

section

variable [Lor.PathCalc]

theorem behind (hz : z ∈ L.S) :
    ∀ᶠ p in 𝓝 (tx 0 z), 0 ≤ j.A.W.Ω p → p 0 ≤ 0 → L.q p ∈ L.past := by
  have hp := (h.bottom.mpr (h.collar.joint hz s)).1
  have ht : j.right.Clock (tx 0) z (fun p => p 0) :=
    ⟨h.upper.temporal _ hp, Eventually.of_forall fun _ => tx_zero ..⟩
  have hs := h.collar.source z hz
  have hc := (ht.map h.collar.copy hs (h.top.above.cd _ (h.collar.joint hz s)).continuousAt).congr
    (h.collar.seam z hz).symm
  have hm := h.bot.local_slice z (h.collar.sub hz) _ hc
  filter_upwards [L.f.open_source.mem_nhds hs, (h.collar.tendsto hz).eventually hm,
    h.germ_edge z hz] with p hs hb he hω ht
  rw [h.ω_f hs, Function.comp_apply, L.f.left_inv hs] at hb
  exact ⟨_, hb hω ht, he⟩

theorem local_top (hy : y ∈ L.wall.face (L.q '' (j.cap a).D)) :
    ∀ᶠ y' in 𝓝 y, 0 ≤ L.wall.Ω y' → y' ∈ L.past ∪ L.q '' (j.cap a).D := by
  obtain ⟨⟨p, hp, rfl⟩, hω⟩ := hy
  have hb := Setup.box_of_D hp
  have hs := h.patch.source hb
  rw [h.ω_q hs] at hω
  rw [← L.q.map_nhds_eq hs, eventually_map]
  have behind : ∀ᶠ p' in 𝓝 p, 0 ≤ j.A.W.Ω p' → p' 0 < 0 → L.q p' ∈ L.past := by
    rcases lt_or_eq_of_le (h.upper.mem hp.1).2.1 with ht | ht
    · filter_upwards [(continuous_apply _).continuousAt.eventually (lt_mem_nhds ht)]
        with _ hv _ ht
      exact (ht.not_gt hv).elim
    obtain ⟨z, hz, rfl⟩ := h.entry.subset ⟨hb, ht.symm⟩
    obtain ⟨θ, rfl⟩ := h.top.face z hz hω
    exact (h.behind (h.collar.edge θ)).mono fun _ hb hω ht => hb hω ht.le
  filter_upwards [L.q.open_source.mem_nhds hs, h.local_cap hp, behind] with p hs hc hb hω
  rw [h.ω_q hs] at hω
  rcases lt_or_ge (p 0) 0 with ht | ht
  · exact .inl (hb hω ht)
  · exact .inr (mem_image_of_mem _ (hc hω ht))

theorem local_wall (hy : y ∈ L.wall.face (L.past ∪ L.q '' (j.cap a).D)) :
    ∀ᶠ y' in 𝓝 y, 0 ≤ L.wall.Ω y' → y' ∈ L.past ∪ L.q '' (j.cap a).D := by
  obtain ⟨hy, hω⟩ := hy
  rcases hy with ⟨x, hx, rfl⟩ | hy
  swap
  · exact h.local_top ⟨hy, hω⟩
  have hs := h.source_e hx
  by_cases hd : x ∈ j.μ '' disk
  · apply h.local_top
    refine ⟨?_, hω⟩
    rw [h.ω_e hs] at hω
    obtain ⟨z, hz, rfl⟩ := hd
    obtain ⟨θ, rfl⟩ := h.bot.face z hz hω
    exact ⟨_, h.edge_cap θ, (h.edge_match θ).symm⟩
  rw [← L.e.map_nhds_eq hs, eventually_map]
  filter_upwards [L.e.open_source.mem_nhds hs, h.bot.local_before x hx hd] with x hs hb hω
  rw [h.ω_e hs] at hω
  exact .inl (mem_image_of_mem _ (hb hω))

end

/-! ### Faults and smoothness -/

theorem fault_E (hy : y ∈ L.fault s) :
    y ∈ (L.eTile s).W ∧ ¬ IsFineE j.c.repaired (L.ec y) := by
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨⟨q, hq.1, rfl⟩, by rw [h.ec_eq (blemish_subset hq)]; exact hq.2.2⟩

variable [LowerAPI]

theorem smooth_fold (hz : z ∈ j.joint s) (hd : z ∈ interior disk)
    (hn : L.mark z ∉ L.fault s) :
    ∀ᶠ z' in 𝓝 z, ContDiffAt ℝ ∞ j.c.fold z' := by
  by_cases hb : z ∈ baseDisk
  · rw [h.mark_disk hb] at hn
    exact h.payload.smooth_top hz.1 hb (fun hω => hn ⟨_, hω, rfl⟩)
  · exact h.bot.smooth z ⟨hd, hb⟩

/-- Smoothness lift on the cap. It suffices for the causal past there to
avoid the fault set (which in the cap can occur only on the joint). -/
theorem lift_cap [Lor.PathCalc] (hp : p ∈ (j.cap a).D)
    (hn : ∀ v, Y.h.Causal (L.q '' j.A.box a) v (L.q p) → v ∉ L.fault s) :
    ∃ U, U ⊆ j.A.U ∧ j.A.W.Good ∞ U ∧ p ∈ U := by
  apply h.upper.lift _ hp.1 (hp.2.trans h.alt)
  intro z hd hc
  have hc' := h.upper.causal_box h.acut hc (Setup.box_of_D hp)
  have hz := h.bottom.mp hc'.left_mem
  apply h.smooth_fold hz hd
  rw [← h.bottom_match z hz]
  exact hn _ (h.patch.iso.map_causal' h.patch.source (mapsTo_image ..) hc')

end Ok
end Layout

/-! ## Chart upgrade

The base layout has been made smooth *as an atlas*, and its criterion
`chart_wall` accommodates charts in which **both** compact fields are smooth.
Thus even though we initially glued with finite-order patches and don't expect
smoothness at every point, we can upgrade a patch locally wherever it is itself
smooth and we avoid the possible fault set.
-/

namespace Layout.Ok

variable {L : Layout j Y} (h : L.Ok a s)
include h

private theorem smooth_copy {X : Tab} {e : OpenPartialHomeomorph X.N Y.N} {V : Set X.N}
    (he : X.Copy Y j.k e) (hr : X.h.Regular ∞ V) (hc : CdOn X.N line ∞ X.Ω V)
    (hs : V ⊆ e.source) (hn : MapsTo e V (L.fault s)ᶜ) :
    CdOn X.N Y.N ∞ e V := by
  intro x hx
  let c := (X.N.chart x).restrOpen V hr.isOpen
  have hcs : c.source ⊆ V := inter_subset_right
  have hx' : x ∈ c.source := ⟨X.N.mem x, hx⟩
  have hci : IsChart X.N ∞ c := isChart_restrOpen x hr.isOpen hr.reg
  have hck := hci.of_le (show j.k + 1 ≤ ∞ from add_le_add_left j.high 1)
  have hi := he.iso.toLocalIso.comp ((X.h.isoEmb_chart_symm hck).toLocalIso.maps
    (fun _ hz => hs (hcs (c.map_target hz))))
  let d := e.symm.trans c
  have sub : d.target ⊆ c.target := inter_subset_left
  have hd : IsChart Y.N ∞ d := by
    apply h.chart_wall
    · exact ⟨hck.cdOn.comp (he.symm.iso.cd.mono inter_subset_left) (fun _ hy => hy.2),
        hi.cd.mono sub⟩
    · exact ((hr.inChart hci hcs).mono d.open_target sub).congr
        (fun z hz => hi.cone z (sub hz))
    · exact ((hc.comp hci.symm_cdOn (fun _ hz => hcs (c.map_target hz))).mono sub).congr
        (fun _ hz => he.omega _ hz.2)
    · apply disjoint_left.mpr
      intro y hy
      rw [← e.right_inv hy.1]
      exact hn (hcs hy.2)
  have hxd : e x ∈ d.source :=
    ⟨e.map_source (hs hx), show e.symm (e x) ∈ c.source by rwa [e.left_inv (hs hx)]⟩
  apply CdAt.cdWithinAt
  refine (cdAt_iff_target hd hxd).mpr ⟨e.continuousAt (hs hx), ?_⟩
  exact (hci.cdAt hx').congr_of_eventuallyEq
    ((e.eventually_left_inverse (hs hx)).mono fun _ he => congrArg c he)

/-- Upgrade a patch on smooth parts away from faults. -/
theorem upgrade {M : Mfd 4} {W : Wall M} {e : OpenPartialHomeomorph M Y.N}
    (he : (tab W j.ℓ).Copy Y j.k e) {U S : Set M} (hw : W.Basic ∞ U)
    (hs : S ⊆ U) (hd : S ⊆ e.source) (hn : MapsTo e S (L.fault s)ᶜ) :
    ∃ g, (tab W j.ℓ).Copy Y ∞ g ∧ S ⊆ g.source ∧ (g : M → Y.N) = e := by
  obtain ⟨O, ho, hω, hc⟩ := hw.cdNear
  obtain ⟨R, hr, hg⟩ := hw.regularNear
  let V := (R ∩ O) ∩ (e.source ∩ e ⁻¹' (L.fault s)ᶜ)
  have hv : IsOpen V := (hg.isOpen.inter ho).inter
    (e.isOpen_inter_preimage h.closed_fault.isOpen_compl)
  have hs' : S ⊆ V := fun _ hx => ⟨⟨hr (hs hx), hω (hs hx)⟩, hd hx, hn hx⟩
  have hd' := h.smooth_copy he (hg.mono hv (fun _ hx => hx.1.1))
    ((cdOn_const (y := j.ℓ)).mul (hc.mono (fun _ hx => hx.1.2)))
    (fun _ hx => hx.2.1) (fun _ hx => hx.2.2)
  have hf := he.restrOpen V hv
  exact ⟨_, ⟨{ hf.iso with cd := hd'.mono inter_subset_right }, hf.omega⟩,
    (fun _ hx => ⟨hd hx, hs' hx⟩), rfl⟩

theorem upgrade_past :
    ∃ g, j.left.Copy Y ∞ g ∧ past j.L j.μ ⊆ g.source ∧ (g : j.L.M → Y.N) = L.e :=
  h.upgrade h.splice.left.toCopy h.lower.mg.toBasic
    (fun _ ⟨_, _, hc⟩ => hc.left_mem) h.splice.left.source
    (fun _ hx => h.not_fault_past (mem_image_of_mem _ hx))

end Layout.Ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build

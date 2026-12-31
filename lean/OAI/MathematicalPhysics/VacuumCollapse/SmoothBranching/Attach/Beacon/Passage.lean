module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon.Cross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Max
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse

/-!
# Reference communication across the outer transition

Implementation of `CrossAPI`. Cf. Ie–Ij. Coordinates:

* `x` in the expanding chamber
* `p` in the host cap
* `i` in the middle, with trail in the cap.

Through the layer we have the chamber coordinates, so use the lights
(`Shines`). The ramp followed by adapter keeps us within their scope:
an early point (through this strip) with side label `last` is either on
the stop or has definitely positive gap close to seam time. A chamber
signal through layer times, starting within layer and ending within
trim, maps back through the layer by the floor property, then stays
in trim by side outflow, so maps to a middle signal.

Late, i.e. from the seam on, we have a monotone label, optical in
the active region. For points reached in the test, the chamber
exclusion of negative gap gives exclusion of low gate label. To
reach a late side point, extend back slowly in this label to the seam,
then we can illuminate as before. And on the pre side we can extend
forward slowly to the gate.

These slow extensions close by exact compactness of middle futures
and pasts; they need only an infinitesimal calculation at a point in
the late part. In particular, in this version no optical extension
back through a highly tilted transition has to be controlled. For
the pre launch through the late end of the chamber we can get by
just with coarse clearance at the seam (supplied by `Shines`).

This gives exactly the signals for the finite tests in `DeckTests`,
where no dependence on the final FAR threshold is needed.

Also:
* Exact cost at active marks: from an active seam mark one can
  continue to gate without cost increase (`Route`, by further
  compactness).
* A shaft and room to signal: at *any* middle point with
  time < 1 we get the alternatives of exposure from seam, ability to
  reach an off-side (strict sublevel) gate, ability to reach all
  reached gates, or being shafted. For this we use additional post-or-pre reach tests on
  the final few chamber epochs. The shaft is still inside the
  expanding-chamber chart; the room test is available there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section
open Cone.Extensions SmoothBranching.Extensions
open scoped RealArith

/-!
## Transition from stop to final optical collar

For the creased branch we implement the outer-side transition in the
chamber with a steep short ramp. This uses:

* stop label β, already temporal;
* the quiet optical label τ at the seam;
* the corresponding radial gap g in the chamber.

First extend the label at the very back to a thin strip while staying
close to the gap throughout the chamber. Then impose a steep time cost
just behind, and take rounded maximum with β. Thus wherever this second
branch can affect the label, we're close to the seam; if the time cost is
small too, we're in fact close to the marker on the seam and τ works.
This keeps the needed radial dependence and ensures the label is weakly increasing
throughout the transition. Also the side is illuminated either as stop or
as post-gap point.

The construction makes a `Host.Graft`, allowing host adaptation (tilt to
outflow). It is used in conjunction with the strict chamber signal
brackets, leaving room to run pre and post signals through the purely
optical part. In particular we needn't maintain an optical equation in
the actual ramp.

Also code for carrying signals through the layer.
-/

section
namespace Dock
open Host World _root_.Set _root_.Filter
open scoped FastInstances FastInstances.Elementwise
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

/-- Layer and input tests. We work with one fixed set of choices, successively
adding the ingredients of the construction. -/
class Rig where
  n : ℕ
  hn : 1 ≤ n
  v : Kite
  ok : v.Ok n
  b : Bay
  sound : b.Sound n v.L v.x v.α v.a
  P : ℝ
  pin : V 3
  D : ℝ
  m : ℝ
  h : ℝ
  reach : Reach b.ge b.T b.H v.a P pin D m h

open Rig
variable [Rig]
variable {p : V 4} {y : V 3}

def d := v.a / 32
def last := 8 * d
def β (p : V 4) := last + b.r p - stop
def τ (p : V 4) := v.a / 2 - v.h p

lemma order : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn

lemma fin : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma dp : 0 < d := div_pos sound.aperture.1 (by rarith)

lemma aperture : v.a = 32 * d := by unfold d; rarith

lemma small : d < 1 / 320000 := by
  have h := sound.aperture.2
  rw [show (0.0001 : ℝ) = 1 / 10000 by norm_num] at h
  rarith [h, aperture]

lemma last_val : last = 8 * d := rfl

/-! ## Relative labels -/

lemma βcd (hp : p ∈ v.L.U) : ContDiffAt ℝ n β p :=
  (contDiffAt_const.add (sound.cd_r hp)).sub contDiffAt_const

lemma βeq (p) : β p = 8 * d + b.r p - 3 / 16 := rfl

lemma τeq (p) : τ p = v.a / 2 - v.h p := rfl

lemma gap_width (p) :
    b.r p - b.g p ∈ Ioo (136 / 1000) (183 / 1000) := by
  rw [Bay.g, sub_sub_cancel]
  convert sound.section_range _ (rad_angle _) using 2 <;> norm_num

lemma gap_high (hg : -13 * d ≤ b.g p) : 0.135 ≤ b.r p := by
  rw [show (0.135 : ℝ) = 135 / 1000 by norm_num]
  rarith [hg, small, (gap_width p).1]

lemma gap_above (p) : β p + 32 * d < b.g p := by
  rarith [small, βeq p, (gap_width p).2]

lemma gap_below (p) : b.g p < β p + 1 / 2 := by
  rarith [dp, βeq p, (gap_width p).1]

lemma sub_stop (hp : β p ≤ 9 * d) : b.r p ≤ 0.1876 := by
  rw [show (0.1876 : ℝ) = 1876 / 10000 by norm_num]
  rarith [hp, βeq p, small]

lemma near_stop (hp : -13 * d ≤ β p) : 0.1874 ≤ b.r p := by
  rw [show (0.1874 : ℝ) = 1874 / 10000 by norm_num]
  rarith [hp, βeq p, small]

/-! ## At the quiet bottom -/

lemma quiet_bounds (hp : p ∈ v.K) : 0 ≤ p 0 ∧ 0 ≤ v.h p := by
  obtain ⟨a, _, c⟩ := (ok.future.local_iff hp).self_of_nhds.mp hp
  exact ⟨a, c⟩

lemma layer_time (hp : p ∈ v.L.U) : p 0 ≤ 0 := hp.1.2.2

omit [Rig] in
lemma seam_repr (h0 : p 0 = 0) : ∃ y, p = tx 0 y :=
  ⟨sp p, by rw [← h0, tx_sp]⟩

lemma seam_mem (hp : p ∈ v.L.U) (h0 : p 0 = 0) :
    p ∈ v.K ↔ b.g p ≤ 16 * d := by
  obtain ⟨y, rfl⟩ := seam_repr h0
  have hy := hp.1.1
  rw [sp_tx] at hy
  have hr : rad y ≤ 10 * v.R := by rarith [hy, ok.small, ok.large]
  rw [ok.future.bottom, and_iff_right hr]
  rcases le_or_gt 0.135 (b.r (tx 0 y)) with h | h
  · rw [(sound.precise hp h).self_of_nhds]
    constructor <;> intro ha <;> rarith [ha, aperture]
  · have hg : b.g (tx 0 y) < -13 * d := lt_of_not_ge fun hg => h.not_ge (gap_high hg)
    exact iff_of_true (sound.aperture.1.trans (sound.low hp h)).le (by rarith [hg, dp])

/-- Optical seam band -/
def band : Set (V 4) :=
  {p | p ∈ v.L.U ∧ p ∈ v.K ∧ -13 * d ≤ b.g p}

lemma meet_zero (hU : p ∈ v.L.U) (hK : p ∈ v.K) : p 0 = 0 :=
  le_antisymm (layer_time hU) (quiet_bounds hK).1

lemma band_eq (hp : p ∈ band) : ∀ᶠ q in 𝓝 p, q 0 = 0 → τ q = b.g q := by
  obtain ⟨hU, hK, hg⟩ := hp
  obtain ⟨y, rfl⟩ := seam_repr (meet_zero hU hK)
  have ha := (ok.future.bottom.mp hK).2
  have he := sound.precise hU (gap_high hg)
  have hm : v.α y ≤ v.a := by
    rw [he.self_of_nhds]
    rarith [aperture, hg, dp]
  have hs : Tendsto sp (𝓝 (tx 0 y)) (𝓝 y) := by
    simpa only [sp_tx] using continuous_sp.tendsto (tx 0 y)
  filter_upwards [hs.eventually he, hs.eventually (ok.future.band ha hm)] with q hq hq' h0
  have hid : tx 0 (sp q) = q := by rw [← h0, tx_sp]
  rw [hid] at hq hq'
  rw [τeq, hq', hq, sub_sub_cancel]

lemma band_high (hp : p ∈ band) : -13 * d ≤ τ p := by
  rw [(band_eq hp).self_of_nhds (meet_zero hp.1 hp.2.1)]
  exact hp.2.2

lemma band_of_high (hU : p ∈ v.L.U) (hK : p ∈ v.K) (ht : -13 * d ≤ τ p) :
    p ∈ band := by
  obtain ⟨y, rfl⟩ := seam_repr (meet_zero hU hK)
  rw [τeq] at ht
  have ha : v.α y ≤ v.a := by
    by_contra! h
    rarith [ok.future.off_band hK h, aperture, ht, dp]
  have hr : 0.135 ≤ b.r (tx 0 y) := le_of_not_gt fun h => ha.not_gt (sound.low hU h)
  rw [(ok.future.band (ok.future.bottom.mp hK).2 ha).self_of_nhds,
    (sound.precise hU hr).self_of_nhds, sub_sub_cancel] at ht
  exact ⟨hU, hK, ht⟩

lemma band_closed : IsClosed band := by
  have hk := ok.future.compact.isClosed
  have hu := ok.fine.compact.isClosed
  have c : ContinuousOn b.g (v.L.U ∩ v.K) :=
    fun _ hp => (sound.cd_g hp.1).continuousAt.continuousWithinAt
  simpa only [band, inter_def, preimage, mem_ofPred_eq, mem_Ici, and_assoc] using
    c.preimage_isClosed_of_isClosed (hu.inter hk) (isClosed_Ici (a := -13 * d))

/-! ## Conormals -/

section
omit [Rig]
variable {f g : V 4 → ℝ} {p : V 4}

def cov (f : V 4 → ℝ) (p : V 4) : V 4 := fun j => pd j f p

lemma cov_dot (f) (p u) : cov f p ⬝ᵥ u = fderiv ℝ f p u := by
  rw [dotProduct_comm, fderiv_apply_eq_sum_pd]
  rfl

lemma cov_congr (he : f =ᶠ[𝓝 p] g) : cov f p = cov g p := by
  unfold cov pd
  rw [he.fderiv_eq]

lemma cov_continuous {k : ℕ∞ω} (hk : 1 ≤ k) (hf : ContDiffAt ℝ k f p) :
    ContinuousAt (cov f) p :=
  continuousAt_pi.2 fun i => (hf.pd (m := 0) i (by simpa using hk)).continuousAt

lemma dot_vert {v : V 4} (hv : sp v = 0) (u : V 4) : v ⬝ᵥ u = v 0 * u 0 := by
  rw [dotProduct, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  intro i _
  change sp v i * _ = 0
  rw [hv, Pi.zero_apply, zero_mul]

end

abbrev C (p : V 4) := Cone.ofSlice (v.c.g p)

lemma sliced (hp : p ∈ v.W) : Sliced (v.c.g p) :=
  ((ok.vacuum hp).self_of_nhds).sliced.self_of_nhds

lemma cone_cont (hp : p ∈ v.W) : ContinuousAt C p := by
  have vac := (ok.vacuum hp).self_of_nhds
  exact vac.cd_g.continuousAt.tendsto.cone_ofSlice (sliced hp)
    (vac.sliced.mono fun _ h => h.isSymm)

structure Optical (p ξ : V 4) : Prop where
  mono : (C p).mono ξ
  spatial : sp ξ ≠ 0
  glide : ∃ u, (C p).causal u ∧ u ≠ 0 ∧ ξ ⬝ᵥ u = 0

lemma optical_of_grad (hs : Sliced (v.c.g p)) (w : V 4)
    (u : V 4) (defn : u = (v.c.g p)⁻¹.mulVec w)
    (hu : 0 < u 0) (hb : bil (v.c.g p) u u = 0) : Optical p (-w) := by
  have ne : u ≠ 0 := fun h => hu.ne' (congrFun h 0)
  have hc := hs.causal_iff.mpr ⟨hb.le, hu.le⟩
  have he : -w ⬝ᵥ u = 0 := by
    rw [neg_dotProduct, ← bil_raise_right hs.det_ne, ← defn, hb, neg_zero]
  refine ⟨hs.good.mono_neg_iff.mpr ?_, ?_, u, hc, ne, he⟩
  · exact defn ▸ hc
  · intro h
    rw [dot_vert h] at he
    have hw := tx_sp (-w)
    rw [h, (mul_eq_zero.mp he).resolve_right hu.ne', tx_zero_zero] at hw
    apply ne
    rw [defn, neg_eq_zero.mp hw.symm, Matrix.mulVec_zero]

lemma optical_τ (hp : p ∈ v.K) (ht : -16 * d ≤ τ p) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ n τ q ∧ Optical q (cov τ q) := by
  have ha : v.h p ≤ v.a := by rarith [ht, τeq p, aperture]
  have hw : p ∈ v.W := .inl (.inl hp)
  filter_upwards [ok.future.optical hp ha, (ok.vacuum hw).self_of_nhds.sliced]
    with q hq hs
  refine ⟨contDiffAt_const.sub hq.1, ?_⟩
  have e : cov τ q = -cov v.h q := by
    unfold τ cov pd
    rw [fderiv_const_sub]
    rfl
  rw [e]
  exact optical_of_grad hs _ _ rfl hq.2.1 hq.2.2

/-! ## Rear continuation -/

/-- Extends the optical band to a label through the chamber, not itself
monotone but close in value to the gap. -/
class Rear where
  back : V 4 → ℝ
  back_cd {p : V 4} : p ∈ v.L.U → ContDiffAt ℝ n back p
  back_close (p : V 4) : b.g p - d ≤ back p ∧ back p ≤ b.g p + d
  back_seam (p : V 4) : p 0 = 0 → back p = b.g p
  back_exact {p : V 4} : p ∈ band → back =ᶠ[𝓝 p] τ

def patch : Set (V 4) :=
  {p | ContDiffAt ℝ n τ p ∧ |τ p - b.g p| < d ∧ (p 0 = 0 → τ p = b.g p)}

lemma patch_mem (hp : p ∈ band) : p ∈ interior patch := by
  have h := optical_τ hp.2.1 (by rarith [band_high hp, dp])
  have e := (band_eq hp).self_of_nhds (meet_zero hp.1 hp.2.1)
  have d0 : |τ p - b.g p| < d := by rw [e, sub_self, abs_zero]; exact dp
  have c := h.self_of_nhds.1.continuousAt.sub (sound.cd_g hp.1).continuousAt
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [h, c.abs.eventually (gt_mem_nhds d0), band_eq hp] with q hq hq' he
  exact ⟨hq.1, hq', he⟩

lemma cutoff :
    ∃ φ : V 4 → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, φ x ∈ Icc 0 1) ∧
      (∀ p ∈ band, ∀ᶠ q in 𝓝 p, φ q = 1) ∧ (∀ p ∉ patch, ∀ᶠ q in 𝓝 p, φ q = 0) := by
  obtain ⟨φ, h0, h1, hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ (V 4)) (n := ⊤) isOpen_interior.isClosed_compl band_closed
    (disjoint_left.mpr fun _ h h' => h (patch_mem h'))
  exact ⟨φ, φ.contMDiff.contDiff, hb, fun _ hp => h1.filter_mono (nhds_le_nhdsSet hp),
    fun p hp => h0.filter_mono (nhds_le_nhdsSet
      (show p ∈ (interior patch)ᶜ from fun h => hp (interior_subset h)))⟩

lemma rear : Nonempty Rear := by
  obtain ⟨φ, c, hb, h1, h0⟩ := cutoff
  refine ⟨⟨fun p => b.g p + φ p * (τ p - b.g p), ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    have cg := sound.cd_g hp
    by_cases h : p ∈ patch
    · exact cg.add (((c.of_le fin).contDiffAt).mul (h.1.sub cg))
    apply cg.congr_of_eventuallyEq
    filter_upwards [h0 p h] with q hq
    rw [hq, zero_mul, add_zero]
  · intro p
    have le : |φ p * (τ p - b.g p)| ≤ d := by
      by_cases h : p ∈ patch
      · rw [abs_mul, abs_of_nonneg (hb p).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hb p).2).trans h.2.1.le
      · rw [(h0 p h).self_of_nhds, zero_mul, abs_zero]
        exact dp.le
    obtain ⟨a, b⟩ := abs_le.mp le
    exact ⟨by rarith [a], by rarith [b]⟩
  · intro p hp
    by_cases h : p ∈ patch
    · rw [h.2.2 hp, sub_self, mul_zero, add_zero]
    · rw [(h0 p h).self_of_nhds, zero_mul, add_zero]
  · intro p hp
    filter_upwards [h1 p hp] with q hq
    rw [hq, one_mul, add_sub_cancel]

/-! ## Strip and slope -/

def ds : V 4 := Pi.single 0 1

def spoke (p : V 4) := tx 0 (sp p)

lemma one : (n : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le order).ne'

lemma at_end (hp : p ∈ v.L.U) (hs : b.e p ∈ b.slab) (h0 : p 0 = 0) :
    b.e p 0 = b.T := sound.slab_seam hs (by rw [sound.ie hp, h0])

lemma ds_positive (hp : p ∈ v.L.U) : (C p).temporal ds :=
  (sliced (.inl (.inr hp))).temporal

variable [Rear]
open Dock.Rear

lemma rear_deriv (hp : p ∈ v.L.U) (h0 : p 0 = 0) :
    cov back p ⬝ᵥ spoke p = fderiv ℝ b.g p (spoke p) := by
  have he : sp (cov back p - cov b.g p) = 0 := by
    obtain ⟨y, rfl⟩ := seam_repr h0
    have e : (fun x => back (tx 0 x)) = fun x => b.g (tx 0 x) :=
      funext fun _ => back_seam _ rfl
    rw [sp_sub, sub_eq_zero]
    funext i
    change pd i.succ _ _ = pd i.succ _ _
    rw [← pd_tx_right ((back_cd hp).differentiableAt one),
      ← pd_tx_right ((sound.cd_g hp).differentiableAt one), e]
  rw [← cov_dot, ← sub_eq_zero, ← sub_dotProduct, dot_vert he, spoke, tx_zero, mul_zero]

structure Close (p : V 4) : Prop where
  time : 0 < b.e p 0
  off : b.T - D < b.e p 0
  post : b.T - h ≤ b.e p 0
  inward : cov back p ⬝ᵥ spoke p < 0
  optical : b.g p ≤ 13 * d → Optical p (cov back p)

lemma close_seam (hp : p ∈ v.L.U) (h0 : p 0 = 0) (hg : -13 * d ≤ b.g p) :
    ∀ᶠ q in 𝓝 p, Close q := by
  have hr := gap_high hg
  have ht := at_end hp (sound.high hp hr) h0
  have he : Tendsto (fun q => b.e q 0) (𝓝 p) (𝓝 b.T) :=
    ht ▸ ((continuous_apply 0).tendsto _).comp (sound.cde hp).continuousAt
  have hi : cov back p ⬝ᵥ spoke p < 0 := (rear_deriv hp h0).trans_lt (sound.inward hp hr).2
  have cs : Continuous spoke := continuous_const.tx continuous_sp
  have ci := (cov_continuous order (back_cd hp)).dotProduct cs.continuousAt
  have opt : ∀ᶠ q in 𝓝 p, b.g q ≤ 13 * d → Optical q (cov back q) := by
    rcases le_or_gt (b.g p) (13 * d) with hl | hl
    · have hk := (seam_mem hp h0).mpr (by rarith [hl, dp])
      have hm : p ∈ band := ⟨hp, hk, hg⟩
      have ho := optical_τ hk (by rarith [band_high hm, dp])
      filter_upwards [ho, (back_exact hm).eventuallyEq_nhds] with q hq e _
      exact cov_congr e ▸ hq.2
    exact ((sound.cd_g hp).continuousAt.eventually (lt_mem_nhds hl)).mono
      (fun _ h h' => False.elim (h.not_ge h'))
  filter_upwards [he.eventually (lt_mem_nhds sound.time),
    he.eventually (lt_mem_nhds (sub_lt_self _ reach.delay.1)),
    he.eventually (le_mem_nhds (sub_lt_self _ reach.width)),
    ci.eventually (gt_mem_nhds hi), opt] with q t u w i o
  exact ⟨t, u, w, i, o⟩

class Slope where
  N : ℝ
  positive : 0 < N
  steep {p : V 4} : p ∈ v.L.U → (C p).temporal (cov back p + N • ds)
  strip {p : V 4} : p ∈ v.L.U → -(N * p 0) ≤ 2 → -13 * d ≤ b.g p → Close p

lemma steep_small : ∀ᶠ ε : ℝ in 𝓝 0, ∀ p ∈ v.L.U,
    (C p).temporal (ε • cov back p + ds) := by
  refine ok.fine.compact.eventually_forall_of_forall_eventually fun p hp => ?_
  have hc := cone_cont (p := p) (.inl (.inr hp))
  have hd := cov_continuous order (back_cd hp)
  have ts := continuous_snd.tendsto ((0 : ℝ), p)
  have tf := continuous_fst.tendsto ((0 : ℝ), p)
  apply (hc.tendsto.comp ts).eventually_temporal
    ((tf.smul (hd.tendsto.comp ts)).add (tendsto_const_nhds (x := ds)))
  simpa only [zero_smul, zero_add] using ds_positive hp

lemma strip_small : ∀ᶠ ε : ℝ in 𝓝 0, ∀ p ∈ v.L.U,
    -2 * ε ≤ p 0 → -13 * d ≤ b.g p → Close p := by
  refine ok.fine.compact.eventually_forall_of_forall_eventually fun p hp => ?_
  have ts := continuous_snd.tendsto ((0 : ℝ), p)
  rcases (layer_time hp).eq_or_lt with h0 | h0
  · rcases le_or_gt (-13 * d) (b.g p) with hg | hg
    · exact (ts.eventually (close_seam hp h0 hg)).mono fun _ hc _ _ => hc
    have h := (sound.cd_g hp).continuousAt.eventually (gt_mem_nhds hg)
    exact (ts.eventually h).mono fun _ hl _ hg => False.elim (hl.not_ge hg)
  have te := (continuous_fst.tendsto ((0 : ℝ), p)).const_mul (-2)
  have t := ((continuous_apply (0 : Fin 4)).tendsto p).comp ts
  have ht := t.eventually_lt te (by simpa only [mul_zero] using h0)
  exact ht.mono fun _ hl he => False.elim (hl.not_ge he)

lemma slope : Nonempty Slope := by
  obtain ⟨ε, ⟨h1, h2⟩, hp⟩ := (((steep_small.and strip_small).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hp
  refine ⟨⟨ε⁻¹, inv_pos.mpr hε, fun hp => ?_, fun hp h => h2 _ hp ?_⟩⟩
  · simpa only [smul_add, inv_smul_smul₀ hε.ne'] using (h1 _ hp).smul (inv_pos.mpr hε)
  · rw [← mul_neg, inv_mul_le_iff₀ hε] at h
    rarith [h]

/-! ## Mixing active branches -/

section
omit [Rear]

structure Speed (p : V 4) (wide : Prop) (ξ : V 4) : Prop where
  mono : (C p).mono ξ
  inward : ξ ⬝ᵥ spoke p < 0
  firm : ¬ wide → (C p).temporal ξ

variable {W : Prop} {ξ ζ : V 4}

lemma Speed.spatial (h : Speed p W ξ) : sp ξ ≠ 0 :=
  fun he => h.inward.ne (by rw [dot_vert he, spoke, tx_zero, mul_zero])

lemma Speed.mix {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hξ : Speed p W ξ) (hζ : Speed p W ζ) : Speed p W (a • ξ + b • ζ) where
  mono := (hξ.mono.smul ha.le).add (hζ.mono.smul hb.le)
  inward := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
    exact add_neg (mul_neg_of_pos_of_neg ha hξ.inward) (mul_neg_of_pos_of_neg hb hζ.inward)
  firm h := ((hξ.firm h).smul ha).add ((hζ.firm h).smul hb)

variable {f g : V 4 → ℝ} {ε : ℝ}

omit [Rig] in
lemma cov_mx (he : 0 < ε) (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    cov (fun q => mx ε (f q) (g q)) p =
      wx ε (f p) (g p) • cov f p + (1 - wx ε (f p) (g p)) • cov g p := by
  unfold cov pd
  rw [fderiv_mx he hf hg]
  rfl

lemma speed_mx (he : 0 < ε)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (h₁ : mx ε (f p) (g p) ≤ f p + ε → Speed p W (cov f p))
    (h₂ : mx ε (f p) (g p) ≤ g p + ε → Speed p W (cov g p)) :
    Speed p W (cov (fun q => mx ε (f q) (g q)) p) := by
  rw [cov_mx he hf hg]
  have x (h : 0 < wx ε (f p) (g p)) : Speed p W (cov f p) := by
    apply h₁
    by_contra! ha
    rw [mx_reaches_right he ha.le] at ha
    exact h.ne' (wx_right he ha.le)
  have y (h : wx ε (f p) (g p) < 1) : Speed p W (cov g p) := by
    apply h₂
    by_contra! ha
    rw [mx_reaches_left he ha.le] at ha
    exact h.ne (wx_left he ha.le)
  obtain ⟨h0, h1⟩ := wx_mem ε (f p) (g p)
  rcases h0.eq_or_lt with h | h
  · rw [← h, zero_smul, sub_zero, one_smul, zero_add]
    exact y (h.symm.trans_lt zero_lt_one)
  rcases h1.eq_or_lt with h' | h'
  · rw [h', one_smul, sub_self, zero_smul, add_zero]
    exact x h
  exact Speed.mix h (sub_pos.mpr h') (x h) (y h')

lemma speed_β (hp : p ∈ v.L.U) (hl : -13 * d ≤ β p) (hu : β p ≤ 9 * d) :
    Speed p W (cov β p) := by
  have e : cov β p = cov b.r p := by
    funext i
    exact (pd_sub_const _).trans (pd_const_add _)
  rw [e]
  have cg := (ok.chamber hp).self_of_nhds.1
  have ht : (C p).temporal (cov b.r p) := by
    rw [C, cg]
    exact sound.stop hp ⟨near_stop hl, sub_stop hu⟩
  refine ⟨ht.mono, ?_, fun _ => ht⟩
  rw [cov_dot]
  exact (sound.inward hp (gap_high (by rarith [hl, dp, gap_above p]))).1

end

/-! ## Ramp -/

variable [Slope]
open Slope

def cost (p : V 4) := -N * p 0 - d / 4

def ramp (p : V 4) := mx (d / 8) (cost p) 0

def mask (p : V 4) := Real.smoothTransition ((3 * d - ramp p) / d)

omit [Rear] [Slope] in
lemma eighth : 0 < d / 8 := by rarith [dp]

lemma ramp_nonneg (p) : 0 ≤ ramp p := right_le_mx eighth _ _

lemma cost_cd (p) : ContDiffAt ℝ n cost p :=
  (contDiffAt_const.mul (contDiff_apply ..).contDiffAt).sub contDiffAt_const

lemma ramp_cd (p) : ContDiffAt ℝ n ramp p :=
  cd_mx fin _ (cost_cd p) contDiffAt_const

lemma mask_cd (p) : ContDiffAt ℝ n mask p :=
  (Real.smoothTransition.contDiff.of_le fin).contDiffAt.comp p
    ((contDiffAt_const.sub (ramp_cd p)).div_const _)

lemma ramp_seam (h0 : 0 ≤ p 0) : ramp =ᶠ[𝓝 p] (fun _ => 0) :=
  mx_right_germ eighth (cost_cd p).continuousAt continuousAt_const
    (by dsimp [cost]; rarith [positive * h0, dp])

lemma rear_strip (hp : p ∈ v.L.U) (hr : ramp p ≤ 1) (hg : -13 * d ≤ b.g p) :
    Close p := by
  have hc : cost p ≤ 1 := (left_le_mx eighth _ _).trans hr
  unfold cost at hc
  exact strip hp (by rarith [hc, small]) hg

lemma mask_range (p) : mask p ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma mask_off (hr : 3 * d < ramp p) : ∀ᶠ q in 𝓝 p, mask q = 0 :=
  ((ramp_cd p).continuousAt.eventually (le_mem_nhds hr)).mono fun _ h =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) dp.le)

def Wide (p : V 4) : Prop := ∀ᶠ q in 𝓝 p, mask q = 1

lemma mask_on (hr : ramp p ≤ d) : Wide p :=
  have h : ramp p < 2 * d := by rarith [hr, dp]
  ((ramp_cd p).continuousAt.eventually (ge_mem_nhds h)).mono fun _ hq =>
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ dp).mpr (by rarith [hq]))

lemma cov_cost (p) : cov cost p = -N • ds := by
  funext i
  unfold cov cost
  rw [pd_sub_const, pd_const_mul, pd_proj]
  simp only [Pi.smul_apply, ds, Pi.single_apply, smul_eq_mul, eq_comm]

lemma ramp_slope (p) :
    ∃ u, cov ramp p = -(u • ds) ∧ 0 ≤ u ∧ (d ≤ ramp p → u = N) := by
  have w := wx_mem (d / 8) (cost p) 0
  refine ⟨wx (d / 8) (cost p) 0 * N, ?_, mul_nonneg w.1 positive.le, fun hr => ?_⟩
  · have e : cov (fun _ => 0) p = 0 := funext fun _ => pd_const _
    unfold ramp
    rw [cov_mx eighth ((cost_cd p).differentiableAt one) (differentiableAt_const 0),
      e, smul_zero, add_zero, cov_cost, neg_smul, smul_neg, mul_smul]
  · have h : 0 + d / 8 ≤ ramp p := by rarith [hr, dp]
    have he : ramp p = cost p := mx_reaches_left eighth h
    rw [he] at h
    rw [wx_left eighth h, one_mul]

/-! ## Bridge in the chamber -/

def σ (p : V 4) := back p - ramp p
def label (p : V 4) := mx d (β p) (σ p)

lemma σcd (hp : p ∈ v.L.U) : ContDiffAt ℝ n σ p :=
  (back_cd hp).sub (ramp_cd p)

lemma label_cd (hp : p ∈ v.L.U) : ContDiffAt ℝ n label p :=
  cd_mx fin _ (βcd hp) (σcd hp)

lemma β_le (p) : β p ≤ label p := left_le_mx dp _ _

lemma σ_le (p) : σ p ≤ label p := right_le_mx dp _ _

lemma σ_lo (p) : b.g p - d - ramp p ≤ σ p := sub_le_sub_right (back_close p).1 _

lemma σ_hi (p) : σ p ≤ b.g p + d - ramp p := sub_le_sub_right (back_close p).2 _

lemma label_hi (p) : label p ≤ b.g p + d := by
  rcases le_total (label p) (β p + d) with h | h
  · rarith [h, gap_above p, dp]
  · have e : label p = σ p := mx_reaches_right dp h
    rarith [e, σ_hi p, ramp_nonneg p]

lemma σ_far (hr : 1 ≤ ramp p) : σ p + 2 * d ≤ β p := by
  rarith [σ_hi p, gap_below p, small, hr]

lemma speed_σ (hp : p ∈ v.L.U)
    (hg : -13 * d ≤ b.g p) (hr : ramp p ≤ 1) (hu : σ p ≤ 9 * d) :
    Speed p (Wide p) (cov σ p) := by
  have hc := rear_strip hp hr hg
  obtain ⟨u, eu, hu0, hN⟩ := ramp_slope p
  have e : cov σ p = cov back p - cov ramp p := funext fun _ =>
    pd_fun_sub ((back_cd hp).differentiableAt one) ((ramp_cd p).differentiableAt one)
  rw [e, eu, sub_neg_eq_add]
  have inward : (cov back p + u • ds) ⬝ᵥ spoke p < 0 := by
    have z : ds ⬝ᵥ spoke p = 0 := by rw [ds, single_one_dotProduct]; rfl
    rw [add_dotProduct, smul_dotProduct, z, smul_zero, add_zero]
    exact hc.inward
  rcases le_total d (ramp p) with hd | hd
  · have ht : (C p).temporal (cov back p + u • ds) := by
      rw [hN hd]
      exact steep hp
    exact ⟨ht.mono, inward, fun _ => ht⟩
  have op := hc.optical (by rarith [σ_lo p, hu, hd, dp])
  exact ⟨op.mono.add ((ds_positive hp).mono.smul hu0), inward,
    fun h => False.elim (h (mask_on hd))⟩

lemma label_speed (hp : p ∈ v.L.U) (hl : -8 * d ≤ label p) (hu : label p ≤ 9 * d) :
    Speed p (Wide p) (cov label p) := by
  apply speed_mx dp ((βcd hp).differentiableAt one) ((σcd hp).differentiableAt one)
  · intro (h : label p ≤ _)
    exact speed_β hp (by rarith [h, hl, dp]) ((β_le p).trans hu)
  · intro (h : label p ≤ _)
    refine speed_σ hp (by rarith [hl, label_hi p, dp]) ?_ ((σ_le p).trans hu)
    exact le_of_not_gt fun hr => by rarith [σ_far hr.le, β_le p, h, dp]

lemma label_seam (hp : p ∈ v.L.U) (h0 : p 0 = 0) :
    label =ᶠ[𝓝 p] back := by
  have e : σ =ᶠ[𝓝 p] back := (ramp_seam h0.ge).mono fun _ h => by rw [σ, h, sub_zero]
  have h : β p + d ≤ σ p := by
    rw [e.self_of_nhds, back_seam p h0]
    rarith [gap_above p, dp]
  exact (mx_right_germ dp (βcd hp).continuousAt (σcd hp).continuousAt h).trans e

lemma label_gap (hp : p ∈ v.L.U) (h0 : p 0 = 0) : label p = b.g p :=
  (label_seam hp h0).self_of_nhds.trans (back_seam p h0)

lemma freeze (hp : p ∈ v.L.U) (hr : 1 ≤ ramp p) :
    label =ᶠ[𝓝 p] β ∧ (∀ᶠ q in 𝓝 p, mask q = 0) :=
  ⟨mx_left_germ dp (βcd hp).continuousAt (σcd hp).continuousAt (by rarith [σ_far hr, dp]),
    mask_off (by rarith [hr, small])⟩

lemma label_dichotomy (hp : p ∈ v.L.U) (hl : -8 * d ≤ label p) :
    (label =ᶠ[𝓝 p] β ∧ (∀ᶠ q in 𝓝 p, mask q = 0)) ∨ Close p := by
  rcases le_total 1 (ramp p) with hr | hr
  · exact .inl (freeze hp hr)
  exact .inr (rear_strip hp hr (by rarith [hl, label_hi p, dp]))

/-- If the mask will permit tilt here, β is not competitive. -/
lemma label_mask (hm : mask p ≠ 0) : β p + 2 * d ≤ label p := by
  have hr : ramp p ≤ 3 * d := le_of_not_gt fun hr => hm (mask_off hr).self_of_nhds
  rarith [σ_lo p, gap_above p, σ_le p, dp, hr]

/-! ## Clamping low

Smooth the low end, where no finer control is needed; in particular
on the whole quiet side we still have causal monotonicity.
-/

section
omit [Rear] [Slope]

def clamp (x : ℝ) := mx d x (-10 * d)

variable {x : ℝ} {f : V 4 → ℝ}

lemma le_clamp (x) : x ≤ clamp x := left_le_mx dp _ _

lemma clamp_lo (hx : x ≤ -11 * d) : clamp x = -10 * d :=
  mx_right dp (by rarith [hx])

lemma clamp_hi (hx : -9 * d ≤ clamp x) : clamp x = x :=
  mx_reaches_left dp (by change _ ≤ clamp x; rarith [hx])

lemma clamp_cd (hf : ContDiffAt ℝ n f p) :
    ContDiffAt ℝ n (clamp ∘ f) p :=
  cd_mx fin _ hf contDiffAt_const

lemma clamp_mono (hf : ContDiffAt ℝ n f p) (hm : (C p).mono (cov f p)) :
    (C p).mono (cov (clamp ∘ f) p) := by
  have e : cov (fun _ => -10 * d) p = 0 := funext fun _ => pd_const _
  unfold clamp Function.comp
  rw [cov_mx dp (hf.differentiableAt one) (differentiableAt_const _), e, smul_zero, add_zero]
  exact hm.smul (wx_mem ..).1

def hush : V 4 → ℝ := fun _ => -10 * d

lemma hush_low (hp : p ∈ v.K) (ht : τ p < -13 * d) :
    clamp ∘ τ =ᶠ[𝓝 p] hush := by
  have h : ∀ᶠ q in 𝓝 p, τ q ≤ -13 * d := by
    rcases le_or_gt (-16 * d) (τ p) with h | h
    · exact (optical_τ hp h).self_of_nhds.1.continuousAt.eventually (ge_mem_nhds ht)
    · have hh : v.a < v.h p := by rarith [aperture, h, τeq p]
      filter_upwards [ok.future.outside hp hh] with q hq
      rarith [hq, τeq q, aperture, dp]
  exact h.mono fun _ hq => clamp_lo (by rarith [hq, dp])

lemma clamp_quiet (hp : p ∈ v.K) :
    ContDiffAt ℝ n (clamp ∘ τ) p ∧ (C p).mono (cov (clamp ∘ τ) p) := by
  rcases le_or_gt (-13 * d) (τ p) with ht | ht
  · obtain ⟨hc, ho⟩ := (optical_τ hp (by rarith [ht, dp])).self_of_nhds
    exact ⟨clamp_cd hc, clamp_mono hc ho.mono⟩
  have e := hush_low hp ht
  refine ⟨contDiffAt_const.congr_of_eventuallyEq e, ?_⟩
  have z : cov hush p = 0 := funext fun _ => pd_const _
  rw [cov_congr e, z]
  exact Cone.mono_zero _
abbrev tail := wedge v.m v.R

lemma tail_closed [Static.API] : IsClosed tail :=
  closed_wedge ok.future.mass ok.future.radius

lemma off_tail (hp : p ∈ v.L.U) : p ∉ tail :=
  fun h => ok.fine.small.not_ge (h.1.trans hp.1.1)

lemma quiet_outer_low (hp : p ∈ v.K) (h0 : p 0 = 0) (hr : v.L.D < rad (sp p)) :
    τ p < -13 * d := by
  obtain ⟨y, rfl⟩ := seam_repr h0
  rw [sp_tx] at hr
  have h := ok.future.off_band hp (sound.outer hr)
  rw [τeq]
  rarith [h, aperture, dp]

end

lemma match_seam (hU : p ∈ v.L.U) (hK : p ∈ v.K) :
    clamp ∘ label =ᶠ[𝓝 p] clamp ∘ τ := by
  have h0 := meet_zero hU hK
  rcases le_or_gt (-13 * d) (b.g p) with hg | hg
  · have hb : p ∈ band := ⟨hU, hK, hg⟩
    exact ((label_seam hU h0).trans (back_exact hb)).fun_comp clamp
  have ht : τ p < -13 * d := lt_of_not_ge fun ht => hg.not_ge (band_of_high hU hK ht).2.2
  have hl : label p < -11 * d := by rw [label_gap hU h0]; rarith [hg, dp]
  refine EventuallyEq.trans ?_ (hush_low hK ht).symm
  exact ((label_cd hU).continuousAt.eventually (ge_mem_nhds hl)).mono fun _ => clamp_lo

/-! ## Joined label -/

class Join where
  l : V 4 → ℝ
  onU {p : V 4} : p ∈ v.L.U → l =ᶠ[𝓝 p] clamp ∘ label
  onK {p : V 4} : p ∈ v.K → l =ᶠ[𝓝 p] clamp ∘ τ
  onTail {p : V 4} : p ∈ tail → l =ᶠ[𝓝 p] (fun _ => -10 * d)

lemma join [Static.API] : Nonempty Join := by
  obtain ⟨f, fK, fU⟩ := joint_closed ok.future.compact.isClosed ok.fine.compact.isClosed
    (fun _ hp => (match_seam hp.2 hp.1).symm)
  have agree : ∀ p ∈ v.core ∩ tail, f =ᶠ[𝓝 p] hush := by
    rintro p ⟨hK|hU, hp⟩
    · have h0 := le_antisymm hp.2.1 (quiet_bounds hK).1
      exact (fK p hK).trans (hush_low hK (quiet_outer_low hK h0 (ok.fine.small.trans_le hp.1)))
    · exact False.elim (off_tail hU hp)
  obtain ⟨l, lf, lt⟩ := joint_closed ok.toStart.compact_core.isClosed tail_closed agree
  exact ⟨⟨l, fun hp => (lf _ (.inr hp)).trans (fU _ hp),
    fun hp => (lf _ (.inl hp)).trans (fK _ hp), fun hp => lt _ hp⟩⟩

open Join
variable [Join]

def G : Graft where
  low := -8 * d
  lo := -7 * d
  last := last
  hi := 9 * d
  l := l
  P := mask
  closed := false

lemma cd (hp : p ∈ v.W) : ContDiffAt ℝ n l p := by
  rcases hp with (hp|hp)|hp
  · exact (clamp_quiet hp).1.congr_of_eventuallyEq (onK hp)
  · exact (clamp_cd (label_cd hp)).congr_of_eventuallyEq (onU hp)
  · exact contDiffAt_const.congr_of_eventuallyEq (onTail hp)

lemma seam (hp : p ∈ v.L.U) (h0 : p 0 = 0) : l p = clamp (b.g p) := by
  rw [(onU hp).self_of_nhds, Function.comp_apply, label_gap hp h0]

lemma tail_low (hp : p ∈ tail) : l p < -8 * d := by
  rw [(onTail hp).self_of_nhds]
  rarith [dp]

lemma quiet_outer (hp : p ∈ v.K) (h0 : p 0 = 0) (hr : v.L.D < rad (sp p)) :
    l p < -8 * d := by
  have e := (onK hp).trans (hush_low hp (quiet_outer_low hp h0 hr))
  rw [e.self_of_nhds, hush]
  rarith [dp]

lemma release {f : V 4 → ℝ} (e : l =ᶠ[𝓝 p] clamp ∘ f)
    (c : ContinuousAt l p) (hl : -8 * d ≤ l p) : l =ᶠ[𝓝 p] f := by
  have h : -9 * d < l p := by rarith [hl, dp]
  filter_upwards [e, c.eventually (le_mem_nhds h)] with q he hq
  exact he.trans (clamp_hi (hq.trans_eq he))

lemma release_U (hp : p ∈ v.L.U) (hl : -8 * d ≤ l p) : l =ᶠ[𝓝 p] label :=
  release (onU hp) (cd (.inl (.inr hp))).continuousAt hl

lemma release_K (hp : p ∈ v.K) (hl : -8 * d ≤ l p) : l =ᶠ[𝓝 p] τ :=
  release (onK hp) (cd (.inl (.inl hp))).continuousAt hl

lemma optical (hp : p ∈ v.K) (hl : -8 * d ≤ l p) : Optical p (cov l p) := by
  have e := release_K hp hl
  have ht : -16 * d ≤ τ p := by rarith [e.self_of_nhds, hl, dp]
  rw [cov_congr e]
  exact (optical_τ hp ht).self_of_nhds.2

def late : Set (V 4) := v.K ∪ tail

lemma late_mono (hp : p ∈ late) : (C p).mono (cov l p) := by
  rcases hp with hp|hp
  · rw [cov_congr (onK hp)]
    exact (clamp_quiet hp).2
  have e : cov (fun _ => -10 * d) p = 0 := funext fun _ => pd_const _
  rw [cov_congr (onTail hp), e]
  exact Cone.mono_zero _

lemma β_le_l (hp : p ∈ v.L.U) : β p ≤ l p := by
  rw [(onU hp).self_of_nhds]
  exact (β_le p).trans (le_clamp _)

lemma gap_bound (hp : p ∈ v.L.U) (hl : -8 * d ≤ l p) : l p ≤ b.g p + d :=
  (release_U hp hl).self_of_nhds.trans_le (label_hi p)

lemma high (hp : p ∈ v.L.U) (hl : -8 * d ≤ l p) : 0.135 ≤ b.r p :=
  gap_high (by rarith [gap_bound hp hl, hl, dp])

lemma illuminate (hp : p ∈ v.L.U) (hl : -8 * d ≤ l p) :
    (l =ᶠ[𝓝 p] β ∧ (∀ᶠ q in 𝓝 p, mask q = 0)) ∨ Close p := by
  have e := release_U hp hl
  exact (label_dichotomy hp (hl.trans_eq e.self_of_nhds)).imp_left
    fun h => ⟨e.trans h.1, h.2⟩

lemma mask_gap (hp : p ∈ v.L.U) (h : mask p ≠ 0) : β p + 2 * d ≤ l p := by
  rw [(onU hp).self_of_nhds]
  exact (label_mask h).trans (le_clamp _)

lemma top (hp : p ∈ v.L.U) (hl : -8 * d ≤ l p) (h : b.e p 0 = 0) :
    l =ᶠ[𝓝 p] β ∧ (∀ᶠ q in 𝓝 p, mask q = 0) :=
  (illuminate hp hl).resolve_right fun c => c.time.ne' h

lemma speed (hp : p ∈ v.core) (hl : -8 * d ≤ l p) (hu : l p ≤ 9 * d) :
    (C p).mono (cov l p) ∧ sp (cov l p) ≠ 0 ∧
      ((C p).temporal (cov l p) ∨ Wide p) := by
  rcases hp with hp | hp
  · have op := optical hp hl
    have hr := (ramp_seam (quiet_bounds hp).1).self_of_nhds
    exact ⟨op.mono, op.spatial, .inr (mask_on (hr.trans_le dp.le))⟩
  have e := release_U hp hl
  rw [cov_congr e]
  rw [e.self_of_nhds] at hl hu
  have hs := label_speed hp hl hu
  exact ⟨hs.mono, hs.spatial, or_iff_not_imp_right.mpr hs.firm⟩

/-! ## Base points -/

section
omit [Rear] [Slope] [Join]

lemma mark_cont : Continuous v.mark :=
  (ok.fine.cd.continuous.tx continuous_id).comp v.x.continuous

lemma quiet_base_zero (hp : v.L.base y ∈ v.K) : v.L.base y 0 = 0 :=
  le_antisymm (ok.fine.nonpos _) (quiet_bounds hp).1

lemma quiet_base_both (hp : v.L.base y ∈ v.K) (hy : rad y ≤ v.L.D) :
    v.L.base y ∈ v.L.U := by
  refine ⟨ok.fine.base_slab hy, ?_⟩
  have he : v.L.base y = tx 0 y :=
    congrArg (fun t => tx t y) (quiet_base_zero hp)
  rw [he] at hp ⊢
  exact (ok.meets y hy hp).1

lemma off_center : v.mark 0 ∉ v.core := by
  rw [Kite.mark, ok.mark.zero]
  intro hp
  have h : v.L.base 0 ∈ v.L.U := by
    rcases hp with hp|hp
    · exact quiet_base_both hp (by rw [rad_zero]; exact sound.internal)
    exact hp
  exact sound.ann h (v.L.sp_base 0)
end

lemma late_base (hp : v.L.base y ∈ late) : l (v.L.base y) < -8 * d := by
  rcases hp with hp|hp
  · have h0 := quiet_base_zero hp
    rcases le_or_gt (rad y) v.L.D with hy|hy
    · have hu := quiet_base_both hp hy
      by_contra! hl
      have hr := high hu hl
      have he := at_end hu (sound.high hu hr) h0
      exact sound.time.ne' (he.symm.trans (sound.base hu hr).1)
    exact quiet_outer hp h0 (by rw [v.L.sp_base]; exact hy)
  exact tail_low hp

lemma layer_base (hp : v.L.base y ∈ v.core) (hl : -8 * d ≤ l (v.L.base y)) :
    v.L.base y ∈ v.L.U := by
  rcases hp with hp|hp
  · exact False.elim ((late_base (.inl hp)).not_ge hl)
  exact hp

lemma radial {z} (hp : v.mark z ∈ v.core) (hl : -8 * d ≤ l (v.mark z)) :
    fderiv ℝ (l ∘ v.mark) z z < 0 := by
  have hu := layer_base hp hl
  have hr := high hu hl
  have e : l ∘ v.mark =ᶠ[𝓝 z] β ∘ v.mark :=
    (top hu hl (sound.base hu hr).1).1.comp_tendsto (mark_cont.tendsto z)
  rw [e.fderiv_eq]
  change fderiv ℝ (fun z => last + (b.r ∘ v.mark) z - stop) z z < 0
  rw [fderiv_sub_const, fderiv_const_add]
  exact sound.radial hu hr

/-! ## Graft conditions -/

lemma cont (hp : p ∈ v.W) : ∀ᶠ q in 𝓝 p, ContinuousAt l q :=
  ((cd hp).eventually (by simp)).mono fun _ => ContDiffAt.continuousAt

lemma off_layer (hp : p ∈ v.L.U) (hl : l p ≤ 9 * d) :
    0 < v.L.χ p ∧ (p 0 = 0 → p ∈ v.K) := by
  constructor
  · exact sound.χ hp ((sub_stop ((β_le_l hp).trans hl)).trans_lt (by norm_num))
  intro h0
  rw [seam_mem hp h0]
  rw [seam hp h0] at hl
  exact (le_clamp _).trans (by rarith [hl, dp])

lemma off_quiet (hp : p ∈ v.K) (hl : l p ≤ 9 * d) : 0 < v.h p := by
  have h : τ p ≤ 9 * d :=
    (le_clamp _).trans ((onK hp).self_of_nhds.symm.trans_le hl)
  rarith [τeq p, h, aperture, dp]

lemma lower (hl : G.lo ≤ G.l p) : -8 * d ≤ l p := by
  change -7 * d ≤ l p at hl
  rarith [hl, dp]

theorem graft : G.Ok v n where
  order := by
    dsimp [G, last]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rarith [dp, aperture]
  neg h := Bool.noConfusion h
  cont hp := cont (.inl hp)
  cd hp _ := cd (.inl hp.1)
  off_layer hp hu := off_layer hu hp.2
  off_quiet hp hk := off_quiet hk hp.2
  shelf hk hr := quiet_outer hk rfl (by rw [sp_tx]; exact ok.fine.small.trans_le hr)
  scri hk _ := by
    filter_upwards [(onK hk).eventuallyEq_nhds, cont (.inl (.inl hk))] with q e c hl _
    apply release e c
    exact hl.elim id fun h => (h.trans (le_clamp (τ q))).trans_eq e.self_of_nhds.symm
  zero hp := off_center hp.1
  radial hp := radial hp.1
  speed hp hl :=
    have h := speed hp.1 (lower hl) hp.2
    ⟨h.1, h.2.1⟩
  mask hp hl := ⟨mask_cd _, mask_range _, (speed hp.1 (lower hl) hp.2).2.2⟩
  stop _ hp hl := by
    have hu := layer_base hp.1 (lower hl)
    obtain ⟨he, hb⟩ := sound.base hu (high hu (lower hl))
    exact ⟨hb, (top hu (lower hl) he).2⟩
  optical h := Bool.noConfusion h

end Dock
end

section
namespace Dock
open Host World _root_.Set _root_.Filter
open scoped FastInstances FastInstances.Elementwise
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

/-! ## Signals in the layer

On the paths below, `s` (coordinate zero) or chamber time is always temporal.
We cross the bottom in increasing direction as well.
-/

section
variable {g h : Lor (flat 4)} {S T : Set (V 4)} {F : V 4 → V 4} {x y : V 4}

lemma tighten [Lor.PathTheory] (good : g.GoodOn S) (h : g.Chron S x y)
    (sub : ∀ z, g.Causal S x z → g.Causal S z y → z ∈ T) : g.Chron T x y := by
  exact h.restrict good fun z => sub z

/-- C¹ cone chart at a point. -/
structure Pass (g h : Lor (flat 4)) (F : V 4 → V 4) (x : V 4) : Prop where
  cd : ContDiffAt ℝ 1 F x
  causal (u) : g.causal x u ↔ h.causal (F x) (fderiv ℝ F x u)
  time (u) : g.time x u ↔ h.time (F x) (fderiv ℝ F x u)

attribute [local irreducible] CdWithinAt

namespace Pass

lemma make (good : (g.cone x).Good) (cd : ContDiffAt ℝ 1 F x) {r : ℝ} (hr : 0 < r)
    (eq : g.cone x = ((h.cone (F x)).pull (jacmat F x)).scale r) : Pass g h F x := by
  rw [eq, Cone.scale_good_iff hr, Cone.pull_good_iff] at good
  have get (u) := jac_flat_mulVec (F := F) (z := x) u
  change ∀ u, Matrix.mulVec (jacmat F x) u = _ at get
  refine ⟨cd, fun u => ?_, fun u => ?_⟩
  · rw [Lor.causal, eq, Cone.scale_causal _ hr, Cone.pull_causal _ good.2, get]
  · rw [Lor.time, eq, Cone.scale_time, Cone.pull_time, get]

lemma derivative {H : V 4 → V 4} (fg : Pass g h F (H y)) (cd : ContDiffAt ℝ 1 H y)
    (e : F ∘ H =ᶠ[𝓝 y] id) (u) : fderiv ℝ F (H y) (fderiv ℝ H y u) = u := by
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp y (fg.cd.differentiableAt one_ne_zero)
    (cd.differentiableAt one_ne_zero), e.fderiv_eq, fderiv_id]; rfl

lemma inverse {H : V 4 → V 4} (fg : Pass g h F (H y)) (cd : ContDiffAt ℝ 1 H y)
    (e : F ∘ H =ᶠ[𝓝 y] id) : Pass h g H y := by
  have ey : F (H y) = y := e.eq_of_nhds
  exact ⟨cd, fun u => by rw [fg.causal, fg.derivative cd e, ey],
    fun u => by rw [fg.time, fg.derivative cd e, ey]⟩

variable [Lor.PathTheory]

lemma causal_map (xy : g.Causal S x y) (into : MapsTo F S T) (p : ∀ z ∈ S, Pass g h F z) :
    h.Causal T (F x) (F y) :=
  xy.map into (fun z hz => cdAt_flat_iff.mpr (p z hz).cd)
    fun z hz u hu => by rw [jac_flat_mulVec]; exact ((p z hz).causal u).mp hu

lemma chron_map (xy : g.Chron S x y) (into : MapsTo F S T) (p : ∀ z ∈ S, Pass g h F z) :
    h.Chron T (F x) (F y) :=
  xy.map into (fun z hz => cdAt_flat_iff.mpr (p z hz).cd)
    fun z hz u hu => by rw [jac_flat_mulVec]; exact ((p z hz).time u).mp hu

lemma speed (fg : Pass g h F x) {t : V 4 → ℝ} (ht : h.TemporalAt t (F x))
    (nz : Function.Injective (fderiv ℝ F x)) : g.TemporalAt (t ∘ F) x :=
  ht.pull (cdAt_flat_iff.mpr fg.cd) fun u hu ne => by
    rw [jac_flat_mulVec]
    exact ⟨(fg.causal u).mp hu, fun eq => ne (nz (eq.trans (map_zero _).symm))⟩

lemma inverse_speed {H : V 4 → V 4} {t : V 4 → ℝ} (fg : Pass g h F (H y))
    (cd : ContDiffAt ℝ 1 H y) (e : F ∘ H =ᶠ[𝓝 y] id)
    (ht : g.TemporalAt t (H y)) : h.TemporalAt (t ∘ H) y :=
  (fg.inverse cd e).speed ht (Function.LeftInverse.injective (fg.derivative cd e))

end Pass

lemma temporal {t : V 4 → ℝ} (cd : ContDiffAt ℝ 1 t x)
    (ht : (g.cone x).temporal (cov t x)) : g.TemporalAt t x := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr cd, fun v hv ne => ?_⟩
  rw [jac_mulVec]
  change 0 < fderiv ℝ t x v
  rw [← cov_dot]
  exact ht _ hv ne

lemma watch {t : V 4 → ℝ} (cd : ContDiffAt ℝ 1 t x)
    (ht : (g.cone x).mono (cov t x)) : g.WTimeAt t x := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr cd, fun v hv => ?_⟩
  rw [jac_mulVec]
  change 0 ≤ fderiv ℝ t x v
  rw [← cov_dot]
  exact ht _ hv

def Barrier (g : Lor (flat 4)) (S : Set (V 4)) (P : V 4 → Prop) (x : V 4) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ a b, g.Causal (S ∩ U) a b → P a → P b

variable {P : V 4 → Prop}

lemma protected_by (h : g.Causal S x y) (bar : ∀ x ∈ S, Barrier g S P x) : P x → P y :=
  h.of_local (fun a b => P a → P b) (fun a b h => b (a h)) bar

lemma Barrier.yes (h : ∀ᶠ y in 𝓝[S] x, P y) : Barrier g S P x :=
  ⟨_, eventually_nhdsWithin_iff.mp h,
    fun _ _ hab _ => hab.right_mem.2 hab.right_mem.1⟩

lemma Barrier.no (h : ∀ᶠ y in 𝓝[S] x, ¬P y) : Barrier g S P x :=
  ⟨_, eventually_nhdsWithin_iff.mp h,
    fun _ _ hab ha => (hab.left_mem.2 hab.left_mem.1 ha).elim⟩

lemma Barrier.by_time [Lor.PathTheory] (hx : x ∈ S) (good : g.GoodOn S)
    {t : V 4 → ℝ} (ht : g.TemporalAt t x) {r : ℝ → Prop}
    (mono : Monotone r) (e : ∀ᶠ y in 𝓝[S] x, P y ↔ r (t y)) :
    Barrier g S P x := by
  refine ⟨_, eventually_nhdsWithin_iff.mp ((ht.eventually good hx).and e), ?_⟩
  intro a b hab
  rw [(hab.left_mem.2 hab.left_mem.1).2, (hab.right_mem.2 hab.right_mem.1).2]
  exact mono (hab.temporal_le fun _ hy => (hy.2 hy.1).1)

end

open Rig
variable [Rig] {p q x y : V 4}

abbrev cap := Lor.ofSlice v.c.g
abbrev east := Lor.ofSlice b.ge

lemma cap_good : cap.GoodOn v.W :=
  Lor.goodOn_flat.mpr ⟨fun _ hp => (sliced hp).good,
    fun _ hp => (cone_cont hp).continuousWithinAt⟩

lemma cap_time : cap.TemporalOn (fun p => p 0) v.W :=
  fun _ hp => Lor.temporalAt_proj_iff.mpr (sliced hp).temporal

def course : Set (V 4) := {x | x ∈ room ∧ x 0 ∈ Icc 0 b.T}

lemma course_slab (hx : x ∈ course) : x ∈ b.slab :=
  ⟨hx.2, hx.1.1, hx.1.2.trans (by norm_num [stop])⟩

lemma east_good : east.GoodOn room :=
  Lor.goodOn_ofSlice (fun _ hx => (reach.tube.regular _ hx).sliced)
    fun _ hx => (reach.tube.regular _ hx).cd.continuousAt.continuousWithinAt

lemma east_time : east.TemporalOn (fun x => x 0) room :=
  fun _ hx => Lor.temporalAt_proj_iff.mpr (reach.tube.regular _ hx).sliced.temporal

lemma chart (hp : p ∈ v.L.U) (hx : b.e p ∈ b.slab) : Pass cap east b.e p := by
  obtain ⟨c, hc, eq⟩ := sound.cone hp hx
  rw [← (ok.chamber hp).self_of_nhds.1] at eq
  exact Pass.make (sliced (.inl (.inr hp))).good (sound.cde hp) hc eq

lemma ei (hx : x ∈ b.slab) : b.e (b.i x) = x := (sound.ei hx).eq_of_nhds

lemma unchart (hx : x ∈ b.slab) (hp : b.i x ∈ v.L.U) : Pass east cap b.i x :=
  Pass.inverse (chart hp (by rwa [ei hx])) (sound.cdi hx) (sound.ei hx)

lemma floor_cd (p) : ContDiffAt ℝ 1 v.L.floorTime p :=
  (contDiff_apply ℝ ℝ _).contDiffAt.sub
    ((ok.fine.cd.of_le order).comp contDiff_sp).contDiffAt

lemma floor_speed (hp : p ∈ v.L.U) (h : v.L.floorTime p = 0) :
    cap.TemporalAt v.L.floorTime p := by
  have ep : v.L.base (sp p) = p := by
    rw [Layer.base, ← sub_eq_zero.mp h, tx_sp]
  have e := ok.fine.temporal (y := sp p) (by rwa [ep])
  rw [ep] at e
  apply temporal (floor_cd p)
  change (Cone.ofSlice (v.c.g p)).temporal _
  rw [(ok.chamber hp).self_of_nhds.1]
  exact e

variable [Lor.PathTheory]

lemma inside (xy : east.Causal course x y) : b.i x ∈ v.L.U → b.i y ∈ v.L.U := by
  apply protected_by xy (P := fun x => b.i x ∈ v.L.U)
  intro z hz
  have hs := course_slab hz
  have c : ContinuousWithinAt (v.L.floorTime ∘ b.i) course z :=
    ((floor_cd _).continuousAt.comp (sound.cdi hs).continuousAt).continuousWithinAt
  rcases lt_trichotomy 0 (v.L.floorTime (b.i z)) with e | e | e
  · apply Barrier.yes
    filter_upwards [c.eventually (lt_mem_nhds e), self_mem_nhdsWithin] with w hw hw'
    exact (sound.floor (course_slab hw')).mpr hw.le
  · have hu := (sound.floor hs).mpr e.le
    apply Barrier.by_time hz (east_good.mono fun _ hw => hw.1)
      ((chart hu (by rwa [ei hs])).inverse_speed (sound.cdi hs) (sound.ei hs)
        (floor_speed hu e.symm))
      (r := fun a => 0 ≤ a) (fun _ _ le h => h.trans le)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact sound.floor (course_slab hw)
  · apply Barrier.no
    filter_upwards [c.eventually (gt_mem_nhds e), self_mem_nhdsWithin] with w hw hw' he
    exact hw.not_ge ((sound.floor (course_slab hw')).mp he)

/-- Paths on the slab from above the floor remain in the layer. -/
lemma ride (xy : east.Chron room x y) (hx : 0 ≤ x 0) (hy : y 0 ≤ b.T)
    (start : b.i x ∈ v.L.U) : cap.Chron v.L.U (b.i x) (b.i y) := by
  have c : east.Chron course x y :=
    tighten east_good xy fun z l r => ⟨l.right_mem,
      hx.trans (l.temporal_le east_time), (r.temporal_le east_time).trans hy⟩
  have g : east.GoodOn course := east_good.mono fun _ hz => hz.1
  have u : east.Chron (course ∩ b.i ⁻¹' v.L.U) x y :=
    tighten g c fun _ l _ => ⟨l.right_mem, inside l start⟩
  exact Pass.chron_map u (fun _ hz => hz.2)
    fun _ hz => unchart (course_slab hz.1) hz.2

lemma travel (xy : east.Causal room x y) (hx : 0 ≤ x 0) (hy : y 0 ≤ b.T)
    (start : b.i x ∈ v.L.U) : cap.Causal v.L.U (b.i x) (b.i y) := by
  have c : east.Causal course x y :=
    xy.restrict fun _ l r => ⟨l.right_mem,
      hx.trans (l.temporal_le east_time), (r.temporal_le east_time).trans hy⟩
  have u : east.Causal (course ∩ b.i ⁻¹' v.L.U) x y :=
    c.restrict fun _ l _ => ⟨l.right_mem, inside l start⟩
  exact Pass.causal_map u (fun _ hz => hz.2)
    fun _ hz => unchart (course_slab hz.1) hz.2

end Dock
end

section
namespace Dock

open Rig Join
open Host World _root_.Set _root_.Filter
open scoped FastInstances FastInstances.Elementwise
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

attribute [local irreducible] CdWithinAt

/-! ## Through tilt to trim -/

variable [Rig] [Rear] [Slope] [Join]

class Boat where
  k : ℕ
  optic : Optics.Chart
  height : ℝ
  log : V 4 → ℝ
  w : Boot.Web
  report : Adapter.Report v G k optic height log (d / 2) w
  paths : w.B.SafePaths w.B.gm
  solid : IsClosed tail

open Boat
variable [Boat]

abbrev bin := Adapter.bin v G optic height log
abbrev B := w.B
abbrev f := w.trail
abbrev L := w.L
abbrev deck := B.hold
abbrev board := Lor.ofSlice B.gm

def X : Set (V 4) := {p | p ∈ bin.K ∧ L p ≤ last}

variable {p q x y i j : V 4} {z : V 3}

lemma end_eq : B.last = last := report.boot.last

lemma order₁ : (1 : ℕ∞ω) ≤ ↑(k + 5000) :=
  by exact_mod_cast (show 1 ≤ k + 5000 by omega)

lemma head (hi : i ∈ deck) : B.A (sp i) < B.hi :=
  hi.2.trans_lt report.boot.ok.gap

lemma over (hi : i ∈ deck) : i ∈ w.slab :=
  ⟨hi.1, (head hi).le⟩

lemma trail (hi : i ∈ deck) : bin.TrailAt (k + 5000) w i :=
  report.boot.trail (over hi)

lemma left (hi : i ∈ deck) : f.symm (f i) = i :=
  f.left_inv (trail hi).source

lemma end_here : last ∈ Icc G.lo w.B.hi :=
  ⟨report.band.lo_last.le, report.hi.le⟩

lemma range : f '' deck = X := by
  unfold deck Middle.Base.hold
  rw [end_eq]
  exact report.image end_here

lemma retain (hi : i ∈ deck) : f i ∈ X :=
  range ▸ mem_image_of_mem f hi

lemma target (hp : p ∈ X) : p ∈ f.target := by
  obtain ⟨i, hi, rfl⟩ := range.symm ▸ hp
  exact f.map_source (trail hi).source

lemma right (hp : p ∈ X) : f (f.symm p) = p := f.right_inv (target hp)

lemma aboard (hp : p ∈ X) : f.symm p ∈ deck := by
  obtain ⟨i, hi, rfl⟩ := range.symm ▸ hp
  rwa [left hi]

lemma untrim (hp : p ∈ X) : p ∈ v.W :=
  hp.1.1.imp_left fun h => h.1

lemma in_cap (hi : i ∈ deck) : f i ∈ v.W :=
  untrim (retain hi)

lemma log_eq (hp : p ∈ bin.K) : log p = max (-8 * d) (l p) := by
  rcases hp.1 with h|h
  · exact report.pocket h
  rw [report.low h, max_eq_left (tail_low h).le]
  rfl

lemma label_lo (hp : p ∈ bin.K) : l p - d / 2 ≤ L p :=
  (sub_le_sub_right ((le_max_right _ _).trans_eq (log_eq hp).symm) _).trans
    (report.boot.tilt.small hp).1

lemma clear (hp : p ∈ X) : l p < 9 * d := by
  rarith [label_lo hp.1, hp.2, last_val, dp]

lemma label_hi' (hp : p ∈ bin.K) : L p ≤ max (-8 * d) (l p) :=
  (report.boot.tilt.small hp).2.trans_eq (log_eq hp)

/-- Side of the final product still has high provisional label. -/
lemma side_L (hi : i ∈ deck) (h : B.A (sp i) = B.last) : L (f i) = last :=
  ((trail hi).label.eq_iff end_here.1).mp (h.trans end_eq)

lemma high_side (hi : i ∈ deck) (h : B.A (sp i) = B.last) : last ≤ l (f i) :=
  (le_max_iff.mp ((side_L hi h).symm.trans_le (label_hi' (retain hi).1))).resolve_left
    (by intro h'; rarith [h', last_val, dp])

lemma keepK (hp : p ∈ v.L.U) (hl : l p ≤ 9 * d) : p ∈ bin.K :=
  (report.chamber ⟨.inr hp, hl⟩ hp).1

lemma keep (hp : p ∈ v.L.U) (hl : l p ≤ last) : p ∈ X :=
  let h := keepK hp (by rarith [hl, last_val, dp])
  ⟨h, (label_hi' h).trans (max_le (by rarith [last_val, dp]) hl)⟩

lemma off_gate (hi : i ∈ deck) (hp : f i ∈ v.L.U) : i 0 < 1 :=
  hi.1.2.lt_of_ne fun e =>
    (report.chamber ⟨.inr hp, (clear (retain hi)).le⟩ hp).2 ((trail hi).top.mp e)

lemma stop_bound (hp : p ∈ v.L.U) (hx : p ∈ X) : b.r p ≤ stop := by
  suffices β p ≤ last from by unfold β at this; rarith [this]
  by_cases e : mask p = 0
  · exact (β_le_l hp).trans (((le_max_right _ _).trans_eq (log_eq hx.1).symm).trans
      ((report.boot.tilt.fixed hx.1 e).symm.trans_le hx.2))
  rarith [mask_gap hp e, clear hx, last_val, dp]

lemma scale (hp : p ∈ bin.K) : ∃ r, 0 < r ∧ bin.cone p = (cap.cone p).scale r := by
  have hd := (report.band.vac hp).self_of_nhds.sliced.det_ne
  let r := (v.c.Ω p)⁻¹ ^ 2
  change (r • v.c.g p).det ≠ 0 at hd
  have hr : 0 < r := (sq_nonneg _).lt_of_ne (by
    intro h
    change 0 = r at h
    rw [← h, zero_smul, Matrix.det_zero] at hd
    exact hd rfl)
  exact ⟨_, hr, Cone.ofSlice_smul hr _⟩

lemma vac (hi : i ∈ deck) : Middle.VacAt (k + 5000) B.gm i :=
  (report.deck.geom.vac ⟨hi.1, head hi⟩).self_of_nhds

lemma good : board.GoodOn deck :=
  Lor.goodOn_ofSlice (fun _ hi => (vac hi).sliced)
    fun _ hi => (vac hi).cd.continuousAt.continuousWithinAt

lemma forward (hi : i ∈ deck) : Pass board cap f i := by
  obtain ⟨r, hr, e⟩ := scale (retain hi).1
  refine Pass.make (good.good _ hi) ((trail hi).cd.of_le order₁) hr ?_
  rw [← Cone.pull_scale, ← e]
  exact (trail hi).cone.self_of_nhds

lemma inverse_cd4 (hp : p ∈ X) : ContDiffAt ℝ 4 f.symm p := by
  have hi := trail (aboard hp)
  have hk : (4 : ℕ∞ω) ≤ ↑(k + 5000) :=
    by exact_mod_cast (show 4 ≤ k + 5000 by omega)
  exact cdAt_flat_iff.mp (cdAt_symm (M := flat 4) (N := flat 4) f (by decide) (target hp)
    (cdAt_flat_iff.mpr (hi.cd.of_le hk)) hi.det)

lemma inverse_cd (hp : p ∈ X) : ContDiffAt ℝ 1 f.symm p :=
  (inverse_cd4 hp).of_le (by decide)

lemma inverse_id (hp : p ∈ X) : f ∘ f.symm =ᶠ[𝓝 p] id := by
  filter_upwards [f.open_target.mem_nhds (target hp)] with q hq
  exact f.right_inv hq

lemma backward (hp : p ∈ X) : Pass cap board f.symm p :=
  Pass.inverse (forward (aboard hp)) (inverse_cd hp) (inverse_id hp)

section
variable [Lor.PathTheory]

lemma outflow (hp : p ∈ v.L.U) : Barrier cap v.L.U (fun p => p ∉ X) p := by
  have c := (cd (.inl (.inr hp))).continuousAt
  rcases le_or_gt (9 * d) (l p) with high | low
  · apply Barrier.yes
    have h : last + d / 2 < l p := by rarith [high, dp, last_val]
    filter_upwards [c.continuousWithinAt.eventually (lt_mem_nhds h)] with q hq hx
    rarith [hq, label_lo hx.1, hx.2]
  have hk := keepK hp low.le
  have cL : ContinuousWithinAt L v.L.U p :=
    (report.boot.tilt.cont hk).self_of_nhds.continuousWithinAt
  have e : ∀ᶠ q in 𝓝[v.L.U] p, q ∉ X ↔ last < L q := by
    filter_upwards [self_mem_nhdsWithin, c.continuousWithinAt.eventually (ge_mem_nhds low)]
      with q hq hl
    rw [X, mem_ofPred, and_iff_right (keepK hq hl), not_le]
  rcases lt_or_ge (L p) last with lt|ge
  · apply Barrier.no
    filter_upwards [e, cL.eventually (gt_mem_nhds lt)] with q eq hq hx
    exact hq.not_gt (eq.mp hx)
  obtain ⟨r, hr, eq⟩ := scale hk
  obtain ⟨cdL, ht⟩ := report.boot.tilt.late hk ge
  apply Barrier.by_time hp (cap_good.mono (fun _ h => .inl (.inr h)))
    (temporal (cdL.of_le order₁) ?_) (r := fun x => last < x)
    (fun _ _ le h => h.trans_le le) e
  rw [eq, Cone.scale_temporal _ hr] at ht
  exact ht

lemma retain_left (pq : cap.Causal v.L.U p q) (hq : q ∈ X) : p ∈ X := by
  by_contra hp
  exact protected_by pq (fun _ => outflow) hp hq

lemma board_signal (xy : east.Chron room x y)
    (hx : 0 ≤ x 0) (hy : y 0 ≤ b.T) (start : b.i x ∈ v.L.U) (stop : b.i y ∈ X) :
    board.Chron deck (f.symm (b.i x)) (f.symm (b.i y)) :=
  Pass.chron_map
    (tighten (cap_good.mono fun _ h => .inl (.inr h)) (ride xy hx hy start)
      fun _ _ r => retain_left r stop)
    (fun _ => aboard) (fun _ => backward)

end

/-! ## The seam -/

abbrev e (i : V 4) := b.e (f i)
abbrev note (i : V 4) := l (f i)
abbrev early : Set (V 4) := deck ∩ f ⁻¹' (v.L.U ∩ b.e ⁻¹' b.slab)
abbrev after : Set (V 4) := deck ∩ f ⁻¹' late

lemma closedDeck : IsClosed deck :=
  (isClosed_Icc.preimage (continuous_apply _)).inter
    (isClosed_Iic.preimage (report.boot.ok.radial.cont.comp continuous_sp))

lemma continuous_trail : ContinuousOn f deck :=
  fun _ hi => (forward hi).cd.continuousAt.continuousWithinAt

lemma closedEarly : IsClosed early :=
  continuous_trail.preimage_isClosed_of_isClosed closedDeck
    (ContinuousOn.preimage_isClosed_of_isClosed
      (fun _ hp => (sound.cde hp).continuousAt.continuousWithinAt) ok.fine.compact.isClosed
      ((isClosed_Icc.preimage (continuous_apply _)).inter
        (isClosed_Icc.preimage (continuous_rad.comp continuous_sp))))

lemma closedAfter : IsClosed after :=
  continuous_trail.preimage_isClosed_of_isClosed closedDeck
    (ok.future.compact.isClosed.union solid)

lemma cover' (hp : p ∈ X) :
    p ∈ late ∨ p ∈ v.L.U ∧ b.e p ∈ b.slab ∧ p 0 < 0 := by
  rcases untrim hp with (h|h)|h
  · exact .inl (.inl h)
  · rcases (layer_time h).eq_or_lt with t|t
    · exact .inl (.inl ((off_layer h (clear hp).le).2 t))
    exact .inr ⟨h, (sound.early h t).1, t⟩
  exact .inl (.inr h)

lemma cover (hi : i ∈ deck) : i ∈ after ∨ i ∈ early :=
  (cover' (retain hi)).imp (And.intro hi) fun h => ⟨hi, h.1, h.2.1⟩

lemma layer (hi : i ∈ early) : f i ∈ v.L.U := hi.2.1

lemma here (hi : i ∈ early) : e i ∈ room :=
  ⟨hi.2.2.2.1, stop_bound (layer hi) (retain hi.1)⟩

lemma upon (hi : i ∈ early) : e i 0 ∈ Icc 0 b.T := hi.2.2.1

lemma identify (hi : i ∈ early) : b.i (e i) = f i := sound.ie (layer hi)

lemma both (hi : i ∈ early) (ha : i ∈ after) : f i 0 = 0 :=
  meet_zero (layer hi) (Or.resolve_right ha.2 (off_tail (layer hi)))

lemma seam_iff (hi : i ∈ early) : i ∈ after ↔ e i 0 = b.T :=
  ⟨fun ha => at_end (layer hi) hi.2.2 (both hi ha),
    fun t => ⟨hi.1, (cover' (retain hi.1)).resolve_right fun h =>
      (sound.early h.1 h.2.2).2.ne t⟩⟩

lemma read_seam (hi : i ∈ early) (ha : i ∈ after) :
    note i = clamp (gap b.H (e i)) :=
  seam (layer hi) (both hi ha)

lemma signal [Lor.PathTheory] (hi : i ∈ early) (hj : j ∈ early)
    (xy : east.Chron room (e i) (e j)) : board.Chron deck i j := by
  have h := board_signal xy (upon hi).1 (upon hj).2
    (by rw [identify hi]; exact layer hi)
    (by rw [identify hj]; exact retain hj.1)
  rwa [identify hi, identify hj, left hi.1, left hj.1] at h

lemma late_barrier (_hp : p ∈ X) : Barrier cap X (fun q => q ∈ late) p := by
  by_cases ht : p ∈ tail
  · apply Barrier.yes
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ok.fine.compact.isClosed.isOpen_compl.mem_nhds
        (show p ∉ v.L.U from fun h => off_tail h ht))] with q hq hn
    exact (cover' hq).resolve_right (fun h => hn h.1)
  refine ⟨_, solid.isOpen_compl.mem_nhds ht, fun a b hab ha => ?_⟩
  have h : a 0 ≤ b 0 := hab.temporal_le fun _ h => cap_time _ (untrim h.1)
  have h0 := (quiet_bounds (Or.resolve_right ha hab.left_mem.2)).1
  exact (cover' hab.right_mem.1).resolve_right fun hb => hb.2.2.not_ge (h0.trans h)

lemma follows [Lor.PathTheory] (ij : board.Causal deck i j) (hi : i ∈ after) : j ∈ after :=
  ⟨ij.right_mem, protected_by (P := fun q => q ∈ late)
    (Pass.causal_map ij (fun _ => retain) (fun _ => forward)) (fun _ => late_barrier) hi.2⟩

lemma note_up [Lor.PathTheory] (ij : board.Causal after i j) : note i ≤ note j := by
  have h : cap.Causal (v.W ∩ late) (f i) (f j) :=
    Pass.causal_map ij (fun _ hi => ⟨in_cap hi.1, hi.2⟩) (fun _ hi => forward hi.1)
  exact h.test_le fun _ hp => watch ((cd hp.1).of_le order) (late_mono hp.2)

lemma early_path [Lor.PathTheory] (ij : board.Causal early i j) :
    east.Causal room (e i) (e j) := by
  have h : cap.Causal (f '' early) (f i) (f j) :=
    Pass.causal_map ij (mapsTo_image ..) (fun _ hi => forward hi.1)
  exact Pass.causal_map h (F := b.e)
    (by rintro _ ⟨_, hi, rfl⟩; exact here hi)
    (by rintro _ ⟨_, hi, rfl⟩; exact chart (layer hi) hi.2.2)

/-- Split an early-to-late path at first contact with the seam. -/
lemma split [Lor.PathTheory] (ij : board.Causal deck i j) (hi : i ∈ early) (hj : j ∈ after) :
    ∃ a, board.Causal early i a ∧ board.Causal after a j := by
  obtain ⟨u, hu, hm, rfl, rfl⟩ := ij
  have kl := isCompact_Icc.of_isClosed_subset
    (hu.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc closedAfter)
    inter_subset_left
  obtain ⟨t, ⟨ht, ht'⟩, min⟩ := kl.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, hj⟩
  refine ⟨u t, (hu.mono (Icc_subset_Icc le_rfl ht.2)).causal ht.1 ?_,
    (hu.mono (Icc_subset_Icc ht.1 le_rfl)).causal ht.2 fun s hs =>
      follows (hu.causal_of_le hm hs.1 (Icc_subset_Icc ht.1 hs.2)) ht'⟩
  rcases ht.1.eq_or_lt with rfl|hlt
  · simpa [MapsTo] using hi
  have cl := hu.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc closedEarly
  have sub : Icc 0 t ⊆ Icc 0 1 ∩ u ⁻¹' early := by
    rw [← closure_Ico hlt.ne]
    apply closure_minimal _ cl
    intro s hs
    have hs' : s ∈ Icc 0 1 := ⟨hs.1, hs.2.le.trans ht.2⟩
    exact ⟨hs', (cover (hm hs')).resolve_left fun ha => hs.2.not_ge (min ⟨hs', ha⟩)⟩
  exact fun _ hs => (sub hs).2

/-! ## High floor and gate labels -/

lemma floor_map (hi : tx 0 z ∈ deck) : f (tx 0 z) = v.post z :=
  report.boot.mark (by simpa only [sp_tx] using (head hi).le)

lemma front_low (hi : tx 0 z ∈ early) (hz : -1 ≤ radClock z) :
    rad (sp (e (tx 0 z))) < 0.135 := by
  have hp := layer hi
  change b.r (f _) < _
  rw [floor_map hi.1] at *
  have hi' : rad (v.x z) < v.R := lt_of_not_ge fun ho => off_tail hp (report.shelf ho)
  rw [Kite.post_inner hi'] at *
  exact sound.front hp hz

lemma low_start (hi : i ∈ after) (h0 : i 0 = 0) : note i < -8 * d := by
  obtain ⟨z, rfl⟩ := seam_repr h0
  have hp : f _ ∈ late := hi.2
  rw [note, floor_map hi.1]
  rw [floor_map hi.1] at hp
  rcases lt_or_ge (rad (v.x z)) v.R with h | h
  · rw [Kite.post_inner h] at *
    exact late_base hp
  · exact tail_low (report.shelf h)

omit [Rig] [Rear] [Slope] [Join] [Boat] in
lemma pier_clock {z : V 3} (hz : 0.134 ≤ rad z) : 1 / 20 ≤ radClock z := by
  rw [le_radClock_iff (by norm_num)]
  exact le_trans ((mul_le_mul_of_nonneg_left (Real.exp_bound_div_one_sub_of_interval
    (x := 1 / 20 / 100) (by norm_num) (by norm_num)) (show 0 ≤ rim by norm_num [rim])).trans
      (by norm_num [rim])) hz

omit [Rig] [Rear] [Slope] [Join] [Boat] in
lemma high_clock {z : V 3} (hz : 0.135 ≤ rad z) : 1 / 20 ≤ radClock z :=
  pier_clock (le_trans (by norm_num) hz)

open World.Panel (invert)

lemma pier {z : V 3} (hz : tx 0 z ∈ room) (hi : 1 / 20 ≤ radClock z) :
    tx 0 (invert z) ∈ early ∧ e (tx 0 (invert z)) = tx 0 z := by
  have hs := course_slab (x := tx 0 z) ⟨hz, le_rfl, sound.time.le⟩
  have hr : rad z ≤ stop := by simpa only [sp_tx] using hz.2
  have hi' := (le_radClock_iff (by norm_num)).mp hi
  obtain ⟨hp, hm⟩ := sound.top ⟨hi', hr.trans (by norm_num [stop])⟩
  let p := b.i (tx 0 z)
  have ht : b.e p 0 = 0 := (ei hs).symm ▸ tx_zero 0 z
  have hl : l p ≤ last := by
    by_contra! h
    have eq := (top hp (by rarith [h, last_val, dp]) ht).1.self_of_nhds
    rw [eq, β, Bay.r, ei hs, sp_tx] at h
    rarith [h, hr]
  have hx := keep hp hl
  have hr' : rad (v.x (invert z)) < v.R := by
    rw [hm] at hp
    simpa only [Layer.sp_base] using hp.1.1.trans_lt ok.fine.small
  have ex : f.symm p = tx 0 (invert z) := by
    have hpp : p = v.post (invert z) := hm.trans (Kite.post_inner hr').symm
    change p ∈ X at hx
    rw [hpp] at hx ⊢
    exact report.bottom_symm hx.1 (hx.2.trans end_here.2)
  rw [← ex]
  have he : e (f.symm p) = tx 0 z := by rw [e, right hx, ei hs]
  exact ⟨⟨aboard hx, by rw [right hx]; exact hp, (show e (f.symm p) ∈ _ from he.symm ▸ hs)⟩, he⟩

lemma stop_side (hi : i ∈ early) (ht : e i 0 = 0) (hr : rad (sp (e i)) = stop) :
    B.A (sp i) = B.last := by
  have hb : β (f i) = last := by rw [β, show b.r _ = _ from hr, add_sub_cancel_right]
  have h := layer hi
  obtain ⟨eq, hm⟩ := top h (by rarith [hb, β_le_l h, last_val, dp]) ht
  have hk := (retain hi.1).1
  rw [end_eq, (trail hi.1).label.eq_iff end_here.1]
  exact (report.boot.tilt.fixed hk hm.self_of_nhds).trans
    ((log_eq hk).trans (by rw [eq.self_of_nhds, hb, max_eq_right (by rarith [last_val, dp])]))

lemma level : Panel.IsLevel (fun _ => stop) B.A B.last := by
  intro θ h
  let z := stop • θ
  have hr : rad z = stop := by
    rw [show z = _ from rfl, rad_smul, h, mul_one, abs_of_pos (by norm_num [stop])]
  have hz : tx 0 z ∈ room := by
    change rad (sp _) ∈ Icc rim stop
    rw [sp_tx, hr]
    exact ⟨reach.tube.lt.le, le_rfl⟩
  obtain ⟨hi, he⟩ := pier hz (high_clock (by rw [hr]; norm_num [stop]))
  simpa only [sp_tx] using stop_side hi (by rw [he]; rfl) (by rwa [he, sp_tx])

lemma gate_after (hi : tx 1 z ∈ deck) : tx 1 z ∈ after :=
  (cover hi).resolve_right fun h => (off_gate hi (layer h)).ne rfl

lemma far_agrees (hi : tx 1 z ∈ deck) :
    bin.matchLabel (note (tx 1 z)) (Middle.L (B.Z z)) := by
  refine Boot.Band.matchLabel.trans ?_
    (report.label_far (by simpa only [sp_tx] using (head hi).le))
  rw [log_eq (retain hi).1]
  rcases le_total (-8 * d) (note (tx 1 z)) with h|h
  · exact Or.inl (max_eq_right h).symm
  have lt : -8 * d < bin.lo := report.band.low_lo
  exact Or.inr ⟨h.trans_lt lt, (max_eq_left h).trans_lt lt⟩

omit [Rear] [Slope] [Join] [Boat] in
lemma margin : 0 < m ∧ m < 4 * d :=
  ⟨reach.margin.1, by rarith [reach.margin.2, aperture]⟩

lemma lo : bin.lo < -m := by
  change -7 * d < _
  rarith [dp, margin.2]

/-! ## Slow passage -/

section Elementary
omit [Rig] [Rear] [Slope] [Join] [Boat]

/-- Through a threshold, in decreasing orientation. -/
def Dips (g : ℝ → ℝ) (r : ℝ) (t : ℝ) : Prop :=
  (0 ≤ t → g 0 ≤ r → g t ≤ r) ∧ (t ≤ 0 → r ≤ g 0 → r ≤ g t)

lemma dips {g : ℝ → ℝ} {v r : ℝ} (dg : HasDerivAt g v 0) (dv : g 0 = r → v < 0) :
    ∀ᶠ t in 𝓝 0, Dips g r t := by
  rcases lt_trichotomy (g 0) r with h|rfl|h
  · filter_upwards [dg.continuousAt.eventually (gt_mem_nhds h)] with t ht
    exact ⟨fun _ _ => ht.le, fun _ he => (h.not_ge he).elim⟩
  · filter_upwards [eventually_nhdsWithin_iff.mp
      (dg.tendsto_slope.eventually (gt_mem_nhds (dv rfl)))] with t ht
    rcases lt_trichotomy 0 t with h|rfl|h
    · have hh := ht h.ne'
      rw [slope_def_field, sub_zero, div_lt_iff₀ h, zero_mul, sub_neg] at hh
      exact ⟨fun _ _ => hh.le, fun he => (h.not_ge he).elim⟩
    · exact ⟨fun _ => id, fun _ => id⟩
    · have hh := ht h.ne
      rw [slope_def_field, sub_zero, div_lt_iff_of_neg h, zero_mul, sub_pos] at hh
      exact ⟨fun he => (h.not_ge he).elim, fun _ _ => hh.le⟩
  · filter_upwards [dg.continuousAt.eventually (lt_mem_nhds h)] with t ht
    exact ⟨fun _ he => (h.not_ge he).elim, fun _ _ => ht.le⟩

def ray (i u : V 4) (t : ℝ) := i + t • u

lemma ray_cd (i u t) : ContDiffAt ℝ 1 (ray i u) t :=
  contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)

lemma ray_deriv (i u t) : HasDerivAt (ray i u) u t := by
  have h := ((hasDerivAt_id' t).smul_const u).const_add i
  rw [one_smul] at h
  exact h

lemma center (i u) : ray i u 0 = i := by simp [ray]

lemma near (i u) : Tendsto (ray i u) (𝓝 0) (𝓝 i) :=
  by simpa [center] using (ray_cd i u 0).continuousAt.tendsto

lemma along {F : V 4 → ℝ} (dF : DifferentiableAt ℝ F i) (u) :
    HasDerivAt (fun t => F (ray i u t)) (fderiv ℝ F i u) 0 := by
  exact dF.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ray_deriv i u 0) (center i u).symm

end Elementary

def tune (a : ℝ) (i : V 4) : ℝ := note i - a * i 0

lemma note_diff (hi : i ∈ deck) : DifferentiableAt ℝ note i :=
  (((cd (in_cap hi)).of_le order).comp i (forward hi).cd).differentiableAt one_ne_zero

lemma glide (hi : i ∈ after) (active : -8 * d ≤ note i) :
    ∃ u, board.causal i u ∧ 0 < u 0 ∧ fderiv ℝ note i u = 0 := by
  obtain ⟨w, cw, nw, flat⟩ :=
    (optical (Or.resolve_right hi.2 (fun h => (tail_low h).not_ge active)) active).glide
  let u := fderiv ℝ f.symm (f i) w
  have hiX := retain hi.1
  have eu : fderiv ℝ f i u = w := by
    have e := (forward (aboard hiX)).derivative (inverse_cd hiX) (inverse_id hiX) w
    rwa [left hi.1] at e
  have cu := ((forward hi.1).causal u).mpr (by rwa [eu])
  have nu : u ≠ 0 := fun h => nw (eu.symm.trans (by rw [h, map_zero]))
  refine ⟨u, cu, (vac hi.1).sliced.causal_pos cu nu, ?_⟩
  change fderiv ℝ (l ∘ f) i u = 0
  rw [fderiv_comp i (((cd (in_cap hi.1)).of_le order).differentiableAt one_ne_zero)
    ((forward hi.1).cd.differentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, eu, ← cov_dot, flat]

variable {a r : ℝ} {u : V 4}

lemma stroke (hi : i ∈ after) (pa : 0 < a) (pr : -8 * d ≤ r) :
    ∃ u, board.time i u ∧ ∀ᶠ t in 𝓝 0, Dips (fun t => tune a (ray i u t)) r t := by
  have g := good.good _ hi.1
  let s (u : V 4) := fderiv ℝ note i u - a * u 0
  have ex : ∃ u, board.time i u ∧ (tune a i = r → s u < 0) := by
    by_cases e : tune a i = r
    · obtain ⟨u, cu, pu, flat⟩ := glide hi
        (pr.trans (e.ge.trans (sub_le_self _ (mul_nonneg pa.le hi.1.1.1))))
      have lim : u ∈ closure {u | (board.cone i).time u} := by rwa [g.closure_time]
      have c : Continuous s :=
        (fderiv ℝ note i).continuous.sub (continuous_const.mul (continuous_apply _))
      have neg : s u < 0 := sub_neg.mpr (flat.trans_lt (mul_pos pa pu))
      obtain ⟨w, neg, tw⟩ := mem_closure_iff.mp lim
        _ (isOpen_Iio.preimage c) neg
      exact ⟨w, tw, fun _ => neg⟩
    exact g.exists_time.imp fun _ tw => ⟨tw, fun h => (e h).elim⟩
  obtain ⟨u, tu, neg⟩ := ex
  refine ⟨u, tu, dips ((along (note_diff hi.1) u).sub (?_)) (by rw [center]; exact neg)⟩
  have h := ((((hasDerivAt_id' (0:ℝ)).mul_const (u 0)).const_add (i 0)).const_mul a)
  rw [one_mul] at h
  exact h

lemma time_pos (hi : i ∈ deck) (tu : board.time i u) : 0 < u 0 :=
  let g := good.good _ hi
  (vac hi).sliced.causal_pos (g.causal_of_time tu) (g.ne_zero tu)

lemma outgoing (hi : i ∈ deck) (tu : board.time i u)
    (ht : i 0 < 1) (off : B.A (sp i) < B.last) :
    ∀ᶠ t in 𝓝[≥] (0:ℝ), ray i u t ∈ deck := by
  have n := (near i u).mono_left (nhdsWithin_le_nhds (s := Ici 0))
  filter_upwards [self_mem_nhdsWithin,
    n.eventually ((continuous_apply _).continuousAt.eventually (ge_mem_nhds ht)),
    n.eventually ((report.boot.ok.radial.cont.comp continuous_sp).continuousAt.eventually
      (ge_mem_nhds off))] with t t0 htop ha
  exact ⟨⟨add_nonneg hi.1.1 (mul_nonneg t0 (time_pos hi tu).le), htop⟩, ha⟩

lemma incoming (hi : i ∈ deck) (tu : board.time i u) (ht : 0 < i 0) :
    ∀ᶠ t in 𝓝[≤] (0:ℝ), ray i u t ∈ deck := by
  have sa : HasDerivAt (fun t => B.A (sp (ray i u t)))
      (fderiv ℝ B.A (sp i) (sp u)) 0 := by
    have sv := ((hasDerivAt_id' (0:ℝ)).smul_const (sp u)).const_add (sp i)
    rw [one_smul] at sv
    simp_rw [ray, sp_add, sp_smul]
    exact (((report.boot.ok.radial.cd (head hi).le).of_le order₁).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 sv (by simp)
  have g := good.good _ hi
  have ds := dips sa.neg (r := -B.last) (fun eq => neg_lt_zero.mpr
    (report.boot.ok.exit zero_lt_one ⟨hi.1, head hi⟩
      (neg_inj.mp (by simpa [center] using eq)).ge _ (g.causal_of_time tu) (g.ne_zero tu)))
  filter_upwards [self_mem_nhdsWithin, ds.filter_mono nhdsWithin_le_nhds,
    ((near i u).eventually ((continuous_apply _).continuousAt.eventually
      (le_mem_nhds ht))).filter_mono nhdsWithin_le_nhds] with t t0 ds h
  refine ⟨⟨h, (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg t0
    (time_pos hi tu).le)).trans hi.1.2⟩, ?_⟩
  exact neg_le_neg_iff.mp (ds.2 t0 (by simpa [center] using hi.2))

lemma stencil (hi : i ∈ deck) (tu : board.time i u) {S : Set ℝ}
    (ev : ∀ᶠ t in 𝓝[S] 0, ray i u t ∈ deck) :
    ∀ᶠ t in 𝓝[S] 0, ray i u t ∈ deck ∧ board.time (ray i u t) u :=
  ev.and (tendsto_nhdsWithin_iff.mpr ⟨(near i u).mono_left nhdsWithin_le_nhds, ev⟩ |>.eventually
    ((good.continuousOn _ hi).eventually_time_const tu))

abbrev Pre (a r : ℝ) := after ∩ tune a ⁻¹' Iic r
abbrev Post := after ∩ tune d ⁻¹' Ici (5 * d)

lemma solid_tune (a) : ContinuousOn (tune a) after :=
  (show ContinuousOn note after from fun _ hi =>
    (note_diff hi.1).continuousAt.continuousWithinAt).sub
    (continuous_const.mul (continuous_apply _)).continuousOn

lemma pre_low (ha : 0 < a) (hi : i ∈ Pre a r) : note i ≤ r + a := by
  have h : note i - a * i 0 ≤ r := hi.2
  rarith [h, mul_le_mul_of_nonneg_left hi.1.1.1.2 ha.le]

lemma post_high (hi : i ∈ Post) : 5 * d ≤ note i :=
  le_trans hi.2 (sub_le_self _ (mul_nonneg dp.le hi.1.1.1.1))

variable [Lor.PathTheory]

lemma march {s t : ℝ} (st : s < t)
    (h : ∀ a ∈ Icc s t, ray i u a ∈ deck ∧ board.time (ray i u a) u) :
    board.Chron deck (ray i u s) (ray i u t) :=
  .of_deriv st (fun _ _ => ray_cd _ _ _) (fun _ ha => (h _ ha).1)
    fun _ ha => by rw [(ray_deriv ..).deriv]; exact (h _ ha).2

lemma pre_step (ha : 0 < a) (rl : -8 * d ≤ r) (rh : r + a < last)
    (hi : i ∈ Pre a r) (ht : i 0 ≠ 1) :
    ∃ j ∈ Pre a r, board.Chron deck i j := by
  obtain ⟨u, tu, dips⟩ := stroke hi.1 ha rl
  have h := hi.1.1
  have off : B.A (sp i) < B.last := h.2.lt_of_ne fun e =>
    rh.not_ge ((high_side h e).trans (pre_low ha hi))
  obtain ⟨s, hs, ev⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
    ((stencil h tu (outgoing h tu (h.1.2.lt_of_ne ht) off)).and
      (dips.filter_mono nhdsWithin_le_nhds))
  obtain ⟨t, ht, hts⟩ := exists_between (show 0 < s from hs)
  have jp := march ht fun a ha => (ev ⟨ha.1, ha.2.trans_lt hts⟩).1
  rw [center] at jp
  have limit := (ev ⟨ht.le, hts⟩).2.1 ht.le
  simp only [center] at limit
  exact ⟨_, ⟨follows (jp.causal good) hi.1, limit hi.2⟩, jp⟩

lemma post_step (hi : i ∈ Post) (he : i ∉ early) :
    ∃ j ∈ Post, board.Chron deck j i := by
  obtain ⟨u, tu, dips⟩ := stroke hi.1 dp (show -8 * d ≤ 5 * d by rarith [dp])
  have h := hi.1.1
  have ht : 0 < i 0 := h.1.1.lt_of_ne' fun e =>
    (low_start hi.1 e).not_ge ((show -8 * d ≤ 5 * d by rarith [dp]).trans (post_high hi))
  have far := (near i u) (closedEarly.isOpen_compl.mem_nhds he)
  obtain ⟨s, hs, ev⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp
    ((stencil h tu (incoming h tu ht)).and
      ((dips.and far).filter_mono nhdsWithin_le_nhds))
  obtain ⟨t, hst, ht⟩ := exists_between (show s < 0 from hs)
  have jp := march ht fun a ha => (ev ⟨hst.trans_le ha.1, ha.2⟩).1
  rw [center] at jp
  obtain ⟨⟨there, _⟩, ds, far⟩ := ev ⟨hst, ht.le⟩
  have limit := ds.2 ht.le
  simp only [center] at limit
  exact ⟨_, ⟨(cover there).resolve_right far, limit hi.2⟩, jp⟩

omit [Lor.PathTheory] in
lemma clock : board.TemporalOn (fun i => i 0) deck :=
  Lor.temporalOn_ofSlice fun _ hi => (vac hi).sliced

/-- Low marks have a strict signal to the gate with spare low margin. -/
lemma pre' (hi : i ∈ after) (ht : i 0 ≠ 1) (low : note i < r)
    (rl : -7 * d < r) (rh : r ≤ 8 * d) :
    ∃ z, Middle.L (B.Z z) < r ∧ board.Chron deck i (tx 1 z) := by
  obtain ⟨s, lt, sl⟩ := exists_between (max_lt low rl)
  have rl' : -8 * d ≤ s := (show -8 * d ≤ -7 * d by rarith [dp]).trans (max_lt_iff.mp lt).2.le
  obtain ⟨a, ha, ha'⟩ := exists_between (sub_pos.mpr sl)
  have rh' : s + a < r := lt_sub_iff_add_lt'.mp ha'
  obtain ⟨j, hj, ij⟩ := pre_step ha rl' (rh'.trans_le rh)
    ⟨hi, (sub_le_self _ (mul_nonneg ha.le hi.1.1.1)).trans
      (max_lt_iff.mp lt).1.le⟩ ht
  have cl : IsClosed (Pre a s) :=
    (solid_tune _).preimage_isClosed_of_isClosed closedAfter isClosed_Iic
  obtain ⟨y, ⟨jy, hy⟩, high⟩ := ((paths.future j).inter_right cl).exists_isMaxOn
    ⟨j, .refl hj.1.1, hj⟩ (continuous_apply (0 : Fin 4)).continuousOn
  have he : y 0 = 1 := by
    by_contra hn
    obtain ⟨z, hz, yz⟩ := pre_step ha rl' (rh'.trans_le rh) hy hn
    exact (yz.temporal_lt good clock).not_ge (high ⟨jy.trans (yz.causal good), hz⟩)
  obtain ⟨z, rfl⟩ : ∃ z, tx 1 z = y := ⟨sp y, by rw [← he, tx_sp]⟩
  refine ⟨z, ?_, paths.push.left ij jy⟩
  rcases far_agrees hy.1.1 with h|h
  · exact h.symm.trans_lt ((pre_low ha hy).trans_lt rh')
  exact h.2.trans rl

lemma pre (hi : i ∈ after) (ht : i 0 ≠ 1) (low : note i ≤ -(2 * m)) :
    ∃ z, Middle.L (B.Z z) < -m ∧ board.Chron deck i (tx 1 z) := by
  exact pre' hi ht (by rarith [low, margin.1]) lo (by rarith [dp, margin.1])

/-- Late high label is reachable from a definitely post seam mark. -/
lemma post (hi : i ∈ deck) (he : i ∉ early) (high_note : last ≤ note i) :
    ∃ j ∈ early, e j 0 = b.T ∧ v.a / 8 ≤ gap b.H (e j) ∧ board.Chron deck j i := by
  have high : 5 * d ≤ tune d i := by
    change 5 * d ≤ l (f i) - d * i 0
    rarith [show last ≤ l (f i) from high_note, last_val, dp,
      mul_le_mul_of_nonneg_left hi.1.2 dp.le]
  obtain ⟨j, hj, ji⟩ := post_step ⟨(cover hi).resolve_right he, high⟩ he
  have cl : IsClosed Post :=
    (solid_tune _).preimage_isClosed_of_isClosed closedAfter isClosed_Ici
  obtain ⟨y, ⟨yj, hy⟩, low⟩ := ((paths.past j).inter_right cl).exists_isMinOn
    ⟨j, .refl hj.1.1, hj⟩ (continuous_apply (0 : Fin 4)).continuousOn
  have ea : y ∈ early := by
    by_contra hn
    obtain ⟨z, hz, zy⟩ := post_step hy hn
    exact (zy.temporal_lt good clock).not_ge (low ⟨(zy.causal good).trans yj, hz⟩)
  refine ⟨y, ea, (seam_iff ea).mp hy.1, ?_, paths.push.right yj ji⟩
  have h := post_high hy
  rw [read_seam ea hy.1] at h
  rw [clamp_hi (by rarith [h, dp])] at h
  rarith [h, aperture, dp]

end Dock
end

section
namespace Dock

/-! ## Exact route

Also export the sharper seam-to-gate cost correspondence, for arguments
where one has to distinguish competing optimal arrivals. Here the floor of
interest will be high. We can split a path at the seam; for lifting paths
in reverse we use the causal version `travel` of `ride`.
-/

open Rig Join Boat
open Host World _root_.Set _root_.Filter
open scoped FastInstances FastInstances.Elementwise
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

attribute [local irreducible] CdWithinAt

variable [Rig] [Rear] [Slope] [Join] [Boat]
variable {p q x i j : V 4} {z : V 3}

lemma early_lift (sx : x ∈ b.slab) (jx : b.i x ∈ v.L.U) (rx : b.i x ∈ X) :
    f.symm (b.i x) ∈ early ∧ e (f.symm (b.i x)) = x := by
  refine ⟨⟨aboard rx, ?_⟩, by rw [e, right rx, ei sx]⟩
  change f (f.symm _) ∈ v.L.U ∩ b.e ⁻¹' b.slab
  rw [right rx]
  exact ⟨jx, show b.e (b.i x) ∈ b.slab from (ei sx).symm ▸ sx⟩

lemma note_price (hj : j ∈ early) (ha : j ∈ after)
    (hg : -(v.a / 8) ≤ gap b.H (e j)) :
    note j = gap b.H (e j) := by
  rw [read_seam hj ha]
  exact clamp_hi ((show -9 * d ≤ _ by rarith [hg, dp, aperture]).trans (le_clamp _))

lemma gate_price (hz : tx 1 z ∈ deck) (hg : -(v.a / 8) ≤ note (tx 1 z)) :
    note (tx 1 z) = Middle.L (B.Z z) := by
  rcases far_agrees hz with h|h
  · exact h
  have lo : -7 * d > note (tx 1 z) := h.1
  rarith [hg, lo, dp, aperture]

lemma board_via [Lor.PathTheory] (pq : cap.Causal v.L.U p q) (hq : q ∈ X) :
    board.Causal deck (f.symm p) (f.symm q) :=
  Pass.causal_map (pq.restrict fun _ _ r => retain_left r hq)
    (fun _ => aboard) (fun _ => backward)

variable [Lor.PathTheory]

lemma travel_from (hi : i ∈ early) (hx : x 0 ≤ b.T) (l : east.Causal room (e i) x) :
    x ∈ b.slab ∧ cap.Causal v.L.U (f i) (b.i x) := by
  have ht := (upon hi).1
  refine ⟨course_slab ⟨l.right_mem, ht.trans (l.temporal_le east_time), hx⟩, ?_⟩
  rw [← identify hi]
  exact travel l ht hx (by rw [identify hi]; exact layer hi)

lemma interpolate (hi : i ∈ early) (hj : j ∈ early)
    (l : east.Causal room (e i) x) (r : east.Causal room x (e j)) :
    ∃ k ∈ early, e k = x ∧ board.Causal deck i k ∧ board.Causal deck k j := by
  have ht := (upon hj).2
  obtain ⟨sx, lx⟩ := travel_from hi ((r.temporal_le east_time).trans ht) l
  have rx := travel r sx.1.1 ht lx.right_mem
  rw [identify hj] at rx
  have jx := retain hj.1
  have xx := retain_left rx jx
  obtain ⟨inE, eq⟩ := early_lift sx lx.right_mem xx
  exact ⟨_, inE, eq, left hi.1 ▸ board_via lx xx, left hj.1 ▸ board_via rx jx⟩

omit [Rear] [Slope] [Join] [Boat] [Lor.PathTheory] in
lemma clamp_lt {s r} (hr : -9 * d ≤ r) (hs : s < r) : clamp s < r := by
  by_contra! h
  rw [clamp_hi (hr.trans h)] at h
  exact hs.not_ge h

lemma make_landfall (hi : i ∈ early)
    (l : east.Causal room (e i) x) (t : x 0 = b.T)
    (hg : gap b.H x < last) :
    ∃ j ∈ early, e j = x := by
  obtain ⟨sx, lx⟩ := travel_from hi t.le l
  have lu := lx.right_mem
  have h0 : b.i x 0 = 0 := by
    refine (layer_time lu).eq_or_lt.resolve_right fun lt => ?_
    have s := (sound.early lu lt).2
    rw [ei sx, t] at s
    exact (lt_irrefl _) s
  have hl := seam lu h0
  have hb : b.g (b.i x) = gap b.H x := by rw [Bay.g, Bay.r, ei sx]; rfl
  rw [hb] at hl
  have xx := keep lu (hl.trans_le (clamp_lt (by rarith [last_val, dp]) hg).le)
  exact ⟨_, early_lift sx lu xx⟩

lemma monotone_path (hi : i ∈ after) (ij : board.Causal deck i j) : note i ≤ note j :=
  note_up (ij.restrict fun _ l _ => follows l hi)

/-- Extend from an active level without cost increase. We approximate by
the slow positive-cost steps of `pre'`, and minimize using compact futures. -/
lemma sail (hi : i ∈ after) (ht : i 0 ≠ 1)
    (hn : note i ∈ Icc (-(v.a / 8)) (v.a / 8)) :
    ∃ z, board.Causal deck i (tx 1 z) ∧ Middle.L (B.Z z) ≤ note i := by
  have he : note i < 8 * d := by rarith [hn.2, dp, aperture]
  have eq {z} (p : board.Causal deck i (tx 1 z)) :=
    gate_price p.right_mem (hn.1.trans (monotone_path hi p))
  let S := {j | board.Causal deck i j} ∩ {j | j 0 = 1}
  have near {r} (lt : note i < r) (le : r ≤ 8 * d) : ∃ j ∈ S, note j < r := by
    obtain ⟨z, lt', ch⟩ := pre' hi ht lt (by rarith [lt, hn.1, dp, aperture]) le
    have p := ch.causal good
    exact ⟨tx 1 z, ⟨p, rfl⟩, (eq p).trans_lt lt'⟩
  have cpt : IsCompact S :=
    (paths.future _).inter_right (isClosed_eq (continuous_apply 0) continuous_const)
  obtain ⟨j, hj, low⟩ := cpt.exists_isMinOn
    (by obtain ⟨j, hj, -⟩ := near he le_rfl; exact ⟨_, hj⟩)
    (f := note) fun _ hj => (note_diff hj.1.right_mem).continuousAt.continuousWithinAt
  obtain ⟨z, rfl⟩ : ∃ z, tx 1 z = j :=
    ⟨sp j, by rw [← show j 0 = 1 from hj.2, tx_sp]⟩
  refine ⟨z, hj.1, (eq hj.1).ge.trans ?_⟩
  by_contra! lt
  obtain ⟨k, hk, bad⟩ := near (lt_min lt he) (min_le_right _ _)
  exact bad.not_ge ((min_le_left _ _).trans (low hk))

theorem route : Route b.ge b.T b.H v.a B := by
  have short {i} (hi : i ∈ early) : i 0 < 1 := off_gate hi.1 (layer hi)
  refine ⟨early, e, ?_, closedEarly, ?_, inter_subset_left, short,
    fun h g => pier h (high_clock g), interpolate, ?_, ?_, ?_⟩
  · rw [end_eq]; rarith [aperture, last_val]
  · intro i hi
    exact ((sound.cde (layer hi)).continuousAt.comp
      (forward hi.1).cd.continuousAt).continuousWithinAt
  · intro i j _ hj lt ij
    apply early_path
    refine ij.restrict fun _ _ r => (cover r.left_mem).resolve_left fun a => ?_
    exact lt.ne ((seam_iff hj).mp (follows r a))
  · intro i z hi iz
    obtain ⟨j, ij, jz⟩ := split iz hi (gate_after iz.right_mem)
    have hj := ij.right_mem
    have ha := jz.left_mem
    refine ⟨j, hj, (seam_iff hj).mp ha, early_path ij, jz.mono inter_subset_left,
      fun hg => ?_⟩
    have le := (note_price hj ha hg).ge.trans (note_up jz)
    exact le.trans (gate_price iz.right_mem (hg.trans le)).le
  · intro i x hi l t hg
    obtain ⟨j, hj, rfl⟩ := make_landfall hi l t (by rarith [hg.2, last_val, aperture, dp])
    have ha := (seam_iff hj).mpr t
    refine ⟨j, hj, rfl, ?_⟩
    have p := note_price hj ha hg.1
    rw [← p] at hg ⊢
    exact sail ha (short hj).ne hg

variable {y : V 4} {r : ℝ}
open World.Panel (invert)

/-! ## Finite tests -/

section
omit [Rear] [Slope] [Join] [Boat]

omit [Rig] [Lor.PathTheory] in
lemma room_contains : eCoords ⊆ room := fun _ hx => hx.2

lemma initial (xy : east.Chron room x y) (hy : y 0 ≤ 0) : east.Chron eCoords x y :=
  tighten east_good xy fun _ _ r =>
    ⟨(r.temporal_le east_time).trans hy, r.left_mem⟩

lemma bottom_crossing {U} (xy : east.Chron U x y) (hx : x 0 < 0) (hy : 0 < y 0) :
    ∃ u, east.Chron U x (tx 0 u) ∧ east.Chron U (tx 0 u) y := by
  obtain ⟨p, hp, hm, rfl, rfl⟩ := xy
  obtain ⟨t, ht, eq⟩ := intermediate_value_Ioo zero_le_one
    ((continuous_apply _).comp_continuousOn hp.continuousOn) ⟨hx, hy⟩
  obtain ⟨u, eu⟩ := seam_repr eq
  exact ⟨u, eu ▸ hp.chron_of_lt hm ht.1 (Icc_subset_Icc le_rfl ht.2.le),
    eu ▸ hp.chron_of_lt hm ht.2 (Icc_subset_Icc ht.1.le le_rfl)⟩

lemma launch (xy : east.Chron room x y) (hx : x 0 < 0) (hy : 0 < y 0) :
    ∃ u, east.Chron eCoords x (tx 0 u) ∧ east.Chron room (tx 0 u) y := by
  obtain ⟨u, xu, uy⟩ := bottom_crossing xy hx hy
  exact ⟨u, initial xu le_rfl, uy⟩

end

omit [Lor.PathTheory] in
lemma same (hi : i ∈ early) (hj : j ∈ early) (eq : e i = e j) : i = j :=
  (left hi.1).symm.trans (by rw [← identify hi, eq, identify hj, left hj.1])

/-! ## Shaft in the chamber

We check the narrow cylinder embeds in the deck up to a time less
than the expanding-chamber seam by one delay. It clears the floor,
the ramp and the tilt.
-/

section
omit [Rig] [Rear] [Slope] [Join] [Boat] [Lor.PathTheory]
abbrev inRing (z : V 3) := rad z ∈ Icc 0.135 0.184
abbrev offRingEdge (z : V 3) := rad z ∈ Icc 0.134 stop

lemma buffer (hz : inRing z) : ∀ᶠ u in 𝓝 z, offRingEdge u :=
  continuous_rad.continuousAt.eventually (Icc_mem_nhds
    (lt_of_lt_of_le (by norm_num) hz.1)
    (hz.2.trans_lt (by norm_num [stop])))

lemma buffered (hx : offRingEdge (sp x)) : x ∈ room :=
  ⟨le_trans (by norm_num [rim]) hx.1, hx.2⟩

lemma interior_room (hx : inRing (sp x)) : room ∈ 𝓝 x :=
  (continuous_sp.continuousAt.eventually (buffer hx)).mono (fun _ => buffered)

end

section
omit [Rear] [Slope] [Join] [Boat]

/-- Near the bottom, a temporal function vanishing on the bottom
must have the same sign as the chamber time: to reach any nearby
point of positive time by timelike path from a fixed point of negative
time (and dually) we pass through the common zero. -/
lemma floor_sign (hb : x 0 = 0) (hx : inRing (sp x)) {F : V 4 → ℝ}
    (hf : east.TemporalAt F x) (zero : ∀ᶠ z in 𝓝 (sp x), F (tx 0 z) = 0) :
    ∀ᶠ y in 𝓝 x, (0 ≤ F y ↔ 0 ≤ y 0) ∧ (F y = 0 ↔ y 0 = 0) := by
  have ev := hf.eventually east_good (mem_of_mem_nhds (interior_room hx))
  rw [nhdsWithin_eq_nhds.mpr (interior_room hx)] at ev
  obtain ⟨U, sub, ho, hx⟩ := mem_nhds_iff.mp (ev.and
    ((continuous_sp.continuousAt.eventually zero).and (interior_room hx)))
  have zero' {z} (hz : tx 0 z ∈ U) : F (tx 0 z) = 0 := by
    simpa only [sp_tx] using (sub hz).2.1
  have tmp : east.TemporalOn F U := fun _ h => (sub h).1
  have ur : U ⊆ room := fun _ h => (sub h).2.2
  have g := east_good.mono ur
  have options := g.frequent_chron (ho.mem_nhds hx)
  obtain ⟨a, ax⟩ := options.2.exists
  obtain ⟨b, xb⟩ := options.1.exists
  have lo := ((ax.mono ur).temporal_lt east_good east_time).trans_eq hb
  have hi := hb.symm.trans_lt ((xb.mono ur).temporal_lt east_good east_time)
  filter_upwards [ax.eventually_right g ho, xb.eventually_left g ho] with y ay yb
  rcases lt_trichotomy 0 (y 0) with h|h|h
  · obtain ⟨z, _, zy⟩ := bottom_crossing ay lo h
    have s := (zero' zy.left_mem).symm.trans_lt (zy.temporal_lt g tmp)
    exact ⟨iff_of_true s.le h.le, iff_of_false s.ne' h.ne'⟩
  · obtain ⟨z, rfl⟩ := seam_repr h.symm
    rw [zero' ay.right_mem]
    exact ⟨.rfl, .rfl⟩
  · obtain ⟨z, yz, _⟩ := bottom_crossing yb h hi
    have s := (yz.temporal_lt g tmp).trans_eq (zero' yz.right_mem)
    exact ⟨iff_of_false s.not_ge h.not_ge, iff_of_false s.ne h.ne⟩

omit [Lor.PathTheory] in
lemma foot_zero (hz : offRingEdge z) :
    v.L.floorTime (b.i (tx 0 z)) = 0 := by
  have hc := (le_radClock_iff (by norm_num)).mp (pier_clock hz.1)
  rw [(sound.top ⟨hc, hz.2.trans (by norm_num [stop])⟩).2, Layer.floorTime,
    Layer.sp_base, Layer.base, tx_zero, sub_self]

abbrev narrow := Geometry.tube 0.135 0.184 (Icc 0 (b.T - D))

omit [Lor.PathTheory] in
lemma narrow_slab (hx : x ∈ narrow) : x ∈ b.slab :=
  course_slab ⟨mem_of_mem_nhds (interior_room hx.2), hx.1.1,
    hx.1.2.trans (sub_le_self _ reach.delay.1.le)⟩

omit [Lor.PathTheory] in
lemma foot_back (hx : x ∈ narrow) (p0 : v.L.floorTime (b.i x) = 0) : x 0 = 0 := by
  have hs := narrow_slab hx
  have ep : v.L.base (sp (b.i x)) = b.i x := by
    rw [Layer.base, ← sub_eq_zero.mp p0, tx_sp]
  have mem := (sound.floor hs).mpr p0.ge
  have h := (sound.base (y := sp (b.i x)) (by rwa [ep])
    (by rw [ep, Bay.r, ei hs]; exact hx.2.1)).1
  rwa [ep, ei hs] at h

/-- Vertical continuation in time: we leave the floor into the
layer; since the floor cannot be met again, we remain in the layer. -/
lemma narrow_inside (hx : x ∈ narrow) : b.i x ∈ v.L.U := by
  obtain ⟨t, z, rfl⟩ : ∃ t z, x = tx t z := ⟨_, _, (tx_sp x).symm⟩
  let F := v.L.floorTime ∘ b.i
  have hz : inRing z := by simpa only [sp_tx] using hx.2
  have h0 := foot_zero (buffer hz).self_of_nhds
  apply (sound.floor (narrow_slab hx)).mpr
  rcases (show 0 ≤ t from hx.1.1).eq_or_lt with rfl|ht
  · exact h0.ge
  have line {r} (hr : r ∈ Icc 0 t) : tx r z ∈ narrow :=
    ⟨⟨hr.1, hr.2.trans hx.1.2⟩, by rwa [sp_tx]⟩
  have hs := narrow_slab (line (left_mem_Icc.mpr ht.le))
  have mem := (sound.floor hs).mpr h0.ge
  have tmp : east.TemporalAt F (tx 0 z) :=
    (chart mem (by rwa [ei hs])).inverse_speed (sound.cdi hs) (sound.ei hs)
      (floor_speed mem h0)
  have pos := floor_sign rfl (by rwa [sp_tx]) tmp
    (by rw [sp_tx]; exact (buffer hz).mono (fun _ => foot_zero))
  have c : Continuous (fun r => tx r z) := continuous_id.tx continuous_const
  obtain ⟨s, hs, sig, hst⟩ := (show ∃ᶠ r : ℝ in 𝓝 0, 0 < r from
    frequently_gt_nhds 0).and_eventually ((c.continuousAt.eventually pos).and
      (gt_mem_nhds ht)) |>.exists
  by_contra! h
  have cont : ContinuousOn (fun r => F (tx r z)) (Icc s t) :=
    fun r hr =>
      let l := line ⟨hs.le.trans hr.1, hr.2⟩
      (show ContinuousAt (fun r => F (tx r z)) r from
        ((floor_cd _).comp _ (sound.cdi (narrow_slab l))).continuousAt.tendsto.comp
          (c.tendsto r)).continuousWithinAt
  obtain ⟨r, hr, eq⟩ := intermediate_value_Icc' hst.le cont ⟨h.le, sig.1.mpr hs.le⟩
  exact (hs.trans_le hr.1).ne' (foot_back (line ⟨hs.le.trans hr.1, hr.2⟩) eq)

end

omit [Boat] in
lemma narrow_label (hx : x ∈ narrow) : l (b.i x) < last := by
  have e := ei (narrow_slab hx)
  by_contra! h
  rcases illuminate (narrow_inside hx) (by rarith [h, dp, last_val]) with eq|close
  · rw [eq.1.self_of_nhds, β, Bay.r, e] at h
    exact (hx.2.2.trans_lt (show _ < stop by norm_num [stop])).not_ge (by rarith [h])
  exact close.off.not_ge (by rw [e]; exact hx.1.2)

lemma narrow_retain (hx : x ∈ narrow) : b.i x ∈ X :=
  keep (narrow_inside hx) (narrow_label hx).le

section
omit [Rig] [Rear] [Slope] [Join] [Boat] [Lor.PathTheory]
/-- Cap and east germwise inverse maps, as an open chart. -/
def clearAt (F H : V 4 → V 4) (p) :=
  ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 4 F q ∧ H (F q) = q

def lens (F H : V 4 → V 4) := {p | clearAt F H p ∧ clearAt H F (F p)}

lemma sends {F H} (hp : p ∈ lens F H) : F p ∈ lens H F :=
  ⟨hp.2, by rw [hp.1.self_of_nhds.2]; exact hp.1⟩

lemma open_lens {F H} : IsOpen (lens F H) := isOpen_iff_mem_nhds.mpr fun _ hp =>
  hp.1.eventually_nhds.and (hp.1.self_of_nhds.1.continuousAt.eventually hp.2.eventually_nhds)

def openChart (F H : V 4 → V 4) : OpenPartialHomeomorph (V 4) (V 4) where
  toFun := F
  invFun := H
  source := lens F H
  target := lens H F
  map_source' _ := sends
  map_target' _ := sends
  left_inv' _ h := h.1.self_of_nhds.2
  right_inv' _ h := h.1.self_of_nhds.2
  open_source := open_lens
  open_target := open_lens
  continuousOn_toFun _ h := h.1.self_of_nhds.1.continuousAt.continuousWithinAt
  continuousOn_invFun _ h := h.1.self_of_nhds.1.continuousAt.continuousWithinAt
end

def shaft : Shaft where
  T := b.T - D
  D := D
  e := b.ge
  mid := (openChart b.i b.e).trans f.symm

omit [Lor.PathTheory] in
lemma mid_apply (x) : shaft.mid x = f.symm (b.i x) := rfl

lemma narrow_source (hx : x ∈ narrow) : x ∈ shaft.mid.source :=
  let hs := narrow_slab hx
  let hp := narrow_inside hx
  ⟨⟨((sound.cdi4 hs).eventually (by decide)).and (sound.ei hs),
    ((sound.cde4 hp).eventually (by decide)).and (sound.ie_germ hp)⟩,
    target (narrow_retain hx)⟩

lemma narrow_cd (hx : x ∈ narrow) : ContDiffAt ℝ 4 shaft.mid x :=
  (inverse_cd4 (narrow_retain hx)).comp x (sound.cdi4 (narrow_slab hx))

lemma narrow_deck (hx : x ∈ narrow) : shaft.mid x ∈ deck := aboard (narrow_retain hx)

lemma narrow_round (hx : x ∈ narrow) : f (shaft.mid x) = b.i x :=
  right (narrow_retain hx)

lemma narrow_chart (hx : x ∈ narrow) : shaft.mid x 0 ∈ Ico 0 1 ∧
    B.A (sp (shaft.mid x)) < B.last := by
  have hd := narrow_deck hx
  refine ⟨⟨hd.1.1, off_gate hd (by rw [narrow_round hx]; exact narrow_inside hx)⟩,
    hd.2.lt_of_ne fun he => (narrow_label hx).not_ge ?_⟩
  simpa only [narrow_round hx] using high_side hd he

omit [Lor.PathTheory] in
lemma early_mid (hi : i ∈ early) : shaft.mid (e i) = i := by
  rw [mid_apply, identify hi, left hi.1]

omit [Lor.PathTheory] in
lemma shaft_pier (hz : inRing z) :
    ∀ᶠ u in 𝓝 z, shaft.mid (tx 0 u) = tx 0 (invert u) := by
  filter_upwards [buffer hz] with u hu
  obtain ⟨hi, eq⟩ := pier (buffered (by rwa [sp_tx])) (pier_clock hu.1)
  rw [← eq, early_mid hi]

lemma foot_mid_back (hx : x ∈ narrow) (h0 : shaft.mid x 0 = 0) : x 0 = 0 := by
  obtain ⟨z, eq⟩ := seam_repr h0
  have hd := narrow_deck hx
  rw [eq] at hd
  have hp : b.i x = v.post z := by rw [← narrow_round hx, eq, floor_map hd]
  have nm := hp ▸ narrow_inside hx
  have hr : rad (v.x z) < v.R := lt_of_not_ge fun ho => off_tail nm (report.shelf ho)
  apply foot_back hx
  rw [hp, Kite.post_inner hr, Kite.mark, Layer.floorTime, Layer.sp_base, Layer.base,
    tx_zero, sub_self]

lemma narrow_floor (hx : x ∈ narrow) :
    ∀ᶠ y in 𝓝 x, (0 ≤ shaft.mid y 0 ↔ 0 ≤ y 0) ∧ (shaft.mid y 0 = 0 ↔ y 0 = 0) := by
  have hu := narrow_deck hx
  rcases hx.1.1.eq_or_lt with h0|h0
  · have hp := narrow_retain hx
    have hs := narrow_slab hx
    rw [mid_apply] at hu
    have tmp := (forward hu).inverse_speed (inverse_cd hp) (inverse_id hp) (clock _ hu)
    apply floor_sign h0.symm hx.2
      ((chart (narrow_inside hx) (by rwa [ei hs])).inverse_speed
        (sound.cdi hs) (sound.ei hs) tmp)
    filter_upwards [shaft_pier hx.2] with u eq
    change shaft.mid _ 0 = _
    rw [eq]
    rfl
  · have hmid := hu.1.1.lt_of_ne' fun he => h0.ne' (foot_mid_back hx he)
    have c : Continuous (fun x : V 4 => x 0) := continuous_apply _
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds h0),
      (narrow_cd hx).continuousAt.eventually
        (c.continuousAt.eventually (lt_mem_nhds hmid))] with y hy h
    exact ⟨iff_of_true h.le hy.le, iff_of_false h.ne' hy.ne'⟩

def vacCone (x : V 4) := Cone.ofSlice (Real.exp (2 * x 0) • b.ge x)

omit [Lor.PathTheory] in
lemma inner_germ (hp : p ∈ v.L.U) (hs : b.e p ∈ b.slab) :
    ∀ᶠ q in 𝓝 p, bin.cone q = (vacCone (b.e q)).pull (jacmat b.e q) := by
  filter_upwards [ok.chamber hp, sound.cone_germ hp hs] with q chamber local_eq
  change Cone.ofSlice ((v.c.Ω q)⁻¹ ^ 2 • v.c.g q) = _
  rw [chamber.1, chamber.2, inv_one, one_pow, one_smul, local_eq,
    vacCone, Cone.ofSlice_smul (Real.exp_pos _), Cone.pull_scale]

omit [Lor.PathTheory] in
lemma early_germ (hi : i ∈ early) :
    ∀ᶠ j in 𝓝 i, DifferentiableAt ℝ e j ∧
      Cone.ofSlice (B.gm j) = (vacCone (e j)).pull (jacmat e j) := by
  have cf := (forward hi.1).cd
  have he := (sound.cde (layer hi)).eventually (by decide)
  filter_upwards [cf.eventually (by decide), (trail hi.1).cone,
    cf.continuousAt.eventually (he.and (inner_germ (layer hi) hi.2.2))]
    with j fc eq hj
  have df := fc.differentiableAt one_ne_zero
  have de := hj.1.differentiableAt one_ne_zero
  refine ⟨de.comp j df, ?_⟩
  rw [eq, hj.2, ← Cone.pull_mul, ← jacmat_comp de df]
  rfl

lemma narrow_germ (hx : x ∈ narrow) :
    ∀ᶠ y in 𝓝 x, (jacmat shaft.mid y).det ≠ 0 ∧
      (Cone.ofSlice (B.gm (shaft.mid y))).pull (jacmat shaft.mid y) = vacCone y := by
  have round : e ∘ shaft.mid =ᶠ[𝓝 x] id := by
    filter_upwards [shaft.mid.open_source.mem_nhds (narrow_source hx)] with y hy
    exact shaft.mid.left_inv hy
  have early' : shaft.mid x ∈ early := by
    refine ⟨narrow_deck hx, ?_, ?_⟩
    · rw [narrow_round hx]; exact narrow_inside hx
    · show e (shaft.mid x) ∈ b.slab
      rw [show e _ = x from round.self_of_nhds]; exact narrow_slab hx
  have c := narrow_cd hx
  filter_upwards [c.continuousAt.eventually (early_germ early'), round.eventuallyEq_nhds,
    c.eventually (by decide)] with y eq inv cy
  have prod := (jacmat_comp eq.1 (cy.differentiableAt (by decide))).symm.trans
    (inv.jacmat_eq.trans (by rw [jacmat_id]))
  constructor
  · apply right_ne_zero_of_mul (a := (jacmat e (shaft.mid y)).det)
    rw [← Matrix.det_mul, prod, Matrix.det_one]; exact one_ne_zero
  · rw [eq.2, ← Cone.pull_mul, prod, Cone.pull_one,
      show e _ = y from inv.self_of_nhds]

theorem shaft_valid : shaft.Valid b.ge B where
  delay := reach.delay.1
  head := by change 3 * D < b.T - D; rarith [reach.delay.2]
  tube := reach.narrow
  room := reach.spacious
  base _ := .rfl
  chart hx := ⟨narrow_source hx, narrow_chart hx⟩
  cd := narrow_cd
  det hx := (narrow_germ hx).self_of_nhds.1
  physical hx := (narrow_germ hx).mono fun _ => And.right
  floor := narrow_floor
  pier := shaft_pier

/-! ## The probe -/

variable {s : ℝ} (beam : Beam b.ge b.T b.H v.a pin D m h s)
include beam

omit [Rear] [Slope] [Join] [Boat] [Lor.PathTheory] in
lemma high_hit (hx : x 0 = s) (xz : east.Causal eCoords x (tx 0 z)) :
    0.135 < rad z := by
  simpa only [sp_tx] using beam.early (xz.mono room_contains) hx rfl

omit [Lor.PathTheory] in
lemma hit (hx : x 0 = s) (xz : east.Causal eCoords x (tx 0 z)) :
    tx 0 (invert z) ∈ early ∧ e (tx 0 (invert z)) = tx 0 z :=
  pier xz.right_mem.2 (high_clock (high_hit beam hx xz).le)

lemma reached_seam (hz : Reached b.ge B.gm B s z) :
    ∃ i ∈ early, i ∈ after ∧ board.Causal after i (tx 1 z) ∧
      ∃ x, x 0 = s ∧ east.Causal room x (e i) := by
  obtain ⟨x, u, hx, xu, uz⟩ := hz
  obtain ⟨hu, eq⟩ := hit beam hx xu
  obtain ⟨i, ui, iz⟩ := split uz hu (gate_after uz.right_mem)
  exact ⟨i, ui.right_mem, iz.left_mem, iz, x, hx,
    (xu.mono room_contains).trans (eq ▸ early_path ui)⟩

lemma exclude (hz : Reached b.ge B.gm B s z) : -m < Middle.L (B.Z z) := by
  obtain ⟨i, hi, ha, iz, x, hx, xi⟩ := reached_seam beam hz
  have hg := beam.exclude xi hx ((seam_iff hi).mp ha)
  have h := hg.trans_le ((le_clamp _).trans (read_seam hi ha ▸ note_up iz))
  exact h.trans_eq ((far_agrees iz.right_mem.1).eq_left (lo.trans h).le)

omit [Lor.PathTheory] in
lemma early_high (hi : i ∈ early) (high : last ≤ l (f i)) :
    east.Chron room (tx s pin) (e i) := by
  have active : -8 * d ≤ l (f i) := by rarith [high, last_val, dp]
  rcases illuminate (layer hi) active with ⟨eq, -⟩|close
  · rw [eq.self_of_nhds, β] at high
    have hr : stop ≤ b.r (f i) := by rarith [high]
    exact beam.through (here hi) ((show 0.183 ≤ stop by norm_num [stop]).trans hr)
      ⟨(min_le_left ..).trans (upon hi).1, (upon hi).2⟩
  · apply beam.post (here hi) ⟨close.post, (upon hi).2⟩
    change v.a / 8 ≤ b.g (f i)
    rarith [gap_bound (layer hi) active, high, last_val, aperture, dp]

lemma lit (hs : s < 0) (hi : i ∈ early) (lamp : east.Chron room (tx s pin) (e i)) :
    LitUp b.ge B.gm B s pin i := by
  have bridge {u} (xu : east.Chron eCoords (tx s pin) (tx 0 u)) :=
    hit beam rfl (xu.causal (east_good.mono room_contains))
  rcases (upon hi).1.eq_or_lt with he|ht
  · have lamp' := initial lamp he.ge
    obtain ⟨u, eq⟩ := seam_repr he.symm
    rw [eq] at lamp'
    obtain ⟨hu, eq'⟩ := bridge lamp'
    exact ⟨u, lamp', .inl (same hu hi (eq'.trans eq.symm))⟩
  · obtain ⟨u, xu, ui⟩ := launch lamp hs ht
    obtain ⟨hu, eq⟩ := bridge xu
    exact ⟨u, xu, .inr (signal hu hi (by rwa [eq]))⟩

lemma lit_high (hs : s < 0) (hi : i ∈ deck) (level : last ≤ note i) :
    LitUp b.ge B.gm B s pin i := by
  by_cases he : i ∈ early
  · exact lit beam hs he (early_high beam he level)
  obtain ⟨j, hj, t, g, ji⟩ := post hi he level
  obtain ⟨u, xu, uj⟩ := lit beam hs hj
    (beam.post (here hj) ⟨(sub_le_self _ reach.width.le).trans t.ge, t.le⟩ g)
  exact ⟨u, xu, .inr (uj.elim (· ▸ ji) (·.trans ji))⟩

lemma flash (hx : x ∈ room) (low : rad (sp x) ≤ 0.135)
    (past : s + D ≤ x 0) (future : x 0 + D ≤ b.T) (hz : Reached b.ge B.gm B s z) :
    ∃ i ∈ early, e i 0 = b.T ∧ board.Causal deck i (tx 1 z) ∧ east.Chron room x (e i) := by
  obtain ⟨i, hi, ha, iz, y, hy, yi⟩ := reached_seam beam hz
  have t := (seam_iff hi).mp ha
  exact ⟨i, hi, t, iz.mono (fun _ h => h.1),
    (reach.flash.send ⟨trivial, hx⟩ (low.trans (by norm_num))
      (yi.mono fun _ h => ⟨trivial, h⟩)
      (by rwa [hy]) (by rwa [t])).mono (fun _ h => h.2)⟩

omit beam in
lemma pre_gap (hi : i ∈ early) (l : east.Chron room (e i) x) (t : x 0 = b.T)
    (rl : -7 * d < r) (rh : r ≤ last) (low : gap b.H x < r) :
    ∃ z, Middle.L (B.Z z) < r ∧ board.Chron deck i (tx 1 z) := by
  obtain ⟨j, hj, rfl⟩ := make_landfall hi (l.causal east_good) t (low.trans_le rh)
  have ha := (seam_iff hj).mpr t
  have price : note j < r := by
    rw [read_seam hj ha]
    exact clamp_lt (by rarith [rl, dp]) low
  obtain ⟨z, hz, jz⟩ := pre' ha (off_gate hj.1 (layer hj)).ne price rl rh
  exact ⟨z, hz, (signal hi hj l).trans jz⟩

omit beam in
/-- Illumination through the late pre strip. -/
lemma low_later (hi : i ∈ early) (low : rad (sp (e i)) ≤ 0.135)
    (t : e i 0 ∈ Ico (b.T - D) b.T) :
    ∃ z, Middle.L (B.Z z) < -m ∧ board.Chron deck i (tx 1 z) := by
  obtain ⟨x, tx, gx, ix⟩ := reach.low (here hi) low t
  exact pre_gap hi ix tx lo (by rarith [margin.1, last_val, dp]) (by rarith [gx, margin.1])

omit beam [Lor.PathTheory] in
lemma depart (pre : ∃ z, Middle.L (B.Z z) < last ∧ board.Chron deck i (tx 1 z)) :
    ∃ z, B.A z < B.last ∧ board.Chron deck i (tx 1 z) := by
  obtain ⟨z, hz, iz⟩ := pre
  have h := iz.right_mem
  have off := h.2.lt_of_ne fun eq =>
    let high : last ≤ note (tx 1 z) := high_side h eq
    have lo : -(v.a / 8) ≤ last := by rarith [last_val, aperture, dp]
    hz.not_ge (high.trans_eq (gate_price h (lo.trans high)))
  exact ⟨z, by simpa only [sp_tx] using off, iz⟩

lemma flash_inner (hi : i ∈ early) (low : rad (sp (e i)) ≤ 0.135)
    (past : s + D ≤ e i 0) (future : e i 0 + D ≤ b.T) :
    ∀ z, Reached b.ge B.gm B s z → board.Chron deck i (tx 1 z) := by
  intro z hz
  obtain ⟨j, hj, _, jz, ij⟩ := flash beam (here hi) low past future hz
  exact paths.push.left (signal hi hj ij) jz

lemma probe {R : ℝ} (hR : 0 < R) (past : s + D ≤ -R) :
    Probe b.ge B.gm B shaft s (-m) R pin where
  low := by rw [end_eq]; rarith [margin.1, dp, last_val]
  early := high_hit beam
  exclude := exclude beam
  side hi e := lit_high beam (by rarith [past, hR, reach.delay.1]) hi (high_side hi e)
  front {z} hz hc := by
    have hi : tx 0 z ∈ deck := ⟨⟨le_rfl, zero_le_one⟩, by rwa [sp_tx]⟩
    by_cases ha : tx 0 z ∈ after
    · exact .inl (pre ha zero_ne_one (by rarith [low_start ha rfl, margin.2]))
    have he := (cover hi).resolve_left ha
    have low := (front_low he hc).le
    rcases le_or_gt (b.T - D) (e (tx 0 z) 0) with h|h
    · have lt := (upon he).2.lt_of_ne fun e => ha ((seam_iff he).mpr e)
      exact .inl (low_later he low ⟨h, lt⟩)
    · right
      exact flash_inner beam he low (by rarith [past, hR, (upon he).1]) (by rarith [h])
  high {x} hx t far :=
    initial (beam.through hx.2 far
      ⟨(min_le_right ..).trans (past.trans t), le_trans hx.1 sound.time.le⟩) hx.1
  inner {x} mem time low := by
    apply or_iff_not_imp_left.mpr
    intro hx z hz
    have t : x 0 ≤ 0 := mem.1
    obtain ⟨j, hj, late, jz, xj⟩ := flash beam mem.2 low (past.trans time)
      (by rarith [t, reach.delay.1, reach.delay.2]) hz
    have path : ∃ u, (x = tx 0 u ∨ east.Chron eCoords x (tx 0 u)) ∧
        east.Chron room (tx 0 u) (e j) := by
      rcases t.eq_or_lt with t|t
      · obtain ⟨u, rfl⟩ := seam_repr t
        exact ⟨u, .inl rfl, xj⟩
      obtain ⟨u, xu, uj⟩ := launch xj t (sound.time.trans_eq late.symm)
      exact ⟨u, .inr xu, uj⟩
    obtain ⟨u, xu, uj⟩ := path
    have h : 1 / 20 < radClock u :=
      lt_of_not_ge fun le => hx ⟨u, by rarith [le], xu⟩
    obtain ⟨hu, eq⟩ := pier uj.left_mem h.le
    exact ⟨u, h, xu, paths.push.left (signal hu hj (by rwa [eq])) jz⟩
  center {i} hi ht := by
    have hs : s < 0 := by rarith [past, hR, reach.delay.1]
    rcases le_or_gt last (note i) with high|pre_mark
    · exact .inl (lit_high beam hs hi high)
    have rl : -7 * d < last := by rarith [last_val, dp]
    by_cases ha : i ∈ after
    · right; right; left
      exact depart (pre' ha ht.ne pre_mark rl le_rfl)
    have he := (cover hi).resolve_left ha
    have t := upon he
    have less := t.2.lt_of_ne fun h => ha ((seam_iff he).mpr h)
    rcases le_or_gt (b.T - 4 * D) (e i 0) with late|first
    · rcases beam.late (here he) ⟨late, less⟩ with lit'|⟨x, xt, gap, ix⟩
      · exact .inl (lit beam hs he lit')
      right; right; left
      exact depart (pre_gap he ix xt rl le_rfl (by rarith [gap, aperture, last_val, dp]))
    rcases le_or_gt 0.183 (rad (sp (e i))) with out|keep
    · exact .inl (lit beam hs he (beam.through (here he) out
        ⟨(min_le_left ..).trans t.1, t.2⟩))
    rcases le_or_gt (rad (sp (e i))) 0.135 with low|inset
    · right; right; right
      exact flash_inner beam he low (by rarith [past, hR, t.1])
        (by rarith [first, reach.delay.1])
    right; left
    have cut : e i 0 < b.T - D - 3 * D := by rarith [first]
    exact ⟨_, ⟨⟨t.1, cut⟩, inset, keep⟩, early_mid he⟩

omit beam in
lemma safe : Safe b.ge P pin B := by
  refine ⟨shaft, shaft_valid, ?_⟩
  intro R hR
  have t : Tendsto (fun n : ℕ => -(n:ℝ) * P) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_mul_const reach.period
  filter_upwards [reach.beam, t.eventually (eventually_le_atBot (-R - D))] with k beam hk
  exact ⟨-m, probe beam hR (by rarith [hk])⟩

end Dock
end

section

open Dock

public theorem crossAPI [Static.API] [Host.Adapter.API] [Lor.PathTheory]
    [Middle.SafePathsAPI] : CrossAPI where
  cross {v} {k} {b} {P} {y} ok _ sound lights := by
    obtain ⟨D, m, h, reach⟩ := lights
    let : Rig := ⟨k + 13000, by omega, v, ok, b, sound, P, y, D, m, h, reach⟩
    obtain ⟨_⟩ := rear
    obtain ⟨_⟩ := slope
    obtain ⟨_⟩ := join
    obtain ⟨optic, height, log, w, report⟩ :=
      Host.Adapter.API.run ok graft (half_pos dp)
    let : Boat := ⟨k, optic, height, log, w, report,
      Middle.SafePathsAPI.ref (by omega) report.deck.geom report.deck.static, tail_closed⟩
    exact ⟨B, report.deck, level, safe, route⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Beacon.crossAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon

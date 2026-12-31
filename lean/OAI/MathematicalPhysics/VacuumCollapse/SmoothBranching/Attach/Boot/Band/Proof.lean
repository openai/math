module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Boot.Band.Clock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# The product on a trimmed exterior band

This completes `Boot.API`. Input: exterior geometry from bottom to
gate, with a side collar label. Compare product choices in Ge4, Iq2
and Ak; for crease collars also Ie2.

For both branches we use a single product through all the
creases and through to the static ramp. We exploit flexibility
in what this reference product is used for:

* do not try to make the label optical on a full strip;
* allow spacelike stops in C;
* do not specify how angles should line up between bottom and gate.

## Strict control by a clock

`Clock.lean` makes the temporal coordinate (`Dial.t`). Not just
temporal: we also need **independence of side label** in the
collar, through light and spacelike parts. Use the face ratio as
the clock at bottom and gate (A has light label there; in C we use
a flat bottom). Use the same ratio on the static tail, so there is
no need to change its prescription there.

Think of the ratio as clamped in the middle by another temporal
variable made to agree with the host slicing up to increasing
reparameterization, and staying near the high end. The clock
follows the face ratio near 0 and 1, **also** uses a steepened
version near 0 to get up to the clamp, and in the tail we lower
the clamp to deactivate it altogether. This works because moving
radially out in the tail has favorable polarity. It's implemented
by two smooth max/min operations on strict conditions.

## Warp, trim and threading

Here we warp the side label (`Warp.L`) at high labels: a small
tilt in clock, zero at the gate; we get strict lateral outflow even
on originally light parts, and we don't lose the crucial independence
since that's open. We can mask off parts where we already have strict
control, e.g., to keep a spacelike stop. The tilt is away from zero
label, so we retain the null sheet through there in A.

Trim to a final cutoff in these tilted labels; `Plan.A` is the
corresponding bottom label with artificial low continuation. Evolve
by vector field with unit clock speed, tangent to label in the collar,
vertical far out. We can solve for it everywhere by local linear
systems and convex gluing. Flow respects the trim since it preserves
high labels and uses exact clock, and it doesn't escape to infinity
since out there it is vertical. `Transport` records, in particular,
coverage through all clock times.

## Product coordinates

Flow in clock time gives the desired product. Rather than only
constructing the chart on a region with corners we prove mutual
inverses on germs; likewise metric matching at the bottom and
the gate. In particular we get a gate marking respecting high
labels without having to prepare any angular matching.

`Route` handles pullbacks and outputs the web in `Boot.API`, including
slice data and the gate bridge. Main result: `Band.ready`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Boot.Band

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise

variable {D : Band} {k : ℕ} {ε : ℝ} {p : V 4} {z : V 3}

def cap (D : Band) := (D.cut + D.hi) / 2

namespace Good
variable (ok : Good D k)
include ok

lemma cut_cap : D.cut < D.cap := left_lt_add_div_two.mpr ok.cut_hi
lemma cap_hi : D.cap < D.hi := add_div_two_lt_right.mpr ok.cut_hi
lemma lo_cut : D.lo < D.cut := ok.lo_last.trans ok.last_cut
lemma lo_cap : D.lo < D.cap := ok.lo_cut.trans ok.cut_cap

end Good

/-- Tilted side label `L` with its properties. -/
structure Warp (D : Band) (k : ℕ) (ε : ℝ) extends D.Dial k where
  L : V 4 → ℝ
  tilt : D.Tilt k ε L
  margin {p : V 4} : p ∈ D.K → L p ≤ D.cap → D.l p < D.hi
  zero_germ {p : V 4} : p ∈ D.K → L p = 0 → L =ᶠ[𝓝 p] D.l
  cd_L {p : V 4} : p ∈ D.K → D.lo ≤ L p → ContDiffAt ℝ k L p
  cross {p : V 4} : p ∈ D.K → D.lo ≤ L p →
    Cross (fderiv ℝ L p) (fderiv ℝ t p)
  radial_mark {z : V 3} : D.mark z ∈ D.K → D.low < L (D.mark z) →
    ContDiffAt ℝ k (L ∘ D.mark) z ∧ fderiv ℝ (L ∘ D.mark) z z < 0

/-! ### Compactness -/

def strip (D : Band) := {p | p ∈ D.K ∧ D.lo ≤ D.l p}

lemma Dial.low_mark (d : D.Dial k) (hz : d.r < rad z) :
    D.l (D.mark z) ≤ D.low := by
  obtain ⟨e, h⟩ := d.shore.mark hz
  exact (d.shore.far h (by rw [radius, sp_mark, e]; exact hz)).low

lemma Good.closed_strip (ok : D.Good k) : IsClosed D.strip :=
  ok.isClosed.isClosed_le continuousOn_const fun _ hp => (ok.cont_l hp).continuousWithinAt

lemma Dial.compact_strip (d : D.Dial k) : IsCompact D.strip := by
  refine (d.ok.compact d.r).of_isClosed_subset d.ok.closed_strip ?_
  rintro p ⟨hp, hl⟩
  refine ⟨hp, le_of_not_gt fun h => ?_⟩
  exact d.ok.low_lo.not_ge (hl.trans (d.shore.far hp h).low)

lemma Dial.compact_mark (d : D.Dial k) : IsCompact (D.mark ⁻¹' D.strip) := by
  refine (isCompact_rad_le d.r).of_isClosed_subset
    (d.ok.closed_strip.preimage d.ok.cd_mark.continuous) ?_
  rintro z ⟨-, hl⟩
  exact le_of_not_gt fun hz => d.ok.low_lo.not_ge (hl.trans (d.low_mark hz))

/-! ### Pencil -/

section
variable {X : Type*} {l u : X → ℝ} {x : X}

def pencil (l u : X → ℝ) (a : ℝ) (x : X) := l x + a * u x

lemma pencil_zero (l u : X → ℝ) : pencil l u 0 = l := by
  funext
  rw [pencil, zero_mul, add_zero]

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma cd_pencil (hl : ContDiffAt ℝ k l x) (hu : ContDiffAt ℝ k u x) (a : ℝ) :
    ContDiffAt ℝ k (pencil l u a) x :=
  hl.add (contDiffAt_const.mul hu)

lemma pencil_cont (hl : ContDiffAt ℝ k l x) (hu : ContDiffAt ℝ k u x) (hk : 1 ≤ (k : ℕ∞ω)) :
    ContinuousAt (fun y => fderiv ℝ (pencil l u y.1) y.2) (0,x) := by
  have h : ContDiffAt ℝ k (Function.uncurry fun y : ℝ × X => pencil l u y.1) ((0,x),x) :=
    (hl.comp _ contDiffAt_snd).add
      (contDiffAt_fst.fst.mul (hu.comp _ contDiffAt_snd))
  exact (h.fderiv (contDiffAt_snd (n := 0)) (by rwa [zero_add])).continuousAt

end

lemma Good.one (ok : D.Good k) : 1 ≤ (k : ℕ∞ω) := by
  have h : k ≠ 0 := by exact_mod_cast ok.order
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

/-! ### Tilt -/

structure Switch (D : Band) (k : ℕ) extends D.Dial k where
  b₀ : ℝ
  b₁ : ℝ
  pos : 0 < b₀
  wait : D.lo < b₀
  step : b₀ < b₁
  ready : b₁ < D.last

lemma Dial.switch (d : D.Dial k) : Nonempty (Switch D k) := by
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt_iff.mpr ⟨d.ok.positive, d.ok.lo_last⟩)
  obtain ⟨c, hc, hc'⟩ := exists_between hb'
  exact ⟨⟨d, b, c, (max_lt_iff.mp hb).1, (max_lt_iff.mp hb).2, hc, hc'⟩⟩

namespace Switch
variable (s : Switch D k)

def σ (p : V 4) := Real.smoothTransition ((D.l p - s.b₀) / (s.b₁ - s.b₀))

def offset (p : V 4) := s.σ p * D.P p * (s.t p - 1)

lemma cd_offset (hp : p ∈ D.strip) : ContDiffAt ℝ k s.offset p := by
  have c := s.ok.collar hp.1 hp.2
  have h : ContDiffAt ℝ k s.σ p :=
    (Real.smoothTransition.contDiff.of_le below_infty.le).contDiffAt.comp p
      ((c.cd.sub contDiffAt_const).div_const _)
  exact (h.mul c.mask.1).mul ((s.cd_t hp.1).sub contDiffAt_const)

lemma offset_off (hl : D.l p ≤ s.b₀) : s.offset p = 0 := by
  have h : s.σ p = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (sub_nonneg.mpr s.step.le))
  rw [offset, h, zero_mul, zero_mul]

lemma offset_on (hp : p ∈ D.K) (hl : D.last ≤ D.l p)
    (h : ∀ᶠ q in 𝓝 p, D.P q = 1) :
    s.offset =ᶠ[𝓝 p] fun q => s.t q - 1 := by
  filter_upwards [h, (s.ok.cont_l hp).eventually (le_mem_nhds (s.ready.trans_le hl))]
    with q hP hl
  have hq : s.σ q = 1 :=
    Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr s.step)).mpr (sub_le_sub_right hl _))
  rw [offset, hq, hP, one_mul, one_mul]

lemma offset_bounds (hp : p ∈ D.K) : s.offset p ∈ Icc (-1) 0 := by
  rcases le_or_gt (D.l p) s.b₀ with h | h
  · rw [s.offset_off h]
    exact ⟨by norm_num, le_rfl⟩
  obtain ⟨u, v⟩ := (s.ok.collar hp (s.wait.trans h).le).mask.2
  have ha : 0 ≤ s.σ p * D.P p := mul_nonneg (Real.smoothTransition.nonneg _) u
  have hb : s.σ p * D.P p ≤ 1 :=
    (mul_le_of_le_one_left u (Real.smoothTransition.le_one _)).trans v
  obtain ⟨ht, ht'⟩ := s.range hp
  refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr ht')⟩
  rw [offset, mul_sub, mul_one, neg_le_sub_iff_le_add]
  exact hb.trans (le_add_of_nonneg_left (mul_nonneg ha ht))

/-- Proposed tilted side. -/
def L := pencil D.l s.offset

variable {a : ℝ}

lemma cd (hp : p ∈ D.strip) : ContDiffAt ℝ k (s.L a) p :=
  cd_pencil (s.ok.collar hp.1 hp.2).cd (s.cd_offset hp) a

lemma small (ha : 0 < a) (hp : p ∈ D.K) : s.L a p ∈ Icc (D.l p - a) (D.l p) := by
  obtain ⟨hx, hy⟩ := s.offset_bounds hp
  refine ⟨add_le_add le_rfl ?_, add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.le hy)⟩
  simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left hx ha.le

lemma agrees (h : s.offset p = 0) : s.L a p = D.l p := by
  rw [L, pencil, h, mul_zero, add_zero]

lemma rest (hp : p ∈ D.K) (hl : D.l p < s.b₀) : s.L a =ᶠ[𝓝 p] D.l :=
  ((s.ok.cont_l hp).eventually (ge_mem_nhds hl)).mono fun _ h => s.agrees (s.offset_off h)

lemma cont (hp : p ∈ D.K) : ∀ᶠ q in 𝓝 p, ContinuousAt (s.L a) q := by
  rcases le_or_gt D.lo (D.l p) with h | h
  · exact ((s.cd ⟨hp, h⟩).eventually below_infty.ne).mono fun q hq => hq.continuousAt
  filter_upwards [(s.rest (a := a) hp (h.trans s.wait)).eventually_nhds, s.ok.cont hp]
    with q eq hq
  exact hq.congr_of_eventuallyEq eq

lemma zero (ha : a ∈ Ioo 0 s.b₀) (hp : p ∈ D.K) : s.L a p = 0 ↔ D.l p = 0 := by
  rcases lt_or_ge (D.l p) s.b₀ with h | h
  · rw [(s.rest hp h).self_of_nhds]
  · exact iff_of_false ((sub_pos.mpr (ha.2.trans_le h)).trans_le (s.small ha.1 hp).1).ne'
      (s.pos.trans_le h).ne'

/-- Compact stability on the strip: transversality and, off the full-mask
region, strict temporal inequality. -/
lemma stable :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ p ∈ D.strip,
      Cross (fderiv ℝ (s.L a) p) (fderiv ℝ s.t p) ∧
      (D.Rising (s.L a) p ∨ ∀ᶠ q in 𝓝 p, D.P q = 1) := by
  refine s.compact_strip.eventually_forall_of_forall_eventually fun p hp => ?_
  have c := s.ok.collar hp.1 hp.2
  have hc : ContinuousAt (fun y => fderiv ℝ (s.L y.1) y.2) (0,p) :=
    pencil_cont c.cd (s.cd_offset hp) s.ok.one
  have e : s.L 0 = D.l := pencil_zero ..
  have pr : Tendsto Prod.snd (𝓝 ((0 : ℝ),p)) (𝓝 p) := continuousAt_snd
  apply Eventually.and
  · apply Cross.eventually _ hc
      (((s.cd_t hp.1).continuousAt_fderiv s.ok.order).tendsto.comp pr)
    rw [e]
    exact (s.lead hp.1).cross hp.2
  rcases c.safe with h | h
  · have rise : D.Rising (s.L 0) p := e.symm ▸ rising_iff.mpr h
    exact (eventually_rising ((s.ok.cont_cone hp.1).tendsto.comp pr)
      hc rise).mono fun _ => Or.inl
  · exact continuousAt_snd.eventually h.eventually_nhds |>.mono fun _ => Or.inr

/-- Where the mask is full the tilt gives an exact addition of a
positive amount of clock differential, hence strict temporal inequality
even on light parts. -/
lemma late (ha : 0 < a) (hp : p ∈ D.strip) (hl : D.last ≤ D.l p)
    (h : ∀ᶠ q in 𝓝 p, D.P q = 1) : D.Rising (s.L a) p := by
  intro v hv hv'
  have c := s.ok.collar hp.1 hp.2
  have dl := c.cd.differentiableAt s.ok.order
  have du := (s.cd_offset hp).differentiableAt s.ok.order
  unfold L pencil
  rw [fderiv_fun_add dl (du.const_mul _), fderiv_const_mul du,
    (s.offset_on hp.1 hl h).fderiv_eq, fderiv_sub_const]
  have hn := c.mono v hv
  rw [grad_dot] at hn
  exact add_pos_of_nonneg_of_pos hn (mul_pos ha ((s.lead hp.1).rising v hv hv'))

lemma stable_mark :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ z ∈ D.mark ⁻¹' D.strip,
      fderiv ℝ (s.L a ∘ D.mark) z z < 0 := by
  refine s.compact_mark.eventually_forall_of_forall_eventually fun z hz => ?_
  have dm := s.ok.cd_mark.contDiffAt (x := z)
  have hc : ContinuousAt (fun y => fderiv ℝ (s.L y.1 ∘ D.mark) y.2) (0,z) :=
    pencil_cont ((s.ok.collar hz.1 hz.2).cd.comp z dm)
      ((s.cd_offset hz).comp z dm) s.ok.one
  apply (hc.clm_apply continuousAt_snd).eventually_lt continuousAt_const
  rw [show s.L 0 = D.l from pencil_zero ..]
  exact (s.ok.radial hz.1 (s.ok.low_lo.trans_le hz.2)).2

lemma radial (ha : 0 < a)
    (hs : ∀ z ∈ D.mark ⁻¹' D.strip, fderiv ℝ (s.L a ∘ D.mark) z z < 0)
    (hz : D.mark z ∈ D.K) (hl : D.low < s.L a (D.mark z)) :
    ContDiffAt ℝ k (s.L a ∘ D.mark) z ∧ fderiv ℝ (s.L a ∘ D.mark) z z < 0 := by
  have dm := s.ok.cd_mark.contDiffAt (x := z)
  rcases le_or_gt D.lo (D.l (D.mark z)) with h | h
  · exact ⟨(s.cd ⟨hz, h⟩).comp z dm, hs z ⟨hz, h⟩⟩
  have eq := (s.rest (a := a) hz (h.trans s.wait)).comp_tendsto dm.continuousAt
  obtain ⟨c, neg⟩ := s.ok.radial hz (hl.trans_le (s.small ha hz).2)
  rw [eq.fderiv_eq]
  exact ⟨(c.comp z dm).congr_of_eventuallyEq eq, neg⟩

end Switch

lemma Dial.warp (d : D.Dial k) (he : 0 < ε) : Nonempty (D.Warp k ε) := by
  obtain ⟨s⟩ := d.switch
  have hm := lt_min s.pos (lt_min he (sub_pos.mpr s.ok.cap_hi))
  obtain ⟨a, ⟨ha, ha'⟩, stable, stable_mark⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hm)).and
      ((s.stable.and s.stable_mark).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hb, hu⟩ := lt_min_iff.mp ha'
  obtain ⟨he', hm⟩ := lt_min_iff.mp hu
  have zero {p} (hp : p ∈ D.K) := s.zero ⟨ha, hb⟩ hp
  have strip {p} (hp : p ∈ D.K) (hl : D.lo ≤ s.L a p) : p ∈ D.strip :=
    ⟨hp, hl.trans (s.small ha hp).2⟩
  have tilt : D.Tilt k ε (s.L a) := {
    cont := s.cont
    small hp := ⟨(sub_le_sub_left he'.le _).trans (s.small ha hp).1, (s.small ha hp).2⟩
    top hp := s.agrees (by rw [Switch.offset, (s.at_top hp.1).mpr hp, sub_self, mul_zero])
    fixed _ h := s.agrees (by rw [Switch.offset, h, mul_zero, zero_mul])
    zero := zero
    late := by
      intro p hp hl
      have h := strip hp (s.ok.lo_last.le.trans hl)
      refine ⟨s.cd h, rising_iff.mp ?_⟩
      exact (stable p h).2.elim id (s.late ha h (hl.trans (s.small ha hp).2))
  }
  exact ⟨{
    toDial := s.toDial
    L := s.L a
    tilt := tilt
    margin hp hl := (sub_le_iff_le_add.mp ((s.small ha hp).1.trans hl)).trans_lt
      (lt_sub_iff_add_lt'.mp hm)
    zero_germ hp hz := s.rest hp (((zero hp).mp hz).trans_lt s.pos)
    cd_L hp hl := s.cd (strip hp hl)
    cross hp hl := (stable _ (strip hp hl)).1
    radial_mark := s.radial ha stable_mark
  }⟩

/-! ### Trim -/

namespace Warp
variable (w : D.Warp k ε)

/-- The trimmed band. -/
def X := {p | p ∈ D.K ∧ w.L p ≤ D.cut}

def tag := w.L ∘ D.mark

lemma cont_L (hp : p ∈ D.K) : ContinuousAt w.L p :=
  (w.tilt.cont hp).self_of_nhds

lemma far_low (hp : p ∈ D.K) (h : w.r < radius p) : w.L p ≤ D.low :=
  (w.tilt.small hp).2.trans (w.shore.far hp h).low

lemma closed : IsClosed w.X :=
  w.ok.isClosed.isClosed_le (fun _ hp => (w.cont_L hp).continuousWithinAt) continuousOn_const

lemma compact (R : ℝ) : IsCompact {p | p ∈ w.X ∧ radius p ≤ R} :=
  (w.ok.compact R).of_isClosed_subset
    (w.closed.isClosed_le continuous_radius.continuousOn continuousOn_const)
    (fun _ h => ⟨h.1.1, h.2⟩)

lemma local_trim (hp : p ∈ w.X) :
    ∀ᶠ q in 𝓝 p, q ∈ w.X ↔ w.t q ∈ Icc 0 1 ∧ w.L q ≤ D.cut := by
  have hl := w.margin hp.1 (hp.2.trans w.ok.cut_cap.le)
  filter_upwards [w.shape hp.1, (w.ok.cont_l hp.1).eventually (ge_mem_nhds hl)] with q h hq
  rw [and_iff_left hq] at h
  exact and_congr h Iff.rfl

lemma cont_tag (hz : D.mark z ∈ D.K) : ContinuousAt w.tag z :=
  (w.cont_L hz).comp w.ok.cd_mark.continuous.continuousAt

lemma tag_low (h : w.r < rad z) : w.tag z ≤ D.low :=
  (w.tilt.small (w.shore.mark h).2).2.trans (w.low_mark h)

lemma far_mark (h : w.r < rad z) : D.mark z ∈ w.X :=
  ⟨(w.shore.mark h).2, (w.tag_low h).trans (w.ok.low_lo.trans w.ok.lo_cut).le⟩

lemma local_mark (hz : D.mark z ∈ w.X) : ∀ᶠ y in 𝓝 z, D.mark y ∈ D.K :=
  w.ok.nhds_mark hz.1 (w.margin hz.1 (hz.2.trans w.ok.cut_cap.le))

lemma t_mark (hz : D.mark z ∈ D.K) : w.t (D.mark z) = 0 :=
  (w.at_base hz).mpr (D.β_mark z)

end Warp

/-- Bottom labeling the trim and matching through an open neighborhood. -/
structure Plan (D : Band) (k : ℕ) (ε : ℝ) extends D.Warp k ε where
  A : V 3 → ℝ
  radial : Middle.Radial k A D.cut
  base {z : V 3} : A z ≤ D.cut ↔ D.mark z ∈ toWarp.X
  near_base {z : V 3} : D.mark z ∈ toWarp.X →
    ∀ᶠ y in 𝓝 z, D.matchLabel (A y) (toWarp.tag y)

/-! ### Artificial low labels

At the bottom high labels already decrease on rays. Continue the
label with the same property out the tail, smoothing over some overlap
and ensuring divergence to minus infinity.
-/

namespace Warp
open Host
open scoped Classical

def δ (D : Band) := (D.lo - D.low) / 5

variable (w : D.Warp k ε)

def slope := δ D / w.r

def anchor (z : V 3) := D.low + 3 * δ D - w.slope * rad z

def row (z : V 3) :=
  if D.low < w.tag z then mx (δ D) (w.tag z) (w.anchor z)
  else w.anchor z

def label (z : V 3) :=
  if D.mark z ∈ D.K then min (w.row z) D.cap else D.cap

include w in
lemma δ_pos : 0 < δ D := div_pos (sub_pos.mpr w.ok.low_lo) (by norm_num)

lemma slope_pos : 0 < w.slope := div_pos w.δ_pos w.shore.pos

lemma anchor_upper (z) : w.anchor z + δ D < D.lo := by
  unfold anchor δ
  linarith only [mul_nonneg w.slope_pos.le (rad_nonneg z), w.ok.low_lo]

lemma anchor_lower (h : rad z ≤ w.r) : D.low + δ D + δ D ≤ w.anchor z := by
  have h' : w.slope * rad z ≤ δ D :=
    (mul_le_mul_of_nonneg_left h w.slope_pos.le).trans_eq
      (div_mul_cancel₀ _ w.shore.pos.ne')
  unfold anchor
  linarith only [h']

lemma cd_anchor (h : z ≠ 0) : ContDiffAt ℝ k w.anchor z :=
  contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_rad h))

lemma neg_anchor (h : z ≠ 0) : fderiv ℝ w.anchor z z < 0 := by
  have hr := rad_pos_iff.mpr h
  unfold anchor
  rw [fderiv_const_sub, fderiv_const_mul (differentiableAt_rad h),
    neg_apply, neg_lt_zero, smul_apply, fderiv_rad h, dir,
    smul_dotProduct, ← rad_sq]
  exact mul_pos w.slope_pos (mul_pos (inv_pos.mpr hr) (pow_pos hr _))

lemma row_anchor (hl : w.tag z ≤ D.low + δ D) : w.row z = w.anchor z := by
  unfold row
  split_ifs with h
  · have hr : rad z ≤ w.r := le_of_not_gt fun hz => h.not_ge (w.tag_low hz)
    exact mx_right w.δ_pos ((add_le_add hl le_rfl).trans (w.anchor_lower hr))
  · rfl

lemma row_tag (z) : D.matchLabel (w.row z) (w.tag z) := by
  have a := w.anchor_upper z
  unfold row
  split_ifs with h
  · rcases le_or_gt D.lo (mx (δ D) (w.tag z) (w.anchor z)) with e | e
    · exact .inl (mx_reaches_left w.δ_pos (a.le.trans e))
    · exact .inr ⟨e, (left_le_mx w.δ_pos _ _).trans_lt e⟩
  · exact .inr ⟨(lt_add_of_pos_right _ w.δ_pos).trans a,
      (le_of_not_gt h).trans_lt w.ok.low_lo⟩

lemma row_regular (hz : D.mark z ∈ D.K) :
    ContDiffAt ℝ k w.row z ∧ fderiv ℝ w.row z z < 0 := by
  have nz : z ≠ 0 := fun e => w.ok.zero (e ▸ hz)
  rcases le_or_gt (w.tag z) D.low with h | h
  · have a := h.trans_lt (lt_add_of_pos_right _ w.δ_pos)
    have e : w.row =ᶠ[𝓝 z] w.anchor :=
      ((w.cont_tag hz).eventually (ge_mem_nhds a)).mono fun _ => w.row_anchor
    rw [e.fderiv_eq]
    exact ⟨(w.cd_anchor nz).congr_of_eventuallyEq e, w.neg_anchor nz⟩
  have e : w.row =ᶠ[𝓝 z] fun y => mx (δ D) (w.tag y) (w.anchor y) :=
    ((w.cont_tag hz).eventually (lt_mem_nhds h)).mono fun _ hy => ite_eq_left hy
  obtain ⟨cd, neg⟩ := w.radial_mark hz h
  rw [e.fderiv_eq]
  exact ⟨(cd_mx below_infty.le _ cd (w.cd_anchor nz)).congr_of_eventuallyEq e,
    d_mx_neg w.δ_pos (cd.differentiableAt w.ok.order)
      ((w.cd_anchor nz).differentiableAt w.ok.order) neg (w.neg_anchor nz)⟩

lemma base_label : w.label z ≤ D.cut ↔ D.mark z ∈ w.X := by
  unfold label
  split_ifs with h
  · rw [min_le_iff, or_iff_left w.ok.cut_cap.not_ge,
      (w.row_tag z).le_iff w.ok.lo_cut.le]
    exact (and_iff_right h).symm
  · exact iff_of_false w.ok.cut_cap.not_ge (fun hz => h hz.1)

lemma label_cont (z) : ContinuousAt w.label z := by
  by_cases hz : D.mark z ∈ D.K
  · have c := (w.row_regular hz).1.continuousAt
    rcases le_or_gt (w.row z) D.cap with h | h
    · have h' := ((w.row_tag z).le_iff w.ok.lo_cap.le).mp h
      have nh := w.ok.nhds_mark hz (w.margin hz h')
      have cm : ContinuousAt (fun y => min (w.row y) D.cap) z := c.min continuousAt_const
      exact cm.congr_of_eventuallyEq
        (nh.mono fun _ hy => ite_eq_left hy)
    · apply (continuousAt_const (y := D.cap)).congr_of_eventuallyEq
      filter_upwards [c.eventually (le_mem_nhds h)] with y hy
      rw [label, min_eq_right hy, ite_self]
  have h := w.ok.cd_mark.continuous.continuousAt.eventually
    (eventually_mem_set.mpr (w.ok.isClosed.isOpen_compl.mem_nhds hz))
  exact (continuousAt_const (y := D.cap)).congr_of_eventuallyEq
    (h.mono fun _ hy => ite_eq_right hy)

lemma label_row (hz : D.mark z ∈ w.X) : w.label =ᶠ[𝓝 z] w.row := by
  have h := (((w.row_tag z).le_iff w.ok.lo_cut.le).mpr hz.2).trans_lt w.ok.cut_cap
  filter_upwards [w.local_mark hz,
    (w.row_regular hz.1).1.continuousAt.eventually (ge_mem_nhds h)] with y hy hrow
  rw [label, ite_eq_left hy, min_eq_left hrow]

lemma label_tail : Tendsto w.label (cocompact _) atBot := by
  refine tendsto_atBot.mpr fun b => ?_
  let r := (D.low + 3 * δ D - b) / w.slope
  filter_upwards [(isCompact_rad_le (max w.r r)).compl_mem_cocompact] with z hz
  obtain ⟨hr, h⟩ := max_lt_iff.mp (show _ < rad z from lt_of_not_ge hz)
  rw [(w.label_row (w.far_mark hr)).self_of_nhds,
    row, ite_eq_right (w.tag_low hr).not_gt, anchor, sub_le_comm]
  exact (div_le_iff₀' w.slope_pos).mp h.le

lemma radial : Middle.Radial k w.label D.cut where
  one := w.ok.one
  cont := continuous_iff_continuousAt.mpr w.label_cont
  center := lt_of_not_ge fun h => w.ok.zero (w.base_label.mp h).1
  tail := w.label_tail
  cd h := by
    have hz := w.base_label.mp h
    exact (w.row_regular hz.1).1.congr_of_eventuallyEq (w.label_row hz)
  neg h := by
    have hz := w.base_label.mp h
    rw [(w.label_row hz).fderiv_eq]
    exact (w.row_regular hz.1).2

end Warp

lemma Dial.plan (d : D.Dial k) (he : 0 < ε) : Nonempty (D.Plan k ε) := by
  obtain ⟨w⟩ := d.warp he
  exact ⟨{
    toWarp := w
    A := w.label
    radial := w.radial
    base := w.base_label
    near_base hz := (w.label_row hz).mono fun y hy => hy.symm ▸ w.row_tag y
  }⟩

/-! ### Threading -/

variable {j : ℕ}

/-- Evolution respecting time and the label, through all of the trim.
Flow to time `b` from time `a` means flow by duration `b-a`. -/
structure Transport (D : Band) (k j : ℕ) (ε : ℝ) extends D.Plan k ε where
  P : Evolution (V 4)
  flow_good : P.Good
  cd_flow {x} : x ∈ P.flowSet → ContDiffAt ℝ j P.flowMap x
  time {a b} {p : V 4} : t p = a → P.Lives a p b → t (P.flow a p b) = b
  label {a b} {p : V 4} : P.Lives a p b → D.matchLabel (L p) (L (P.flow a p b))
  tail {a b} {p : V 4} : P.Lives a p b → r + 1 < radius p → sp (P.flow a p b) = sp p
  full {a b} {p : V 4} : p ∈ toWarp.X → t p = a → b ∈ Icc 0 1 →
    P.Lives a p b ∧ P.flow a p b ∈ toWarp.X

/-! ### A field for threading -/

abbrev Field := V 4 → V 4

/-- Smooth solution locally for values constrained by R. -/
def Solvable (j : ℕ) (R : V 4 → Set (V 4)) (p : V 4) :=
  ∃ v : Field, ContDiffAt ℝ j v p ∧ ∀ᶠ q in 𝓝 p, v q ∈ R q

lemma open_solvable (j) (R) : IsOpen {p | Solvable j R p} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨v, cd, hv⟩
  filter_upwards [cd.eventually below_infty.ne, hv.eventually_nhds] with q cd h
  exact ⟨v, cd, h⟩

lemma global {R} (hc : ∀ p, Convex ℝ (R p)) (hs : ∀ p, Solvable j R p) :
    ∃ v : Field, ContDiff ℝ j v ∧ ∀ p, v p ∈ R p := by
  obtain ⟨v, hv⟩ := exists_contMDiffMap_forall_mem_convex_of_local
      (modelWithCornersSelf ℝ (V 4)) (n := j) hc (by
    intro p
    obtain ⟨v, cd, h⟩ := hs p
    refine ⟨_, (cd.eventually below_infty.ne).and h, v, ?_, fun _ h => h.2⟩
    rw [contMDiffOn_iff_contDiffOn, WithTop.coe_natCast]
    exact fun _ h => h.1.contDiffWithinAt)
  rw [← WithTop.coe_natCast]
  exact ⟨v, v.contMDiff.contDiff, hv⟩

lemma glue {R K} (hK : IsClosed K)
    (hc : ∀ p, Convex ℝ (R p)) (hs : ∀ p ∈ K, Solvable j R p) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ v : Field, ContDiff ℝ j v ∧ ∀ p ∈ U, v p ∈ R p := by
  obtain ⟨U, hu, hku, h⟩ :=
    normal_exists_closure_subset hK (open_solvable j R) (fun p => hs p)
  let R' (p) := {x | p ∈ U → x ∈ R p}
  have hc' (p) : Convex ℝ (R' p) := by
    intro _ hx _ hy _ _ ha hb he hp
    exact hc p (hx hp) (hy hp) ha hb he
  have hs' (p) : Solvable j R' p := by
    by_cases hp : p ∈ closure U
    · obtain ⟨v, cd, h⟩ := h hp
      exact ⟨v, cd, h.mono fun _ h _ => h⟩
    · exact ⟨fun _ => 0, contDiffAt_const,
        (eventually_mem_set.mpr (isClosed_closure.isOpen_compl.mem_nhds hp)).mono
          fun _ h h' => (h (subset_closure h')).elim⟩
  exact ⟨U, hu, hku, global hc' hs'⟩

namespace Plan
variable (s : D.Plan k ε)

/-- Slightly enlarge the collar in which we hold labels fixed. -/
def Rank (p : V 4) :=
  ContDiffAt ℝ k s.L p ∧ Cross (fderiv ℝ s.L p) (fderiv ℝ s.t p)

lemma near_rank (hp : p ∈ D.K) (hl : D.lo ≤ s.L p) : ∀ᶠ q in 𝓝 p, s.Rank q :=
  ((s.cd_L hp hl).eventually below_infty.ne).and
    ((s.cross hp hl).eventually ((s.cd_L hp hl).continuousAt_fderiv s.ok.order)
      ((s.cd_t hp).continuousAt_fderiv s.ok.order))

lemma enlarge :
    ∃ a ∈ Ioo D.low D.lo, ∀ p ∈ D.K, a ≤ s.L p → s.Rank p := by
  have h : ∀ᶠ a in 𝓝 D.lo, ∀ p ∈ {p | p ∈ D.K ∧ radius p ≤ s.r}, a ≤ s.L p → s.Rank p := by
    refine (s.ok.compact s.r).eventually_forall_of_forall_eventually fun p hp => ?_
    rcases le_or_gt D.lo (s.L p) with hl | hl
    · exact (continuousAt_snd.eventually (s.near_rank hp.1 hl)).mono fun _ h _ => h
    · have c : ContinuousAt (fun q => s.L q.2) (D.lo,p) :=
        (s.cont_L hp.1).tendsto.comp continuousAt_snd
      exact (c.eventually_lt continuousAt_fst hl).mono fun _ h h' => (h.not_ge h').elim
  obtain ⟨a, ha, h⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT s.ok.low_lo)).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨a, ha, fun p hp hl => h p ⟨hp, ?_⟩ hl⟩
  exact le_of_not_gt fun hr => ha.1.not_ge (hl.trans (s.far_low hp hr))

/-- Linear side and tail constraints. -/
structure Fixed (a : ℝ) (p v : V 4) : Prop where
  side : a ≤ s.L p → DifferentiableAt ℝ s.L p ∧ fderiv ℝ s.L p v = 0
  tail : s.r + 1 < radius p → sp v = 0

structure Speed (a : ℝ) (p v : V 4) : Prop extends s.Fixed a p v where
  cont : ContinuousAt s.L p
  diff : DifferentiableAt ℝ s.t p
  rate : fderiv ℝ s.t p v = 1

variable {a : ℝ} {v w : V 4}

lemma Fixed.add {s : D.Plan k ε} (hv : s.Fixed a p v) (hw : s.Fixed a p w) :
    s.Fixed a p (v + w) where
  side h := ⟨(hv.side h).1, by rw [map_add, (hv.side h).2, (hw.side h).2, add_zero]⟩
  tail h := by rw [sp_add, hv.tail h, hw.tail h, add_zero]

lemma Fixed.smul {s : D.Plan k ε} (hv : s.Fixed a p v) (b : ℝ) :
    s.Fixed a p (b • v) where
  side h := ⟨(hv.side h).1, by rw [map_smul, (hv.side h).2, smul_zero]⟩
  tail h := by rw [sp_smul, hv.tail h, smul_zero]

lemma convex (p) : Convex ℝ {v | s.Speed a p v} := by
  intro _ hv _ hw b c _ _ h
  refine ⟨(hv.toFixed.smul b).add (hw.toFixed.smul c), hv.cont, hv.diff, ?_⟩
  rw [map_add, map_smul, map_smul, hv.rate, hw.rate, ← add_smul, h, one_smul]

lemma normalize (hj : (j : ℕ∞ω) + 1 ≤ k) (hp : p ∈ D.K)
    {f : Field} (cd : ContDiffAt ℝ j f p)
    (ht : 0 < fderiv ℝ s.t p (f p)) (h : ∀ᶠ q in 𝓝 p, s.Fixed a q (f q)) :
    Solvable j (fun q => {v | s.Speed a q v}) p := by
  have ct := ((s.cd_t hp).fderiv_right hj).clm_apply cd
  refine ⟨_, (ct.inv ht.ne').smul cd, ?_⟩
  filter_upwards [h, s.tilt.cont hp, (s.cd_t hp).eventually below_infty.ne,
    ct.continuousAt.eventually (lt_mem_nhds ht)] with q hq hl ht pos
  refine ⟨hq.smul _, hl, ht.differentiableAt s.ok.order, ?_⟩
  change fderiv ℝ s.t q ((fderiv ℝ s.t q (f q))⁻¹ • f q) = 1
  rw [map_smul]
  exact inv_mul_cancel₀ (ne_of_gt pos)

lemma solve (hj : (j : ℕ∞ω) + 1 ≤ k) (ha : D.low < a)
    (hp : p ∈ D.K) (hk : a ≤ s.L p → s.Rank p) :
    Solvable j (fun q => {v | s.Speed a q v}) p := by
  rcases lt_or_ge s.r (radius p) with hr | hr
  · refine s.normalize hj hp contDiffAt_const
      ((s.lead hp).rising vertical (s.shore.far hp hr).up vertical_ne) ?_
    have hl := (s.far_low hp hr).trans_lt ha
    filter_upwards [(s.cont_L hp).eventually (gt_mem_nhds hl)] with q hq
    exact ⟨fun h => (not_lt.mpr h hq).elim, fun _ => sp_single_zero _⟩
  have nh : ∀ᶠ q in 𝓝 p, radius q ≤ s.r + 1 :=
    continuous_radius.continuousAt.eventually (ge_mem_nhds (hr.trans_lt (lt_add_one _)))
  rcases lt_or_ge (s.L p) a with hl | hl
  · have g := s.ok.good hp
    obtain ⟨v, hv⟩ := g.exists_time
    refine s.normalize hj hp contDiffAt_const
      ((s.lead hp).rising v (g.causal_of_time hv) (g.ne_zero hv)) ?_
    filter_upwards [(s.cont_L hp).eventually (gt_mem_nhds hl), nh] with q hq hr
    exact ⟨fun h => (not_lt.mpr h hq).elim, fun h => (h.not_ge hr).elim⟩
  -- Tangent to the tilted label
  obtain ⟨cd, v, w, -, ht⟩ := hk hl
  have d := cd.fderiv_right hj
  have h : ContDiffAt ℝ j (fun q => adj v w (fderiv ℝ s.L q)) p :=
    ((d.clm_apply contDiffAt_const).smul contDiffAt_const).sub
      ((d.clm_apply contDiffAt_const).smul contDiffAt_const)
  refine s.normalize hj hp h ht ?_
  filter_upwards [cd.eventually below_infty.ne, nh] with q cq hr
  exact ⟨fun _ => ⟨cq.differentiableAt s.ok.order, adj_kernel ..⟩, fun h => (h.not_ge hr).elim⟩

end Plan

structure Pilot (D : Band) (k j : ℕ) (ε : ℝ) extends D.Plan k ε where
  high : 1 ≤ (j : ℕ∞ω)
  u : ℝ
  gap : u < D.lo
  U : Set (V 4)
  open_U : IsOpen U
  cover : D.K ⊆ U
  v : Field
  cd : ContDiff ℝ j v
  controls {p : V 4} : p ∈ U → toPlan.Speed u p (v p)

lemma Plan.pilot (s : D.Plan k ε) (high : 1 ≤ (j : ℕ∞ω)) (hj : (j : ℕ∞ω) + 1 ≤ k) :
    Nonempty (D.Pilot k j ε) := by
  obtain ⟨a, ha, hk⟩ := s.enlarge
  obtain ⟨U, hu, hk, v, cd, hv⟩ := glue s.ok.isClosed s.convex
    (fun p hp => s.solve hj ha.1 hp (hk p hp))
  exact ⟨⟨s, high, a, ha.2, U, hu, hk, v, cd, fun hp => hv _ hp⟩⟩

/-! ### Conservation along flow -/

/-- A continuous quantity with derivative zero while in a neighborhood of
its initial value keeps that value for the whole lifespan. -/
lemma conserved {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {I : Set ℝ} {a b : ℝ} {S : Set Y} {f : ℝ → Y}
    (hp : IsPreconnected I) (ho : IsOpen I)
    (ha : a ∈ I) (hb : b ∈ I) (hs : S ∈ 𝓝 (f a))
    (hc : ∀ x ∈ I, ContinuousAt f x)
    (hd : ∀ x ∈ I, f x ∈ S → HasDerivAt f 0 x) :
    f b = f a := by
  refine Evolution.induction_clopen hp ha (fun x => f x = f a) rfl ?_ ?_ b hb
  · intro x hx e
    have h : ∀ᶠ y in 𝓝 x, HasDerivAt f 0 y := by
      filter_upwards [ho.mem_nhds hx, hc x hx (e.symm ▸ hs)] with y hy hy'
      exact hd y hy hy'
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp h
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)] with y hy
    exact (Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x r).isPreconnected
      (fun _ hz => (sub hz).differentiableAt.differentiableWithinAt)
      (fun _ hz => (sub hz).deriv)
      hy (Metric.mem_ball_self hr)).trans e
  · intro x hx h
    exact (isClosed_singleton (x := f a)).mem_of_frequently_of_tendsto h
      (hc x hx).continuousWithinAt

namespace Pilot
variable (s : D.Pilot k j ε) {a b : ℝ}

def P := ode (Prod.snd ⁻¹' s.U) (s.v ∘ Prod.snd)

lemma good : s.P.Good :=
  ode_good_of_contDiff (s.open_U.preimage continuous_snd)
    ((s.cd.of_le s.high).comp contDiff_snd)

lemma cd_flow {x} (hx : x ∈ s.P.flowSet) : ContDiffAt ℝ j s.P.flowMap x := by
  obtain ⟨a,p,b⟩ := x
  exact s.good.contDiffAt_flowMap hx s.high
    (below_infty.trans_le le_top).ne (fun _ _ => (s.cd.comp contDiff_snd).contDiffAt)

lemma speed (h : s.P.Lives a p b) :
    s.toPlan.Speed s.u (s.P.flow a p b) (s.v (s.P.flow a p b)) :=
  s.controls (s.good.finish h)

lemma deriv (h : s.P.Lives a p b) :
    HasDerivAt (s.P.flow a p) (s.v (s.P.flow a p b)) b :=
  s.good.hasDerivAt h

lemma start (h : s.P.Lives a p b) : a ∈ s.P.life a p :=
  s.good.uIcc_life h left_mem_uIcc

lemma time (ha : s.t p = a) (h : s.P.Lives a p b) : s.t (s.P.flow a p b) = b := by
  have d (x) (hx : x ∈ s.P.life a p) :
      HasDerivAt (fun y => s.t (s.P.flow a p y) - y) 0 x := by
    have dg := (s.speed hx).diff.hasFDerivAt.comp_hasDerivAt x (s.deriv hx)
    rw [(s.speed hx).rate] at dg
    exact sub_self (1 : ℝ) ▸ dg.sub (hasDerivAt_id x)
  have e := (s.good.isOpen_life a p).is_const_of_deriv_eq_zero
    (s.good.isPreconnected_life a p)
    (fun x hx => (d x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (d x hx).deriv)
    h (s.start h)
  rwa [s.P.flow_self, ha, sub_self, sub_eq_zero] at e

lemma tail (h : s.P.Lives a p b) (hr : s.r + 1 < radius p) :
    sp (s.P.flow a p b) = sp p := by
  conv_rhs => rw [← s.P.flow_self a p]
  apply conserved (f := sp ∘ s.P.flow a p) (S := {x | s.r + 1 < rad x})
    (s.good.isPreconnected_life a p) (s.good.isOpen_life a p) (s.start h) h
  · rw [Function.comp_apply, s.P.flow_self]
    exact continuous_rad.continuousAt (lt_mem_nhds hr)
  · exact fun _ hx => (s.deriv hx).sp.continuousAt
  · intro x hx hr
    rw [← (s.speed hx).tail hr]
    exact (s.deriv hx).sp

lemma same_label (h : s.P.Lives a p b) (hp : D.lo ≤ s.L p) :
    s.L (s.P.flow a p b) = s.L p := by
  conv_rhs => rw [← s.P.flow_self a p]
  apply conserved (f := s.L ∘ s.P.flow a p) (S := Ici s.u)
    (s.good.isPreconnected_life a p) (s.good.isOpen_life a p) (s.start h) h
  · rw [Function.comp_apply, s.P.flow_self]
    exact le_mem_nhds (s.gap.trans_le hp)
  · exact fun _ hx => (s.speed hx).cont.comp (s.deriv hx).continuousAt
  · intro x hx hu
    obtain ⟨d, e⟩ := (s.speed hx).side hu
    rw [← e]
    exact d.hasFDerivAt.comp_hasDerivAt x (s.deriv hx)

lemma label (h : s.P.Lives a p b) : D.matchLabel (s.L p) (s.L (s.P.flow a p b)) := by
  rcases le_or_gt D.lo (s.L p) with hp | hp
  · exact .inl (s.same_label h hp).symm
  rcases le_or_gt D.lo (s.L (s.P.flow a p b)) with hq | hq
  · have e := s.same_label h.symm hq
    rw [s.good.flow_back h] at e
    exact .inl e
  exact .inr ⟨hp, hq⟩

lemma bound (h : s.P.Lives a p b) :
    radius (s.P.flow a p b) ≤ max (radius p) (s.r + 1) := by
  rcases le_or_gt (radius (s.P.flow a p b)) (s.r + 1) with hr | hr
  · exact hr.trans (le_max_right ..)
  have e := s.tail h.symm hr
  rw [s.good.flow_back h] at e
  rw [radius, ← e]
  exact le_max_left ..

/-! ### Staying in the band and continuation -/

lemma stays (hp : p ∈ s.X) (ha : s.t p = a) (h : s.P.Lives a p b) (hb : b ∈ Icc 0 1) :
    s.P.flow a p b ∈ s.X := by
  have hab : uIcc a b ⊆ Icc 0 1 :=
    (ordConnected_Icc).uIcc_subset (ha ▸ s.range hp.1) hb
  have live := s.good.uIcc_life h
  have cont := fun x hx => s.good.continuousAt_flow (show x ∈ s.P.life a p from live hx)
  refine Evolution.induction_clopen isPreconnected_uIcc left_mem_uIcc
    (fun x => s.P.flow a p x ∈ s.X) (by rwa [s.P.flow_self]) ?_ ?_ b right_mem_uIcc
  · intro x hx mem
    filter_upwards [self_mem_nhdsWithin,
      (cont x hx).continuousWithinAt.tendsto.eventually (s.local_trim mem)] with y hy g
    refine g.mpr ⟨?_, ((s.label (live hy)).le_iff s.ok.lo_cut.le).mp hp.2⟩
    rw [s.time ha (live hy)]
    exact hab hy
  · intro x hx h
    exact s.closed.mem_of_frequently_of_tendsto h (cont x hx).continuousWithinAt

lemma full (hp : p ∈ s.X) (ha : s.t p = a) (hb : b ∈ Icc 0 1) :
    s.P.Lives a p b ∧ s.P.flow a p b ∈ s.X := by
  have h : Icc 0 1 ⊆ s.P.life a p :=
    s.good.subset_life_of_isCompact isPreconnected_Icc (ha ▸ s.range hp.1) (s.cover hp.1)
      (s.compact _) (fun _ h => s.cover h.2.1.1)
      (fun _ hx h => ⟨s.stays hp ha h hx, s.bound h⟩)
  exact ⟨h hb, s.stays hp ha (h hb) hb⟩

end Pilot

theorem Good.transport [Static.API] [Middle.ReferenceAPI]
    (ok : D.Good k) (hj : 1 ≤ j) (hk : j < k) (he : 0 < ε) :
    Nonempty (D.Transport k j ε) := by
  obtain ⟨d⟩ := ok.dial
  obtain ⟨plan⟩ := d.plan he
  obtain ⟨s⟩ := plan.pilot (j := j) (by exact_mod_cast hj)
    (by exact_mod_cast Nat.succ_le_iff.mpr hk)
  exact ⟨{
    toPlan := s.toPlan
    P := s.P
    flow_good := s.good
    cd_flow := s.cd_flow
    time := s.time
    label := s.label
    tail := s.tail
    full := s.full
  }⟩

open Coord

/-! ### Mutual inverse germs -/

namespace Back
variable {X : Type*} [TopologicalSpace X]

/-- Continuous with left inverse in some neighborhood. -/
def One (f g : X → X) (x : X) := ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ g (f y) = y

def src (f g : X → X) := {x | One f g x ∧ One g f (f x)}

variable {f g : X → X} {x : X}

lemma One.cont (h : One f g x) : ContinuousAt f x := h.self_of_nhds.1
lemma One.inv (h : One f g x) : g (f x) = x := h.self_of_nhds.2
lemma One.germ (h : One f g x) : g ∘ f =ᶠ[𝓝 x] id := h.mono fun _ => And.right

lemma open_src : IsOpen (src f g) := isOpen_iff_mem_nhds.mpr fun _ hx =>
  hx.1.eventually_nhds.and (hx.1.cont.eventually hx.2.eventually_nhds)

lemma maps (h : x ∈ src f g) : f x ∈ src g f :=
  ⟨h.2, by rw [h.1.inv]; exact h.1⟩

def chart (f g : X → X) : OpenPartialHomeomorph X X where
  toFun := f
  invFun := g
  source := src f g
  target := src g f
  map_source' _ := maps
  map_target' _ := maps
  left_inv' _ hx := hx.1.inv
  right_inv' _ hx := hx.1.inv
  open_source := open_src
  open_target := open_src
  continuousOn_toFun _ hx := hx.1.cont.continuousWithinAt
  continuousOn_invFun _ hx := hx.1.cont.continuousWithinAt

end Back

lemma jac_left {f g : V 4 → V 4}
    (df : DifferentiableAt ℝ f p) (dg : DifferentiableAt ℝ g (f p))
    (e : g ∘ f =ᶠ[𝓝 p] id) :
    (jacmat f p).det ≠ 0 := by
  have h : (jacmat (g ∘ f) p).det ≠ 0 := by
    rw [e.jacmat_eq, jacmat_id, Matrix.det_one]
    exact one_ne_zero
  rw [jacmat_comp dg df, Matrix.det_mul] at h
  exact right_ne_zero_of_mul h

/-! ### Chart -/

structure Route (D : Band) (k : ℕ) (ε : ℝ) extends D.Transport (k+10) (k+5) ε where
  high : 3 ≤ (k : ℕ∞ω)

lemma loss_one : (k : ℕ∞ω) + 1 ≤ ((k+5 : ℕ) : ℕ∞ω) := by
  exact_mod_cast show k+1 ≤ k+5 by omega

lemma lo_mid : (k : ℕ∞ω) ≤ ((k+5 : ℕ) : ℕ∞ω) := by
  exact_mod_cast Nat.le_add_right k 5

lemma mid_hi : ((k+5 : ℕ) : ℕ∞ω) ≤ ((k+10 : ℕ) : ℕ∞ω) := by
  exact_mod_cast show k+5 ≤ k+10 by omega

lemma lo_hi : (k : ℕ∞ω) ≤ ((k+10 : ℕ) : ℕ∞ω) :=
  lo_mid.trans mid_hi

lemma mid_one : 1 ≤ ((k+5 : ℕ) : ℕ∞ω) := by
  exact_mod_cast show 1 ≤ k+5 by omega

lemma mid_ne : ((k+5 : ℕ) : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le mid_one).ne'

namespace Route
variable (s : D.Route k ε)

def fly (p : V 4) := s.P.flow 0 (D.mark (sp p)) (p 0)

def foot (p : V 4) := s.P.flow (s.t p) p 0

def land (p : V 4) := tx (s.t p) (D.x.symm (sp (s.foot p)))

def span := {p : V 4 | p 0 ∈ Icc (0 : ℝ) 1 ∧ s.A (sp p) ≤ D.cut}

lemma tx_span {a} (ha : a ∈ Icc (0 : ℝ) 1) (hz : s.A z ≤ D.cut) :
    tx a z ∈ s.span :=
  ⟨by rwa [tx_zero], by rwa [sp_tx]⟩

lemma fly_mark (z) : s.fly (tx 0 z) = D.mark z := by
  rw [fly, sp_tx, tx_zero, s.P.flow_self]

structure Start (p : V 4) : Prop where
  mem : D.mark (sp p) ∈ D.K
  live : s.P.Lives 0 (D.mark (sp p)) (p 0)

lemma trip (hp : p ∈ s.span) : s.Start p ∧ s.fly p ∈ s.X := by
  have hz := s.base.mp hp.2
  obtain ⟨h, h'⟩ := s.full hz (s.t_mark hz.1) hp.1
  exact ⟨⟨hz.1, h⟩, h'⟩

lemma start (hp : p ∈ s.span) : s.Start p := (s.trip hp).1
lemma fly_mem (hp : p ∈ s.span) : s.fly p ∈ s.X := (s.trip hp).2
lemma fly_K (hp : p ∈ s.span) : s.fly p ∈ D.K := (s.fly_mem hp).1

include s in
lemma cd_src (p : V 4) :
    ContDiffAt ℝ ((k+5 : ℕ) : ℕ∞ω) (fun q => ((0 : ℝ), D.mark (sp q), q 0)) p := by
  have dm := (s.ok.cd_mark.comp contDiff_sp).of_le mid_hi
  exact contDiffAt_const.prodMk (dm.contDiffAt.prodMk (contDiff_apply ℝ ℝ _).contDiffAt)

lemma near_start (hp : p ∈ s.span) : ∀ᶠ q in 𝓝 p, s.Start q := by
  filter_upwards [continuous_sp.continuousAt.eventually (s.local_mark (s.base.mp hp.2)),
    (s.cd_src p).continuousAt.eventually
      (s.flow_good.isOpen_flowSet.eventually_mem (s.start hp).live)]
      with q h h'
  exact ⟨h, h'⟩

lemma cd_fly (hp : p ∈ s.span) : ContDiffAt ℝ ((k+5 : ℕ) : ℕ∞ω) s.fly p :=
  (s.cd_flow (s.start hp).live).comp p (s.cd_src p)

lemma stamp (hp : s.Start p) : s.t (s.fly p) = p 0 :=
  s.time (s.t_mark hp.mem) hp.live

lemma near_stamp (hp : p ∈ s.span) :
    s.t ∘ s.fly =ᶠ[𝓝 p] fun q => q 0 :=
  (s.near_start hp).mono fun _ => s.stamp

lemma left (hp : s.Start p) : s.land (s.fly p) = p := by
  rw [land, foot, s.stamp hp, fly, s.flow_good.flow_back hp.live, sp_mark,
    D.x.symm_apply_apply, tx_sp]

lemma forward (hp : p ∈ s.span) : Back.One s.fly s.land p := by
  filter_upwards [s.near_start hp, (s.cd_fly hp).eventually below_infty.ne] with q h cd
  exact ⟨cd.continuousAt, s.left h⟩

lemma return_trip (hp : p ∈ s.X) : s.P.Lives (s.t p) p 0 ∧ s.foot p ∈ s.X :=
  s.full hp rfl (left_mem_Icc.mpr zero_le_one)

lemma cd_tgt (hp : p ∈ s.X) :
    ContDiffAt ℝ ((k+5 : ℕ) : ℕ∞ω) (fun q => (s.t q, q, (0 : ℝ))) p :=
  ((s.cd_t hp.1).of_le mid_hi).prodMk (contDiffAt_id.prodMk contDiffAt_const)

lemma cd_foot (hp : p ∈ s.X) : ContDiffAt ℝ ((k+5 : ℕ) : ℕ∞ω) s.foot p :=
  (s.cd_flow (s.return_trip hp).1).comp p (s.cd_tgt hp)

lemma cd_land (hp : p ∈ s.X) : ContDiffAt ℝ ((k+5 : ℕ) : ℕ∞ω) s.land p :=
  ((s.cd_t hp.1).of_le mid_hi).tx
    ((s.ok.cd_inv.of_le below_infty.le).contDiffAt.comp p (s.cd_foot hp).sp)

lemma home (h : s.P.Lives (s.t p) p 0) (hw : 0 < D.width (s.foot p)) :
    D.mark (D.x.symm (sp (s.foot p))) = s.foot p :=
  mark_of_base ((s.t_zero hw).mp (s.time rfl h))

lemma backward (hp : p ∈ s.X) : Back.One s.land s.fly p := by
  obtain ⟨hl, hf⟩ := s.return_trip hp
  filter_upwards [(s.cd_land hp).eventually below_infty.ne,
    (s.cd_tgt hp).continuousAt.eventually (s.flow_good.isOpen_flowSet.eventually_mem hl),
    (s.cd_foot hp).continuousAt.eventually (s.ok.near_width hf.1)] with q cd hl hw
  refine ⟨cd.continuousAt, ?_⟩
  rw [fly, land, tx_zero, sp_tx, s.home hl hw]
  exact s.flow_good.flow_back hl

lemma image : s.fly '' s.span = s.X := by
  refine subset_antisymm (image_subset_iff.mpr (fun _ => s.fly_mem)) ?_
  intro p hp
  obtain ⟨hl, hf⟩ := s.return_trip hp
  refine ⟨s.land p, s.tx_span (s.range hp.1) (s.base.mpr ?_), (s.backward hp).inv⟩
  rwa [s.home hl (s.ok.width_pos hf.1)]

def trail := Back.chart s.fly s.land

lemma source (hp : p ∈ s.span) : p ∈ s.trail.source :=
  ⟨s.forward hp, s.backward (s.fly_mem hp)⟩

lemma jac (hp : p ∈ s.span) : (jacmat s.fly p).det ≠ 0 :=
  jac_left ((s.cd_fly hp).differentiableAt mid_ne)
    ((s.cd_land (s.fly_mem hp)).differentiableAt mid_ne) (s.forward hp).germ

lemma gate_iff (hp : p ∈ s.span) : p 0 = 1 ↔ s.fly p ∈ D.gate := by
  rw [← s.at_top (s.fly_K hp), s.stamp (s.start hp)]

lemma near_label (hp : p ∈ s.span) :
    ∀ᶠ q in 𝓝 p, D.matchLabel (s.A (sp q)) (s.L (s.fly q)) := by
  filter_upwards [s.near_start hp,
    continuous_sp.continuousAt.eventually (s.near_base (s.base.mp hp.2))] with q h m
  exact m.trans (s.label h.live)

lemma ink (hp : p ∈ s.span) : D.matchLabel (s.A (sp p)) (s.L (s.fly p)) :=
  (s.near_label hp).self_of_nhds

lemma ink_germ (hp : p ∈ s.span) (ha : D.lo < s.A (sp p)) :
    s.A ∘ sp =ᶠ[𝓝 p] s.L ∘ s.fly := by
  filter_upwards [s.near_label hp, (s.radial.cont.comp continuous_sp).continuousAt.eventually
    (le_mem_nhds ha)] with q m h
  exact m.eq_left h

end Route

/-! ### Adapted frame -/

/-- Temporal coordinate criterion, tracking also orientation. -/
lemma frame {f : V 4 → V 4} {t : V 4 → ℝ}
    (hs : Sliced (D.g (f p))) (ht : D.Rising t (f p))
    (hj : (jacmat f p).det ≠ 0)
    (df : DifferentiableAt ℝ f p) (dt : DifferentiableAt ℝ t (f p))
    (e : t ∘ f =ᶠ[𝓝 p] fun q => q 0) :
    Sliced (pullback f D.g p) ∧
    Cone.ofSlice (pullback f D.g p) = (D.cone (f p)).pull (jacmat f p) := by
  have c := hs.good.pull hj
  have temp : ((D.cone (f p)).pull (jacmat f p)).temporal (Pi.single 0 1) := by
    intro v hv hv'
    rw [single_one_dotProduct, ← d_coord p v, ← e.fderiv_eq, d_comp dt df]
    exact ht _ (((D.cone _).pull_causal hj).mp hv) (mv_ne hj hv')
  exact ⟨c.sliced temp, c.slice_eq temp⟩

lemma metric_at (h : ∀ᶠ q in 𝓝 p, Middle.VacAt k D.g q) :
    IsMetricAt k D.g p :=
  ⟨h.self_of_nhds.cd, h.mono fun _ h => h.sliced.isSymm, h.self_of_nhds.sliced.det_ne⟩

lemma frame_chain {f h : V 4 → V 4} {g g' : Middle.Met}
    (cf : ContDiffAt ℝ 1 f p) (ch : ContDiffAt ℝ 1 h (f p))
    (hg : g =ᶠ[𝓝 (f p)] pullback h g') :
    pullback f g =ᶠ[𝓝 p] pullback (h ∘ f) g' := by
  filter_upwards [cf.eventually (by decide), cf.continuousAt.eventually
      ((ch.eventually (by decide)).and hg)] with q cf h
  rw [pullback_comp (h.1.differentiableAt one_ne_zero) (cf.differentiableAt one_ne_zero)]
  conv_lhs => rw [pullback, h.2]
  rfl

/-! ### The static tail -/

namespace Route
variable (s : D.Route k ε)

lemma tail_start (hp : s.Start p) (hr : s.r + 1 < radius p) :
    sp (s.fly p) = sp p := by
  have e : sp (D.mark (sp p)) = sp p :=
    (D.sp_mark _).trans (s.shore.mark ((lt_add_one _).trans hr)).1
  exact (s.tail hp.live (by rw [radius, e]; exact hr)).trans e

lemma tail_bound (hp : p ∈ s.span) (hr : s.r + 1 < radius p) :
    s.r < radius (s.fly p) := by
  rw [radius, s.tail_start (s.start hp) hr]
  exact (lt_add_one _).trans hr

lemma tail_far (hp : p ∈ s.span) (hr : s.r + 1 < radius p) :
    D.FarAt (s.fly p) :=
  s.shore.far (s.fly_K hp) (s.tail_bound hp hr)

lemma tail_ramp (hp : p ∈ s.span) (hr : s.r + 1 < radius p) :
    Static.bend D.m D.R ∘ s.fly =ᶠ[𝓝 p] Middle.ramp D.m D.G := by
  have exact_at := s.exact_at (s.fly_K hp) (.inr (.inr (s.tail_bound hp hr)))
  filter_upwards [(s.cd_fly hp).continuousAt.eventually
      ((s.tail_far hp hr).ramp.and exact_at), s.near_start hp,
      continuous_radius.continuousAt.eventually (lt_mem_nhds hr)]
    with q hf h hr
  rw [Function.comp_apply, hf.1, ← hf.2, s.stamp h, s.tail_start h hr, tx_sp]

lemma tail_fly (hp : p ∈ s.span) (hr : s.r + 1 < radius p) :
    s.fly =ᶠ[𝓝 p] Static.bend D.m D.R ∘ Middle.ramp D.m D.G := by
  filter_upwards [s.tail_ramp hp hr] with q h
  rw [Function.comp_apply, ← h, Function.comp_apply, Static.bend_bend]

lemma tail_pull [Static.API] (hp : p ∈ s.span) (hr : s.r + 1 < radius p) :
    pullback s.fly D.g =ᶠ[𝓝 p] Middle.rampMet D.m D.G := by
  have far := s.tail_far hp hr
  exact (frame_chain ((s.cd_fly hp).of_le mid_one)
      ((Static.API.bend_cd D.R far.outer).of_le (by decide)) far.metric).trans
    (pullback_congr (s.tail_ramp hp hr) _)

/-! ### The middle metric -/

/-- Pullback metric. Use the prescribed exact tail formula even outside
the span. -/
def gm (p : V 4) :=
  if radius p < s.r + 1 + 1 then pullback s.fly D.g p else Middle.rampMet D.m D.G p

lemma pull_germ [Static.API] (hp : p ∈ s.span) :
    s.gm =ᶠ[𝓝 p] pullback s.fly D.g := by
  rcases lt_or_ge (radius p) (s.r + 1 + 1) with h | h
  · filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds h)] with q h
    exact ite_eq_left h
  filter_upwards [s.tail_pull hp ((lt_add_one _).trans_le h)] with q h
  rw [gm, h, ite_self]

structure Local (p : V 4) : Prop where
  host : ∀ᶠ q in 𝓝 (s.fly p), Middle.VacAt (k+10) D.g q
  cd : ContDiffAt ℝ ((k+5 : ℕ) : ℕ∞ω) s.fly p
  jac : (jacmat s.fly p).det ≠ 0
  metric : s.gm =ᶠ[𝓝 p] pullback s.fly D.g
  sliced : Sliced (s.gm p)
  cone : Cone.ofSlice (s.gm p) = (D.cone (s.fly p)).pull (jacmat s.fly p)

lemma near_local [Static.API] (hp : p ∈ s.span) : ∀ᶠ q in 𝓝 p, s.Local q := by
  have hk := s.fly_K hp
  have rise := s.ok.near_rising hk (s.cd_t hk) (s.lead hk).rising
  have c := s.cd_fly hp
  have cj := (c.jacmat (r := 0) (by rw [zero_add]; exact mid_one)).matrix_det
  filter_upwards [c.continuousAt.eventually (s.ok.vac hk).eventually_nhds,
    c.continuousAt.eventually rise,
    c.continuousAt.eventually ((s.cd_t hk).eventually below_infty.ne),
    c.eventually below_infty.ne, cj.continuousAt.eventually_ne (s.jac hp),
    (s.near_stamp hp).eventually_nhds, (s.pull_germ hp).eventually_nhds]
    with q vac rise cd_t cd hj stamp met
  obtain ⟨hs, eq⟩ := frame vac.self_of_nhds.sliced rise hj (cd.differentiableAt mid_ne)
    (cd_t.differentiableAt s.ok.order) stamp
  exact ⟨vac, cd, hj, met, met.self_of_nhds.symm ▸ hs, met.self_of_nhds.symm ▸ eq⟩

namespace Local
variable {s}

lemma causal (h : s.Local p) (v) :
    (Cone.ofSlice (s.gm p)).causal v ↔
    (D.cone (s.fly p)).causal (jacmat s.fly p *ᵥ v) := by
  rw [h.cone]
  exact (D.cone _).pull_causal h.jac

lemma vac [CurvatureAPI] (h : s.Local p) : Middle.VacAt k s.gm p := by
  have m := (metric_at h.host).of_le lo_hi
  refine ⟨(m.pullback (h.cd.of_le loss_one) h.jac).contDiffAt.congr_of_eventuallyEq h.metric,
    h.sliced, ?_⟩
  rw [ricci_congr h.metric, (m.of_le ((by decide : (2 : ℕ∞ω) ≤ 3).trans s.high)).ricci_pullback
    (h.cd.of_le (s.high.trans lo_mid)) h.jac, pullback, h.host.self_of_nhds.ricci, zero_pull]

end Local

/-! ### Side -/

lemma exit [Static.API] (hp : p ∈ s.span) (ha : D.last ≤ s.A (sp p)) :
    Middle.ExitAt s.A (s.gm p) p := by
  have high := s.ok.lo_last.trans_le ha
  have late := s.tilt.late (s.fly_K hp)
    (ha.trans_eq ((s.ink hp).eq_left high.le))
  have da := (s.radial.cd hp.2).differentiableAt s.ok.order
  have h := (s.near_local hp).self_of_nhds
  intro v hv hv'
  have e : fderiv ℝ (s.A ∘ sp) p v = fderiv ℝ s.A (sp p) (sp v) := by
    rw [fderiv_comp p da (differentiable_sp p),
      show fderiv ℝ sp p = spCLM 3 from (spCLM 3).fderiv]
    rfl
  rw [← e, (s.ink_germ hp high).fderiv_eq,
    d_comp (late.1.differentiableAt s.ok.order) (h.cd.differentiableAt mid_ne)]
  exact (rising_iff.mpr late.2) _ ((h.causal v).mp hv) (mv_ne h.jac hv')

lemma covector {u : V 4 → ℝ}
    (df : DifferentiableAt ℝ s.fly p) (dl : DifferentiableAt ℝ D.l (s.fly p))
    (e : u =ᶠ[𝓝 p] D.l ∘ s.fly) :
    grad u p = (jacmat s.fly p)ᵀ *ᵥ grad D.l (s.fly p) := by
  funext i
  rw [← dotProduct_single_one (grad u p) i, grad_dot, e.fderiv_eq, d_comp dl df,
    ← grad_dot, Matrix.dotProduct_mulVec, dotProduct_single_one, Matrix.mulVec_transpose]

lemma Local.optical {s : D.Route k ε} (h : s.Local p) {u : V 4 → ℝ}
    (dl : DifferentiableAt ℝ D.l (s.fly p))
    (e : u =ᶠ[𝓝 p] D.l ∘ s.fly)
    (ho : Bichar.Optical D.g D.l (s.fly p)) :
    Bichar.Optical s.gm u p := by
  have cov := s.covector (h.cd.differentiableAt mid_ne) dl e
  have hs := h.host.self_of_nhds.sliced
  constructor
  · rw [cov, h.metric.self_of_nhds, pullback, bil_inv_pull _ h.jac]
    exact ho.1
  let v := -((s.gm p)⁻¹ *ᵥ grad u p)
  let w := -((D.g (s.fly p))⁻¹ *ᵥ grad D.l (s.fly p))
  have ev : jacmat s.fly p *ᵥ v = w := by
    dsimp only [v, w]
    rw [Matrix.mulVec_neg, cov, h.metric.self_of_nhds, pullback, raise_pull _ h.jac]
  have pos : 0 < w 0 := neg_pos.mpr ho.2
  have hw : (D.cone (s.fly p)).causal w := hs.causal_iff.mpr ⟨by
    unfold w
    rw [bil_neg_neg, bil_raise hs.isSymm hs.det_ne]
    exact ho.1.le, pos.le⟩
  have hv : v ≠ 0 := by
    intro hz
    rw [← ev, hz, Matrix.mulVec_zero] at pos
    exact pos.ne rfl
  exact neg_pos.mp (h.sliced.causal_pos ((h.causal v).mpr (ev.symm ▸ hw)) hv)

lemma optical [Static.API] (hc : D.closed = true) (hp : p ∈ s.span)
    (ha : s.A (sp p) = 0) :
    ∀ᶠ q in 𝓝 p, Bichar.Optical s.gm (s.A ∘ sp) q := by
  have high := (s.ok.neg hc).trans_eq ha.symm
  have hz := ((s.ink hp).eq_left high.le).symm.trans ha
  have hk := s.fly_K hp
  have c := (s.cd_fly hp).continuousAt
  have germ := (s.ink_germ hp high).trans ((s.zero_germ hk hz).comp_tendsto c)
  have col := s.ok.collar hk ((s.ok.neg hc).le.trans_eq ((s.tilt.zero hk).mp hz).symm)
  filter_upwards [s.near_local hp, germ.eventually_nhds,
    c.eventually (col.cd.eventually below_infty.ne),
    c.eventually (col.optical (.inl hc))] with q h e cd ho
  exact h.optical (cd.differentiableAt s.ok.order) e ho

end Route

/-! ### Face derivatives -/

lemma jac_time {f : V 4 → V 4} (df : DifferentiableAt ℝ f p) :
    jacmat f p 0 0 = fderiv ℝ (fun q => f q 0) p vertical := by
  have e := d_comp (differentiableAt_apply 0 (f p)) df vertical
  rw [d_coord, jacmat_mulVec] at e
  exact e.symm

namespace Route
variable (s : D.Route k ε)

lemma tick (hp : p ∈ s.span)
    (h : D.β (s.fly p) = 0 ∨ D.Y (s.fly p) = D.G) :
    fderiv ℝ D.ratio (s.fly p) (jacmat s.fly p *ᵥ vertical) = 1 := by
  have hk := s.fly_K hp
  have eq := s.exact_at hk (h.imp_right Or.inl)
  rw [← eq.fderiv_eq, ← d_comp ((s.cd_t hk).differentiableAt s.ok.order)
    ((s.cd_fly hp).differentiableAt mid_ne), (s.near_stamp hp).fderiv_eq, d_coord, vertical_zero]

lemma bottom_deriv (hp : p ∈ s.span) (hb : D.β (s.fly p) = 0) :
    0 < fderiv ℝ (D.β ∘ s.fly) p vertical := by
  have hk := s.fly_K hp
  rw [d_comp (s.ok.cd_β.differentiable s.ok.order (s.fly p))
    ((s.cd_fly hp).differentiableAt mid_ne),
    ← s.ok.d_base hk hb, s.tick hp (.inl hb), mul_one]
  exact s.ok.width_pos hk

lemma top_deriv (hp : p ∈ s.span) (hg : s.fly p ∈ D.gate) :
    fderiv ℝ (D.Y ∘ s.fly) p vertical < 0 := by
  rw [d_comp ((s.ok.cd_y hg.1).differentiableAt s.ok.order)
    ((s.cd_fly hp).differentiableAt mid_ne),
    ← neg_pos, ← s.ok.d_top hg, s.tick hp (.inr hg.2), mul_one]
  exact s.ok.width_pos hg.1

end Route

/-! ### The bottom slice -/

/-- Lifting to graph coordinates in the band, as used for `Band.slice`. -/
def liftBase (D : Band) (p : V 4) := tx (p 0 + D.b (sp p)) (sp p)

def lower (D : Band) (p : V 4) := tx (D.β p) (sp p)

def graphMet (D : Band) := pullback D.liftBase D.g

lemma β_lift (D : Band) (p) : D.β (D.liftBase p) = p 0 := by
  rw [β, liftBase, tx_zero, sp_tx, add_sub_cancel_right]

lemma lift_lower (D : Band) (p) : D.liftBase (D.lower p) = p := by
  rw [liftBase, lower, tx_zero, sp_tx, β, sub_add_cancel, tx_sp]

lemma lower_lift (D : Band) (p) : D.lower (D.liftBase p) = p := by
  rw [lower, β_lift, liftBase, sp_tx, tx_sp]

lemma lift_mark (D : Band) (z) : D.liftBase (tx 0 (D.x z)) = D.mark z := by
  rw [liftBase, tx_zero, sp_tx, zero_add, mark]

namespace Good
variable (ok : D.Good k)
include ok

lemma cd_lift : ContDiff ℝ k D.liftBase :=
  ((contDiff_apply ℝ ℝ 0).add (ok.cd_b.comp contDiff_sp)).tx contDiff_sp

lemma cd_lower : ContDiff ℝ k D.lower := ok.cd_β.tx contDiff_sp

lemma lift_det (p) : (jacmat D.liftBase p).det ≠ 0 :=
  jac_left (ok.cd_lift.differentiable ok.order p)
    (ok.cd_lower.differentiable ok.order _) (.of_forall D.lower_lift)

end Good

namespace Route
variable (s : D.Route k ε)

include s in
lemma graph_base (hz : D.mark z ∈ D.K) :
    IsMetricAt 1 D.graphMet (tx 0 (D.x z)) ∧ Sliced (D.graphMet (tx 0 (D.x z))) := by
  have hk : D.liftBase (tx 0 (D.x z)) ∈ D.K := by rwa [lift_mark]
  have hb : D.β (D.liftBase (tx 0 (D.x z))) = 0 := by rw [β_lift, tx_zero]
  have hj := s.ok.lift_det (tx 0 (D.x z))
  constructor
  · exact ((metric_at (s.ok.vac hk)).of_le s.ok.one).pullback
      (s.ok.cd_lift.contDiffAt.of_le ((by decide : (1 : ℕ∞ω) + 1 ≤ 3).trans
        (s.high.trans lo_hi))) hj
  · exact (frame (s.ok.sliced hk) (rising_iff.mpr (s.ok.base hk hb)) hj
      (s.ok.cd_lift.differentiable s.ok.order _)
      (s.ok.cd_β.differentiable s.ok.order _) (.of_forall D.β_lift)).1

def change := D.lower ∘ s.fly

lemma cancel : D.liftBase ∘ s.change = s.fly :=
  funext fun _ => D.lift_lower _

lemma cd_change (hp : p ∈ s.span) :
    ContDiffAt ℝ 2 s.change p :=
  let h := (show (2 : ℕ∞ω) ≤ 3 from by decide).trans s.high
  (s.ok.cd_lower.contDiffAt.of_le (h.trans lo_hi)).comp p ((s.cd_fly hp).of_le (h.trans lo_mid))

lemma change_graph (z) : s.change (tx 0 z) = tx 0 (D.x z) := by
  rw [change, Function.comp_apply, fly_mark, lower, β_mark, sp_mark]

lemma change_det (hp : p ∈ s.span) : (jacmat s.change p).det ≠ 0 := by
  have h := s.jac hp
  rw [← s.cancel, jacmat_comp (s.ok.cd_lift.differentiable s.ok.order _)
    ((s.cd_change hp).differentiableAt (by decide)), Matrix.det_mul] at h
  exact right_ne_zero_of_mul h

lemma data [Static.API] [SecondAPI] (hz : s.A z ≤ D.cut) :
    sliceData s.gm 0 z = D.slice.pullback D.x z := by
  have hp := s.tx_span (left_mem_Icc.mpr zero_le_one) hz
  have cd := s.cd_change hp
  have g : s.gm =ᶠ[𝓝 (tx 0 z)] pullback s.change D.graphMet := by
    refine (s.pull_germ hp).trans ?_
    rw [← s.cancel]
    exact (frame_chain (cd.of_le (by decide))
      (s.ok.cd_lift.contDiffAt.of_le s.ok.one) (.refl ..)).symm
  obtain ⟨m, sl⟩ := s.graph_base (s.base.mp hz).1
  rw [sliceData_congr g]
  apply sliceData_pullback' m sl cd (.of_forall s.change_graph) (s.change_det hp)
  have e : (fun q => s.change q 0) = D.β ∘ s.fly := by
    funext
    rw [change, Function.comp_apply, lower, tx_zero]
    rfl
  rw [jac_time (cd.differentiableAt (by decide)), e]
  exact s.bottom_deriv hp (by rw [s.fly_mark, β_mark])

/-! ### Gate and bridge -/

def into := s.trail.trans D.Δ

def Z (z : V 3) := sp (s.into (tx 1 z))

lemma top (hz : s.A z ≤ D.cut) : tx 1 z ∈ s.span :=
  s.tx_span (right_mem_Icc.mpr zero_le_one) hz

lemma gate (hz : s.A z ≤ D.cut) : s.fly (tx 1 z) ∈ D.gate :=
  (s.gate_iff (s.top hz)).mp (tx_zero ..)

lemma slot (hz : s.A z ≤ D.cut) : tx 1 z ∈ s.into.source :=
  ⟨s.source (s.top hz), (s.ok.bridge (s.gate hz)).source⟩

lemma into_y (hz : s.A z ≤ D.cut) :
    (fun q => s.into q 0) =ᶠ[𝓝 (tx 1 z)] D.Y ∘ s.fly :=
  (s.ok.bridge (s.gate hz)).y.symm.comp_tendsto (s.cd_fly (s.top hz)).continuousAt

lemma seam (hz : s.A z ≤ D.cut) : ∀ᶠ y in 𝓝 z, s.into (tx 1 y) = tx D.G (s.Z y) := by
  have hp := s.top hz
  have h := (s.cd_fly hp).continuousAt.eventually (s.ok.near_width (s.fly_K hp))
  have ct : ContinuousAt (tx 1) z := continuousAt_const.tx continuousAt_id
  filter_upwards [ct.eventually ((s.into_y hz).and (h.and (s.near_stamp hp)))]
    with y hy
  have he : s.into (tx 1 y) 0 = D.G :=
    hy.1.trans ((s.t_one hy.2.1).mp (hy.2.2.trans (tx_zero ..)))
  rw [← he, Z, tx_sp]

lemma bridge [Static.API] (hz : s.A z ≤ D.cut) :
    Middle.BridgeAt k 1 D.G s.Z s.gm (Far.phys D.h) s.into z := by
  have hp := s.top hz
  have c := s.cd_fly hp
  have b := s.ok.bridge (s.gate hz)
  have cd : ContDiffAt ℝ ((k+5 : ℕ) : ℕ∞ω) s.into (tx 1 z) :=
    (b.cd.of_le mid_hi).comp _ c
  refine ⟨cd.of_le lo_mid, ?_, ?_, s.seam hz, ?_⟩
  · change (jacmat (D.Δ ∘ s.fly) _).det ≠ 0
    rw [jacmat_comp (b.cd.differentiableAt s.ok.order)
      (c.differentiableAt mid_ne), Matrix.det_mul]
    exact mul_ne_zero b.det (s.jac hp)
  · rw [jac_time (cd.differentiableAt mid_ne), (s.into_y hz).fderiv_eq]
    exact s.top_deriv hp (s.gate hz)
  · exact (s.pull_germ hp).trans (frame_chain (c.of_le mid_one) (b.cd.of_le s.ok.one) b.metric)

lemma paint (h : p ∈ D.gate) : D.matchLabel (s.L p) (Far.t (D.Δ p)) := by
  rw [s.tilt.top h]
  exact (s.ok.bridge h).label

lemma match_side (hz : s.A z ≤ D.cut) :
    D.matchLabel (s.A z) (Middle.L (s.Z z)) := by
  have m := s.ink (s.top hz)
  rw [sp_tx] at m
  exact m.trans (s.paint (s.gate hz))

end Route

lemma matchLabel.lt_iff {a b c} (h : D.matchLabel a b) (hc : D.lo ≤ c) : a < c ↔ b < c := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, h.le_iff hc, Ne, h.eq_iff hc]

namespace Route
variable (s : D.Route k ε)

lemma Z_maps (hz : s.A z < D.cut) : s.Z z ∈ Middle.outside D.cut := by
  have h := mem_image_of_mem D.Δ (s.gate hz.le)
  rw [s.ok.image] at h
  exact ⟨h.2.1, ((s.match_side hz.le).lt_iff s.ok.lo_cut.le).mp hz⟩

lemma Z_inj {y} (hz : s.A z ≤ D.cut) (hy : s.A y ≤ D.cut) (e : s.Z z = s.Z y) : z = y := by
  have t := s.into.injOn (s.slot hz) (s.slot hy) (by
    rw [(s.seam hz).self_of_nhds, (s.seam hy).self_of_nhds, e])
  simpa only [sp_tx] using congrArg sp t

lemma Z_surj {ζ} (h : ζ ∈ Middle.outside D.cut) :
    ∃ z, s.A z < D.cut ∧ s.Z z = ζ := by
  have target : tx D.G ζ ∈ D.Δ '' D.gate := by
    rw [s.ok.image, mem_ofPred, Middle.t_eq_L, sp_tx]
    exact ⟨tx_zero .., h.1, (h.2.trans s.ok.cut_hi).le⟩
  obtain ⟨p, hp, e⟩ := target
  have m := s.paint hp
  rw [e, Middle.t_eq_L, sp_tx] at m
  have hl := (m.lt_iff s.ok.lo_cut.le).mpr h.2
  obtain ⟨q, hq, rfl⟩ : p ∈ s.fly '' s.span := by
    rw [s.image]
    exact ⟨hp.1, hl.le⟩
  refine ⟨sp q, ((s.ink hq).lt_iff s.ok.lo_cut.le).mpr hl, ?_⟩
  rw [Z, ← (s.gate_iff hq).mpr hp, tx_sp]
  exact (congrArg sp e).trans (sp_tx ..)

lemma Z_mark [Static.API] :
    Middle.Mark k s.Z {z | s.A z < D.cut} (Middle.outside D.cut) := by
  refine ⟨⟨fun _ => s.Z_maps, ?_, fun _ => s.Z_surj⟩, ?_, ?_⟩
  · exact fun _ hz _ hy => s.Z_inj (le_of_lt hz) (le_of_lt hy)
  · intro z hz
    exact contDiffAt_of_slice (s.bridge (le_of_lt hz)).cd (s.seam (le_of_lt hz))
  · intro z hz
    have b := s.bridge (le_of_lt hz)
    have jac := b.jac
    have hk : 0 < (k : ℕ∞ω) := (show (0 : ℕ∞ω) < 3 from by decide).trans_le s.high
    rw [(sliceJac (b.cd.differentiableAt hk.ne') (s.seam (le_of_lt hz))).det] at jac
    exact right_ne_zero_of_mul jac

lemma Z_far (hr : s.r + 1 < rad z) : s.Z z = z := by
  have hz := s.base.mpr (s.far_mark ((lt_add_one _).trans hr))
  have hp := s.top hz
  have h : s.r + 1 < radius (tx 1 z) := by rwa [radius, sp_tx]
  exact ((s.tail_far hp h).far (s.gate hz)).trans
    ((s.tail_start (s.start hp) h).trans (sp_tx ..))

/-! ### Output -/

def deck : Middle.Base where
  A := s.A
  lo := D.lo
  last := D.last
  hi := D.cut
  G := D.G
  Z := s.Z
  gm := s.gm
  h := D.h

def web : Web := ⟨s.deck, s.L, s.trail⟩

lemma deck_ok [Static.API] [CurvatureAPI] : s.deck.Ok 1 k where
  time := zero_le_one
  pos := s.ok.pos
  lo_le := s.ok.lo_last.le
  gap := s.ok.last_cut
  radial := s.radial.of_le ((by decide : (1 : ℕ∞ω) ≤ 3).trans s.high) lo_hi
  vac hp := (s.near_local ⟨hp.1, hp.2.le⟩).mono fun _ h => h.vac
  exit _ hp := s.exit ⟨hp.1, hp.2.le⟩
  mark := s.Z_mark
  match_side hz := s.match_side hz.le
  dn h := s.ok.dn ⟨h.1, h.2.trans s.ok.cut_hi⟩
  bridge hz := ⟨_, s.bridge hz.le⟩

lemma deck_static : s.deck.StaticTail D.m where
  mass := s.ok.mass
  gate := s.ok.bound
  mark := ⟨s.r + 1, fun _ => s.Z_far⟩
  metric := ⟨s.r + 1 + 1, fun _ h => ite_eq_right (not_lt.mpr h.le)⟩

lemma tilt_ok : D.Tilt k ε s.L :=
  { s.tilt with late := fun hp h =>
      ⟨(s.tilt.late hp h).1.of_le lo_hi, (s.tilt.late hp h).2⟩ }

lemma result [Static.API] [CurvatureAPI] [SecondAPI] : D.Result k ε s.web where
  lo := rfl
  last := rfl
  hi := rfl
  gate := rfl
  far := rfl
  ok := s.deck_ok
  static := s.deck_static
  bridge hz := ⟨s.slot hz, s.bridge hz⟩
  optical hc hp := s.optical hc hp
  tilt := s.tilt_ok
  bottom := s.base
  mark _ := s.fly_mark _
  data := s.data
  trail hp := {
    source := s.source hp
    cd := (s.cd_fly hp).of_le lo_mid
    det := s.jac hp
    cone := (s.near_local hp).mono fun _ h => h.cone
    label := s.ink hp
    top := s.gate_iff hp
  }
  image := s.image
  tail := ⟨s.r + 1, fun _ hp => s.tail_fly hp⟩

end Route

public theorem ready [Static.API] [Middle.ReferenceAPI] [CurvatureAPI] [SecondAPI] :
    Boot.API where
  run {D k} hk ok {ε} he := by
    have good : D.Good (k+10) :=
      ⟨ok, by exact_mod_cast show k+10 ≠ 0 by omega⟩
    obtain ⟨u⟩ := good.transport (j := k+5) (by omega) (by omega) he
    let s : D.Route k ε := ⟨u, by exact_mod_cast show 3 ≤ k by omega⟩
    exact ⟨s.web, s.result⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Boot.Band.ready

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Boot.Band

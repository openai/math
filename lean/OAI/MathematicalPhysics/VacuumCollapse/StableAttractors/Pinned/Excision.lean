module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Bay
import Mathlib.Algebra.Order.Ring.Star
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Harbor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Lace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Localization
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Short
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldImpl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondRobustBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Slab
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierVolume
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.EnergyJet

/-!
# Excision at the source [V M6]

One side of the source-pole argument.

If there's no activity (off-axis), we prove `Excised` by a forward
excursion for data hidden above the low graph. This is a support
restriction on a hypothetical dual functional ℓ: at each (standard)
time, any test invisible on a source window below that graph has
negligible pairing with ℓ. Tests here are moderate at level `workHi`.

* `burst`: localize a putative violator to one cap at inverse
  polynomial depth above the low graph. It remains audible
  (slots zero and non-negligible pairing). To stay at least inverse
  polynomial away from the source, use translation.
* `embark`: start a classical wave with these data. Support confined
  to the path of a notch knocking its way out, growing exponentially
  (`notched`). This gives a good long trip: energy controlled for
  logarithmic time by the `Long` estimate, terminal support away
  from the source.
* `no_trip`: thus the projected data remain moderate (`bellman`).
  So the trip ends still audible (`still_heard`). But at the end
  we're well away from the source; contradiction (`centered`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Excision

set_option autoImplicit false

open scoped Accelerate FastAdditive

noncomputable section

open scoped Dominance Sat.Tactic Source.Config

open Set Filter Topology
open Focus Aug Wedge Mirage Short

variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
    {p : ℋ (Play c)} {D : Shade j K p} {t : ℝ} {x : ℋ (State c)}

/-! ## Extracting an audible cap -/

/-- Without activity, audible support must approach the source. -/
lemma centered [c.Ready] (h : D.Valid v) (dark : ∀ z, ¬ D.Active z) (hx : Hearable D t x) :
    ∃ y : ℋ (X 3), Cv y j.D.o ∧ Ev (y ∈ j.base.slice t ∧ x.decode.pair y ≠ 0) := by
  obtain ⟨z, y, _, hy, hx, ha⟩ := h.localize_time hx.ok hx.slots hx.heard cv_const
  have he : z.tail = j.D.o := by_contradiction fun hn => dark _ ⟨(ha hn).1, _, (ha hn).2⟩
  exact ⟨y, he ▸ hy, hx⟩

/-- Can move an audible test by some negative power of K. Indeed
for negligible shifts the change in pairing is negligible (the dual
bound leaves us a derivative to pay for shifting). -/
lemma nudge [c.Ready] (h : D.Valid v) (hx : Hearable D t x) (a : X 3) :
    ∃ b < (0 : ℝ), Hearable D t (shiftData (K.val ^ b • a) x) := by
  have near (δ : ℋ ℝ) (hd : K.Negl δ) :
      ¬ K.Negl (D.ℓ t (shiftData (δ • a) x)) := by
    obtain ⟨R, hm, hb⟩ := h.bound (t := t) cv_const.dom
    have he : K.Negl (‖R‖ * (‖δ‖ * len a * x.norm (workHi c))) :=
      hm.norm.mul_negl ((hd.norm.mul_modt (K.const_bd _).modt).mul_modt hx.ok.norm)
    refine (Shade.Echo.sub (he.mono_norm ?_)).loud hx.heard
    evt [hb, hx.ok.has] with hb hx
    have hc := (shiftData_rate c (work c) (δ • a)).bd
      (hx.bd.lower (by budget c []))
    rw [len_smul] at hc
    exact (hb _ hc.has).trans
      (mul_le_mul (le_abs_self _) hc.norm_le (HScale.norm_nonneg ..) (norm_nonneg _))
  obtain ⟨b, hb⟩ := Scale.Negl.overspill (f := fun δ : ℝ => δ)
    (P := fun δ => ¬ K.Negl (D.ℓ t (shiftData (δ • a) x)))
    (by simp only [not_not]; sati) near
  obtain ⟨b', hb'⟩ := exists_lt (min b 0)
  obtain ⟨hle, hneg⟩ := lt_min_iff.mp hb'
  exact ⟨b', hneg, .of_bd ((K.const_bd 2).modt.mul hx.ok.norm)
    (hx.ok.bd.mono fun hy => (shiftData_op ..).bd hy),
    hx.slots, hb _ ((K.pow_mag _).bd.mono hle.le)⟩

-- The nudge opens a vertical gap (upper−lower) * δ, i.e. the band width at ρ=δ.

def dip (j : Job c) : X 3 := X.cons (-(j.D.upper - j.D.lower)) 0

def Above (j : Job c) (z : X 4) : Prop :=
  ‖j.D.rel z‖ < j.D.patch ∧ j.D.lo (j.D.θ z) < j.D.v z

/-- Any support tending to the source has to clear the gap (the
low graph is independent of vertical coordinate). Thus the band
there must be wider still, yielding our lower bound on depth. -/
lemma gap {y : ℋ (X 3)} {r b : ℝ} (hr : Room j r) (hb : b < 0)
    (hx : Ev (x.decode.Agree (underLo j r) 0)) (hy : Cv y j.D.o)
    (hn : Ev (y ∈ j.base.slice t ∧ (shiftData (K.val ^ b • dip j) x).decode.pair y ≠ 0)) :
    Ev (Above j (X.cons t y) ∧ K.val ^ b < j.D.ρ (X.cons t y)) := by
  have hc := hy.add (((K.pow_mag b).bd.cv_of_neg hb).smul_const (dip j))
  rw [zero_smul, add_zero, hr.center] at hc
  evt [hx, hn, Cv.ev hc (Metric.ball_mem_nhds _ hr.pos),
    hy.ev (Metric.ball_mem_nhds _ hr.patch_pos)] with hx hn hnear hp
  let δ := K.val ^ b
  let z := X.cons t y
  have hpatch : ‖j.D.rel z‖ < j.D.patch := by
    simpa [z, Drum.rel, Metric.mem_ball, dist_eq_norm] using hp
  have hi : j.D.v z ≤ j.D.hi (j.D.θ z) := hn.1.2 hpatch
  have lo : j.D.lo (j.D.θ z) < j.D.v z + δ * (-(j.D.upper - j.D.lower)) := by
    by_contra! hh
    apply hn.2
    rw [shiftData_pair]
    apply hx.2
    refine ⟨hnear, ?_⟩
    rw [add_sub_right_comm]
    simpa [z, Drum.v, Drum.θ, Drum.rel, dip, δ] using hh
  have small : δ * (-(j.D.upper - j.D.lower)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg K.pos.le _) (neg_nonpos.mpr hr.width_pos.le)
  refine ⟨⟨hpatch, lo.trans_le (add_le_of_nonpos_right small)⟩,
    (mul_lt_mul_iff_left₀ hr.width_pos).mp ?_⟩
  unfold Drum.hi barrier at hi
  unfold Drum.lo barrier at lo
  change δ * _ < rho _ (j.D.θ z) * _
  linarith only [lo, hi]

/-- Test support lies above the low graph in a cap, depth d (factor two). -/
def Cap (j : Job c) (d t : ℝ) (x : State c) : Prop :=
  ∀ y ∈ j.base.slice t, x.decode.pair y ≠ 0 →
    Above j (X.cons t y) ∧ j.D.ρ (X.cons t y) / d ∈ Icc (1 / 2) 2

structure Thin (K : Scale) (d : ℋ ℝ) : Prop where
  cv : Cv d 0
  floor : ∃ b : ℝ, Ev (K.val ^ b < d)

/-- With no activity, from any audible test hidden on a window
we get an audible test supported in a cap at polynomial depth. -/
lemma burst [c.Ready] (h : D.Valid v) (dark : ∀ z, ¬ D.Active z)
    {r : ℝ} (hr : Room j r) (hx : Hearable D t x) (hz : Ev (x.decode.Agree (underLo j r) 0)) :
    ∃ u : ℋ (State c), Hearable D t u ∧ ∃ d : ℋ ℝ, Thin K d ∧ Ev (Cap j d t u) := by
  -- Nudge by scale K^b and localize even finer, within K^a of w.
  obtain ⟨b, hb, hs⟩ := nudge h hx (dip j)
  obtain ⟨a, ha⟩ := exists_lt b
  obtain ⟨w, u, hu, e, hn⟩ := h.focus hs.ok hs.slots hs.heard (-a)
  rw [neg_neg] at e
  have loud : Hearable D t u := ⟨hu, e.mono And.left, hn⟩
  obtain ⟨z, hc, he⟩ := centered h dark loud

  let f := j.D.ρ ∘ X.cons t
  have hf : ContDiffAt ℝ 1 f j.D.o := hr.ρ_reg.contDiffAt.comp _ (by fun_prop)
  have h0 : Cv (f z) 0 := by
    rw [← show f j.D.o = 0 from j.D.ρ_axis t]
    exact hc.post hf.continuousAt
  have loc {y : ℋ (X 3)} (hy : Ev (y ∈ j.base.slice t ∧ u.decode.pair y ≠ 0)) :
      K.Bd a (y - w) ∧
        (Cv y j.D.o → Ev (Above j (X.cons t y) ∧ K.val ^ b < f y)) := by
    refine ⟨.of_le ?_, fun hc => gap hr hb hz hc ?_⟩
    · evt [e, hy]
      exact (e.2.2.2 y hy.1 hy.2).2
    · evt [e, hy]
      exact ⟨hy.1, (e.2.2.2 y hy.1 hy.2).1⟩
  -- Thus ρ(z) serves as cap depth; other support points have ratio tending to one.
  have floor := ((loc he).2 hc).mono And.right
  have lo : K.Lo b (f z) := .of_ge (floor.mono fun h => h.le.trans (le_abs_self _))

  refine ⟨u, loud, f z, ⟨h0, b, floor⟩, Ev.forall_iff.mpr fun y =>
    Ev.imp_iff.mpr fun hm => Ev.imp_iff.mpr fun hn => ?_⟩
  obtain ⟨h1, h2⟩ := loc (hm.and hn)
  have h3 : K.Bd a (y - z) := by simpa using h1.sub (loc he).1
  have hy := hc.perturb_bd h3 (ha.trans hb)
  have ht : Cv (f y / f z) 1 := by
    refine cv_const.perturb_bd (((h3.post_cv hf hy hc).div lo).congr ?_) (sub_neg.mpr ha)
    evt [lo.ne_zero] with hz
    rw [sub_div, div_self hz]
  exact ((h2 hy).mono And.left).and (ht.ev (Icc_mem_nhds (by norm_num) (by norm_num)))

/-! ## Wind the clock

Follow a notch. Its depth `swell` grows exponentially. Start at
polynomial separation from zero; in logarithmic time we reach
macroscopic separation. Need to stop at a seam, and before depth
gets *too* large for the available long cost estimate. -/

def lap (j : Job c) (n : ℕ) : ℝ := n * j.root.L

lemma lap_mono (hp : 0 < j.root.L) : Monotone (lap j) := fun _ _ hn =>
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hp.le

@[simp] lemma lap_zero : lap j 0 = 0 := by simp [lap]

def launch (j : Job c) := Ico (-j.root.L) 0

lemma launch_lt (ht : t ∈ launch j) (hp : 0 < j.root.L) (n) : t < lap j n :=
  ht.2.trans_le (lap_zero ▸ lap_mono hp (Nat.zero_le n))

open Wedge renaming depth → swell

lemma land (hs : j.D.Sound) (hp : 0 < j.root.L) {τ w : ℝ} (h : swell j.D.b τ 0 ≤ w) :
    ∃ n, swell j.D.b τ (lap j n) ∈ Icc (w / swell j.D.b 0 j.root.L) w := by
  have hx := (one_le_div (depth_pos ..)).mpr h
  have hy : 1 < swell j.D.b 0 j.root.L := Real.one_lt_exp_iff.mpr (mul_pos hs.κ_pos (by simpa))
  obtain ⟨n, hi, lo⟩ := exists_nat_pow_near hx hy
  have he : swell j.D.b 0 j.root.L ^ n = swell j.D.b 0 (lap j n) := by
    unfold swell lap
    rw [← Real.exp_nat_mul, sub_zero, sub_zero, mul_left_comm]
  rw [le_div_iff₀' (depth_pos ..), he, depth_mul] at hi
  rw [div_lt_iff₀' (depth_pos ..), pow_succ, he, ← mul_assoc, depth_mul] at lo
  exact ⟨n, (div_le_iff₀ (depth_pos ..)).mpr lo.le, hi⟩

lemma span_bound {D : Drum} (h : D.Sound) {t T τ a k : ℝ} (hk : 0 < k)
    (hd : k ^ a ≤ swell D.b τ t) (he : swell D.b τ T ≤ 1) :
    T ≤ t + (-a / D.b.κ) * Real.log k := by
  have hh := Real.log_le_log (Real.rpow_pos_of_pos hk _) hd
  have hu := Real.log_le_log (depth_pos ..) he
  rw [Real.log_rpow hk, Wedge.depth, Real.log_exp] at hh
  rw [Wedge.depth, Real.log_exp, Real.log_one] at hu
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ h.κ_pos]
  linarith only [hh, hu]

def Landed (j : Job c) (τ T w η : ℝ) : Prop :=
  η ≤ swell j.D.b τ T ∧ 4 * swell j.D.b τ T ≤ min j.D.tail w

lemma ready {d : ℋ ℝ} (hs : j.D.Sound) (hp : 0 < j.root.L)
    (hd : Thin K d) (t : ℝ) {w : ℝ} (hw : 0 < w) :
    ∃ M : ℝ, ∃ η > 0, Ev (∃ N τ, lap j N ≤ t + M * Real.log K.val ∧
      swell j.D.b τ t = d ∧ Landed j τ (lap j N) w η) := by
  let b := min j.D.tail w / 4
  have hb := div_pos (lt_min hs.tail_pos hw) (by norm_num : (0 : ℝ) < 4)
  obtain ⟨a, ha⟩ := hd.floor
  refine ⟨-a / j.D.b.κ, b / swell j.D.b 0 j.root.L, div_pos hb (depth_pos ..), ?_⟩
  have hh := hd.cv.mul_const (swell j.D.b t 0)
  rw [zero_mul] at hh
  evt [ha, hh.eventually (ge_mem_nhds hb)] with ha hh
  obtain ⟨τ, he⟩ := set_depth hs t ((Real.rpow_pos_of_pos K.pos _).trans ha)
  have hz : swell j.D.b τ 0 ≤ b := by rw [← depth_mul _ τ t, he]; exact hh
  obtain ⟨n, hlo, hhi⟩ := land hs hp hz
  refine ⟨n, τ, span_bound hs K.pos (ha.le.trans he.ge) (hhi.trans ?_), he, hlo, ?_⟩
  · unfold b; linarith only [min_le_left j.D.tail w, hs.tail_small]
  · exact (le_div_iff₀' (by norm_num)).mp hhi

variable {N : ℋ ℕ}

lemma laps_cost (hp : 0 < j.root.L) {M : ℝ}
    (hT : Ev (lap j N ≤ t + M * Real.log K.val)) : K.Modt (fun [Cur] => (N : ℝ)) := by
  have : K.Modt ((t + M * Real.log K.val) * j.root.L⁻¹) := by
    dominance only [K.log_mag]
  refine this.mono_norm ?_
  evt [hT] with hT
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hp]
  exact hT

/-! ## Propagation in the notch -/

section
open Wedge.Drum
variable {τ T w η : ℝ} {u : Field} {z : X 4}

/-- The wave stays in a moving band of comparable depth. -/
def Trail (j : Job c) (τ t T : ℝ) (u : Field) : Prop :=
  ∀ z ∈ j.base.slab (Icc t T), val u z ≠ 0 →
    z ∈ j.D.band (4 * swell j.D.b τ (z 0)) ∧ swell j.D.b τ (z 0) < 4 * j.D.ρ z

lemma Landed.bound (h : Landed j τ T w η) (hs : j.D.Sound) {s} (ht : s ≤ T) :
    4 * swell j.D.b τ s ≤ j.D.tail ∧ 4 * swell j.D.b τ s ≤ w := by
  refine le_min_iff.mp (le_trans ?_ h.2)
  have := hs.κ_pos
  unfold swell
  gcongr

/-- Geometry: being outside the notched domain
means the notch dipped at that angle. -/
lemma notch_region (h : j.D.Sound) (hz : z ∈ j.D.wedge) (hn : z ∉ j.D.morph notch τ)
    (hd : swell j.D.b τ (z 0) ≤ j.D.tail) :
    z ∈ j.D.band (4 * swell j.D.b τ (z 0)) ∧ swell j.D.b τ (z 0) < 4 * j.D.ρ z := by
  have ha : ¬(‖j.D.rel z‖ < j.D.patch →
      j.D.v z ≤ j.D.graph notch (j.D.moving τ (z 0)) (j.D.θ z)) :=
    fun he => hn ⟨hz.1, he⟩
  rw [h.moving_eq hd, Classical.not_imp, not_le] at ha
  have hi : j.D.v z ≤ j.D.hi (j.D.θ z) := hz.2 ha.1
  have hw := (h.graph_mem dip_notch _ _).1.trans ha.2.le
  have hm : notch (j.D.ρ z / swell j.D.b τ (z 0)) ≠ 1 := by
    intro hh
    unfold Drum.ρ at hh
    apply not_lt_of_ge hi
    simpa [Drum.graph, hh, Drum.hi] using ha.2
  have hp : 0 < swell j.D.b τ (z 0) := depth_pos ..
  have hl := (lt_div_iff₀ hp).mp (lt_of_not_ge fun g => hm (notch_small g))
  have hu := (div_lt_iff₀ hp).mp (lt_of_not_ge fun g => hm (notch_large g))
  exact ⟨⟨hu.le, hw, hi⟩, by linarith only [hl]⟩

/-- Cap data are zero on the initial notched domain (`notch_zero`).
As depth increases the domain continues to enjoy outflow barriers, so
there's still zero solution inside: all we need for the trail. -/
lemma notched [c.Ready] {q : Play c} {x : State c} (h : Runway j q)
    (ht : t < T) (hl : Landed j τ T w η) (hc : Cap j (swell j.D.b τ t) t x)
    (hu : ∀ z ∈ j.base.slab (Icc t T), Natural q.alignedEqn u z)
    (hi : ∀ y ∈ j.base.slice t, val u (X.cons t y) = x.decode.pair y) :
    Trail j τ t T u := by
  have small {s} (hs : s ≤ T) : swell j.D.b τ s ≤ j.D.tail := by
    linarith only [(hl.bound h.sound hs).1, h.sound.tail_pos]
  have sub := h.sound.morph_subset_wedge dip_notch τ
  intro z hz hn
  refine notch_region h.sound hz.1 (fun hm => hn ?_) (small hz.2.2)
  refine Prod.ext_iff.mpr (h.unique (g := fun y => (q.alignedEqn.prin y).metric)
    ht (.morph _ dip_notch _) sub Subset.rfl (fun _ _ => self_mem_nhdsWithin)
    Harbor.slab_escapes (fun _ _ => rfl) ?_ ?_ ?_ ⟨hm, hz.2⟩)
  · intro y hy δ m hd hg
    exact hg.barrier_morph h.sound hd dip_notch
      (small (Harbor.slab_closed.closure_subset hy.2).2) hy.1
  · exact fun _ hy => hu _ ⟨sub hy.1, Harbor.slab_closed.closure_subset hy.2⟩
  · suffices init : ∀ y, X.cons t y ∈ j.D.morph notch τ → val u (X.cons t y) = 0 by
      rintro y hy rfl
      exact Prod.ext_iff.mp (by simpa using init y.tail (by simpa using hy.1))
    intro y hy
    rw [hi y (sub hy)]
    by_contra hn
    obtain ⟨⟨hp, hv⟩, hb⟩ := hc y (sub hy) hn
    have hh := hy.2 hp
    beta_reduce at hh
    unfold Drum.ρ at hb
    rw [X.cons_zero, h.sound.moving_eq (small ht.le), graph_eq, notch_zero hb, mul_zero,
      zero_mul, add_zero] at hh
    exact hv.not_ge hh

lemma Trail.off (hu : Trail j τ t T u) (hs : j.D.Sound) (s) :
    j.D.axis s ∉ closure (j.base.slab (Icc t T) ∩ Function.support u) := by
  intro hh
  have hc : IsClosed {z : X 4 | swell j.D.b τ (z 0) ≤ 4 * j.D.ρ z} :=
    isClosed_le (by unfold swell; fun_prop) (continuous_const.mul hs.ρ_reg.continuous)
  have hi : swell j.D.b τ s ≤ 4 * j.D.ρ (j.D.axis s) :=
    closure_minimal (fun z hz => (hu z hz.1 (fun he => hz.2 (Prod.ext_iff.mp he).1)).2.le) hc hh
  exact (depth_pos ..).not_ge (by simpa using hi)

lemma Trail.strip (hu : Trail j τ t T u) (hs : j.D.Sound) (hl : Landed j τ T w η)
    (hz : z ∈ j.base.slab (Icc t T)) (hn : u z ≠ 0) {b : ℝ} (hb : b ≤ T) :
    z ∈ j.D.strip ∧ j.D.ρ z ≤ w * swell j.D.b b (z 0) := by
  have ha := (hu z hz (fun he => hn (Prod.ext_iff.mp he).1)).1
  refine ⟨j.D.band_mono (hl.bound hs hz.2.2).1 ha, ha.1.trans ?_⟩
  rw [← depth_mul _ τ b, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hl.bound hs hb).2 (depth_pos ..).le

end

/-! ## Transfer of the low cost

Slice energy ∫|first jet|² over the interior. At launch this is
moderate even by supremum bounds. Conversely moderate slice energy
suffices to test the projected data at level zero. -/

open Robust (first eSq)
variable {u : ℋ Field}

section
open MeasureTheory

lemma initial (hs : j.base.toStage.Valid) (hx : Test K (workHi c) x)
    (hu : Ev (COn 2 u univ)) (hm : Matches j u t x) :
    K.Modt (eSq j.base.slice t u) := by
  obtain ⟨M, hr, hb⟩ := Short.data hx
  let S := interior (j.base.slice t)
  have hS : volume S < ⊤ :=
    (measure_mono interior_subset).trans_lt (hs.compact_slice t).measure_lt_top
  refine ((hr.pow 2).mul (K.const_bd (volume.real S)).modt).mono_norm ?_
  evt [hu, hm, hb]
  refine norm_setIntegral_le_of_norm_le_const hS fun y hy => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hj : Wave.JetBound 1 (fun z => val u (X.cons t z)) y M :=
    ((hb y).lower (by omega)).congr (hm.2.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hy))
  refine (pi_norm_le_iff_of_nonneg hj.nonneg).mpr ?_
  rintro (_ | i)
  · exact hj.fst.norm_le
  cases i using Fin.cases with
  | zero => exact hj.snd.norm_le
  | succ k =>
    rw [Robust.first_some, ← Wave.pd_slice k ((hu _ trivial).diff (by decide))]
    exact (hj.fst.pd k le_rfl).norm_le

/-- Compare energy to level-zero cost via `holds_energy`, essentially
using the projected data of an L² representative (indicator cutoff).
We're generous and use radius 1 + energy, no square root necessary. -/
lemma test_low [c.Ready] (hs : j.base.toStage.Valid) {s : ℋ ℝ}
    (hu : Ev (COn 2 u univ)) (hm : Ev (j.base.Holds (workHi c) s (.fromPair 0 u s) x))
    (he : K.Modt (eSq j.base.slice s u)) :
    Test K 0 x := by
  obtain ⟨C, _, hc⟩ := hs.holds_energy c (k := workHi c) (by budget c [])
  refine Test.of_bd ((K.const_bd C).modt.mul ((K.const_bd 1).modt.add he)) ?_
  evt [hu, hm]
  let S := interior (j.base.slice s)
  let f := S.indicator (fun y => ‖first u (X.cons s y)‖ ^ 2)
  have hi : Integrable f :=
    (Robust.eSq_int hs fun _ _ => hu _ trivial).integrable_indicator isOpen_interior.measurableSet
  have hf y : 0 ≤ f y := indicator_nonneg (fun _ _ => sq_nonneg _) y
  have hμ := (Torus.μ_le_restrict 3).trans Measure.restrict_le_self
  have h0 := Robust.eSq_nonneg j.base.slice s u
  rw [State.Bd, Nat.cast_zero]
  refine hc hm ?_ (hi.mono_measure hμ) hf ?_ ?_
  · rw [show (Snap.fromPair 0 u s : Snap c ℂ).slots = 0 from rfl, norm_zero]
    positivity
  · refine (integral_mono_measure hμ (.of_forall hf) hi).trans ?_
    unfold f S
    rw [integral_indicator isOpen_interior.measurableSet]
    change eSq j.base.slice s u ≤ _
    nlinarith only [h0]
  · intro y hy
    unfold f S
    rw [indicator_of_mem hy]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h := norm_le_pi_norm (first u (X.cons s y))
    exact max_le (h none) (h (some 0))

end

/-! ## The excursion -/

/-- An off-axis classical solution making a long trip. Its terminal
data are supported away from the source; the low energy stays
moderate at seams. -/
structure Trip (j : Job c) (K : Scale) (p : ℋ (Play c)) (t : ℝ) (x : ℋ (State c))
    (N : ℋ ℕ) (u : ℋ Field) : Prop extends TestWave j p t (lap j N) u where
  start : Matches j u t x
  off : Ev (∀ s, j.D.axis s ∉ closure (j.base.slab (Icc t (lap j N)) ∩ Function.support u))
  length : K.Modt (fun [Cur] => (N : ℝ))
  cost (n : ℋ ℕ) : Ev (n ≤ N) → K.Modt (eSq j.base.slice (lap j n) u)
  gone (y : ℋ (X 3)) : Cv y j.D.o → Ev (y ∈ j.base.slice (lap j N)) →
    Ev (val u (X.cons (lap j N) y) = 0)

variable [c.Ready]

/-- Get a trip by Cauchy evolution from cap data. -/
lemma embark (h : World v K p) (ht : t ∈ launch j)
    (hx : Test K (workHi c) x) (hz : Ev (x.slots = 0))
    {d : ℋ ℝ} (hd : Thin K d) (hc : Ev (Cap j d t x)) :
    ∃ N u, Trip j K p t x N u := by
  obtain ⟨w, hw, hL⟩ := h.long_aligned h.size
  obtain ⟨_, hs⟩ := h.deck.nest.sturdy
  obtain ⟨M, η, hη, hN⟩ := ready hs.toSound h.positive hd t hw
  obtain ⟨N, hN⟩ := Ev.exists_iff.mp hN
  obtain ⟨τ, hN⟩ := Ev.exists_iff.mp hN
  obtain ⟨u, hu, hm⟩ := solve h t (lap j N) hx hz
  have lt := launch_lt ht h.positive
  have hp : Ev (Trail j τ t (lap j N) u) := by
    evt [runway h, hN, hc, hu.low, hu.eqn, hm] with hr hN hc hu he hm
    apply notched hr (lt _) hN.2.2 (by rwa [hN.2.1])
    · exact fun _ hz => ⟨hu _ trivial, sub_eq_zero.mp (he hz)⟩
    · exact fun _ hy => hm.2 hy
  refine ⟨N, u, hu, hm, hp.mono fun hp => hp.off hs.toSound,
    laps_cost h.positive (hN.mono And.left), ?_, ?_⟩
  · intro n hn
    -- Low energy: apply Long on the prefix of n laps. The trail ensures the strip bound.
    obtain ⟨C, hC, hL⟩ := hL M
    apply (hC.mul (initial h.valid hx hu.low hm)).mono_norm
    evt [hn, hN, hp, hL, hu.low, hu.eqn] with hn hN hp hL hu he
    have hl := lap_mono h.positive hn
    specialize hL t _ (lt n).le (hl.trans hN.1) u
    rw [Stage.region_eq] at hL
    rw [Real.norm_of_nonneg (Robust.eSq_nonneg ..)]
    have sub : j.base.slab (Icc t (lap j n)) ⊆ j.base.slab (Icc t (lap j N)) :=
      fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans hl⟩
    exact hL (fun _ _ => hu _ trivial) (fun _ hz => he (sub hz))
      (fun _ hz hn => hp.strip hs.toSound hN.2.2 (sub hz) hn hl)
  · intro y hy hm
    -- Terminal separation: the trail excludes any y tending to the source.
    have hc : Cv (4 * j.D.ρ (X.cons t y)) 0 := by
      have hz : Cv (X.cons t y) (j.D.axis t) := hy.post (by fun_prop)
      simpa using (hz.post hs.ρ_reg.continuous.continuousAt).const_mul 4
    evt [hp, hm, hN, hc.ev (ge_mem_nhds hη)] with hp hm hN hc
    by_contra hn
    have ha := (hp _ ⟨hm, (lt _).le, le_rfl⟩ hn).2
    exact ha.not_ge (by
      rw [X.cons_zero]
      refine le_trans ?_ hN.2.2.1
      simpa [Drum.ρ, Drum.θ, Drum.rel] using hc)

/-! ## Lap itinerary -/

/-- Iterate the period map. -/
def laps (q : Play c) (x : State c) (n : ℕ) : State c :=
  (q.freeProp 0 q.L)^[n] x

omit [c.Ready] in
lemma laps_succ (q : Play c) (x : State c) (n : ℕ) :
    laps q x (n + 1) = q.freeProp 0 q.L (laps q x n) :=
  Function.iterate_succ_apply' ..

lemma lap_shift {q : Play c} (hq : q.Host) (he : q.L = j.root.L)
    {x : State c} (hx : x.Has (workHi c)) (n : ℕ) :
    q.freeProp (lap j n) (lap j (n + 1)) x = q.freeProp 0 q.L x := by
  have hs := hq.prop_shift workHi_working ⟨by simp, by simp⟩ hq.stage.pos.le .zero hx rfl (n : ℤ)
  rw [Int.cast_natCast, zero_add, add_comm q.L] at hs
  simpa only [lap, ← he, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using! hs

omit [c.Ready] in
lemma launch_short (ht : t ∈ launch j) : (0 : ℝ) ≤ t + j.root.L := by linarith only [ht.1]

/-- The classical solution shadows the actual sequence of states at seams
(the solution stays off-axis, so we can apply `World.holds`). -/
lemma Trip.seats (hu : Trip j K p t x N u) (h : World v K p) (ht : t ∈ launch j)
    (hx : Test K (workHi c) x) :
    Ev (∀ n ≤ N, j.base.Holds (workHi c) (lap j n) (.fromPair 0 u (lap j n))
      (laps p (p.freeProp t 0 x) n)) := by
  evt [hu.start, hu.reg, hu.eqn, hu.off, hx.has, h.holds workHi_working, h.host, h.stage]
    with hi hr he ho hx holds hq hstage
  -- Each hop (ending at a seam) transports matching data by freeProp.
  have hop {n} (hn : n ≤ N) {a} (ha : t ≤ a)
      (lt : a < lap j n) (le : lap j n ≤ a + j.root.L) := by
    have sub : j.base.slab (Icc a (lap j n)) ⊆ j.base.slab (Icc t (lap j N)) :=
      fun _ hz => ⟨hz.1, ha.trans hz.2.1, hz.2.2.trans (lap_mono h.positive hn)⟩
    exact holds a _ lt le 0 u ⟨_, CBd.zero⟩ (fun _ _ => hr _ trivial) (he.mono sub)
      (fun s _ hs => ho s (closure_mono (inter_subset_inter_left _ sub) hs))
  intro n hn
  induction n with
  | zero =>
    have h0 := hop hn le_rfl (launch_lt ht h.positive 0) (by simpa using launch_short ht) _ hx hi
    rw [lap_zero] at h0 ⊢
    exact h0
  | succ n ih =>
    specialize ih (Nat.le_of_succ_le hn)
    have hs : lap j (n + 1) = lap j n + j.root.L := by simp [lap, add_mul]
    rw [laps_succ, ← lap_shift hq (j := j) (by rw [hstage]; rfl) ih.has n]
    exact hop hn (launch_lt ht h.positive n).le (by rw [hs]; exact lt_add_of_pos_right _ h.positive)
      hs.le _ ih.has ih.agree

/-! ## Bellman estimate -/

lemma maximum (f : ℕ → ℝ) (N : ℕ) : ∃ m ≤ N, ∀ n ≤ N, f n ≤ f m := by
  simpa using Finset.exists_max_image (Finset.Iic N) f (Finset.nonempty_Iic)

section
variable (h : World v K p)
include h

lemma short : Ev (0 ≤ p.L ∧ p.L ≤ 0 + j.root.L) := by
  evt [h.stage] with hp
  rw [hp, zero_add]
  exact ⟨h.positive.le, le_rfl⟩

lemma few (hx : Test K (workHi c) x) (n : ℕ) :
    Test K (workHi c) (laps p x n) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    simp only [laps_succ]
    exact h.free workHi_working ih (short h)

/-- If the low norm stays moderate for N laps, then so does
the high norm. Even though we may lose polynomially each lap! At a
peak m of the high norm, go back a fixed sufficiently large number
(a) of laps and use the high-frequency squeeze estimate: half the
high norm plus an already moderate low cost. If we can't go back that
far, the peak is moderate anyway. -/
lemma bellman (hx : Test K (workHi c) x)
    (hi : Ev (∀ n ≤ N, (laps p x n).Has (workHi c)))
    (hl : ∀ n : ℋ ℕ, Ev (n ≤ N) → Test K 0 (laps p x n))
    {n : ℋ ℕ} (hn : Ev (n ≤ N)) :
    Test K (workHi c) (laps p x n) := by
  obtain ⟨m, hm⟩ := Ev.exists_iff.mp (Ev.all (maximum (fun n => (laps p x n).norm (workHi c)) N))
  suffices hp : K.Modt ((laps p x m).norm (workHi c)) by
    apply Test.of_bd hp
    evt [hi, hn, hm] with hi hn hm
    exact (hi n hn).bd.mono (hm.2 _ hn)
  obtain ⟨a, M, hM, hsq⟩ := (h.fleet.squeeze true workHi_working (ε := 1 / 2) (by norm_num)).exists
  rcases Ev.or_iff.mp (Ev.all (le_total m a)) with ha | ha
  · obtain ⟨k, _, he⟩ := Ev.exists_mem_const (finite_Iic a) ha
    exact (few h hx k).norm.congr (he.mono fun he => by rw [he])
  · have hb := hM.mul (hl (m - a) (hm.mono fun hm => (Nat.sub_le ..).trans hm.1)).norm
    apply (hb.add hb).mono_norm
    evt [ha, hi, hm, hsq]
    rw [Real.norm_of_nonneg (HScale.norm_nonneg ..)]
    have hn' := (Nat.sub_le _ a).trans hm.1
    specialize hsq _ (hi _ hn')
    change (laps p (laps p x (m - a)) a).norm _ ≤ _ at hsq
    have add : laps p (laps p x (m - a)) a = laps p x m := by
      unfold laps
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le ha]
    rw [add] at hsq
    linarith only [hsq, hm.2 _ hn']

end

/-! ## Telescoping -/

/-- As long as laps stay moderate, we can return a negligible-pairing
conclusion to the beginning of the trip. Indeed, on these high tests,
we can telescope the negligible dual errors. The twist’s powers remain
bounded (no need for reciprocal powers here). -/
lemma still_heard (h : D.Valid v) (hN : K.Modt (fun [Cur] => (N : ℝ)))
    (ht : ∀ n : ℋ ℕ, Ev (n ≤ N) → Test K (workHi c) (laps p x n))
    (hx : ¬ K.Negl (D.ℓ 0 x)) :
    ¬ K.Negl (D.ℓ 0 (laps p x N)) := by
  let g : ℋ (ℕ → ℂ) := fun n => D.w ^ n * D.ℓ 0 (laps p x n)
  have pow (n : ℋ ℕ) : K.Modt (D.w ^ n) := by
    apply (K.const_bd (1 : ℝ)).modt.mono_norm
    evt [h.disk] with hw
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hw.2
  have total : K.Negl (g N - g 0) := by
    by_contra hn
    obtain ⟨n, hn, he⟩ := loud_step g hN hn
    have jump := h.step cv_const.dom (ht n hn) (short h.toWorld)
    apply he
    apply ((pow n).mul_negl jump).congr
    evt [h.twist, h.stage] with hw hp
    have hw' : D.ℓ p.L = D.w • D.ℓ 0 := by
      rw [hp]
      simpa using! hw 0
    dsimp only [g]
    rw [hw', laps_succ, LinearMap.smul_apply, smul_eq_mul, pow_succ, mul_sub, mul_assoc]
  intro he
  have last : K.Negl (g N) := (pow N).mul_negl he
  apply hx
  simpa only [sub_sub_cancel, g, pow_zero, one_mul] using! last.sub total

/-- In the absence of activity a trip is impossible on audible data. -/
lemma no_trip (h : D.Valid v) (dark : ∀ z, ¬ D.Active z)
    (ht : t ∈ launch j) (hx : Hearable D t x) (hu : Trip j K p t x N u) : False := by
  let y : ℋ (State c) := p.freeProp t 0 x
  have holds := hu.seats h.toWorld ht hx.ok
  have short : Ev (t ≤ (0 : ℝ) ∧ 0 ≤ t + j.root.L) := Ev.all ⟨ht.2.le, launch_short ht⟩

  -- At every seam, cost upgrades the matches to high tests by Bellman.
  have tests (n : ℋ ℕ) (hn : Ev (n ≤ N)) : Test K (workHi c) (laps p y n) := by
    refine bellman h.toWorld (h.free workHi_working hx.ok short)
      (holds.mono fun h n hn => (h n hn).has) ?_ hn
    intro m hm
    refine test_low h.valid hu.low ?_ (hu.cost m hm)
    evt [holds, hm]
    exact holds m hm

  -- So the final state at seam zero is audible. Use periodicity to return the
  -- resulting nearby nonzero point to the slice at the actual end of the trip.
  have seats := holds.mono fun h => (h _ le_rfl).agree
  have loud : Hearable D 0 (laps p y N) :=
    ⟨tests _ (Ev.all le_rfl), seats.mono fun h => h.1.symm, still_heard h hu.length tests
      ((h.step cv_const.dom hx.ok short).loud hx.heard)⟩
  obtain ⟨z, hz, hn⟩ := centered h dark loud
  have hs : Ev (z ∈ j.base.slice (lap j N)) := by
    evt [hn]
    rw [show j.base.slice (lap j N) = j.base.slice 0 by simpa [lap] using! h.valid.echo.nsmul N 0]
    exact hn.1
  refine Ev.const_iff.mp ?_
  evt [hn, hs, seats, hu.gone z hz hs] with hn hs seats hg
  exact hn.2 ((seats.2 hs).symm.trans hg)

/-- With no activity, pairings are local to any window below the low graph. -/
public theorem excise (h : D.Valid v) (dark : ∀ z, ¬ D.Active z) : Excised D := by
  intro r hr x hx hz s
  have hp : Function.Periodic (fun t => K.Negl (D.ℓ t x)) j.root.L := by
    simpa using h.periodic_negl 0 x
  obtain ⟨t, ht, he⟩ := hp.exists_mem_Ico h.positive s (-j.root.L)
  rw [neg_add_cancel] at ht
  apply Eq.mpr he
  by_contra hn
  obtain ⟨y, hy, d, hd, hc⟩ := burst h dark hr ⟨hx, hz.mono And.left, hn⟩ hz
  obtain ⟨_, _, hu⟩ := embark h.toWorld ht hy.ok hy.slots hd hc
  exact no_trip h dark ht hy hu

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Excision

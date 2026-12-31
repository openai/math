module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Cargo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Loaded
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Light
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Coast
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Cross
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Cleared
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthBadWedgeHarbor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.BadChipsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Mild.MildAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand

/-!
# Detachment through the wedge (EDrop)

Last pieces of EDrop.2 and final assembly:

* The cutoff on the regular continuation gives a good start: its baseline
  bounds and localization of its defect.
* Partition that defect. Across **each** piece: wide sector coordinates
  and estimates on the partition chip (`sliver`). Thus we can feed it to
  the wave solver on a sector — including the crossing, and obtaining
  coefficient estimates from either mild or deep mode.
* Assemble, arriving at `sail` (any cargo coupling gives a sound coupler,
  in particular can detach packets arriving at the gate).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section

open scoped Tactic.Generic

open scoped Accelerate
open Gauge Win Slab
open Ep (K p rates root)
open Wedge Filter Topology

section
open scoped Dominance Price Sat.Tactic

variable [Epoch] {k : Shape} (t : Embarked k)
variable {x y : ℋ (X 4)} {w : ℋ Win}

namespace Embarked

/-! ## Start near the gate -/

lemma located (h : ¬ Ev (t.start x = 0 ∧ t.defect x = 0)) :
    Ev (dist x t.a.pt ≤ t.r ^ 29) := by
  by_contra u
  have a := t.empty ((Ev.not_iff.mpr u).mono fun v => lt_of_not_ge v)
  exact h (a.mono fun b => t.silent (.inr b))

section
variable [Ground] [Ladder]

lemma started : t.Budgeted t.start := by
  refine t.budgeted (fun _ => t.start_tame) ?_ (by price only [t.gradient_pos])
    (by price only [t.gradient_hi]) (by price only [t.fee, t.m_pos])
  refine Ev.forall_imp.mpr fun x h => t.short (t.closer (t.located fun u => ?_))
  exact (Ev.not_iff.mp h) (Ev.and_iff.mp u).1

/-- Residual of the starting wave is its defect, modulo negligible. -/
lemma saving (hx : Ev (x ∈ Ep.wedge 25)) :
    K.Negl ((t.op .act).act t.start x - t.J x - t.defect x) := by
  have a : K.Negl ((t.op .reg).act t.wave x - t.J x) := t.lamp.error x hx
  have b := t.wick_global (x := x)
  have d : K.Negl (t.wick x • ((t.op .reg).act t.wave x - t.J x)) := by
    dominance only [a, b.sym.val]
  apply d.congr
  evt [width_pos, t.lamp.bright.below, bar_nn (ψ x)] with w h p
  have e : t.wick x • t.J x = t.J x := by
    by_cases z : t.J x = 0
    · simp [z]
    · have u : t.wick x = 1 :=
        (t.dye_frost w (by linarith only [h x z, p])).eq_of_nhds
      rw [u, one_smul]
  rw [smul_sub, e, defect, sub_sub_sub_cancel_left]

end

/-! ## Defect localization -/

/-- Belt where the source lives to full accuracy. -/
def Belt [Cur] (x : X 4) : Prop :=
  dist x t.a.pt ≤ t.r ^ 29 ∧
    K.val ^ (-2*p) ≤ dep (ψ x) ∧
    |v (ψ x)| ≤ 0.28 * bar (ψ x)

omit [Epoch] in
lemma level : Level 25 := by constructor <;> norm_num

omit [Epoch] in
lemma high : Level 50 := by constructor <;> norm_num

section
variable [Ground]

lemma nest : (Ep.wedgeV 25).Sub (Ep.wedgeV 50) :=
  Ground.wedges.wedge_mono (Ev.all level.mem) (Ev.all high.mem) (Ev.all (by norm_num))

variable [Ladder] [Anchored]

/-- Hidden defect: below the cutoff or in the deepest region.
Here the cutoff agrees with one, and cargo agreement applies to both operators. -/
lemma hidden (hx : Ev (x ∈ Ep.wedge 50)) (a : t.Around x)
    (h : Ev (dep (ψ x) < K.val ^ (-2*p) ∨ v (ψ x) < -0.21 * bar (ψ x))) :
    K.Negl (t.defect x) := by
  have n := t.lamp.bright.near _ a
  have f : Frost x := by
    refine ⟨n, ?_, hx⟩
    rcases Ev.or_iff.mp h with d | d
    · exact n.ice high hx (by dominance only [d, dep_nn' (ψ x)])
    · exact Ice.of_le (by norm_num) (d.mono fun u => u.le)
  have gap : Ev (K.val ^ (-2*p) ≤ t.line) := by
    unfold line
    dominance only [t.gradient_hi]
  have w := t.wick_frozen ((gap.and h).mono fun e =>
    e.2.imp_left fun d => d.trans_le e.1)
  apply (Pair.act_close (t.pipes .act) (t.pipes .reg) t.wave_tame t.m_pos.le
    (t.pipe_ok.frost' _ f)).congr
  evt [w, (t.wave_tame (x := x)).smooth] with w s
  rw [defect, w.eq_of_nhds, one_smul, Twin.act_congr _ (t.agrees w),
    Voyage.pipes, Voyage.pipes, Pair.ofTwin_act _ (s.lower le_top),
    Pair.ofTwin_act _ (s.lower le_top)]

/-- Therefore the remaining defect on the target wedge lives on the
belt (the upper bound on v there follows from wedge membership). -/
lemma belt (hx : Ev (x ∈ Ep.wedge 25)) (h : ¬ K.Negl (t.defect x)) :
    Ev (t.Belt x) := by
  have b := t.located (x := x) fun e => h (by dominance only [(Ev.and_iff.mp e).2])
  have a := t.closer b
  have n := t.lamp.bright.near _ a
  have r := Ev.not_iff.mpr (mt (t.hidden (nest x hx).1 a) h)
  have d : Ev (K.val ^ (-2*p) ≤ dep (ψ x)) :=
    r.mono fun h => le_of_not_gt (mt Or.inl h)
  have z : ¬ Flat (ψ x) := by
    intro f
    dominance only [d, f.tiny_dep (-2*p-1)]
  have u := (n.upper level hx z (show _ < 0.28 by norm_num)).1
  evt [b, d, u, r, bar_nn (ψ x)] with b d u r p
  have l := le_of_not_gt (mt Or.inr r)
  exact ⟨b, d, abs_le.mpr ⟨by linarith only [l, p], u⟩⟩

end

/-! ## Coverage by a wide sector -/

section
variable [Ground]

/-- Tiny tangential coordinate and belt membership suffice for coverage.
Compare depth with that at longitudinal coordinate 0 (a bounded point of
the chart). Depth doesn't depend on this coordinate. Using the belt bound
on v then captures the longitudinal coordinate as well. -/
lemma capture (g : Good w) (b : Ev (t.Belt (w.event y)))
    (u : Ev (‖X.tail y‖ ≤ t.r ^ 109)) :
    Ev (y ∈ hatch t.r) := by
  let z : ℋ (X 4) := X.cons 0 (X.tail y)
  have h : ordinary.Dom z 1 := by
    apply Dom.of_le
    have : Ev (‖X.tail y‖ ≤ 1) := by dominance only [u, t.small]
    evt [this]
    simpa [z, X.norm_cons]
  have e : Cv (bar (w.align y) / (step y * w.z)) 1 := by
    simpa only [bar, dep, θ_align] using! (g.aligned h).bar_cv
  evt [u, t.margin.1, b, aligned_event w y, step_pos y, g.zpos,
      e.ev (gt_mem_nhds (by norm_num : (1 : ℝ) < 1.1))] with u a b v s p r
  constructor
  · have i := mul_pos s p
    have k := (div_lt_iff₀ i).mp r
    have d := b.2.2
    rw [v, v_align, ← mul_assoc, abs_mul, abs_of_pos i] at d
    rw [← mul_le_mul_iff_right₀ i]
    linarith only [k, d, i]
  · exact u.trans (pow_le_pow_of_le_one a.1.le a.2 (by decide))

/-- Wide chart based at x. -/
def berth [Cur] (x : X 4) := atQ (ψ x)

omit [Ground] in
lemma berth_tail [Cur] (x : X 4) :
    X.tail ((berth x).coord x) = 0 := by
  apply X.ext_tail <;> simp [coord, unalign, label, berth, atQ, uncom, θ, rel, tail2]

lemma berth_good (b : Ev (t.Belt x)) : Good (berth x) :=
  good_atQ (t.lamp.bright.near _ (t.closer (b.mono fun h => h.1)))
    (by dominance only [b.mono (fun h => h.2.1)])

/-- Sector through a belt center. -/
def sector (b : Ev (t.Belt x)) : WideSector t where
  w := berth x
  good := t.berth_good b
  shallow := by
    change Ev (bar (ψ x) ≤ t.r ^ 15000)
    dominance only [t.lamp.bright.thin _ (t.closer (b.mono fun h => h.1)), t.small, t.margin.pos]
  center := by
    have g := t.berth_good b
    have h : Ev (t.Belt ((berth x).event ((berth x).coord x))) := by
      evt [g.right, b] with r b
      rwa [r]
    refine ⟨_, ?_, h.mono fun e => e.1⟩
    have u : Ev (‖X.tail ((berth x).coord x)‖ ≤ t.r ^ 109) := by
      evt [t.margin.pos] with p
      rw [berth_tail, norm_zero]; positivity
    evt [t.capture g h u] with m
    refine ⟨m.1.trans (by norm_num), ?_⟩
    rw [berth_tail, norm_zero]; positivity

/-- Coverage needed in `Sliver`, given tight support **everywhere**
in tangential coordinates and moderate weight. -/
lemma covers [Ladder] [Anchored] {χ : ℋ (X 4 → ℝ)} (g : Good w)
    (tiny : ∀ y : ℋ (X 4), Ev (χ (w.event y) ≠ 0) → Ev (‖X.tail y‖ ≤ t.r ^ 109))
    (hx : Ev (x ∈ Ep.wedge 25)) (d : K.Modt (χ x)) (hc : ¬ K.Negl (χ x • t.defect x)) :
    Ev (x ∈ w.event '' hatch t.r) := by
  have b := t.belt hx (by dominance only [hc, d])
  have n : Ev (χ x ≠ 0) := by dominance only [hc]
  have e := g.right.mono fun r => r x
  have h := t.capture g (by evt [e, b]; rwa [e]) (tiny (w.coord x) (by evt [e, n]; rwa [e]))
  exact (h.and e).mono fun u => ⟨_, u⟩

end

/-! ## Two-level partition

We partition the Belt by log depth to obtain overlapping depth bins.
On each bin we then partition by *comoving* transverse coordinates, scaled
at the bin, together with time. This second projection takes a particularly
simple form along wide windows: just affine in the three tangential
variables with ordinary-unit scale factors.
-/

/-! ### Nets to use at each level -/

/-- A partition in image space, pulled back by `proj`. -/
structure Net (d : ℕ) where
  zone : Set (X 4)
  proj : X 4 → X d
  width : ℝ

namespace Net

variable {d : ℕ}

def radius [Cur] : ℝ := K.val ^ (4*p)

def chips [Cur] (n : Net d) : Chips d :=
  Chips.make (n.proj '' n.zone) n.width radius

def keys [Cur] (n : Net d) := n.chips.keys
def flag [Cur] (n : Net d) (i : ℕ) := n.chips.cut i ∘ n.proj
def atKey [Cur] (n : Net d) (i : ℕ) := n.chips.ctr i

/-- Projected positions in range; width between subpowers. -/
structure Legal (n : ℋ (Net d)) : Prop where
  pos : Ev (0 < n.width)
  mag : K.Mag 0 n.width
  bound (x : ℋ (X 4)) (hx : Ev (x ∈ n.zone)) : K.Bd (2*p) (n.proj x)

/-- The projection behaves well in a sector. -/
structure Clean (n : ℋ (Net d)) (w : ℋ Win) (y : ℋ (X 4)) : Prop where
  smooth : Ev (CAt ⊤ (n.proj ∘ w.event) y)
  drift : ordinary.Drift ⊤ (n.proj ∘ w.event) y (fun _ => 1) 1

namespace Legal

variable {n : ℋ (Net d)} (h : Legal n)
include h

lemma weight (i : ℋ ℕ) (x : ℋ (X 4)) : ordinary.Dom (n.flag i x) 1 :=
  (Chips.make_sym _ _ h.pos i (n.proj x)).val

lemma spec :
    Ev (n.chips.Valid (n.proj '' n.zone) n.width ∧
      (n.keys.card : ℝ) ≤ (100 * (1 + radius / n.width)) ^ d) := by
  have q : Ev (∀ x ∈ n.zone, ‖n.proj x‖ ≤ radius/2) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    unfold radius
    dominance only [h.bound _ hx, show 0 < p from Epoch.tiny_pos _]
  evt [q, h.pos] with q a
  apply Chips.make_spec a (Real.rpow_nonneg K.pos.le _)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (dist_le_norm_add_norm ..).trans (by unfold radius at q; linarith only [q _ hx, q _ hy])

lemma count : K.Bd (d*(4*p)) (n.keys.card : ℋ ℝ) := by
  have u := h.spec.mono fun e => e.2
  have z : Ev (0 ≤ (n.keys.card : ℝ)) := Ev.all (Nat.cast_nonneg _)
  unfold radius at u
  dominance only [u, z, h.mag, show 0 < p from Epoch.tiny_pos _]

lemma total : Ev (∀ x ∈ n.zone, ∑ i ∈ n.keys, n.flag i x = 1) :=
  h.spec.mono fun e _ a => e.1.sum _ ⟨_, a, rfl⟩

variable {i : ℋ ℕ} (e : Ev (i ∈ n.keys))
include e

lemma center : ∃ x : ℋ (X 4), Ev (x ∈ n.zone) ∧ Ev (n.proj x = n.atKey i) := by
  have u : Ev (∃ x ∈ n.zone, n.proj x = n.atKey i) :=
    (h.spec.and e).mono fun d => d.1.1.mem i d.2
  exact Ev.exists_and.mp u

lemma location (v : Ev (n.flag i x ≠ 0)) :
    Ev (‖n.proj x - n.atKey i‖ ≤ n.width) := by
  evt [h.spec, e, v] with s e v
  rw [← dist_eq_norm]
  exact s.1.supp i e (subset_tsupport _ v)

lemma cap (c : Clean n w y) :
    Ev (CAt ⊤ (n.flag i ∘ w.event) y) ∧
    K.g.Sym ⊤ (n.flag i ∘ w.event) y (fun _ => meter) 1 := by
  constructor
  · evt [h.spec, e, c.smooth] with s e a
    exact (s.1.smooth i e).contDiffAt.comp _ a
  · exact ((Chips.make_sym _ _ h.pos i _).of_ordinary.comp
      (c.drift.of_ordinary.fits fun _ => by dominance only [h.mag])).cost fun _ => unit_meter

end Legal
end Net

/-! ### Bin net -/

/-- Partition Belt by log bar-depth into bins. -/
def bin [Cur] : Net 1 where
  zone := {x | t.Belt x}
  proj := fun x _ => Real.log (berth x).z
  width := 1

section

variable [Ground]

lemma z_floor (g : Good w) : K.Lo (-2*p) w.z := by
  unfold z
  dominance only [g.floor, large]

lemma log_bound (h : Ev (t.Belt x)) : K.Bd (2*p) (Real.log (berth x).z) := by
  have g := t.berth_good h
  have u : Ev (|Real.log (berth x).z| ≤ max (berth x).z (berth x).z⁻¹) := by
    evt [g.zpos] with p
    rw [abs_le']
    exact ⟨(Real.log_le_self p.le).trans (le_max_left ..), by
      rw [← Real.log_inv]
      exact (Real.log_le_self (inv_nonneg.mpr p.le)).trans (le_max_right ..)⟩
  dominance only [u, g.zsmall, z_floor g, show 0 < p from Epoch.tiny_pos _]

lemma bin_ok : Net.Legal t.bin :=
  ⟨Ev.all one_pos, by change K.Mag 0 1; dominance, fun _ h =>
    Scale.Bd.of_dom (Dom.pi fun _ => (t.log_bound h).dom)⟩

lemma bin_clean (g : Good w) (b : ordinary.Dom y 1) :
    Net.Clean t.bin w y := by
  let f : ℋ (X 4 → ℝ) := fun z => bar (w.align z)
  have d : ordinary.Drift ⊤ f y (fun _ => 1) (f y) :=
    ((Sym.const Dom.refl).mul ((g.dep_sym b).mono (g.aligned b).dep_dom.2)).drift
  have n := (g.aligned b).bar_pos.mono fun e => e.ne'
  have e : Ev (t.bin.proj ∘ w.event = fun z _ => Real.log (f z)) := by
    evt [left] with h
    exact funext fun z => funext fun _ => congrArg (fun q => Real.log (bar q)) (h _)
  constructor
  · evt [e, n, (g.aligned b).dep_pos] with e n p
    rw [e]
    exact contDiffAt_pi.mpr fun _ =>
      (contDiffAt_const.mul ((dep_smooth p).chain (w.align_smooth y))).log n
  · exact (Drift.pi fun _ => d.log Dom.refl n).congr (e.mono fun a => a.eventuallyEq)

end

/-! ### Tail net

In each bin, a net `loom` in 3D:
partition the part of the Belt where the bin weight is nonzero.

For the second projection to have controlled slopes on a wide
sector, project away the longitudinal dimension, and work in
**comoving** transverse coordinates (removing the dilation). Use
the scale chosen for the bin.
-/

section

variable [Cur]

def baseTime := ψ t.a.pt 0

def offsetTime (w : Win) := w.s - t.baseTime

/-- Screen scaling factor, including undoing dilation and scaling by the
bin's square-root scale. -/
def gain (i : ℕ) (w : Win) (j : Fin 2) :=
  Real.exp (-(αs rates j * rates.κ) * t.offsetTime w - t.bin.atKey i 0 / 2)

/-- Second projection (to be applied via berth). -/
def mark (i : ℕ) (w : Win) : X 3 :=
  X.cons (t.offsetTime w) fun j => t.gain i w j * w.u j

/-- Second level of the partition. -/
def loom (i : ℕ) : Net 3 where
  zone := {x | t.Belt x ∧ t.bin.flag i x ≠ 0}
  proj := t.mark i ∘ berth
  width := t.r ^ 115

/-- Slope of the second projection on this window. -/
def tilt (i : ℕ) (w : Win) : X 3 :=
  X.cons 1 fun j => t.gain i w j * Real.sqrt w.z

lemma adjust (i : ℕ) (w : Win) (y : X 4) (j : Fin 2) :
    t.gain i (atQ (w.align y)) j * (step y ^ αs rates j) = t.gain i w j := by
  simp only [gain, offsetTime, atQ, time_align, step]
  rw [← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

lemma project (i : ℕ) (w : Win) (y : X 4) :
    t.mark i (atQ (w.align y)) = t.mark i w + t.tilt i w * X.tail y := by
  funext j
  cases j using Fin.cases with
  | zero =>
    change w.s + y 1 - t.baseTime = w.s - t.baseTime + 1 * y 1
    ring
  | succ j =>
    change t.gain i (atQ (w.align y)) j * θ (w.align y) j =
      t.gain i w j * w.u j + t.gain i w j * Real.sqrt w.z * tail2 y j
    rw [θ_align, adil_apply, ← mul_assoc, t.adjust]
    change _ * (w.u j + Real.sqrt w.z * tail2 y j) = _
    ring

end

variable [Ground]

lemma loom_eq (i : ℋ ℕ) (w : ℋ Win) :
    Ev ((t.loom i).proj ∘ w.event = fun y => t.mark i w + t.tilt i w * X.tail y) := by
  evt [left] with h
  funext y
  change t.mark i (atQ (ψ (φ _))) = _
  rw [h, t.project]

section

variable {i : ℋ ℕ}
variable (h : Ev (x ∈ (t.loom i).zone))
include h

lemma loom_good : Good (berth x) := t.berth_good (h.mono fun b => b.1)

lemma offset_bound : ordinary.Dom (t.offsetTime (berth x)) 1 := by
  change ordinary.Dom ((ψ x - ψ t.a.pt) 0) 1
  have b := h.mono fun u => u.1.1
  simp only [dist_eq_norm] at b
  dominance only [b, t.small, component (ψ x - ψ t.a.pt) 0, ψ_lip x t.a.pt]

variable (e : Ev (i ∈ t.bin.keys))
include e

/-- In the sector through x in bin i,
the second projection for i acts with ordinary-unit slopes. -/
lemma tilt_unit (j : Fin 3) :
    ordinary.Dom (t.tilt i (berth x) j) 1 ∧ ordinary.Dom (1 : ℋ ℝ) (t.tilt i (berth x) j) := by
  cases j using Fin.cases with
  | zero => exact ⟨.refl, .refl⟩
  | succ j =>
    -- Calibration: tilt is an exponential at bounded argument, thanks
    -- to cancellation of log depth and bin parameter.
    let d : ℋ ℝ := (Real.log (berth x).z - t.bin.atKey i 0)
    have a : ordinary.Dom d 1 := by
      refine Dom.of_le ?_
      evt [t.bin_ok.location e (h.mono fun b => b.2)] with r
      simpa using! (norm_le_pi_norm _ 0).trans r
    have b : ordinary.Dom (-(αs rates j * rates.κ) * t.offsetTime (berth x) + d/2) 1 := by
      dominance only [a, t.offset_bound h]
    obtain ⟨q, g⟩ := b.exists_cv
    have m : Cv (t.tilt i (berth x) j.succ) (Real.exp q) := by
      apply (g.post Real.continuous_exp.continuousAt).congr_ev
      evt [(t.loom_good h).zpos] with p
      rw [tilt, X.cons_succ, Real.sqrt_eq_rpow, Real.rpow_def_of_pos p, gain, ← Real.exp_add]
      dsimp only [Function.comp_apply, d]
      congr 1; ring
    exact ⟨m.dom, m.lower_dom (Real.exp_pos _).ne'⟩

lemma mark_bound : K.Bd (2*p) (t.mark i (berth x)) := by
  apply Scale.Bd.of_dom
  refine Dom.pi fun j => ?_
  have p₀ : 0 < p := Epoch.tiny_pos _
  cases j using Fin.cases with
  | zero =>
    change K.g.Dom (t.offsetTime _) _
    dominance only [t.offset_bound h, p₀]
  | succ j =>
    have g := t.loom_good h
    have a := (t.tilt_unit h e j.succ).1
    simp only [tilt, X.cons_succ] at a
    simp only [mark, X.cons_succ]
    dominance only [a, p₀, z_floor g, g.zpos,
      component (berth x).u j, g.size, small_tail]

lemma loom_clean : Net.Clean (t.loom i) (berth x) y where
  smooth := by
    evt [t.loom_eq i (berth x)] with u
    rw [u]
    exact contDiffAt_const.add (contDiffAt_pi.mpr fun _ =>
      contDiffAt_const.mul (contDiff_apply ..).contDiffAt)
  drift := by
    refine (Drift.add (.const _) (Drift.pi ?_)).congr
      ((t.loom_eq i (berth x)).mono fun e => EventuallyEq.of_eq e)
    intro j
    refine Drift.of_linear (t.tilt i (berth x) j • Axes.coord j.succ) fun k => ?_
    simp only [smul_apply]
    dominance only [(t.tilt_unit h e j).1]

/-- The second projection controls tangential coordinates globally. -/
lemma tail_bound
    (u : Ev (‖(t.loom i).proj ((berth x).event y) - t.mark i (berth x)‖ ≤ t.r ^ 115)) :
    Ev (‖X.tail y‖ ≤ t.r ^ 109) := by
  have z : ordinary.Dom (X.tail y) (t.r ^ 115) := Dom.pi fun j => by
    have b : Ev (|t.tilt i (berth x) j * y j.succ| ≤ t.r ^ 115) := by
      evt [u, t.loom_eq i (berth x)] with v a
      rw [← Function.comp_apply (f := (t.loom i).proj), a, add_sub_cancel_left] at v
      exact (norm_le_pi_norm _ j).trans v
    change ordinary.Dom (y j.succ) _
    dominance only [b, (t.tilt_unit h e j).2]
  dominance only [z, t.small, t.margin.pos]

end

lemma loom_ok {i : ℋ ℕ} (e : Ev (i ∈ t.bin.keys)) : Net.Legal (t.loom i) where
  pos := t.margin.pos.mono fun h => pow_pos h _
  mag := by
    change K.Mag 0 (t.r ^ 115)
    dominance only [t.margin.mag]
  bound x h := t.mark_bound h e

/-! ### The resulting partition -/

abbrev Index := Σ _ : ℕ, ℕ

def keys [Cur] : Finset Index := t.bin.keys.sigma fun i => (t.loom i).keys

/-- Product chip. -/
def chip [Cur] (n : Index) (x : X 4) : ℝ :=
  t.bin.flag n.1 x * (t.loom n.1).flag n.2 x

lemma total : Ev (∀ x, t.Belt x → ∑ n ∈ t.keys, t.chip n x = 1) := by
  have v : Ev (∀ i ∈ t.bin.keys, ∀ x ∈ (t.loom i).zone,
      ∑ j ∈ (t.loom i).keys, (t.loom i).flag j x = 1) :=
    Ev.forall_imp.mpr fun i e => (t.loom_ok e).total
  evt [v, t.bin_ok.total] with v u
  intro x h
  simp only [keys, chip, Finset.sum_sigma, ← Finset.mul_sum]
  refine (Finset.sum_congr rfl ?_).trans (u x h)
  intro i e
  by_cases z : t.bin.flag i x = 0
  · rw [z, zero_mul]
  · rw [v i e x ⟨h, z⟩, mul_one]

lemma count : K.Bd (100*p) (t.keys.card : ℋ ℝ) := by
  simp only [keys, Finset.card_sigma, Nat.cast_sum]
  have u := t.bin_ok.count.hsum (f := fun i => ((t.loom i).keys.card : ℝ))
    (fun i e => (t.loom_ok e).count)
  exact u.mono (by push_cast; linarith only [show 0 < p from Epoch.tiny_pos _])

variable {n : ℋ Index}

lemma weight (e : Ev (n ∈ t.keys)) (x : ℋ (X 4)) : K.Bd 0 (t.chip n x) := by
  have g := t.loom_ok (e.mono fun u => (Finset.mem_sigma.mp u).1)
  unfold chip
  dominance only [t.bin_ok.weight n.1 x, g.weight n.2 x]

variable [Ladder] [Anchored]

/-- Each chip becomes a sliver, on a sector at a center x for a
second-level chip. Thus x on Belt, also in the bin.
In that sector we get tangential confinement (second projection)
and the sliver coverage from `capture`. -/
lemma sliver (e : Ev (n ∈ t.keys)) :
    ∃ c : WideSector t, Sliver c (t.chip n) := by
  obtain ⟨a, b⟩ := Ev.and_iff.mp (e.mono fun u => Finset.mem_sigma.mp u)
  have l := t.loom_ok a
  obtain ⟨x, h, u⟩ := l.center b
  have g := t.loom_good h
  have tiny (y : ℋ (X 4)) (v : Ev (t.chip n ((berth x).event y) ≠ 0)) :
      Ev (‖X.tail y‖ ≤ t.r ^ 109) := by
    apply t.tail_bound h a
    evt [u, l.location b (v.mono fun d => right_ne_zero_of_mul d)] with u d
    rw [← u] at d
    exact d
  refine ⟨t.sector (h.mono fun z => z.1), {
    support := Ev.forall_imp.mpr fun y _ => Ev.imp_iff.mpr (tiny y)
    high := ?_
    receipt z hz := t.covers g tiny hz (t.weight e z).modt }⟩
  intro y hy
  obtain ⟨d, p⟩ := t.bin_ok.cap a (t.bin_clean g (t.bounded hy))
  obtain ⟨r, q⟩ := l.cap b (t.loom_clean h a (y := y))
  exact ⟨(d.and r).mono fun z => z.1.mul z.2, (p.mul q).mono (by dominance)⟩

/-- The partition is adequate to clear the residual on wedge 25. -/
lemma residue (hx : Ev (x ∈ Ep.wedge 25)) :
    K.Negl ((t.op .act).act t.start x - t.J x - (∑ n ∈ t.keys, t.chip n x) • t.defect x) := by
  by_cases h : K.Negl (t.defect x)
  · have u : K.Modt (∑ n ∈ t.keys, t.chip n x) :=
      (t.count.hsum (f := fun n => t.chip n x) (fun _ e => t.weight e x)).modt
    dominance only [t.saving hx, h, u]
  · apply (t.saving hx).congr
    evt [t.belt hx h, t.total] with b u
    rw [u x b, one_smul]

/-! ## Crossing and assembling -/

/-- Choose sector solutions internally across all chips. -/
lemma debit (bound : toll ≤ Epoch.big 200000)
    (supply : ∀ c : WideSector t, Nonempty (Spar c)) :
    ∃ f : ℋ (Index → k.Field), ∀ n : ℋ Index, Ev (n ∈ t.keys) →
      t.Budgeted (f n) ∧ t.Pays (t.chip n) (f n) := by
  obtain ⟨f, hf⟩ := Sat.selector (R := fun (n : ℋ Index) (u : ℋ k.Field) =>
    t.Budgeted u ∧ t.Pays (t.chip n) u) (by sati)
  refine ⟨f, fun n e => hf n ?_⟩
  obtain ⟨c, g⟩ := t.sliver e
  exact (supply c).some.debit Slab.cross bound g

/-- A residual negligible in value has negligible jets. -/
lemma residual_null {u : ℋ k.Field}
    (hu : (Ep.wedgeV 25).Cap (t.m + 3*p) u)
    (h : ∀ x : ℋ (X 4), Ev (x ∈ Ep.wedge 25) → K.Negl (((t.op .act).act u - t.J) x)) :
    (Ep.wedgeV 25).Null ((t.op .act).act u - t.J) := by
  have g : (Ep.wedgeV 25).Cap t.m t.J := by
    refine ⟨100*t.m, .of_sym fun x _ => ?_⟩
    simpa only [Ep.wedgeV, View.of, one_mul] using (t.works.tame_J x).sym
  have c : (Ep.wedgeV 25).Cap (4*p) (t.op .act) :=
    ((t.cargo.twin_ready (k := k)).band.restrict nest).cap
  apply (Ground.wedges.wedge_reg (x := t.m + 4*p) (Ev.all level.mem)).null
  · exact ((hu.mono (by price)).act (c.mono (by price only [t.m_pos]))).sub
      (g.mono (by price))
  · intro _ x hx
    change K.g.Dom _ (1 * _)
    dominance only [h x hx]

/-- Sum and subtract all debits from the starting wave. -/
lemma detach (bound : toll ≤ Epoch.big 200000)
    (supply : ∀ c : WideSector t, Nonempty (Spar c)) :
    ∃ u : ℋ k.Field, Detached (coupler t.f) t.r t.B t.a t.m u := by
  obtain ⟨f, hf⟩ := t.debit bound supply
  let u : ℋ k.Field := fun x => ∑ i ∈ t.keys, f i x
  have hsm : Ev (∀ i ∈ t.keys, COn ⊤ (f i) Set.univ) :=
    Ev.forall_imp.mpr fun i hi => (hf i hi).1.smooth
  have hu : Ev (COn ⊤ u Set.univ) := by
    evt [hsm]
    exact fun x hx => ContDiffAt.sum fun i hi => hsm i hi x hx
  have band (j : ℕ) (hj : j ≤ root) :
      (Ep.wedgeV 25).Band j (t.m + 3*p) (j*t.m + (t.m+p)*Epoch.big 500000) (t.start - u) :=
    ((t.started.band j hj).grow (by price only [t.m_pos])).sub
      ((View.Band.hsum t.count fun i hi => (hf i hi).1.band j hj).grow (by price only [t.m_pos]))
  refine ⟨_, ?_, ?_, band, t.residual_null (band 0 (Nat.zero_le _)).cap ?_⟩
  · evt [t.started.smooth, hu] with hs hu
    exact fun x hx => (hs x hx).sub (hu x hx)
  · have hs : Ev (∀ i ∈ t.keys, ∀ x, f i x ≠ 0 → |x 0 - t.a.s| ≤ t.r ^ 5) :=
      Ev.forall_imp.mpr fun i hi => (hf i hi).1.short
    evt [hs, t.started.short] with hs he
    intro x hx
    by_contra h
    apply hx
    rw [Pi.sub_apply, sub_eq_zero]
    exact (not_not.mp (mt (he x) h)).trans
      (Finset.sum_eq_zero fun i hi => not_not.mp (mt (hs i hi x) h)).symm
  · -- Compare residual and debits in the value equation.
    intro x hx
    have hn : K.Negl (∑ i ∈ t.keys, ((t.op .act).act (f i) x - t.chip i x • t.defect x)) :=
      Scale.Negl.hsum ⟨_, t.count⟩ fun i hi => (hf i hi).2 x hx
    apply ((t.residue hx).sub hn).congr
    evt [hsm, hu, t.started.smooth] with hsm hu hs
    simp only [Pi.sub_apply]
    rw [(t.op .act).act_sub ((hs x trivial).lower le_top) ((hu x trivial).lower le_top)]
    have e : u = ∑ i ∈ t.keys, f i := by rw [Finset.sum_fn]
    rw [e, (t.op .act).act_sum (fun i hi => (hsm i hi x trivial).lower le_top),
      Finset.sum_sub_distrib, Finset.sum_smul, sub_sub_sub_cancel_right, sub_right_comm]

end Embarked

/-! ## Internalizing across all calls

The solution must be given by the same internal function across
all frequencies (see `Admits`).
Recode prices using the measured carrier magnitude in place of an
external frequency exponent, so that the solving condition is Sat.
-/

local notation "I" => Region.interior
open Run

private def charge [Cur] (M : ℝ) (j n : ℕ) : ℝ :=
  |M| ^ j * (|M| * K.val ^ p) ^ Epoch.big 500000 *
    (|M| * K.val ^ (3*p)) ^ (n-j)

/-- Solving condition with measured price. -/
private def Screen (C : ℋ (Coupler k)) (r : ℋ ℝ)
    (B : ℋ (Book I k)) (a : ℋ (Atom I k)) (u : ℋ k.Field) : Prop :=
  Ev (COn ⊤ u Set.univ) ∧
  Ev (∀ x, u x ≠ 0 → |x 0 - a.s| ≤ r ^ 5) ∧
  (Ep.wedgeV 25).Null ((C.op I).act u - B.J C a) ∧
  ∀ j : ℕ, j ≤ root → ∀ w : List (Fin 4), ∀ x : ℋ (X 4), Ev (x ∈ Ep.wedge 25) →
    K.g.Dom (pds w u x) (charge a.M j w.length)

variable [Ladder]

private theorem charge_mag (j n : ℕ) :
    K.Mag (j*t.m + (t.m+p)*Epoch.big 500000 + (↑(n-j) : ℝ) * max (t.m+3*p) 0)
      (charge t.a.M j n) := by
  unfold charge
  rw [max_eq_left (by price only [t.m_pos] : 0 ≤ t.m+3*p)]
  dominance only [t.freq]

private theorem screen_iff (u : ℋ k.Field) :
    Screen (coupler t.f) t.r t.B t.a u ↔ Detached (coupler t.f) t.r t.B t.a t.m u := by
  constructor
  · rintro ⟨hs, ht, he, hb⟩
    refine ⟨hs, ht, fun j hj => .intro ?_ ?_, he⟩
    · exact fun x _ => .of_ev (hs.mono fun h => h _ trivial)
    · intro w x hx
      exact (hb j hj w x hx).trans (by
        simp only [View.of, one_mul]
        exact (charge_mag t j _).1.dom)
  · intro h
    refine ⟨h.smooth, h.short, h.error, ?_⟩
    intro j hj w x hx
    exact ((h.band j hj).jet w x hx).trans (by
      simp only [View.of, one_mul]
      dominance only [charge_mag t j w.length])

/-- Availability of launch and of mild optics leaves us a positive
gate threshold, under which we can carry out the detachment. -/
lemma depart [Ground] [Anchored] {η v : ℋ ℝ} {short long}
    (l : CanLight) (o : Opt.Mild.Both [] η v short long)
    (bound : toll ≤ Epoch.big 200000) : CanSail := by
  obtain ⟨g, mg, l⟩ := l
  have pos := o.pos.mono fun d => d.1
  have margin : Margin (min g η) := by
    constructor
    · evt [mg.1, pos] with h p
      exact ⟨lt_min h.1 p, (min_le_left ..).trans h.2⟩
    · dominance only [pos, o.mag.1, mg.2, mg.pos]
  intro k f h
  refine ⟨h.eligible, h.discount.band.mono le_rfl (by price) (by norm_num),
    Ev.forall_imp.mpr h.discount.smooth, _, margin, ?_⟩
  intro r hr hm
  have a := hm.mono fun e => e.trans (min_le_left ..)
  have b := hm.mono fun e => e.trans (min_le_right ..)
  have d : ¬ ordinary.Dom (1 : ℋ ℝ) r := by
    dominance only [hr.pos, b, o.small, pos, o.pos.mono (fun z => z.2.2)]
  obtain ⟨u, hu⟩ := Sat.selector
    (R := fun (z : ℋ (Book I k × Atom I k)) v => Screen (coupler f) r z.1 z.2 v) (by sati)
  refine ⟨fun B i => u (B, i), ?_⟩
  intro c B i m base freq gate works
  let s : Voyage k := ⟨r, f, i, m, c, B, hr, h, base, freq, gate, works⟩
  let t : Embarked k := ⟨s, d, (l k s a).some⟩
  obtain ⟨z, hz⟩ := t.detach bound (Spar.obtainable o b)
  exact (screen_iff t _).mp (hu (B, i) ⟨z, (screen_iff t _).mpr hz⟩)

end

/-- We can sail with any off-diagonal cargo (discounted). -/
public lemma sail : Usually CanSail := by
  generic e =>
    have : Ground := demand% ground
    have : Ladder := demand% ladder
    have : Anchored := demand% loaded
    have : Rigged := Hull.rigged
    obtain ⟨_, _, _, _, o⟩ := demand% Opt.Mild.both []
    exact depart ((demand% light) inferInstance inferInstance inferInstance inferInstance) o
      (demand% (Early.const 200000 Slab.toll).lt_big).le

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

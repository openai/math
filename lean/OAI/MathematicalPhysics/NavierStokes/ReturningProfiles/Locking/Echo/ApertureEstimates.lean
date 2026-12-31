module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.EchoTheory
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens.LensRelay
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec.Stencil

/-!
# Spot and aperture estimates

Two parts:

* Pricing spots on a triple. Through the actually varying arm frames.
* Harmonic accuracy in differences on a parent-child edge: read
  both apertures on *difference signals*. The bills from part 1
  provide the raw difference bounds to truncate from.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Echo

open Analysis.AsymptoticField StableCascade.PhysicalCascade Lens
  StableCascade.Calendar StableCascade.PhysicalRecovery Recovery Set Metric
open scoped Analysis.VectorCalculus.FastVector ContDiff

/-!
## I. Spot triples

First we give linear estimates, applied directly to each grade:
reader coefficients, regular and singular rendering, Biot–Savart.
Then we use the graded composition rule.
-/

section

variable [Scale] [p : Params]

/-! ### Reader coefficients -/

structure ReaderCost (i : ℕ) (R : Flow → Aperture) : Prop where
  sub {v w} : Continuous v → Continuous w → R (v - w) = R v - R w
  smul (r : ℝ) (v) : R (r • v) = r • R v
  bound {v M} : (∀ x ∈ scope i, ‖v x‖ ≤ M) → ‖R v‖ ≤ high 948 i * M

class Photometers (i : ℕ) : Prop where
  inward : ReaderCost i (inward i)
  outward : ReaderCost i (outward i)

section
variable [Separated p] [HarmFrame]
open Analysis.Harmonic.SolidHarmonic.VJet

/- Transfer estimates at unit resolution: sample on `acr 1170`, rescale
coefficients onto `rc`. -/
theorem rescale {i : ℕ} [Funded i]
    (h : readC (p.K 1070) ≤ cash 67 i) (L : Aperture →L[ℝ] Aperture)
    (B : Flow → Aperture) (hl : ‖L‖ ≤ high 947 i)
    (sub : ∀ ⦃v w⦄, Continuous v → Continuous w → B (v - w) = B v - B w)
    (smul : ∀ (r : ℝ) (v), B (r • v) = r • B v)
    (bound : ∀ ⦃v M⦄, (∀ x, ‖x‖ ≤ 2 → ‖v x‖ ≤ M) → ‖B v‖ ≤ readC (p.K 1070) * M) :
    ReaderCost i (fun v => L (B (fun x => v (acr 1170 i • x)))) := by
  let Z (x : R3) := acr 1170 i • x
  have z : Continuous Z := continuous_const_smul _
  constructor
  · intro v w hv hw
    rw [← map_sub, ← sub (hv.comp' z) (hw.comp' z)]; rfl
  · intro r v
    rw [← map_smul, ← smul]; rfl
  intro v M b
  have b' x (hx : ‖x‖ ≤ 2) : ‖v (Z x)‖ ≤ M := by
    apply b
    rw [scope, mem_closedBall_zero_iff, norm_smul_of_nonneg (scalePower_pos ..).le]
    bank [hx]
  refine (L.le_of_opNorm_le hl (B (v ∘ Z))).trans ?_
  bank [bound (v := v ∘ Z) b', b' 0 (by simp), h, readC_pos (p.K 1070)]

theorem photometers : Ev i, Photometers i := by
  filter_upwards [eventually_funded, holds_le_scalePower (p.S_pos 67) (readC (p.K 1070))] with i _ h
  have le : 1 ≤ rc i / acr 1170 i := by bank []
  have pos := one_pos.trans_le le
  constructor
  · refine Echo.rescale h (VJet.scale _) (VJet.fit _) ?_
      (fun v w hv hw => fit_sub _ hv.continuousOn hw.continuousOn)
      (Reading.fit_smul _) (fun _ _ b => norm_fit_le _ (fun x hx => b x
        ((mem_closedBall_zero_iff.mp hx).trans (by norm_num))))
    refine (norm_scale_le _ _).trans ?_
    rw [abs_of_pos pos, max_eq_right le, ← Pi.div_apply, ← scalePower_sub, ← Pi.pow_apply,
      ← scalePower_mul_natCast]
    bank []
  · refine Echo.rescale h (scaleOut _) (readOut _) ?_
      (fun v w hv hw => readOut_sub _ hv.continuousOn hw.continuousOn)
      (Reading.readOut_smul _) (fun _ _ b => norm_readOut_le _ (fun x hx => b x hx.2))
    refine (norm_scaleOut_le _ _).trans ?_
    rw [abs_of_pos (inv_pos.mpr pos), max_eq_left (inv_le_one_of_one_le₀ le), one_pow]
    bank [le]
end

variable {i : ℕ} {P : Sec}

theorem ReaderCost.bill {R} (h : ReaderCost i R)
    {kb kd k : ℕ} {A B : ℝ} {f : Fork → Flow}
    (hc : ∀ b, Continuous (f b)) (w : P.Jets kb kd k A B f (scope i)) :
    P.Bill (high 948 i * B) (fun b => R (f b)) := by
  refine .of_read fun g hg => ?_
  have e := g.read_on P Continuous R (fun _ _ a b => ⟨a.sub b, h.sub a b⟩)
    (fun _ _ a => ⟨a.const_smul _, h.smul ..⟩) hc
  rw [← e.2]
  exact h.bound fun x hx => (w.variation hg x hx).norm_le

section
variable [Photometers i] {v w : Flow}

theorem inTail_sub (hv : Continuous v) (hw : Continuous w) :
    inTail i (v - w) = inTail i v - inTail i w := by
  unfold inTail
  rw [Photometers.inward.sub hv hw, regular_sub, sub_sub_sub_comm]

theorem outTail_sub (hv : Continuous v) (hw : Continuous w) :
    outTail i (v - w) = outTail i v - outTail i w := by
  unfold outTail
  rw [Photometers.outward.sub hv hw, singular_sub, sub_sub_sub_comm]
end

/-! ### Aperture data as velocities -/

variable [Separated p]

theorem render (L : R3 → Aperture →L[ℝ] R3) {S : Set R3}
    (h : ∀ k, JetBoundOn (m + 2) 1 1 (fun x => L x k) S (big 260 i * ‖k‖))
    {f : Fork → Aperture} (base : ‖f .base‖ ≤ vpow 0.00001 i) (bill : P.Bill (high 949 i) f) :
    P.Jets (m + 2) (m + 1) m (high 949.01 i) (high 949.01 i)
      (fun b x => L x (f b)) S := by
  refine .of_read fun g => ?_
  have e : g.read P (fun b x => L x (f b)) = fun x => L x (g.read P f) := by
    funext x
    rw [g.read_apply]
    exact g.read_map P (L x).toLinearMap f
  rw [e]
  refine ((h _).order (by apply g.pick_le <;> decide)).weaken ?_
  apply (mul_le_mul_of_nonneg_left (bill.read_all base g) (scalePower_pos ..).le).trans
  rw [← g.pick_mul, g.pick_self]
  apply g.pick_le <;> rw [← scalePower_add_apply] <;> exact scalePower_mono (by separate) i

namespace Exposed

variable [Calendar] [Cinema] {a j : ℕ} {r : Fork → Spot}
variable (h : Exposed i a j P r)
include h

omit [Separated p] in
theorem lit (hp : Positive i j) (b) : Exposure i a j (r b) := ⟨h.seen b, hp⟩

variable [Almanac] [Markers] [Snapshots i]

theorem regular [Valve i] (hp : Positive i j) :
    P.Jets (m + 2) (m + 1) m (high 949.01 i) (high 949.01 i)
      (fun b => (r b).reg i) (closedBall 0 (rc i)) :=
  render (fun x => VJet.evalL ((rc i)⁻¹ • x))
    (fun k _ hx => Valve.tend k (mem_closedBall_zero_iff.mp hx)) (h.lit hp _).k h.K

theorem filled [Valve i] (hp : Positive i j) (ha : 0 < a) :
    P.Jets (m + 2) (m + 1) m (high 949.01 i) (high 949.01 i)
      (fun b => singular i (r b).J) univ :=
  render (fun x => VJet.fillL (cash 1170 i)⁻¹ ((rc i)⁻¹ • x))
    (fun k x _ => Valve.fill k x) ((h.lit hp _).claim ha) h.J

/-! ### Biot–Savart -/

structure Source (i : ℕ) (q v : Flow) : Prop where
  cont : Continuous q
  supp : Function.support q ⊆ closedBall 0 (acr 1067 i)
  solves : v = biotSavart 0 q

variable [KernelTheory]

omit [Separated p] in
theorem source (g : Grade) :
    Source i (g.read P (fun b => (r b).q)) (g.read P (fun b => (r b).body)) := by
  refine g.read_rel P (Source i) ?_ ?_ ?_
  · intro _ _ _ _ u v
    have cp {q w} (s : Source i q w) : HasCompactSupport q :=
      .of_support_subset_isCompact (isCompact_closedBall ..) s.supp
    refine ⟨u.cont.sub v.cont, (Function.support_sub _ _).trans
      (union_subset u.supp v.supp), ?_⟩
    rw [u.solves, v.solves, biotSavart_sub u.cont v.cont (.inr ⟨cp u, cp v⟩)]
  · intro _ _ _ u
    exact ⟨continuous_const.smul u.cont,
      (Function.support_const_smul_subset ..).trans u.supp, by rw [u.solves, biotSavart_smul]⟩
  · intro b
    have s := Snapshots.store (h.seen b)
    exact ⟨s.smooth.continuous, s.support_ball, rfl⟩

variable [Funded i] [Purse i]

theorem body_fee (g : Grade) (x) :
    JetBoundAt (g.pick (m + 2) (m + 1) m) 1 (d x)
      (g.read P (fun b => (r b).body)) x (high 949.01 i / d x ^ 2) := by
  have s := h.source g
  have v := h.q.read g
  rw [g.pick_self] at v
  rw [s.solves]
  refine (decay_bs (by apply g.pick_le <;> decide) s.supp v).weaken ?_
  unfold d
  bank []

theorem body :
    P.Jets (m + 2) (m + 1) m (high 949.01 i) (high 949.01 i)
      (fun b => (r b).body) univ :=
  .of_read fun g => by
    rw [g.pick_self]
    intro x _
    exact ((h.body_fee g x).shrink (one_le_d _)).weaken
      (div_le_self (scalePower_pos ..).le (one_le_pow₀ (one_le_d _)))

theorem body_decay (l : Prong) (x) :
    ‖(r (.tip l)).body x - (r .base).body x‖ ≤ P.cost l * (high 949.01 i / d x ^ 2) := by
  change ‖chg l (fun b => (r b).body) x‖ ≤ _
  rw [← Grade.read_diff P, Pi.smul_apply, norm_smul_of_nonneg (P.cost_pos l).le]
  exact mul_le_mul_of_nonneg_left (h.body_fee (.diff l) x).norm_le (P.cost_pos l).le

end Exposed

/-! ### Placement and inner velocity -/

variable [Funded i]

theorem scope_rc : scope i ⊆ closedBall 0 (rc i) :=
  closedBall_subset_closedBall (by bank [])

omit [Funded i] in
theorem cabin_rc : cabin i ⊆ closedBall 0 (rc i) :=
  fun _ hx => mem_closedBall_zero_iff.mpr (room_rc hx)

namespace Exposed

variable [Calendar] [Almanac] [Cinema] [Markers] [Snapshots i]
variable {a j : ℕ} {r : Fork → Spot}
variable (h : Exposed i a j P r) (hp : Positive i j)
include h hp

variable [Valve i]

/- Singular placement: `arm.symm.pull` includes no boost; we
only need the estimates on `rc` after placement. -/
theorem sing :
    P.Jets (m + 2) (m + 1) m (high 949.03 i) (high 949.03 i)
      (fun b => (r b).sing i a) (closedBall 0 (rc i)) := by
  unfold Spot.sing arriving
  rcases a.eq_zero_or_pos with rfl | ha
  · simp only [ite_true]
    exact Sec.Jets.zero.weaken (by bank []) (by bank [])
  simp only [ite_eq_right ha.ne']
  exact ((h.filled hp ha).act h.arm.symm.pull (by decide)
    (fun _ hx => mem_closedBall_zero_iff.mp hx) .univ).weaken (by bank []) (by bank [])

variable [KernelTheory] [Purse i]

theorem blend :
    P.Jets (m + 2) (m + 1) m (high 949.03 i) (high 949.03 i)
      (fun b => (r b).reg i + (r b).body) (closedBall 0 (rc i)) :=
  ((h.regular hp).add (h.body.subset (subset_univ _))).weaken (by bank []) (by bank [])

theorem inner :
    P.Jets (m + 2) (m + 1) m (high 949.1 i) (high 949.1 i)
      (fun b => (r b).inner i a) (cabin i) :=
  (((h.blend hp).add (h.sing hp)).subset cabin_rc).weaken (by bank []) (by bank [])

/-! ### The signals on the scope and the two message bills

Signals in child coordinates in both directions, at the same
resolution. For inbound (`h` on parent), take the regular plus
body estimate through a boost and `arm.pull`.
-/

theorem outbound :
    P.Jets (m + 2) (m + 1) m (high 949.05 i) (high 949.05 i)
      (fun b => outSignal i a (r b)) (scope i) :=
  ((h.body.subset (subset_univ _)).add ((h.sing hp).subset scope_rc)).weaken
    (by bank []) (by bank [])

variable [Stamped i]

theorem inbound (ha : 0 < a) :
    P.Jets (m + 2) (m + 1) m (high 949.05 i) (high 949.05 i)
      (fun b => inSignal i (r b)) (scope i) := by
  have base : ‖(r .base).flash‖ ≤ high 949.01 i := by
    apply (norm_le_norm_sub_add _ (r .base).arm.u).trans
    bank [h.arm.u.bound .base, (h.lit hp .base).armed.flash]
  have b := (h.blend hp).sub (.const (x := fun b => (r b).flash) base h.flash)
  have map : ForksTo (fun b => (r b).arm.space) (scope i) (closedBall 0 (rc i)) :=
    .convex (convex_closedBall ..) fun b _ hx =>
      mem_closedBall_zero_iff.mpr ((h.lit hp b).probe_scope ha hx).1
  exact (b.act h.arm.pull (by decide) (fun _ hx => mem_closedBall_zero_iff.mp hx)
    map).weaken (by bank []) (by bank [])

variable [Photometers i] [HarmTheory]

theorem inward (ha : 0 < a) :
    P.Bill (high 949.1 i) (fun b => PhysicalCascade.inward i (inSignal i (r b))) :=
  (Photometers.inward.bill (fun b => (h.lit hp b).regularity.1.continuous)
    (h.inbound hp ha)).weaken (by bank [])

variable [ReadPrices i] [HarmFrame] [HarmShift]

omit [ReadPrices i] in
theorem outward :
    P.Bill (high 949.1 i) (fun b => PhysicalCascade.outward i (outSignal i a (r b))) :=
  (Photometers.outward.bill (fun b => (h.lit hp b).transmit.1)
    (h.outbound hp)).weaken (by bank [])

end Exposed

end

/-!
## II. Endpoint comparisons

Two kinds of small effects:

1. Harmonic tails. Read both apertures directly on the difference
   signal in child coordinates, for truncation with the gap factor.
2. Extremely weak leakage terms. Transport their *individual*
   smallness into a difference estimate using a bend bill. No such
   transport needed for point motion: we already have it controlled
   with the gap factor.

These meet in the incoming tail (curl correction).
-/

attribute [local trop_rule] radial_pos Recovery.length_pos

section

variable {f : Flow} {x y : R3} {r ε A : ℝ}

theorem interp_move (hr : 0 < r) (hr' : r ≤ 1)
    (hi : JetBoundOn 2 1 1 f (closedBall x (2 * r)) A)
    (lo : ∀ z ∈ closedBall x (2 * r), ‖f z‖ ≤ ε)
    (hy : ‖x - y‖ ≤ r) :
    ‖f x - f y‖ ≤ r⁻¹ * (512 ^ 2 * √(ε * A)) * ‖x - y‖ := by
  refine JetBoundOn.norm_sub_le_unit (σ := 1) ?_ le_rfl (convex_closedBall ..)
    (mem_closedBall_self hr.le) (by rwa [mem_closedBall', dist_eq_norm])
  intro z hz
  have sub : closedBall z r ⊆ closedBall x (2 * r) :=
    closedBall_subset_closedBall' (by rw [mem_closedBall] at hz; linarith only [hz])
  exact gradient_receipt hr hr' (hi.subset sub) (fun _ hw => lo _ (sub hw))

end

section

variable [Scale] [p : Params] [Calendar] [Cinema]
variable {i a j : ℕ} {σ : ℝ} {x y : R3} {s t : Spot}

namespace Bond

variable (h : Bond i a j σ s t)
include h

theorem seen : Seen i a j s ∧ Seen i a j t := by
  obtain ⟨_, _, _, rfl, rfl, e⟩ := h.extend ⟨le_rfl, h.le⟩
  exact ⟨e.seen _, e.seen _⟩

theorem lit (hp : Positive i j) : Exposure i a j s ∧ Exposure i a j t :=
  ⟨⟨h.seen.1, hp⟩, ⟨h.seen.2, hp⟩⟩

variable [Separated p] [Funded i]

theorem frame : FramePair i σ s.arm t.arm :=
  ⟨h.pos.le, h.le, h.arm_locks.weaken (by bank [h.pos])⟩

/-! ### Body and regular velocity prices -/

section
variable [Almanac] [Markers] [Snapshots i] [KernelTheory] [Purse i]

omit h in
theorem body_size (hs : Seen i a j s) (x) :
    JetBoundAt 3 1 (d x) s.body x (high 951 i / d x ^ 2) :=
  (((receipt (Snapshots.store hs)).weighted x).order (by decide)).weaken (by unfold d; bank [])

theorem body (hy : ‖x - y‖ ≤ σ / high 950.8 i * d x) :
    Price σ (s.body x) (t.body y) (high 951.16 i / d x ^ 2) := by
  refine ⟨h.pos.le, by bank [(body_size h.seen.1 x).norm_le], ?_⟩
  have move := radial_move (M := 2 * high 951 i / d x) (by decide) (by bank [])
    (fun z hz _ => (body_size h.seen.2 z).weaken (by bank [hz]))
    (show ‖x - y‖ ≤ d x / 2 by bank [hy, h.le])
  apply (norm_sub_le_norm_sub_add_norm_sub _ (t.body x) _).trans
  obtain ⟨P, _, g, rfl, rfl, e⟩ := h.extend ⟨le_rfl, h.le⟩
  bank [e.body_decay .fst x, move, hy, P.cost_pos .fst, g.fst]

omit [KernelTheory] [Purse i] in
theorem regular [Valve i] [Stamped i] (hp : Positive i j) (hx : x ∈ cabin i)
    (hz : ‖x - y‖ ≤ σ / high 950.8 i * d x) :
    Price σ (s.reg i x) (t.reg i y) (high 953 i) := by
  refine ⟨h.pos.le, by bank [((h.lit hp).1.reg (room_rc hx)).norm_le], ?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (t.reg i x) _).trans
  obtain ⟨P, _, g, rfl, rfl, e⟩ := h.extend ⟨le_rfl, h.le⟩
  have k := e.regular hp
  unfold d at hz
  have cy : y ∈ closedBall (0 : R3) (rc i) := by
    rw [mem_closedBall_zero_iff]
    rw [norm_sub_rev] at hz
    bank [hz, h.le, (show ‖x‖ ≤ acr 1068 i from hx), norm_le_norm_sub_add y x]
  have move := k.base.norm_sub_le_unit (by decide) (convex_closedBall ..)
    (cabin_rc hx) cy
  refine (add_le_add (k.diff .fst x (cabin_rc hx)).norm_le move).trans ?_
  bank [P.cost_pos .fst, g.fst, hz, room_rc hx]

end

/-! ### Leakage

Here an absolute tiny error can be made to carry the gap factor:
the bend bill lets us probe further out when the gap is too small
to pay from the absolute errors directly.
-/

theorem faint (f : Spot → R3)
    (abs : ∀ {z}, Seen i a j z → ‖f z‖ ≤ chilly 0.009 i)
    (bill : ∀ {P r}, Exposed i a j P r → P.Bill (high 950 i) (fun b => f (r b))) :
    Price σ (f s) (f t) (1 / high 965 i) := by
  refine ⟨h.pos.le, by bank [abs h.seen.1], ?_⟩
  rcases le_total (1 / high 970 i) σ with big | small
  · bank [big, abs h.seen.1, abs h.seen.2]
  obtain ⟨P, r, g, rfl, rfl, e⟩ := h.extend ⟨small, by bank []⟩
  have d := (bill e).defect
  unfold bend chg at d
  apply (norm_le_norm_sub_add _ (P.t • (f (r (.tip .snd)) - f (r .base)))).trans
  bank [d, g.t, g.d, P.t_pos, P.d_pos, h.pos, abs (e.seen (.tip .snd)), abs (e.seen .base)]

variable [Almanac] [Markers] [Snapshots i] [Stamped i]

theorem leak (ha : 0 < a)
    (hx : 0.009 ≤ E i (time i a j) x) (hy : ‖x - y‖ ≤ σ / high 950.8 i * d x) :
    Price σ (s.q x) (t.q y) (1 / high 963 i) := by
  have ht : time i a j ∈ pockets i := time_pockets ha.ne'
  have size : d x ≤ high 950 i := by
    unfold d
    bank [Stamped.e.small ht (le_trans (by norm_num) hx)]
  have same := h.faint (fun z => z.q x)
    (fun hz => Snapshots.tail hz ha (le_trans (by norm_num) hx))
    (fun e => (e.q.eval (mem_univ x)).weaken (by bank []))
  have tiny z (hz : z ∈ closedBall x (2 * (1 / high 950 i))) : ‖t.q z‖ ≤ chilly 0.009 i := by
    apply Snapshots.tail h.seen.2 ha
    rw [mem_closedBall', dist_eq_norm] at hz
    have b := Stamped.e.near ht ht (by rw [sub_self, abs_zero]; bank [])
      (hz.trans (by bank []))
    linarith only [hx, (abs_le.mp (b.trans Eyelet.pad_le)).2]
  have move := interp_move (by bank []) (by bank [])
    (((Snapshots.store h.seen.2).jet.order (by decide)).subset (subset_univ _)) tiny
    (y := y) (by bank [hy, size, h.le])
  refine ⟨h.pos.le, same.first.trans (by bank []), ?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (t.q x) _).trans
  bank [same.diff, move, hy, size, h.pos]

/-! ### Inward tail (these studies at positive steps only)

Take the difference with no re-alignment of the parent arms:
we can bill even then. For the curl this sends us probing the
pocket at moved points, within range of `leak`.

`in_same`: read the difference; truncation with leakage on the
scope. `in_price`: allow moving evaluation point using interpolation
on *single-history* tail estimates (with margin around cabin).
Also here: pay for the difference in boost correction (`lag`).
-/

variable (hp : Positive i j)
include hp

section Inbound

variable (ha : 0 < a)
include ha

omit [Stamped i] in
theorem lag :
    Price σ (lagBoost s) (lagBoost t) (1 / high 963 i) := by
  let b (z : Spot) := z.flash - z.arm.u
  have same := h.faint b
    (fun hz => (Snapshots.armed hz).flash.trans (by bank []))
    (fun e => (e.flash.sub e.arm.u.bill).weaken (by bank []))
  exact (h.frame.receive (u := fun _ => b s) (v := fun _ => b t)
    (x := 0) (y := 0) same).payTo (by bank [(h.lit hp).1.shrink ha])

theorem leakage (hx : x ∈ scope i) :
    ‖s.arm.vort s.q x - t.arm.vort t.q x‖ ≤ σ / high 962 i := by
  have hs := (h.lit hp).1
  have size : d x ≤ high 950 i := by
    unfold d
    bank [mem_closedBall_zero_iff.mp hx]
  have near : ‖s.arm.space x - t.arm.space x‖ ≤ σ / high 950.8 i * d (s.arm.space x) :=
    (h.frame.place_error x).trans
      (by bank [one_le_d (s.arm.space x), hs.shrink ha, size, h.pos])
  have leak := h.leak ha (hs.probe_scope ha hx).2 near
  exact (h.frame.receive_twice leak).diff.trans (by bank [h.pos, hs.shrink ha])

variable [KernelTheory] [Purse i] [Valve i] [HarmTheory] [Photometers i]

theorem in_same [ReadPrices i] (hx : ‖x‖ ≤ acr 1069 i) :
    ‖inTail i (inSignal i s) x - inTail i (inSignal i t) x‖ ≤ σ / high 961 i := by
  obtain ⟨hs, ht⟩ := h.lit hp
  obtain ⟨sm, sd, sc⟩ := hs.regularity
  obtain ⟨tm, td, tc⟩ := ht.regularity
  have ds := sm.differentiable (by decide)
  have dt := tm.differentiable (by decide)
  rw [← Pi.sub_apply, ← inTail_sub sm.continuous tm.continuous]
  refine ReadPrices.ball h.pos (sm.sub tm) ?_ ?_ ?_ hx
  · funext y; rw [coordDivergence_op.sub_pi (ds y) (dt y), sd, td, sub_self]; rfl
  · obtain ⟨P, _, g, rfl, rfl, e⟩ := h.extend ⟨le_rfl, h.le⟩
    exact fun y hy => ((e.inbound hp ha).diff .fst y hy).norm_le.trans
      (by bank [P.cost_pos .fst, g.fst])
  · intro y hy
    rw [curl_op.sub_pi (ds y) (dt y), sc, tc]
    exact h.leakage hp ha hy

omit [HarmTheory] in
theorem in_coarse :
    JetBoundOn 2 1 1 (inTail i (inSignal i t)) (scope i) (high 951 i) := by
  have raw : JetBoundOn 2 1 1 (inSignal i t) (scope i) (high 949.05 i) := by
    obtain ⟨_, _, _, rfl, rfl, e⟩ := h.extend ⟨le_rfl, h.le⟩
    exact (e.inbound hp ha).base.order (by decide)
  have read := Photometers.inward.bound (fun z hz => (raw z hz).norm_le)
  intro z hz
  have hr := mem_closedBall_zero_iff.mp (scope_rc hz)
  exact (((Valve.tend _ hr).order (by decide)).sub (raw z hz)).weaken (by bank [read])

theorem in_price [ReadPrices i] (hx : x ∈ cabin i)
    (hy : ‖x - y‖ ≤ σ / high 950.8 i * d x) :
    Price σ (inTail i (inSignal i s) x) (inTail i (inSignal i t) y) (1 / high 959 i) := by
  obtain ⟨hs, ht⟩ := h.lit hp
  change ‖x‖ ≤ acr 1068 i at hx
  have hx' : ‖x‖ ≤ acr 1069 i := by bank [hx]
  have near z (hz : z ∈ closedBall x (2 * 1)) : ‖z‖ ≤ acr 1069 i := by
    rw [mem_closedBall, dist_eq_norm] at hz
    bank [hz, hx, norm_le_norm_sub_add z x]
  unfold d at hy
  have sub : closedBall x (2 * 1) ⊆ scope i :=
    fun z hz => mem_closedBall_zero_iff.mpr ((near z hz).trans (by bank []))
  have move := interp_move one_pos le_rfl ((h.in_coarse hp ha).subset sub)
    (fun z hz => ht.receive ha (near z hz)) (y := y) (by bank [hy, hx, h.le])
  refine ⟨h.pos.le, by bank [hs.receive ha hx'], ?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (inTail i (inSignal i t) x) _).trans
  bank [h.in_same hp ha hx', move, hy, hx, h.pos]

end Inbound

/-! ### Outward tail

Truncation of difference with decay allowance from shell.
Point motion cost from harmonic interior estimate on a ball
of radius comparable to distance to origin (we will be strictly
beyond the reading radius).

Here `s`, `t` are on the child side. Going back to the parent
(`equip`, below) means supplying child-coordinate displacement
by arm comparison and paying for two different frame transformations.
-/

variable [KernelTheory] [Purse i] [Valve i] [HarmTheory] [ReadPrices i] [HarmFrame] [HarmShift]

theorem out_same [Photometers i] (hx : acr 1170 i ≤ ‖x‖) :
    ‖outTail i (outSignal i a s) x - outTail i (outSignal i a t) x‖ ≤
      σ / high 961 i / d x := by
  obtain ⟨hs, ht⟩ := h.lit hp
  obtain ⟨sc, sd⟩ := hs.transmit
  obtain ⟨tc, td⟩ := ht.transmit
  rw [← Pi.sub_apply, ← outTail_sub sc tc]
  refine ReadPrices.shell h.pos ?_ ?_ hx
  · exact ⟨fun z hz => (sd.pot z hz).sub (td.pot z hz), sd.decay.sub td.decay⟩
  · obtain ⟨P, _, g, rfl, rfl, e⟩ := h.extend ⟨le_rfl, h.le⟩
    exact fun z hz => ((e.outbound hp).diff .fst z hz).norm_le.trans
      (by bank [P.cost_pos .fst, g.fst])

omit h hp in
theorem out_gradient (hs : Exposure i a j s) (hx : 8 * acr 1170 i ≤ ‖x‖) :
    JetBoundOn 1 1 (d x / 4 / harmC) (outTail i (outSignal i a s))
      (closedBall x (d x / 4)) (2 * (2 / high 961 i / d x)) := by
  have rad z (hz : z ∈ ball x (d x / 2)) : d x / 2 ≤ d z := by
    rw [mem_ball', dist_eq_norm] at hz
    exact (radial_near hz.le).1
  have far z (hz : z ∈ ball x (d x / 2)) : acr 1170 i < ‖z‖ := by
    have := rad z hz
    unfold d at this
    bank [this, hx]
  refine IsHarmonicOn.interior_ball (r := d x / 2) ?_ ?_ (by bank []) (by bank []) 1
  · intro z hz
    have hz' : acr 1068 i < ‖z‖ := by bank [far z hz]
    exact ((singular_pot _ (far z hz)).sub (hs.transmit.2.pot z hz')).harm
  · intro z hz
    apply (hs.emit (far z hz).le).trans
    change 1 / high 961 i / d z ≤ _
    bank [rad z hz]

theorem out_price [Photometers i] (hc : harmC ≤ cash 67 i)
    (hx : 8 * acr 1170 i ≤ ‖x‖) (hy : ‖x - y‖ ≤ σ / high 950.7 i * d x) :
    Price σ (outTail i (outSignal i a s) x) (outTail i (outSignal i a t) y)
      (1 / high 959 i / d x) := by
  obtain ⟨hs, ht⟩ := h.lit hp
  have hx' : acr 1170 i ≤ ‖x‖ := by bank [hx]
  have hy' : y ∈ closedBall x (d x / 4) := by
    rw [mem_closedBall', dist_eq_norm]
    bank [hy, h.le]
  have move := (out_gradient ht hx).norm_sub_le (by bank [harmC_pos]) le_rfl
    (convex_closedBall ..) (mem_closedBall_self (by bank [])) hy'
  refine ⟨h.pos.le, (hs.emit hx').trans (by unfold d; bank []), ?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (outTail i (outSignal i a t) x) _).trans
  bank [h.out_same hp hx', move, hy, h.pos, hc, harmC_pos]

end Bond

/-! ### The receipts at both ends of the edge -/

variable [Almanac] [Markers] [Separated p] [Funded i] [Snapshots i] [Stamped i]
variable [KernelTheory] [Purse i] [Valve i] [HarmTheory] [ReadPrices i] [HarmFrame] [HarmShift]

theorem equip [Photometers i] (hc : harmC ≤ cash 67 i) : Equipped i where
  inward hp ha e := e.inward hp ha
  outward hp e := e.outward hp
  inner hp e := e.inner hp
  body_diff h _ _ hy := h.body hy
  leak h ha _ _ hx hy := h.leak ha hx hy
  reg_diff hp h _ _ hx hz := h.regular hp hx hz
  incoming_diff := by
    intro a j σ s t u v hp h lu lv x y hx hy
    simp only [incoming, Pi.sub_apply]
    rw [receipt_in lu hp, receipt_in lv hp]
    have ha := Nat.succ_pos a
    exact ((h.in_price hp ha hx hy).sub (h.lag hp ha)).payTo (by bank [])
  outgoing_diff := by
    intro a j σ s t u v hp h k lu lv x y hx hy
    simp only [outgoing, Pi.sub_apply]
    rw [receipt_out lu hp, receipt_out lv hp]
    have f := h.frame
    have hs := (h.lit hp).1
    have ha := Nat.succ_pos a
    obtain ⟨far, ratio⟩ := hs.distal ha hx
    have d_le : d x ≤ 8 * d (s.arm.symm.space x) := by unfold d; bank [ratio]
    refine (f.send (k.out_price hp hc far ?_)).payTo (by bank [d_le, hs.inv ha])
    rw [← dist_eq_norm]
    apply (f.from_epoch ..).trans
    rw [dist_eq_norm]
    bank [hy, h.pos, d_le, hs.inv ha]

end

public theorem license [HarmTheory] [HarmFrame] [HarmShift] [KernelTheory] :
    WStep (Classic Recorded) (: Licensed) := by
  filter_upwards [eventually_isSeparated] with p _
  intros
  constructor
  filter_upwards [eventually_funded, Classic.good, Recorded.good, valves, purse, read_prices,
    photometers, holds_le_scalePower (p.S_pos 67) harmC] with i _ _ _ _ _ _ _ hc
  exact equip hc

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Echo

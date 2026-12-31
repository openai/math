module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Course.Hours
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCenter

/-!
# Transition estimates to and from tape coordinates

For EOpt. Under the clearance and timing hypotheses (`Hours`),
consider a tape point (`Across`). Its coordinates are
(label, two transverse, tick); don't confuse with the optical
coordinates we ultimately want to build.

At a tape box point, pass to outer coordinates by the following
two-step map, also with maps the other way:

```
       stick            frame
  x  ---------> z  ----------------> q
 tape         natural              outer
```

* For regular placements use the (centered) master coordinates as
  natural coordinates.
* For tail placements use comoving coordinates anchored at the lens,
  with centered timestamp (and unsmoothed chart).

Here we develop the estimates through arbitrary order. For the return trip,
even points off the strict tape can be used; we give a neighborhood.
Throughout, we use `light` as the common derivative cap. In the tail we
also need the smallness to high order of a specific angular error
(see `Across.angular` and `Across.window`).

The axis curves and clock reset come next (`AxisReplay`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Course

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance EvRW Price VDom

open Set Function Filter
open Ep Wedge Cyl Kit Ribbon
open scoped Topology Accelerate

open Course.Tail

variable [Epoch] {R : Region} {j : Task}
  {b : ℋ (Ticket R j)} {t : ℋ ℝ} {x : ℋ (X 4)}

/-! ## Factoring the transition -/

namespace Ticket
variable [Cur] (b : Ticket R j)

/-- Tape to natural coordinates. -/
def stick :=
  if j.tail then b.rail.deep R.loom b.tape else b.tape.emb

/-- Reverse of sticking. -/
def peel :=
  if j.tail then b.rail.deepBack R.loom b.tape else b.tape.back

/-- Natural to outer coordinates (think frame of reference). -/
def frame (z : X 4) :=
  if j.tail then switch .raw .nice b.i.t b.a (z + b.c.offset)
  else readMaster R (z + b.c.offset)

/-- Reverse frame. -/
def localize (q : X 4) :=
  (if j.tail then switch .nice .raw b.a b.i.t q else R.master q) - b.c.offset

lemma offset_zero : b.c.offset 0 = b.i.t := by cases R <;> rfl

lemma offset_space : b.c.offset.tail = 0 := by
  simp [Case.offset]

end Ticket

section
variable [Season] (h : Hour b t)
include h

lemma Hour.factor : Ev (b.event = b.frame ∘ b.stick) := by
  cases e : j.tail
  · unfold Ticket.frame
    simp only [event_regular e, Ticket.world_eq, Ticket.stick,
      e, reduceCtorEq, ite_false]
    exact .all rfl
  obtain rfl := h.interior e
  evt [redo .raw (a := b.i.t)] with back
  funext x
  simp only [Ticket.event, Ticket.frame, Ticket.stick, Rail.deep, comp_apply,
    withdraw, e, ite_true, switch, ← Rail.unmap_center]
  exact congrArg _ (back (b.world x)).symm

lemma Hour.factor_read : Ev (b.read = b.peel ∘ b.localize) := by
  unfold Ticket.read Region.decode
  simp only [← Region.path_case]
  cases e : j.tail
  · unfold Ticket.localize
    simp only [Ticket.peel, place_regular e, e, reduceCtorEq, ite_false]
    exact .all rfl
  obtain rfl := h.interior e
  evt [redo .raw (a := b.i.t)] with back
  funext x
  simp only [Ticket.peel, Ticket.localize, Rail.deepBack, place_deep e,
    e, ite_true, switch, comp_apply]
  congr 1
  symm
  rw [eq_sub_iff_add_eq, ← Rail.map_center, sub_add_cancel]
  exact back (send .nice b.a x)

end

/-! ## Estimate conventions

Some estimates run at two levels:
the ordinary gauge to first order, and K gauge to arbitrary order.
-/

inductive Level (R : Region) : Gauge → ℕ∞ → (ℋ ℝ) → Prop where
  | low : Level R ordinary 1 1
  | high : Level R K.g ⊤ (light R)

variable {G : Gauge} {k : ℕ∞} {L : ℋ ℝ}

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A drift with uniform derivative cap, whose first derivative is bounded
even without a cap charge (for positive smoothness order, `1 ≤ k`). -/
abbrev Coasts (G : Gauge) (k : ℕ∞) (L : ℋ ℝ) (f : ℋ (E → F)) (z : ℋ E) :=
  G.Drift k f z (fun _ => L) L⁻¹

variable [Season] {f : ℋ (E → F)} {z : ℋ E}

lemma Level.one (l : Level R G k @L) : G.Dom (1 : ℋ ℝ) L := by
  cases l
  · exact .refl
  · dominance only [light_one R]

lemma Level.coasts (l : Level R G k @L) (h : ordinary.Drift ⊤ f z 1 1) :
    Coasts G k L f z :=
  (h.lower le_top).of_ordinary.raise_unit l.one

lemma Level.sym (l : Level R G k @L) {m : ℋ ℝ} (h : ordinary.Sym ⊤ f z 1 m) :
    G.Sym k f z (fun _ => L) m :=
  (h.lower le_top).of_ordinary.cost (fun _ => l.one)

lemma Level.vanish (l : Level R G k @L) {m : ℋ ℝ} (h : Evap ⊤ f z) (p : ¬ K.Negl m) :
    G.Sym k f z (fun _ => L) m :=
  l.sym (h.ord p)

omit [Epoch] [Season] in
lemma Coasts.bounded (h : Coasts G k L f z) (one : G.Dom (1 : ℋ ℝ) L) (b : G.Dom (f z) 1) :
    G.Sym k f z (fun _ => L) 1 :=
  (h.mono (by dominance only [one])).sym b

end

lemma reed_paid [Season] (R : Region) : K.g.Dom R.reed.R (light R) :=
  .of_le ((light_sep R).mono fun h => by price only [h.1, h.2.1, h.2.2])

/-! ## Sticking the tape -/

namespace Across
variable [Season] (h : Across b t x)
include h

/-- Deep inside the early band; access to the moving-plane description. -/
lemma snow (e : j.tail = true) :
    R.reed.Tail b.rail (fun _ => b.seed) (fun _ => b.tape) x :=
  h.tape.product.drawn.tail h.here (h.tail e)

lemma patch :
    R.reed.Patch b.rail (fun _ => b.stick) (fun _ => b.peel) x := by
  cases e : j.tail
  · simp only [Ticket.stick, Ticket.peel, e, reduceCtorEq, ite_false]
    exact h.tape.product.drawn.patch h.here (h.warm e)
  · simp only [Ticket.stick, Ticket.peel, e, ite_true]
    exact (h.snow e).patch

omit h in
lemma press {f : ℋ (X 4 → X 4)} (s : R.reed.Stamp b.rail (fun _ => f) x t) :
    Coasts K.g ⊤ (light R) f x :=
  s.high.onFiber.raise_iso (reed_paid R)

lemma stick_high : Coasts K.g ⊤ (light R) b.stick x :=
  press h.patch.fw

end Across

/-! ## Sticking in tail: the little moving plane -/

namespace Ticket
variable [Cur] (b : Ticket R j)

/-- Phase in that description (depends only on label and tick). -/
def moved (x : X 4) :=
  (b.rail.launch R.loom).Z (x 3) (b.seed.label (x 0))

end Ticket

/-- Small positive gain exponent, e.g. for longitudinal errors. -/
def slip := 0.1 * rates.α 0

lemma slip_pos [Season] : 0 < slip :=
  mul_pos (by norm_num) ((by norm_num : (0 : ℝ) ≤ _).trans_lt (Season.good.α_range 0).1)

section
variable [Season]

namespace Across
variable (h : Across b t x) (e : j.tail = true)
include h e

lemma plane :
    Ev (∀ᶠ z in 𝓝 x, b.stick z = X.cons (z 3) (Ep.plane (b.moved z) (xx z))) := by
  simp only [Ticket.stick, e, ite_true]
  evt [(h.snow e).map] with p
  have v := (continuousAt_const.prodMk continuousAt_id).eventually p
  exact v.mono fun _ g => g.1

/-- Import a gain from the tape estimates, changing to the depth
we use in the outer chart. -/
lemma gain {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} {a c : ℝ}
    (l : Level R G k @L)
    (hc : 0 < c) (ha : c ≤ a)
    (g : R.reed.Gain b.rail x (fun _ => f) (b.s.d (x 3) ^ a)) :
    G.Sym k f x (fun _ => L) (b.d t ^ c) := by
  have m : G.Sym k f x (fun _ => L) (b.s.d (x 3) ^ a) := by
    cases l
    · exact g.slope
    · exact g.high.onFiber.cost (fun _ => reed_paid R)
  have p : Ev (0 < b.s.d (x 3)) := by
    simp only [Ticket.depth_eq]
    exact .all (depth_pos ..)
  exact m.mono (.of_ordinary
    (by dominance only [hc, ha, p, Ev.all (b.dpos t), (h.deep_depth e).1, h.bounded]))

lemma longitudinal_move :
    ordinary.Sym 1 (fun z => b.moved z - b.seed.label (z 0)) x 1
      (b.d t ^ slip) := by
  refine h.gain e .low slip_pos le_rfl ?_
  have he : ∀ [Cur], 0.1 * b.s.α 0 = slip := by
    intro; rw [Ticket.span]; rfl
  simp only [← he]
  exact (h.snow e).correction

lemma angular_move (l : Level R G k @L) :
    G.Sym k (fun z => X.tail (b.moved z).1 - b.seed.y) x (fun _ => L)
      (b.d t ^ (0.67 : ℝ)) := by
  have m : G.Sym k (fun z => X.tail (b.moved z - b.seed.label (z 0)).1) x
      (fun _ => L) (b.d t ^ (0.67 : ℝ)) :=
    h.gain e l (by norm_num) (by norm_num : (0.67 : ℝ) ≤ 0.7) (h.snow e).transverse
  simpa only [Prod.fst_sub, Seed.label, X.tail_sub, X.tail_cons] using! m

lemma builds : R.reed.Builds b.i b.rail (fun _ => b.seed) := by
  obtain rfl := h.interior e
  exact ⟨h.ok, Or.inl ⟨rfl, h.tape.inner rfl⟩, h.tape.loaded⟩

lemma deep_low :
    ordinary.Sym 1 (fun z => X.tail (b.stick z)) x 1 1 := by
  simp only [Ticket.stick, e, ite_true]
  exact (Season.ribbon.2 (h.builds e)).1 h.here (h.tail e)

omit e in
lemma stick_low :
    ordinary.Drift 1 b.stick x 1 1 := by
  cases e : j.tail
  · simp only [Ticket.stick, e, reduceCtorEq, ite_false]
    exact h.tape.product.drawn.slope h.here
  · refine .pi (fun i => ?_)
    cases i using Fin.cases with
    | zero =>
      refine (Gauge.Drift.id.apply 3).congr ?_
      exact (h.plane e).mono fun g => g.mono fun z hz => by dsimp only; rw [hz]; rfl
    | succ i => exact ((h.deep_low e).apply i).drift

omit e in
lemma stick_coasts (l : Level R G k @L) :
    Coasts G k L b.stick x := by
  cases l
  · simpa only [Coasts, inv_one] using! h.stick_low
  · exact h.stick_high

end Across
end

/-! ## The frame change -/

lemma Hour.safe_depth (h : Hour b t) (e : j.tail = true) {a s : ℋ ℝ}
    (near : ordinary.Dom (a - b.a) 1) (time : Fleck s t) :
    ordinary.Dom (depth rates a s) 1 ∧ K.Modt (depth rates a s)⁻¹ := by
  have d := h.bounded
  have m := h.moderate
  simp only [Ticket.deep e] at d m
  have c := depth_equiv (a := a) (a' := b.a) (u := s) (t := t)
    (by vdom [time.cv.dom, near])
  exact ⟨c.1.trans d, by dominance only [c.2, m, Ev.all (depth_pos rates b.a t)]⟩

lemma Hour.anchor_near (h : Hour b t) (e : j.tail = true) :
    ordinary.Dom (b.i.t - b.a) 1 := by vdom [(h.deep e).2.anchor]

lemma Ticket.frame_time (e : j.tail = true) [Cur] (b : Ticket R j) (z : X 4) :
    b.frame z 0 = (z + b.c.offset) 0 := by
  rw [Ticket.frame, ite_eq_left e, switch_time]

namespace Across
variable [Season] (h : Across b t x)
include h

lemma frame_time (e : j.tail = true) :
    Fleck ((b.stick x + b.c.offset) 0) t := by
  have a : Ev (b.stick x 0 = x 3) :=
    (h.plane e).mono fun p => by rw [p.self_of_nhds]; rfl
  simp only [Pi.add_apply, Ticket.offset_zero]
  exact h.close.dom (by vdom [a, h.stamp e])

lemma frame_point (e : j.tail = true) :
    Point b.i.t (b.stick x + b.c.offset) ∧
      K.Modt (depth rates b.a ((b.stick x + b.c.offset) 0))⁻¹ := by
  have s := h.frame_time e
  refine ⟨⟨(h.safe_depth e (h.anchor_near e) s).1, ?_⟩, (h.safe_depth e (by vdom) s).2⟩
  simp only [X.tail_add, Ticket.offset_space, add_zero]
  exact (h.deep_low e).val

lemma frame_belt (e : j.tail = false) :
    Belt R (b.stick x + b.c.offset) := by
  simp only [Ticket.stick, e, reduceCtorEq, ite_false]
  exact h.belt

lemma frame_drift :
    ordinary.Drift ⊤ b.frame (b.stick x) 1 1 := by
  have plus : ordinary.Drift ⊤ (fun z => z + b.c.offset) (b.stick x) 1 1 :=
    Gauge.Drift.id.add (.const _)
  unfold Ticket.frame
  cases e : j.tail
  · simp only [reduceCtorEq, ite_false]
    exact (h.frame_belt e).read_drift.comp
      (f := fun z => z + b.c.offset) plus.fits_one
  · obtain ⟨p, m⟩ := h.frame_point e
    simp only [ite_true]
    exact (switch_drift _ _ p m (h.checked.ratio e).1).1.comp
      (f := fun z => z + b.c.offset) plus.fits_one

/-- Complete the isotropic derivative bounds on the outward trip. -/
lemma coasts (l : Level R G k @L) : Coasts G k L b.event x := by
  evrw [h.factor]
  exact (l.coasts h.frame_drift).comp (h.stick_coasts l).fits_inv

lemma low : ordinary.Drift 1 b.event x 1 1 := by
  simpa only [Coasts, inv_one] using! h.coasts .low

lemma space : ordinary.Dom (b.event x).tail 1 := by
  cases e : j.tail
  · simp only [event_regular e]
    exact h.spatial
  · evrw [h.factor]
    obtain ⟨p, m⟩ := h.frame_point e
    simp only [comp_apply, Ticket.frame, e, ite_true]
    exact (switch_drift _ _ p m (h.checked.ratio e).1).2

variable {q : ℋ (X 4)}

lemma point (e : j.tail = true) (hq : Fleck q (b.event x)) :
    Point b.a q ∧ K.Modt (depth rates b.i.t (q 0))⁻¹ := by
  have f : Fleck (q 0) t := (hq.coord 0).trans (by
    evrw [h.factor]
    simpa only [comp_apply, Ticket.frame_time, e] using h.frame_time e)
  exact ⟨⟨(h.safe_depth e (by vdom) f).1, hq.tail.bounded h.space⟩,
    (h.safe_depth e (h.anchor_near e) f).2⟩

lemma outer_belt (e : j.tail = false) (hq : Fleck q (b.event x)) : Belt R q := by
  simp only [event_regular e] at hq
  exact h.world_belt.fleck hq

lemma localize_drift (hq : Fleck q (b.event x)) :
    ordinary.Drift ⊤ b.localize q 1 1 := by
  unfold Ticket.localize
  cases e : j.tail
  · simp only [reduceCtorEq, ite_false]
    exact (h.outer_belt e hq).master_drift.sub (.const _)
  · obtain ⟨p, m⟩ := h.point e hq
    simp only [ite_true]
    have d : ordinary.Dom (depth rates b.a b.i.t) 1 := by
      have w : ordinary.Dom b.D⁻¹ 1 := by dominance only [(h.checked.ratio e).2]
      simpa only [Ticket.D, depth_inv] using w
    exact (switch_drift _ _ p m d).1.sub (.const _)

lemma localized : Ev (b.localize (b.event x) = b.stick x) := by
  evrw [h.factor]
  cases e : j.tail
  · evt [(h.frame_belt e).recall] with p
    simp only [comp_apply, Ticket.localize, Ticket.frame, e, reduceCtorEq, ite_false]
    exact sub_eq_iff_eq_add.mpr p
  · evt [redo .nice (a := b.a), undo .raw (a := b.i.t)] with f g
    simp only [comp_apply, Ticket.localize, Ticket.frame, e, ite_true,
      switch, f _, g _, add_sub_cancel_right]

lemma redo_frame (hq : Fleck q (b.event x)) :
    Ev (∀ᶠ z in 𝓝 q, b.frame (b.localize z) = z) := by
  cases e : j.tail
  · simp only [Ticket.frame, Ticket.localize, e, reduceCtorEq, ite_false, sub_add_cancel]
    exact (h.outer_belt e hq).forget
  · simp only [Ticket.frame, Ticket.localize, e, ite_true, sub_add_cancel]
    evt [redo .raw (a := b.i.t), undo .nice (a := b.a)] with f g
    exact .of_forall fun _ => by simp only [switch, comp_apply, f _, g _]

lemma local_lip (hq : Fleck q (b.event x)) :
    ordinary.Dom (b.localize q - b.stick x) ‖q - b.event x‖ := by
  evrw [← h.localized]
  exact secant le_top fun _ hz => h.localize_drift (hq.symm.seg hz)

end Across

/-! ## The aperture: transition back, even off the sheet -/

/-- In the aperture: q within `radius` price of the image point.
Here we can retrace our steps: see especially `Edge.read_step`,
`read_high` and `right`. -/
structure Edge (b : ℋ (Ticket R j)) (t : ℋ ℝ) (x q : ℋ (X 4)) : Prop extends Across b t x where
  step : K.g.Dom (q - b.event x) (radius R)

lemma Across.center (h : Across b t x) : Edge b t x (b.event x) :=
  ⟨h, by vdom⟩

namespace Edge
open scoped VPrice
variable [Season] {q : ℋ (X 4)} (h : Edge b t x q)
include h

lemma fleck : Fleck q (b.event x) :=
  (radius_fleck R).dom (by vdom [h.step])

lemma lip : K.g.Dom (b.localize q - b.stick x) ‖q - b.event x‖ :=
  (h.local_lip h.fleck).of_ordinary

lemma room :
    Ev (dist (b.localize q) (b.stick x) ≤ b.s.width ^ 2) := by
  simp only [dist_eq_norm_sub]
  dominance only [h.lip, h.step, aperture b]

lemma peel :
    R.reed.Stamp b.rail (fun _ => b.peel) (b.localize q) (x 3) :=
  (h.patch.right _ h.room).1

lemma read_step :
    K.g.Dom (b.read q - x) ‖q - b.event x‖ := by
  evrw [h.factor_read]
  exact (h.patch.right _ h.room).2.2.trans (by dominance only [h.lip])

lemma read_high :
    Coasts K.g ⊤ (light R) b.read q := by
  evrw [h.factor_read]
  exact (Across.press h.peel).comp
    (Level.high.coasts (h.localize_drift h.fleck)).fits_inv

lemma read_sym :
    K.g.Sym ⊤ b.read q (fun _ => light R) 1 := by
  refine h.read_high.bounded Level.high.one ?_
  evrw [h.factor_read]
  exact h.peel.low.val

lemma jac_high :
    K.g.Sym ⊤ (jac b.read) q (fun _ => light R) 1 :=
  (h.read_high.along_jac_iso le_top).mono (by dominance only)

lemma right :
    Ev (∀ᶠ z in 𝓝 q, b.event (b.read z) = z) := by
  evrw [h.factor, h.factor_read]
  evt [(h.patch.right _ h.room).2.1, h.redo_frame h.fleck,
    (h.localize_drift h.fleck).uc.continuous] with p f g
  filter_upwards [(continuousAt_const.prodMk g).eventually p, f] with z e w
  exact (congrArg b.frame e).trans w

lemma tape_near : Fleck (b.read q) x :=
  h.fleck.dom h.read_step

lemma on_tape (focused : Ev (|x 0| ≤ 7.2 * shutter ∧ ‖xx x‖ ≤ 0.95 * b.s.width)) :
    Across b t (b.read q) := by
  have tick := h.shift (h.tape_near.coord 3)
  have small : Ev (‖b.read q - x‖ ≤ 0.05 * b.s.width) := by
    have w : ordinary.Dom b.s.width 1 := (Ticket.narrow b).bounded (by dominance only)
    have s : Ev (0 < b.s.width) := (width_shutter b).mono fun a => a.1
    dominance only [h.read_step, h.step, aperture b, w, s, show (0 : ℝ) < 0.05 by norm_num]
  refine ⟨tick, ?_⟩
  unfold On
  evt [small, focused, tick.inside, width_shutter b] with s p i w
  refine ⟨⟨?_, ?_⟩, i.1.le, i.2.le⟩
  · change |b.read q 0| ≤ 8 * b.s.r
    rw [Ticket.shutter_eq]
    vprice only [s, p.1, w.2]
  · change ‖xx (b.read q)‖ ≤ b.s.width
    have d : ‖xx (b.read q) - xx x‖ ≤ ‖b.read q - x‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
        norm_le_pi_norm (b.read q - x) (tx j)
    vprice only [s, p.2, d]

end Edge

lemma Across.read_negl [Season] (h : Across b t x) {q : ℋ (X 4)}
    (n : K.Negl (q - b.event x)) :
    K.Negl (b.read q - x) ∧ K.Negl (jac b.read q - jac b.read (b.event x)) := by
  have g : Edge b t x q :=
    ⟨h, by dominance only [n, radius_pos R, radius_mod R]⟩
  refine ⟨by dominance only [n, g.read_step], ?_⟩
  have seg (z : ℋ (X 4)) (hz : Ev (z ∈ segment ℝ (b.event x) q)) :
      Edge b t x z :=
    ⟨h, h.center.step.on_segment g.step hz⟩
  have d := secant_scaled le_top fun z hz => (seg z hz).jac_high.drift
  dominance only [d, n, light_moderate R]

/-! ## Anisotropic conclusion

Up to negligible errors the tail frame change is a dilation.
This preserves the good transverse errors from the moving-plane
construction. So at the event map the angular transition is
diagonal to high order with controlled small errors. We also
invert this relation on a focused aperture.
-/

namespace Ticket
variable [Cur] (b : Ticket R j)

def dilation : X 3 :=
  fun i => b.D ^ wt rates i

lemma dilation_pos (i) : 0 < b.dilation i :=
  Real.rpow_pos_of_pos (depth_pos ..) _

lemma dilation_zero : b.dilation 0 = b.D := by simp [dilation]

abbrev y := Clearance.label b.a b.i

/-- Angular position error from the model (diagonal affine in transverse input). -/
def transverse (x : X 4) :=
  (b.event x).tail.tail - b.y - b.dilation.tail * xx x

end Ticket

lemma Hour.weight (h : Hour b t) (c : ℝ) :
    ¬ K.Negl (b.d t ^ c) := by
  dominance only [h.moderate, h.bounded, Ev.all (b.dpos t)]

lemma Hour.dilation (h : Hour b t) (e : j.tail = true) :
    ordinary.Dom b.dilation 1 ∧ ordinary.Dom (fun i => (b.dilation i)⁻¹) 1 := by
  unfold Ticket.dilation
  constructor <;> refine .pi fun i => ?_ <;>
    dominance only [h.checked.ratio e, Ev.all (show 0 < b.D from depth_pos ..)]

namespace Across
variable [Season] (h : Across b t x) (e : j.tail = true)
include h e

lemma dilated (l : Level R G k @L) (c : ℝ) :
    G.Sym k (fun z => (b.event z).tail - b.dilation * (b.stick z).tail) x (fun _ => L)
      (b.d t ^ c) := by
  obtain ⟨p, d⟩ := h.frame_point e
  have f : Coasts G k L (fun z => b.stick z + b.c.offset) x :=
    (h.stick_coasts l).add (.const _)
  have g := l.vanish (switch_evap .raw .nice p d) (h.weight c)
  refine ((g.comp (f := fun z => b.stick z + b.c.offset) f.fits_inv).clm (X.tailL 3)).congr ?_
  evrw [h.factor]
  exact .all (.of_forall fun z => by
    simp only [Ticket.frame, comp_apply, e, ite_true, X.tailL_apply, Pi.sub_apply,
      X.tail_sub, dilate, X.tail_cons, X.tail_add, Ticket.offset_space, add_zero]
    rfl)

/-- Good transverse error survives, using the plane. -/
lemma angular (l : Level R G k @L) :
    G.Sym k b.transverse x (fun _ => L) (b.d t ^ (0.67 : ℝ)) := by
  have d : G.Dom b.dilation.tail 1 :=
    (h.dilation e).1.tail.of_ordinary
  have m := (Gauge.Sym.const d).mul (h.angular_move e l)
  simp only [one_mul] at m
  refine (((h.dilated e l 0.67).clm (X.tailL 2)).add m).congr ?_
  evt [h.plane e] with p
  filter_upwards [p] with z hz
  have mul (u v : X 3) : (u * v).tail = u.tail * v.tail := rfl
  simp only [Ticket.transverse, hz, Ep.plane, X.tail_cons, X.tailL_apply,
    X.tail_sub, mul, X.tail_add]
  change _ - b.dilation.tail * b.seed.y - _ = _
  rw [mul_add, mul_sub]
  abel

end Across

/-- Through an aperture, reading transverse coordinates: diagonal
to high accuracy (positive decay gain; only nontrivial in the tail).
For `Pass` use. -/
lemma Across.window [Season] (h : Across b t x)
    (focused : Ev (|x 0| ≤ 7.2 * shutter ∧ ‖xx x‖ ≤ 0.95 * b.s.width)) :
    ∃ diag : ℋ (X 2), K.g.Dom diag 1 ∧
      ∀ q : ℋ (X 4), Edge b t x q →
      K.g.Drift ⊤ (fun z => xx (b.read z) - diag * z.tail.tail) q
        (fun _ => light R) (b.d t ^ (0.6 : ℝ)) := by
  cases e : j.tail
  · refine ⟨0, by dominance only, fun q g => ?_⟩
    simp only [zero_mul, sub_zero, Ticket.regular e, Pi.one_apply, Real.one_rpow]
    exact .pi fun i => g.read_sym.drift.apply (tx i)

  let diag : ℋ (X 2) := fun i => (b.dilation.tail i)⁻¹
  have bound : K.g.Dom diag 1 :=
    (h.dilation e).2.tail.of_ordinary
  refine ⟨diag, bound, fun q g => ?_⟩
  have a := ((g.on_tape focused).angular e .high).comp g.read_high.fits_inv
  have d := ((Gauge.Sym.const bound).mul a).neg.drift
  refine ((d.sub (.const (diag * b.y))).mono
    (by dominance only [Ev.all (b.dpos t), h.bounded])).congr ?_
  evt [g.right] with p
  filter_upwards [p] with z hz
  have cancel (u : X 2) : diag * (b.dilation.tail * u) = u :=
    funext fun i => inv_mul_cancel_left₀ (b.dilation_pos i.succ).ne' _
  simp only [comp_apply, Ticket.transverse, hz, mul_sub, cancel]
  abel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Course

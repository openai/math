module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Broadside
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Coast
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWindHorizon
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# An aiming strike from very early times

Take the endpoint of the arc in the escape test; this is our seed `w₀`,
on slice `a`. Its **position label** in zoom coordinates is zero by
horizontality of the arc. So, by tail convergence, for sufficiently
early `u` we may launch from the pole (marked position) to some `w`
near `w₀`. See `Calm.aim_past` (Coast).

We get a `Shot`:

* a travel certificate including ranks for the **sky** plane of this
  launch through both passages;
* the outer sheet test (Broadside), with the **mark itself** as guide.

Both variations ultimately test the **same plane** — the fast contact
plane at `w₀` — though for different reasons. We exploit the fact
that the sweep (from `w` back to slice `u` in comoving coordinates)
converges differentiably to the label map.

Main argument in namespace `Draw`, especially:

* `lifts`: any fast contact vector lifts exactly into the sky plane
  (prescribe label variation as sweep variation).
* `half`, `angle`: sign argument passing from sweep to label to pin the
  longitudinal variation also in the limit of the sheet test.

The resulting shots (`Calm.strike`) are prototypes for ruling rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

open scoped Accelerate FastAdditive

noncomputable section

open Set

open Cyl Ray Wedge Filter Topology

variable {c : Source.Config} {S : Station c}

/-! ### Position-label constancy and choosing the seed -/

/-- On the fast space, longitudinal label variation fully accounts for taut. -/
lemma Calm.longitudinal {u : ℝ} {z v : Phase 3} (h : Calm S)
    (hb : S.zoom.Basin u z) (hx : len z.1 ≤ 1)
    (r : ℝ) (hv : v ∈ fiber S.G S.H u z) :
    z.2 ⬝ᵥ v.1 =
      (S.zoom.label r u z).2 0 * (fderiv ℝ (S.zoom.label r u) z v).1 0 := by
  have y := (h.label_fiber hb hx r v).mpr hv
  change taut z v = _
  rw [← h.decodes.label_taut hb r v]
  unfold taut
  rw [X.dot_tail, y, dotProduct_zero, add_zero]

lemma Calm.label_fast {u : ℝ} {z v : Phase 3} (h : Calm S)
    (hb : S.zoom.Basin u z) (hx : len z.1 ≤ 1)
    (r : ℝ) (hv : v ∈ fastI S.G S.H u z) :
    (fderiv ℝ (S.zoom.label r u) z v).1 = 0 := by
  have y := (h.label_fiber hb hx r v).mpr hv.1
  have t := (h.longitudinal hb hx r hv.1).symm.trans hv.2
  exact X.ext_tail ((mul_eq_zero.mp t).resolve_left (hb.label_neg r).ne) y

lemma Calm.path {u : ℝ} {x : X 3} {f : ℝ → Phase 3} (h : Calm S)
    (p : RudderArc S.G S.H S.mark.ray u x 0 f) :
    S.zoom.Basin u (f 1) ∧ (S.zoom.label u u (f 1)).1 = 0 := by
  have e := p.start.trans (dir_ray ..)
  have b s (hs : s ∈ line) : S.zoom.Basin u (f s) := by
    obtain ⟨_, ns, _⟩ := h.opt.ns
    rw [h.winds.basin_poles ns (p.ne hs) (p.ball hs)]
    have n := (h.winds.basin_poles ns (h.genPole u).snd (h.genPole u).lt.le).mp (h.basin_pole u)
    exact (p.fixed_label h.world hs).trans_ne (by rwa [e])
  have zero : (S.zoom.label u u (f 0)).1 = 0 := by
    rw [e, h.label_pole, h.read_fst]
  refine ⟨b _ right_line, (constant_interval
    (f := fun t => (S.zoom.label u u (f t)).1) ?_ right_line left_line).trans zero⟩
  intro t ht
  have m := ((h.decodes.label_reg (b _ ht) u).diff le_rfl).hasFDerivAt.fst.comp_hasDerivAt _
    (p.der ht)
  exact m.congr_deriv (h.label_fast (b t ht) (p.ball ht) u (p.tangent ht))

/-- The reference phase, ready to aim. -/
structure Seed (S : Station c) (a : ℝ) (w : Phase 3) (e : ℝ) : Prop where
  calm : Calm S
  journey : Travels S.G S.H a w c.count a e (fastI S.G S.H a w)
  basin : S.zoom.Basin a w
  zero : (S.zoom.label a a w).1 = 0

lemma Calm.seed (h : Calm S) (esc : Escape c.count S.G S.H S.mark.ray) :
    ∃ a w e, Seed S a w e := by
  obtain ⟨a, _, f, e, p, j⟩ := esc
  obtain ⟨b, z⟩ := h.path p
  exact ⟨_, _, _, h, j, b, z⟩

/-! ### Sampling derivatives -/

lemma spatial_diff {F : Phase 3 → Phase 3} (d : Differentiable ℝ F)
    (f : ∀ x y : Phase 3, x.1 = y.1 → (F x).1 = (F y).1)
    {x y v w : Phase 3} (hx : x.1 = y.1) (hv : v.1 = w.1) :
    (fderiv ℝ F x v).1 = (fderiv ℝ F y w).1 := by
  have m (a b : Phase 3) :
      HasDerivAt (fun t : ℝ => (F (a + t • b)).1) (fderiv ℝ F a b).1 0 :=
    (d a).hasFDerivAt.fst.hasLineDerivAt b
  apply (m x v).unique
  refine (m y w).congr_of_eventuallyEq (.of_forall fun t => ?_)
  apply f
  simp only [Prod.fst_add, Prod.smul_fst, hx, hv]

/-- Sample at time u, using coordinates anchored at a. -/
abbrev sweep (S : Station c) (a u : ℝ) := S.zoom.read a u ∘ glide S a u

namespace Calm

variable (h : Calm S) {a u : ℝ} {w v : Phase 3}
include h

lemma read_d (a u : ℝ) : Differentiable ℝ (S.zoom.read a u) := fun z =>
  (h.charted.read_reg (a, u, z) (mem_univ _)).right.right.diff (by decide)

variable (f : Flows (S.G .inner) 0 a u w)
include f

/-- If the ray passes through the mark, a sign against marked momentum
translates into a sign of longitudinal sweep variation. -/
lemma sweep_mark (hb : (glide S a u w).1 = (pole S u).1)
    (hm : 0 ≤ markP S u ⬝ᵥ (fderiv ℝ (glide S a u) w v).1) :
    (fderiv ℝ (sweep S a u) w v).1 0 ≤ 0 := by
  let V := fderiv ℝ (glide S a u) w v
  have e := spatial_diff (h.read_d a u)
    (fun _ _ => read_spatial _ _ _) hb (rfl : V.1 = V.1)
  have m := (h.read_mark_sign a u V).mpr hm
  rw [← e] at m
  unfold sweep
  rw [fderiv_comp w (h.read_d _ _ _) f.differentiableAt]
  exact m

lemma sweep_vertical (hv : (fderiv ℝ (sweep S a u) w v).1 = 0) :
    (fderiv ℝ (glide S a u) w v).1 = 0 := by
  have d : DifferentiableAt ℝ (sweep S a u) w :=
    (h.read_d a u _).comp w f.differentiableAt
  have e : S.zoom.emit a u ∘ sweep S a u = glide S a u :=
    funext fun _ => h.charted.emit_read _ _ _
  have de : Differentiable ℝ (S.zoom.emit a u) := fun z =>
    (h.charted.emit_reg (a, u, z) (mem_univ _)).right.right.diff (by decide)
  have k := spatial_diff de (fun _ _ => emit_spatial _ _ _)
    (rfl : (sweep S a u w).1 = _) (w := 0) hv
  rw [← e, fderiv_comp _ (de _) d]
  rw [ContinuousLinearMap.map_zero] at k
  exact k

end Calm

/-! ### Moving between slices -/

/-- Change of launch time on the inner leg. -/
structure Retiming (g : Pair) (h : Side → Horizon) (u : ℝ) (z : Phase 3)
    (u' : ℝ) : Prop where
  tour : Tour g h u z
  le : u' ≤ endTime g u z
  small_flow : len (flow (g .inner) 0 u u' z).1 < 0.5

section
variable {g : Pair} {h : Side → Horizon} {u : ℝ} {z : Phase 3} {t : ℝ}

namespace Retiming
variable {u' : ℝ} {s : Side} (r : Retiming g h u z u')
include r

abbrev z' (_r : Retiming g h u z u') := through g Side.inner u u' z

lemma new : Tour g h u' r.z' :=
  ⟨r.tour.world, r.tour.exits.restart r.tour.good r.le r.small_flow⟩

lemma window : Window g s u' t r.z' ↔ Window g s u t z :=
  r.tour.exits.window_restart r.tour.good r.le r.small_flow

lemma birth_eq : birth g u' r.z' = birth g u z :=
  le_antisymm ((r.window (s := .outer)).mpr le_rfl) ((r.window (s := .outer)).mp le_rfl)

lemma end_eq : endTime g u' r.z' = endTime g u z :=
  le_antisymm ((r.window (s := .inner)).mp le_rfl) ((r.window (s := .inner)).mpr le_rfl)

lemma through_eq (hw : Window g s u t z) : through g s u' t r.z' = through g s u t z :=
  r.tour.exits.through_restart r.tour.good r.le r.small_flow hw

lemma gap_eq (hw : birth g u z ≤ t) : gapOut g h u' r.z' t = gapOut g h u z t := by
  rw [gapOut, r.through_eq (s := .outer) hw, ← gapOut]

lemma relay_eq (hw : Window g s u t z) (L : Plane) :
    relay g s u' t r.z' (prop (g .inner) u u' z L) = relay g s u t z L :=
  relay_restart r.tour.good r.tour.exits hw r.le r.small_flow

lemma fast_eq (hw : Window g s u t z) : fastAt g h u' r.z' s t = fastAt g h u z s t := by
  rw [fastAt, ← r.tour.inner_fast r.le]
  exact r.relay_eq hw _

lemma clear {a b} (ha : Window g s u a z) (hb : Window g s u b z)
    (hc : Clear g h u z s a b) : Clear g h u' r.z' s a b := by
  rcases hc with h | ⟨v, hv, h⟩
  · left
    intro t ht
    rw [r.fast_eq (window_between ha hb ht)]
    exact h _ ht
  · right
    refine ⟨v, r.window.mpr hv, ?_⟩
    rwa [r.through_eq hv]

lemma travels {n : ℕ} {a e : ℝ} {L : Plane} (p : Travels g h u z n a e L) :
    Travels g h u' r.z' n a e (prop (g .inner) u u' z L) where
  exits := r.new.exits
  early := by rw [r.end_eq]; exact p.early
  tail t ht := by
    rw [r.fast_eq (s := .inner) (ht.trans p.early.le)]
    exact p.tail t ht
  innerPatches := by
    rw [r.end_eq]
    exact p.innerPatches.map p.early.le fun _ _ _ h h' => r.clear (h.trans h') h'
  inner := by
    rw [r.end_eq]
    intro t ht
    rw [r.relay_eq (s := .inner) ht.2]
    exact p.inner t ht
  after := by rw [r.birth_eq]; exact p.after
  gap := by rw [r.gap_eq p.after.le]; exact p.gap
  outerPatches := by
    rw [r.birth_eq]
    exact p.outerPatches.map p.after.le fun _ _ h h' _ => r.clear h (h.trans h')
  outer := by
    rw [r.birth_eq]
    intro t ht
    rw [r.gap_eq ht.1, r.through_eq (s := .outer) ht.1, r.relay_eq (s := .outer) ht.1]
    exact p.outer t ht

end Retiming
end

lemma Tour.retreat {g : Pair} {h : Side → Horizon} {u t : ℝ} {z : Phase 3}
    (q : Tour g h u z) (ht : t ≤ u) :
    Retiming g h u z t := by
  have hle := ht.trans q.exits.lt.le
  have hr : (0.5 : ℝ) ∈ Icc 0.5 1 := by norm_num
  exact ⟨q, hle, (q.exits.len_lt_iff q.good hr hle).mpr
    (ht.trans_lt (q.exits.rimTime_mem q.good hr).1)⟩

lemma Tour.relay_diff {g : Pair} {h : Side → Horizon} {s : Side} {a t : ℝ} {w : Phase 3}
    (q : Tour g h a w) (hw : Window g s a t w) :
    DifferentiableAt ℝ (through g s a t) w :=
  (q.exits.reg q.good hw).right.right.diff (by decide)

lemma Retiming.relay {g : Pair} {h : Side → Horizon} {s : Side} {a u t : ℝ} {w : Phase 3}
    (k : Retiming g h a w u) (hw : Window g s a t w) (v : Phase 3) :
    relayD g s u t k.z' (relayD g .inner a u w v) =
      relayD g s a t w v := by
  have f := k.tour.exits.restart_eventually k.tour.good k.le k.small_flow hw
  have i : ContinuousAt (fun v => (a, u, t, v)) w := by fun_prop
  have e : through g s u t ∘ through g .inner a u =ᶠ[𝓝 w] through g s a t :=
    i.eventually f
  have de := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp w (k.new.relay_diff (k.window.mpr hw))
    (k.tour.relay_diff (s := .inner) (t := u) k.le)] at de
  exact DFunLike.congr_fun de v

/-! ### Sufficient test in the seed frame -/

/-- Sufficient test for outer knots, using the seed frame.
Test fast variations at time `a` whose spatial response at slice `u`
has opposite signs against ray momentum and against the mark.
The former pairing equals the one at time `a`. -/
def ProperAngle (S : Station c) (a u t : ℝ) (w : Phase 3) :=
  ∀ v ∈ fiber S.G S.H a w,
    w.2 ⬝ᵥ v.1 < 0 →
    0 < markP S u ⬝ᵥ (relayD S.G .inner a u w v).1 →
    Rooted S.G S.H .outer a t w →
    ¬ Parallel (relayD S.G .outer a t w v).1 (knot S.G S.H .outer a t w)

lemma ProperAngle.sound {a u t : ℝ} {w : Phase 3}
    (h : Calm S)
    (k : Retiming S.G S.H a w u)
    (hb : k.z'.1 = (pole S u).1)
    (hw : Window S.G .outer a t w)
    (test : ProperAngle S a u t w) :
    Cross S.G S.H .outer u t k.z'
      (cable (S.G .inner) u k.z' (markP S u)) := by
  intro r v' m hx hp
  unfold Rooted at r
  rw [k.through_eq hw] at r
  have wi : Window S.G .inner a u w := k.le
  -- Represent variation via slice a, to apply the test.
  obtain ⟨v, rfl⟩ := (k.tour.exits.bijective k.tour.good wi).surjective v'
  change Parallel (relayD _ _ _ _ _ (relayD _ _ _ _ _ _)).1 _ at hp
  unfold knot at hp
  rw [k.relay hw, k.through_eq hw] at hp
  obtain ⟨_, pos, neg⟩ := k.new.signs h hb
  rw [← hx] at pos neg
  have mv := ((h.world.attractor .inner).fast_flow (k.tour.seg k.le) v).mp m
  refine test v mv ?_ pos r hp
  change taut w v < 0
  rw [← k.tour.exits.taut_through k.tour.good wi]
  exact neg

/-! ### Striking -/

lemma lift_cv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : ℋ (E →L[ℝ] E)} {L₀ : E →L[ℝ] E}
    (h : Cv L L₀) (b : Function.Bijective L₀) (v₀ : E) :
    ∃ v : ℋ E, Cv v v₀ ∧ Ev (L v = L₀ v₀) := by
  have i : L₀.IsInvertible :=
    ⟨.ofBijective L₀ (LinearMap.ker_eq_bot.mpr b.1) (LinearMap.range_eq_top.mpr b.2), rfl⟩
  have j : Ev L.IsInvertible := h.ev (ContinuousLinearEquiv.isOpen.mem_nhds i)
  have c := (h.post (i.contDiffAt_map_inverse (n := 0)).continuousAt).clm_apply (Cv.constC (L₀ v₀))
  rw [i.inverse_apply_self] at c
  exact ⟨_, c, j.mono fun n => n.self_apply_inverse _⟩

/-- Setting for verifying all the tests: any successful aim at the mark
in the very remote past. -/
structure Draw (S : Station c) (a : ℝ) (w₀ : Phase 3) (e : ℝ) (u : ℋ ℝ)
    (w : ℋ (Phase 3)) : Prop extends Seed S a w₀ e where
  past : Follows u atBot
  phase : Cv w w₀
  base : Ev ((glide S a u w).1 = (pole S u).1)

namespace Draw

variable {a e : ℝ} {w₀ : Phase 3} {u : ℋ ℝ} {w : ℋ (Phase 3)}
  (d : Draw S a w₀ e u w)
include d

lemma early : Ev (u < a) := d.past (eventually_lt_atBot a)

lemma ref : Tour S.G S.H a w₀ := d.journey.tour d.calm.world

lemma scope : Scope S S 0 a w₀ a w :=
  .mk' d.calm.soft.zero d.ref.exits (d.journey.proj le_rfl) (Cv.zero_centerC _)
    (d.phase.dirC d.ref.ne) (d.phase.sndC.neC d.ref.ne)

lemma retreat : Ev (Retiming S.G S.H a w u) := by
  evt [d.scope.shadow.tour, d.early] with q h
  exact q.retreat h.le

lemma past0 : Follows (u - 0) atBot := by simpa using d.past

lemma sample : CvD (sweep S a u) w (S.zoom.label a a) w₀ := by
  have m := d.scope.drifts.tail (Cv.zero_centerC a) (Cv.zero_centerC a)
    d.phase d.past0 d.ref.inside d.basin
  exact m.right.right.toCvD

omit d in
/-- Sky from slice u, as seen in the seed slice. -/
def sky (S : Station c) (a u : ℝ) (w : Phase 3) : Plane :=
  vertPlane.comap (relayD S.G .inner a u w).toLinearMap

lemma lifts :
    Lifts Corr.id a w w₀ (sky S a u w) (fastI S.G S.H a w₀) := by
  intro v₀ hv
  obtain ⟨v, cv, hv'⟩ := lift_cv d.sample.cv (d.calm.decodes.label_bijective d.basin a) v₀
  refine ⟨v, ?_, ?_⟩
  · evt [d.retreat, hv'] with k e
    apply d.calm.sweep_vertical (k.tour.seg k.le).flows
    rw [e]
    exact d.calm.label_fast d.basin d.ref.inside.le a hv
  · apply ((d.phase.post ((dir_reg d.ref.ne).continuousAt_fderiv (by simp))).clm_apply cv).congr_ev
    exact d.scope.shadow.ne.mono fun hn => (turn_id hn a v).symm

lemma play : Ev (prop (S.G .inner) a u w (sky S a u w) = vertPlane) := by
  evt [d.retreat] with k
  apply Submodule.map_comap_eq_self
  intro v _
  exact (k.tour.exits.bijective k.tour.good (s := .inner) (t := u) k.le).surjective v

omit d in
lemma end_std : Cv (e - center .outer 0) e := by
  show Cv (e - -0) e
  rw [neg_zero]; exact Cv.zero_centerC _

lemma bow :
    Ev (Travels S.G S.H u (glide S a u w) c.count a e vertPlane) := by
  have tv := d.scope.shadow.travels (Cv.zero_centerC a) end_std d.lifts d.journey
  evt [d.retreat, tv, d.play] with k j play
  exact play ▸ k.travels j

/-- The marked half-space after pullback from slice `u`:
for spatial inputs (even after nonnegative scaling), the limiting
direction is nonnegative against ray momentum. -/
lemma half {v : ℋ (Phase 3)} {r : ℋ ℝ} {x : X 3}
    (mv : Ev (v ∈ fiber S.G S.H a w))
    (pos : Ev (0 < markP S u ⬝ᵥ (relayD S.G .inner a u w v).1))
    (hr : Ev (0 ≤ r)) (cx : Cv ((r • v).1) x) :
    0 ≤ w₀.2 ⬝ᵥ x := by
  -- Use hoists for the scaled input so we have convergence also in
  -- momentum; the radial ambiguity doesn't affect spatial output.
  obtain ⟨ex, m, _⟩ := d.scope.helm₀.hoist_spec x
  rw [← ex, d.calm.longitudinal d.basin d.ref.inside.le a m]
  apply mul_nonneg_of_nonpos_of_nonpos (d.basin.label_neg a).le
  have c := (d.phase.pairC cx).post (d.scope.helm₀.hoist_reg x).continuousAt
  apply ((d.sample.apply c).fstC.coordC 0).leC cv_const
  evt [mv, pos, hr, d.retreat, d.scope.helm, d.base] with mv pos hr k p b
  apply d.calm.sweep_mark (k.tour.seg k.le).flows b
  change 0 ≤ markP S u ⬝ᵥ (relayD S.G .inner a u w (hoist _ _ _ _ _)).1
  rw [← k.tour.relayD_hoist (s := .inner) k.le p (Submodule.smul_mem _ r mv),
    ContinuousLinearMap.map_smul, Prod.smul_fst, dotProduct_smul]
  exact mul_nonneg hr pos.le

lemma angle {t : ℋ ℝ} {t₀ : ℝ} (ct : Cv (t - center .outer 0) t₀)
    (hw : Ev (Window S.G .outer a t w))
    (ht : t₀ ∈ Icc (birth S.G a w₀) e) :
    Ev (ProperAngle S a u t w) := by
  refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun mv => Ev.imp_iff.mpr fun neg =>
    Ev.imp_iff.mpr fun pos => ?_
  let r : ℋ ℝ := ‖v.1‖⁻¹
  have hr : Ev (0 ≤ r) := Ev.all (inv_nonneg.mpr (norm_nonneg _))
  have ne : Ev (v.1 ≠ 0) :=
    neg.mono fun h e => h.ne (by rw [e, dotProduct_zero])
  obtain ⟨x, hx, cx⟩ := exists_cv_norm ne
  change Cv (r • v.1) x at cx
  have eq : w₀.2 ⬝ᵥ x = 0 := by
    refine le_antisymm ((d.phase.sndC.dotC cx).leC cv_const ?_) (d.half mv pos hr cx)
    evt [neg, hr] with neg hr
    rw [dotProduct_smul]
    exact mul_nonpos_of_nonneg_of_nonpos hr neg.le
  -- The squeezed direction x gives reference transversality by
  -- contact. Thus also actual transversality.
  have q : Cross S.G S.H .outer a t₀ w₀ x := by
    rintro root v₀ m rfl
    exact d.ref.independent ht.1 ((d.journey.outer _ ht).2.2 (Eq.le root)) root ⟨m, eq⟩ hx
  evt [mv, d.scope.cross .outer ct hw cx q] with mv q
  intro root p
  apply q root (r • v) (Submodule.smul_mem _ _ mv) rfl
  rw [ContinuousLinearMap.map_smul, Prod.smul_fst]
  exact p.smul _

lemma shot : Ev (Shot S u (glide S a u w) a e) := by
  have m : Ev (∀ t ∈ Icc (birth S.G a w) e, ProperAngle S a u t w) :=
    ev_Icc d.scope.shadow.cv_birth end_std fun _ ht _ ht₀ ct =>
      d.angle ct (ht.mono fun h => h.1) ht₀
  have b := d.scope.drifts.basin (Cv.zero_centerC a) d.phase d.ref.inside d.basin
  evt [d.retreat, d.bow, d.early, d.base, m, b] with k bow later hb m b
  refine ⟨bow, later, hb, b.flow (k.tour.seg k.le).flows, fun t ht => ?_⟩
  rw [show birth S.G u (glide S a u w) = _ from k.birth_eq] at ht
  exact (m _ ht).sound d.calm k hb ht.1

lemma near :
    Cv (Lanes.miss S u (ang (glide S a u w).2)) 0 := by
  have m := d.scope.drifts.tail_approach (Cv.zero_centerC a) d.phase d.ref.inside d.basin d.past0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' cv_const m
    (Ev.all dist_nonneg)
    (Ev.all (le_max_right ..))

end Draw

/-- At any sufficiently early launch time, a prototype for the ruling
direction (use after shifting by any number of echoes). -/
public theorem Calm.strike (h : Calm S) (esc : Escape c.count S.G S.H S.mark.ray)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u in atBot, ∃ z a e, Shot S u z a e ∧ Lanes.miss S u (ang z.2) < δ := by
  obtain ⟨a, w₀, e, s⟩ := h.seed esc
  apply eventually_of_follows
  intro u hu
  obtain ⟨w, cw, b⟩ := h.aim_past s.basin (s.journey.tour h.world).inside s.zero hu
  have d : Draw S a w₀ e u w := ⟨s, hu, cw, b⟩
  evt [d.shot, d.near.lt_constC hδ] with p k
  exact ⟨_, _, _, p, k⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

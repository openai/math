module

public import Mathlib.Analysis.Normed.Operator.Prod
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Bounds
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Rigging

/-! # Costs for placing and moving

A few basic tools for the ordinary-scale constructive geometry in Paper I.
The price notions here complement the construction targets; in intermediate
steps we needn't have all the target properties at once, and we need estimates
that behave well in some long compositions.

* `Rate`: price on all the Gevrey-2 positive-order derivatives, at a length scale.
* `Cost` for motions, `Price` for placements with chosen label axes. In each
  case a **single** parameter limits both the size and the smallness of the
  derivative length. We have a price to pay even for a static ambient
  transformation.

Paying a lot here (including high powers) is fine; the budgets can accommodate
it. But keep an eye on iterations. For instance the price of a pointwise
composition of two motions should be merely *the product* (see `Cost`
below) – no raising to powers in that rule.

For the price arithmetic we'll use `payfund`: compare positive quantities by
size calculus, including the fund tiers (each higher one dominates high
powers of its predecessors). We use a shorthand `bill` to also split off
conjuncts.
-/

open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Layout

open Set Filter Metric VortexLayer VortexWinding
open scoped Real Topology ContDiff FastVector

open Trop (tropArgs) in
/-- Like `payfund`, also for conjunctions of comparisons. -/
scoped macro &"bill" args:(Trop.tropArgs)? : tactic => `(tactic|
  (repeat' apply And.intro) <;> payfund $[$args]?)

/-! ## Derivative prices -/

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Derivative estimate at a point `x`, from length `r` to size `A` (both
parameters in respective **local units**). All finite jet orders at once.
This doesn't constrain `f x`, only the higher part; think the germ of
`f - f x`.

Although these are Gevrey bounds, `Rate` doesn't on its own guarantee
smoothness on a neighborhood, let alone any control throughout a ball
of radius `r`. -/
structure Rate (f : E → F) (x : E) (r A : ℝ) : Prop where
  pos : 0 < r
  c (k : ℕ) : ContDiffAt ℝ k f x
  high (k : ℕ) : jetSeminorm k 2 r f x ≤ A

namespace Rate
variable {f : E → F} {x : E} {r s A B : ℝ}

theorem smooth (h : Rate f x r A) : ContDiffAt ℝ ∞ f x :=
  contDiffAt_infty.mpr h.c

theorem nonneg (h : Rate f x r A) : 0 ≤ A := jetSeminorm_nonneg.trans (h.high 1)

theorem of_jet (hr : 0 < r) (hf : ∀ k, JetBoundAt k 2 r f x A) : Rate f x r A :=
  ⟨hr, fun k => (hf k).smooth, fun k => (hf k).hle⟩

theorem jet (h : Rate f x r A) (k) : JetBoundAt k 2 r f x (‖f x‖ + A) :=
  ⟨h.c k, by rw [jetNorm_eq]; gcongr; exact h.high _⟩

theorem weaken (h : Rate f x r A) (hb : A ≤ B) : Rate f x r B :=
  ⟨h.pos, h.c, fun k => (h.high k).trans hb⟩

theorem shrink (h : Rate f x r A) (hs : 0 < s ∧ s ≤ r ∧ A * (s / r) ≤ B) :
    Rate f x s B where
  pos := hs.1
  c := h.c
  high k := by
    have ha := (div_pos hs.1 h.pos).le
    rw [← div_mul_cancel₀ s h.pos.ne']
    exact (jetSeminorm_shrink ha ((div_le_one h.pos).mpr hs.2.1)).trans
      ((mul_le_mul_of_nonneg_left (h.high k) ha).trans (by rw [mul_comm]; exact hs.2.2))

theorem congr {g : E → F} (h : Rate f x r A) (he : g =ᶠ[𝓝 x] f) : Rate g x r A :=
  ⟨h.pos, fun k => (h.c k).congr_of_eventuallyEq he,
    fun k => (jetSeminorm_congr he).le.trans (h.high k)⟩

theorem comp {g : F → G} (hg : Rate g (f x) A B) (hf : Rate f x r A) :
    Rate (fun y => g (f y)) x r B :=
  ⟨hf.pos, fun k => (hg.c k).comp x (hf.c k), fun k =>
    (jetSeminorm_comp (hg.c k) (hf.c k)).trans
      ((jetSeminorm_mono le_rfl le_rfl (hf.high k)).trans (hg.high k))⟩

theorem post {g : F → G} (hf : Rate f x r A) (hg : Rate g (f x) A B) :
    Rate (fun y => g (f y)) x r B := hg.comp hf

theorem id (x : E) (hr : 0 < r) : Rate (fun y => y) x r r :=
  ⟨hr, fun _ => contDiffAt_id, fun _ => jetSeminorm_id.trans (max_le hr.le le_rfl)⟩

theorem add {g : E → F} (hf : Rate f x r A) (hg : Rate g x r B) :
    Rate (fun y => f y + g y) x r (A + B) :=
  ⟨hf.pos, fun k => (hf.c k).add (hg.c k), fun k =>
    (jetSeminorm_add (hf.c k) (hg.c k)).trans (add_le_add (hf.high k) (hg.high k))⟩

theorem const (c : F) (hr : 0 < r) : Rate (fun _ => c) x r 0 :=
  ⟨hr, fun _ => contDiffAt_const, fun _ => (jetSeminorm_const c).le⟩

theorem add_const (hf : Rate f x r A) (c : F) : Rate (fun y => f y + c) x r A :=
  (hf.add (.const _ hf.pos)).weaken (by simp)

theorem const_add (hf : Rate f x r A) (c : F) : Rate (fun y => c + f y) x r A :=
  ((const _ hf.pos).add hf).weaken (by simp)

theorem map (hf : Rate f x r A) (L : F →L[ℝ] G) :
    Rate (fun y => L (f y)) x r (‖L‖ * A) :=
  ⟨hf.pos, fun k => L.contDiff.contDiffAt.comp x (hf.c k), fun k =>
    (jetSeminorm_map L (hf.c k)).trans (mul_le_mul_of_nonneg_left (hf.high k) (norm_nonneg L))⟩

theorem clm (L : E →L[ℝ] F) (x : E) (hr : 0 < r) : Rate L x r (‖L‖ * r) :=
  (id x hr).map L

theorem smul (hf : Rate f x r A) (c : ℝ) : Rate (fun y => c • f y) x r (|c| * A) := by
  refine ⟨hf.pos, fun k => (hf.c k).const_smul c, fun k => ?_⟩
  rw [jetSeminorm_const_smul _ (hf.c k)]
  exact mul_le_mul_of_nonneg_left (hf.high k) (norm_nonneg c)

theorem sub {g : E → F} (hf : Rate f x r A) (hg : Rate g x r B) :
    Rate (fun y => f y - g y) x r (A + B) :=
  ⟨hf.pos, fun k => (hf.c k).sub (hg.c k), fun k =>
    (jetSeminorm_sub (hf.c k) (hg.c k)).trans (add_le_add (hf.high k) (hg.high k))⟩

theorem prodMk {g : E → G} (hf : Rate f x r A) (hg : Rate g x r B) :
    Rate (fun y => (f y, g y)) x r (A + B) :=
  ⟨hf.pos, fun k => (hf.c k).prodMk (hg.c k), fun k =>
    (jetSeminorm_prodMk (hf.c k) (hg.c k)).trans (add_le_add (hf.high k) (hg.high k))⟩

theorem snd {f : E → F × G} (hf : Rate f x r A) :
    Rate (fun y => (f y).2) x r A :=
  (hf.map (.snd ℝ F G)).weaken
    (mul_le_of_le_one_left hf.nonneg (ContinuousLinearMap.norm_snd_le ..))

theorem fst {f : E → F × G} (hf : Rate f x r A) :
    Rate (fun y => (f y).1) x r A :=
  (hf.map (.fst ℝ F G)).weaken
    (mul_le_of_le_one_left hf.nonneg (ContinuousLinearMap.norm_fst_le ..))

theorem diff (h : Rate f x r A) : DifferentiableAt ℝ f x :=
  h.smooth.differentiableAt (by simp)

theorem center (h : Rate f x r A) (k) :
    JetBoundAt k 2 r (fun y => f y - f x) x A :=
  ⟨(h.c k).sub contDiffAt_const, (jetNorm_center (h.c k)).le.trans (h.high k)⟩

theorem jac (h : Rate f x r A) (k) :
    JetBoundAt k 2 (r / 4) (fderiv ℝ f) x (4 * A / r) := by
  have g := (h.center (k + 1)).fderiv_shrink h.pos
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  rw [show fderiv ℝ (fun y => f y - f x) = fderiv ℝ f from
    funext fun _ => fderiv_sub_const _] at g
  norm_num at g
  convert! g using 1 <;> ring

theorem jac_rate (h : Rate f x r A) : Rate (fderiv ℝ f) x (r / 4) (4 * A / r) :=
  .of_jet (by bill [h.pos]) h.jac

theorem jac_norm (h : Rate f x r A) : ‖fderiv ℝ f x‖ ≤ 4 * A / r :=
  (h.jac 0).norm_le

theorem lip {s : Set E} (hs : Convex ℝ s) (h : ∀ z ∈ s, Rate f z r A) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) ≤ 4 * A / r * dist x y := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  exact hs.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (h z hz).diff)
    (fun z hz => (h z hz).jac_norm) hy hx

end Rate
end

/-! ## Motion costs -/

/-- Motion (not necessarily from rest) at price `P`. Strengthens
`IncompressibleFlow.VolumePreserving.Motion.Bound P`, with converse up to a polynomial. As there, the norm is
on the joint space-time jet.

The advantage is the unit cost on positive derivatives. This makes motion
prices **multiplicative**:

* A jet at length `1/P` bounds the same jet at length `1/(P*Q)`; the
  positive part costs at most `1/Q` as much on that smaller scale.
* Now a motion costing `P` gives us positive jets at input length
  `1/(P*Q)` of size `≤ 1/Q`. This is poised for composition with the
  motion costing `Q`!

Thus iterated compositions admit **exponential** costs, not double exponential
(as one could risk simply iterating a polynomial estimate). -/
structure Cost (F : Motion) (P : ℝ) : Prop where
  large : 8 ≤ P
  disp (t : ℝ) (x : R3) : ‖F t x - x‖ ≤ P / 2
  fwd (z) : Rate F.track z P⁻¹ 1
  bwd (z) : Rate F.symm.track z P⁻¹ 1

namespace Cost

variable {F G : Motion} {P Q : ℝ}

theorem one (h : Cost F P) : 1 ≤ P := by bill [h.large]

theorem pos (h : Cost F P) : 0 < P := lt_of_lt_of_le one_pos h.one

theorem symm (h : Cost F P) : Cost F.symm P :=
  ⟨h.large, fun t x => by
    simpa only [norm_sub_rev _ x, F.apply_symm_apply] using h.disp t (F.symm t x),
    h.bwd, h.fwd⟩

theorem mono (h : Cost F P) (hp : P ≤ Q) : Cost F Q :=
  have hr : 0 < Q⁻¹ ∧ Q⁻¹ ≤ P⁻¹ ∧ 1 * (Q⁻¹ / P⁻¹) ≤ 1 := by bill [h.one, hp]
  ⟨h.large.trans hp, fun t x => by bill [h.disp t x, hp, h.pos],
   fun z => (h.fwd z).shrink hr, fun z => (h.bwd z).shrink hr⟩

theorem trans (h : Cost F P) (g : Cost G Q) : Cost (F.trans G) (P * Q) where
  large := by bill [h.large, g.large]
  disp t x := (norm_sub_le_norm_sub_add_norm_sub _ (F t x) _).trans (by
    rw [Motion.trans_apply]
    bill [g.disp t (F t x), h.disp t x, h.large, g.large])
  fwd z := (h.fwd z |>.shrink (by bill [h.one, g.one])).post (g.fwd _)
  bwd z := (g.bwd z |>.shrink (by bill [h.one, g.one])).post (h.bwd _)

theorem jet (h : Cost F P) (k z) : JetBoundAt k 2 (1 / P) F.disp z P := by
  have hr := (h.fwd z).snd.sub (Rate.id z (inv_pos.mpr h.pos)).snd
  rw [one_div]
  refine (hr.jet k).weaken ?_
  change ‖F z.1 z.2 - z.2‖ + _ ≤ _
  bill [h.disp z.1 z.2, h.large]

theorem bound (h : Cost F P) : F.Bound P := ⟨h.one, h.jet, h.symm.jet⟩

private theorem rate_bound (h : F.Bound P) (z) :
    Rate F.track z (8 * P ^ 2)⁻¹ 1 :=
  Rate.shrink ⟨inv_pos.mpr h.pos,
    fun k => (contDiff_infty.mp F.smooth_track k).contDiffAt,
    fun k => h.track_jetNorm k z⟩ (by bill [h.one_le])

theorem of_bound (h : F.Bound P) : Cost F (8 * P ^ 2) where
  large := by bill [h.one_le]
  disp t x := (h.jetNorm 0 (t, x)).norm_le.trans (by bill [h.one_le])
  fwd := rate_bound h
  bwd := rate_bound h.symm

theorem refl : Cost Motion.refl 8 := by
  simpa only [one_pow, mul_one] using of_bound Motion.refl_bound

theorem slice (h : Cost F P) (t : ℝ) (x) : Rate (F t) x P⁻¹ 1 := by
  have hp := inv_pos.mpr h.pos
  have g := (Rate.const t hp).prodMk (Rate.id x hp)
  rw [zero_add] at g
  exact (g.post (h.fwd _)).snd

theorem jac_norm (h : Cost F P) (t x) : ‖fderiv ℝ (F t) x‖ ≤ 4 * P := by
  simpa using (h.slice t x).jac_norm

theorem lip (h : Cost F P) (t x y) : dist (F t x) (F t y) ≤ 4 * P * dist x y := by
  simpa using Rate.lip (convex_univ (𝕜 := ℝ) (E := R3))
    (fun z _ => h.slice t z) (mem_univ x) (mem_univ y)

theorem lip_back (h : Cost F P) (t x y) : dist x y ≤ 4 * P * dist (F t x) (F t y) := by
  simpa using h.symm.lip t (F t x) (F t y)

theorem jac_lip (h : Cost F P) (t x y) :
    dist (fderiv ℝ (F t) x) (fderiv ℝ (F t) y) ≤ 64 * P ^ 2 * dist x y :=
  (Rate.lip (convex_univ (𝕜 := ℝ)) (fun z _ => (h.slice t z).jac_rate)
    (mem_univ x) (mem_univ y)).trans (by bill [h.pos])

end Cost

/-- An elementary move and its budgets. Start and stop at 0 and 1, before
deployment on a real time slot or in a synthesizer. Keep support control
alongside cost. -/
structure Free (F : Motion) (P : ℝ) : Prop where
  move : F.IsMove
  cost : Cost F P
  supp : F.SupportedIn (closedBall 0 P)

namespace Free
variable {F G : Motion} {P Q : ℝ}

theorem one (h : Free F P) : 1 ≤ P := h.cost.one

theorem bound (h : Free F P) : F.Bound P := h.cost.bound

theorem refl : Free Motion.refl 8 :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, .refl, fun _ _ _ => rfl⟩

theorem symm (h : Free F P) : Free F.symm P :=
  ⟨h.move.symm, h.cost.symm, h.supp.symm⟩

theorem mono (h : Free F P) (hp : P ≤ Q) : Free F Q :=
  ⟨h.move, h.cost.mono hp, h.supp.mono (closedBall_subset_closedBall hp)⟩

theorem trans (h : Free F P) (g : Free G Q) : Free (F.trans G) (P * Q) :=
  ⟨h.move.trans g.move, h.cost.trans g.cost,
    (h.mono (by bill [h.one, g.one])).supp.trans (g.mono (by bill [h.one, g.one])).supp⟩

theorem fixed (h : Free F P) {x : R3} (hx : P < ‖x‖) (t : ℝ) : F t x = x :=
  h.supp _ _ (mem_closedBall_zero_iff.not.mpr hx.not_ge)

end Free

/-! ### Unitary change of scene is not necessary

Conjugate both ways by a linear equivalence; maintains unit Jacobian
even under anisotropic dilation.
-/

section
variable (L : R3 ≃L[ℝ] R3) {F : Motion} {P D : ℝ}
  (hD : 1 ≤ D ∧ ‖L.toContinuousLinearMap‖ ≤ D ∧ ‖L.symm.toContinuousLinearMap‖ ≤ D)
include hD

private theorem conj_rate (h : Cost F P) (z) :
    Rate (F.conjugate L).track z (P * (16 * D ^ 2))⁻¹ 1 := by
  have r := Rate.id z (by bill [h.one, hD] : 0 < (4 * D * P)⁻¹)
  have g := (r.fst.prodMk (r.snd.map L.symm.toContinuousLinearMap)
    |>.weaken (by bill [h.one, hD])).post (h.fwd _)
  exact (g.fst.prodMk (g.snd.map L.toContinuousLinearMap)).shrink (by bill [h.one, hD])

theorem Cost.conjugate (h : Cost F P) :
    Cost (F.conjugate L) (P * (16 * D ^ 2)) where
  large := by bill [h.one, hD]
  disp t x := by
    rw [Motion.conjugate_apply, show _ - x = L (F t (L.symm x) - L.symm x) by simp]
    exact (L.toContinuousLinearMap.le_opNorm _).trans (by bill [h.one, hD, h.disp t (L.symm x)])
  fwd := conj_rate L hD h
  bwd := conj_rate L hD h.symm

theorem Free.conjugate (h : Free F P) :
    Free (F.conjugate L) (P * (16 * D ^ 2)) where
  cost := h.cost.conjugate L hD
  move := h.move.conjugate L
  supp := (h.supp.conjugate L).mono (by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact (L.toContinuousLinearMap.le_opNorm _).trans (by bill [hx, hD]))
end

theorem Free.dilate {F : Motion} {P D : ℝ} (h : Free F P) (d : ℝ)
    (hd : 0 < d ∧ Within D d 1) :
    Free (F.dilate d) (P * (16 * D ^ 2)) := by
  let L := ContinuousLinearEquiv.equivOfInverse
    (d • ContinuousLinearMap.id ℝ R3) (d⁻¹ • ContinuousLinearMap.id ℝ R3)
    (inv_smul_smul₀ hd.1.ne') (smul_inv_smul₀ hd.1.ne')
  have e : F.dilate d = F.conjugate L := by
    ext t x : 2
    rw [F.dilate_apply hd.1.ne']
    rfl
  rw [e]
  apply h.conjugate
  change 1 ≤ D ∧ ‖d • ContinuousLinearMap.id ℝ R3‖ ≤ D ∧
    ‖d⁻¹ • ContinuousLinearMap.id ℝ R3‖ ≤ D
  simp [norm_smul, abs_of_pos hd.1]
  bill [hd]

/-! ## Chart prices in physical-scale axes

For flat labels the lengths for derivative bounds are $r,r,r^{-2}$;
the actual height (or depth) $r$ can fluctuate within the prices between
uses of such a chart, without changing its map.
The bound `Price` temporarily ignores position itself. We include the
estimate even between separate strands in it: not an automatic consequence
of local chart metrics. This lets us do the entire placement calculus
once (even where the cross-strand estimate is unneeded).
-/

/-! ### Diagonal utilities -/

theorem norm_le_three (x : R3) : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
  simpa [Fin.sum_univ_succ, add_assoc] using norm_le_sum_coord x

theorem abs_entry {n : ℕ} (x : V n) (i : Fin n) : |x i| ≤ ‖x‖ :=
  PiLp.norm_apply_le x i

attribute [scoped simp] diag_0 diag_1 diag_2 zoom_0 zoom_1 zoom_one
attribute [scoped trop_rule] norm_diag norm_zoom

/-! ### Placement prices -/

theorem axis_mul (r s : ℝ) (x : R3) : axis r (axis s x) = axis (r * s) x := by
  simp only [axis, zoom_zoom, mul_pow, mul_inv]

theorem axis_cancel {r : ℝ} (hr : r ≠ 0) (x : R3) : axis r (axis r⁻¹ x) = x := by
  rw [axis_mul, mul_inv_cancel₀ hr]
  simp [axis]

/-- The frame delivered by the placement, applying the derivative to the
axes at its depth. -/
def frame (f : R3 → R3) (r : ℝ) (x : R3) := (fderiv ℝ f x).comp (axis r)

/-- Price at a particular placement: jet control at every label point,
plus a Lipschitz bound on the frame **in physical distance**. This second
bound includes pairs even on distinct strands or separate components. -/
structure Price (f : R3 → R3) (s : Set R3) (r P : ℝ) : Prop where
  pos : 0 < r
  one : 1 ≤ P
  rate (x) : x ∈ s → Rate (fun y => f (x + axis r y)) 0 P⁻¹ P
  across (x y) : x ∈ s → y ∈ s →
    dist (frame f r x) (frame f r y) ≤ P * dist (f x) (f y)

theorem dist_comp_right (a b c : Mat 3 3) :
    dist (a.comp c) (b.comp c) ≤ dist a b * ‖c‖ := by
  rw [dist_eq_norm_sub, ← ContinuousLinearMap.sub_comp, dist_eq_norm_sub]
  exact ContinuousLinearMap.opNorm_comp_le ..

theorem dist_comp_le (a b c d : Mat 3 3) :
    dist (a.comp b) (c.comp d) ≤ dist a c * ‖b‖ + ‖c‖ * dist b d := by
  refine (dist_triangle ..).trans (add_le_add (dist_comp_right ..) ?_)
  rw [dist_eq_norm_sub, ← ContinuousLinearMap.comp_sub, dist_eq_norm_sub]
  exact c.opNorm_comp_le _

namespace Price
variable {f g : R3 → R3} {s : Set R3} {r P Q D : ℝ}

theorem mono (h : Price f s r P) (hp : P ≤ Q) : Price f s r Q :=
  ⟨h.pos, h.one.trans hp, fun x hx => (h.rate x hx).shrink (by bill [h.one, hp]),
    fun x y hx hy => (h.across x y hx hy).trans (by bill [h.one, hp])⟩

theorem sub (h : Price f s r P) {s' : Set R3} (hi : s' ⊆ s) : Price f s' r P :=
  ⟨h.pos, h.one, fun _ hx => h.rate _ (hi hx), fun _ _ hx hy => h.across _ _ (hi hx) (hi hy)⟩

theorem congr (h : Price f s r P) (hs : IsOpen s) (he : EqOn g f s) : Price g s r P where
  pos := h.pos
  one := h.one
  rate x hx := (h.rate x hx).congr <| (he.eventuallyEq_of_mem (hs.mem_nhds hx)).comp_tendsto
    (show Tendsto (fun y => x + axis r y) (𝓝 0) (𝓝 x) by
      simpa [ContinuousAt] using! continuousAt_const (y := x) |>.add
        ((axis r).continuous.continuousAt (x := 0)))
  across x y hx hy := by
    unfold frame
    rw [(he.eventuallyEq_of_mem (hs.mem_nhds hx)).fderiv_eq,
      (he.eventuallyEq_of_mem (hs.mem_nhds hy)).fderiv_eq, he hx, he hy]
    exact h.across _ _ hx hy

theorem diff (h : Price f s r P) (x) (hx : x ∈ s) : DifferentiableAt ℝ f x := by
  have hd : DifferentiableAt ℝ (fun y => f (x + axis r y)) (axis r⁻¹ (x - x)) := by
    simpa using (h.rate x hx).diff
  simpa [Function.comp_def, axis_cancel h.pos.ne'] using hd.comp (f := fun y => axis r⁻¹ (y - x)) x
    ((axis r⁻¹).differentiableAt.comp x (differentiableAt_id.sub_const x))

theorem frame_norm (h : Price f s r P) (x) (hx : x ∈ s) :
    ‖frame f r x‖ ≤ 4 * P ^ 2 := by
  have g : HasFDerivAt (fun y => f (x + axis r y)) (frame f r x) 0 :=
    HasFDerivAt.comp 0
      (show HasFDerivAt f (fderiv ℝ f x) (x + axis r 0) by
        simpa using (h.diff x hx).hasFDerivAt)
      ((axis r).hasFDerivAt.const_add x)
  rw [← g.fderiv]
  exact (h.rate x hx).jac_norm.trans (by bill [h.one])

theorem add (h : Price f s r P) (v : R3) : Price (fun x => v + f x) s r P where
  pos := h.pos
  one := h.one
  rate x hx := (h.rate x hx).const_add v
  across x y hx hy := by
    rw [dist_add_left]
    simpa [frame] using h.across x y hx hy

/-- The depth need only be given up to bounded factors. -/
theorem depth (h : Price f s r P) {r' : ℝ} (hd : 1 ≤ D ∧ Within D r' r) :
    Price f s r' (4 * P * D ^ 2) := by
  let L := axis (r' / r)
  have hn : ‖L‖ ≤ 4 * D ^ 2 := by
    unfold L
    bill [hd, h.pos]
  have he x : axis r (L x) = axis r' x := by
    rw [axis_mul, mul_div_cancel₀ _ h.pos.ne']
  refine ⟨by bill [hd, h.pos], by bill [hd, h.one], ?_, ?_⟩
  · intro x hx
    have g := h.rate x hx
    rw [← L.map_zero] at g
    simpa only [he] using g.weaken (B := 4 * P * D ^ 2) (by bill [hd, h.one]) |>.comp
      ((Rate.clm L 0 (r := (4 * P * D ^ 2)⁻¹) (by bill [hd, h.one])).weaken
        (by bill [hn, hd, h.one]))
  · have fm x : frame f r' x = (frame f r x).comp L :=
      ContinuousLinearMap.ext fun y => congrArg (fderiv ℝ f x) (he y).symm
    intro x y hx hy
    rw [fm, fm]
    exact (dist_comp_right ..).trans (by bill [hd, hn, h.across x y hx hy, h.one])

theorem post (h : Price f s r P) {m : Motion} (g : Cost m Q) (t) :
    Price (m t ∘ f) s r ((4 * P * Q) ^ 10) := by
  refine ⟨h.pos, by bill [h.one, g.one], ?_, ?_⟩
  · intro x hx
    exact (((h.rate x hx).shrink (by bill [h.one, g.one])).post (g.slice t _)).weaken
      (by bill [h.one, g.one])
  · have fm x (hx : x ∈ s) :
        frame (m t ∘ f) r x = (fderiv ℝ (m t) (f x)).comp (frame f r x) := by
      rw [frame, fderiv_comp x (m.diff t _) (h.diff x hx)]
      rfl
    intro x y hx hy
    rw [fm x hx, fm y hy, Function.comp_apply, Function.comp_apply]
    exact (dist_comp_le ..).trans (by
      bill [h.one, g.one, h.frame_norm x hx, h.across x y hx hy,
        g.lip_back t (f x) (f y), g.jac_norm t (f y), g.jac_lip t (f x) (f y)])

end Price

end VorticityPreparation.LayerGeneration.Layout

end

end OAI.MathematicalPhysics.NavierStokes

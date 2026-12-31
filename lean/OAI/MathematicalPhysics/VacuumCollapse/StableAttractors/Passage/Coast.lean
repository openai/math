module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Dawn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthBarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCausal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindDecode
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWindHorizon
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Coasting close to the marked generator

**Main result:** `Calm.coast`. Portion of Kit.2: avoiding both exceptional
directions (zero angular label; hit on Γ). We use a site even closer
in angle to Γ in the collar scaling. Specifically, put the whole
position offset at order σ², pairing comparably and positively with
the generator momentum. The site is just inside. Launch there with
angular miss r (distance of unit momentum from the pole) small but
at least order σ. Then both exceptions are avoided, and we stay near
until crossing to outside. See `Coast`, `Floats` for precise conclusions,
including two signs used downstream. For brevity:

* tide = gap (negative inside); glide = flow; tack = flow with momentum
  renormalized at endpoint. Track = flow segment, crew = generator.

Rather than computing parabolic-limit rays, allow even very long
future coasting times throughout the proof. For infinitesimal launches
(`Offset`, `Floe`) we argue:

1. Y label at the launch is nonzero by first-order variation
   (sky rank). This is the easy exception.
2. While the ray is still on or inside the horizon and not too far
   from the pole, the phase (after normalizing) limits to the pole
   in local units and there is no hit on Γ (`within`). Cases:
   - bounded duration: for no-hit use linearized disconjugacy;
     for infinitesimal duration use velocity comparison instead;
   - infinite past: `Drifts.tail_approach` (also of independent
     interest, with station variation); no hit by barrier;
   - infinite future: `future` (heart of the proof). Use the
     late phase to look at a zoom sample at the launch epoch; it tends
     to the label of the limiting late phase. Curiously, the *early*
     position being so small controls even the *late* position: the
     weight count `reset_detect` forces zero position label there!
     Thus the limiting late phase is the pole, by barriers and
     horizon-label uniqueness (`pole_of_label`). At a putative hit
     one can zoom further into the late phase (sky secant); `reset_detect`
     again inhibits position label to leading order, but this time
     it must appear by sky rank.
3. Hence the phase never strays while on or inside (first exit, `close`).

Also: in the course of proving the position-label criterion
we get `Calm.aim_past`, of use in Passage aiming.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

open scoped Accelerate FastAdditive

noncomputable section

open Set

open scoped Price
open Cyl
open Ray Wedge Lanes Filter Topology

variable {c : Source.Config} {S : Station c} {T : ℋ (Station c)} {B : ℋ ℝ}

public section

lemma scaled_pair {x : ℋ (X 3)} {v w : X 3} {a b : ℋ ℝ}
    (h : Cv (a • x) v) (k : Cv (b • x) w) (p : X 3) :
    (p ⬝ᵥ v) • w = (p ⬝ᵥ w) • v := by
  have hp := Cv.constC p
  refine ((hp.dotC h).smulC k).eqC ((hp.dotC k).smulC h) (Ev.all ?_)
  intro _
  rw [dotProduct_smul, dotProduct_smul, smul_smul, smul_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  price only

lemma Drifts.tail_depth (d : Drifts S T B) {t u : ℋ ℝ} {u₀ : ℝ}
    (hu : Cv (u - B) u₀) (ht : Follows (t - B) atBot) :
    Cv (depth T.zoom.b u t) 0 := by
  have h : Cv (depth S.v u t) 0 :=
    Real.tendsto_exp_atBot.comp ((bot_right ht hu).const_mul_atBot d.base.κ)
  refine h.congr_ev ?_
  change Ev (_ = depth T.v u t)
  evt [d.v] with e
  rw [e]

/-! ### Gap barriers -/

abbrev tide (S : Station c) (u : ℝ) (z : Phase 3) := gap (S.H .inner) (event u z)

abbrev glide (S : Station c) := flow (S.G .inner) 0

abbrev tack (S : Station c) := dflow (S.G .inner)

abbrev Track (S : Station c) (u t : ℝ) (z : Phase 3) :=
  Segment (S.G .inner) u t z (tube 1)

abbrev Crew (S : Station c) (u : ℝ) (z : Phase 3) :=
  Gen S.G S.H .inner u z

namespace Calm
variable (h : Calm S) {u s t : ℝ} {z : Phase 3}
include h

lemma tide_nonneg (hs : Track S u t z) (ht : u ≤ t) (ha : 0 ≤ tide S u z) :
    0 ≤ tide S t (glide S u t z) :=
  h.world.barrier ht hs ha

lemma tide_pos (hs : Track S u t z) (ht : u ≤ t) (ha : 0 < tide S u z) :
    0 < tide S t (glide S u t z) := by
  have hg : GoodSide 1 _ _ := (h.world.side .inner).of_le (by decide)
  have k := ((h.world.hor .inner).of_le (by decide)).barrier_strict hg
    (le_segment hg.regular ht hs)
  simp only [Side.sign, neg_one_mul, neg_neg_iff_pos] at k
  exact k ha

lemma tide_crew (hs : Track S u t z) (hne : u ≠ t) (ha : tide S u z = 0)
    (hb : tide S t (glide S u t z) = 0) :
    Crew S u z :=
  ⟨h.world, ((h.world.hor2 .inner).barrier_segment (h.world.side2 .inner)
    hs hne ha).1 hb⟩

lemma tide_after (hs : Track S u t z) (ht : u < t) (ha : tide S u z = 0)
    (hn : ¬ Crew S u z) : 0 < tide S t (glide S u t z) :=
  (h.tide_nonneg hs ht.le ha.ge).lt_of_ne' fun e => hn (h.tide_crew hs ht.ne ha e)

lemma tide_before (hs : Track S u s z) (ht : Track S u t z) (hle : s ≤ t)
    (ha : tide S t (glide S u t z) ≤ 0) : tide S s (glide S u s z) ≤ 0 := by
  by_contra! k
  have w := h.tide_pos (hs.change ht) hle k
  exact not_lt_of_ge ha (by simpa only [glide, hs.flows.flow_change ht.flows] using w)

lemma tide_backward (hs : Track S u t z) (hle : t ≤ u)
    (ha : tide S u z < 0) : tide S t (glide S u t z) < 0 := by
  by_contra! k
  have w := h.tide_nonneg hs.symm hle k
  exact ha.not_ge (by simpa only [glide, hs.flows.flow_symm] using w)

lemma tide_pole (e : z.1 = (pole S u).1) : tide S u z = 0 := by
  change gap _ (X.cons _ z.1) = _
  rw [e]
  exact h.zero u

/-! ### Zero position label -/

variable {r : ℝ}

/-- With position label zero one may perturb the ray slightly to hit
the marked position on any sufficiently early slice. -/
lemma aim_past (hz : S.zoom.Basin u z) (hx : len z.1 < 1)
    (hl : (S.zoom.label r u z).1 = 0)
    {v : ℋ ℝ} (hv : Follows v atBot) :
    ∃ w : ℋ (Phase 3), Cv w z ∧ Ev ((glide S u v w).1 = (S.mark.z v).1) := by
  have j : ∀ w : ℋ (Phase 3), Cv w z →
      CvJet 1 (fun p => S.zoom.sample r u p v) w (S.zoom.label r u) z :=
    fun _ hw => (h.soft.zero.tail (Cv.zero_centerC r) (Cv.zero_centerC u)
      hw (by simpa only [sub_zero] using hv) hx hz).right.right
  obtain ⟨w, hw, he⟩ := CvJet.exists_cv_preimage j (h.decodes.label_bijective hz r).2 (Cv.constC _)
  refine ⟨w, hw, ?_⟩
  evt [he] with he
  exact h.sample_zero_iff.mp ((congrArg Prod.fst he).trans hl)

lemma tide_of_label (hz : S.zoom.Basin u z) (hx : len z.1 < 1)
    (hl : (S.zoom.label r u z).1 = 0) :
    0 ≤ tide S u z := by
  obtain ⟨v, hv, hle⟩ := exists_follows (eventually_le_atBot u).frequently
  obtain ⟨w, hw, he⟩ := h.aim_past hz hx hl hv
  apply h.soft.zero.frost.gap_nonneg .inner (Cv.zero_centerC u) hw.fstC (Cv.constC 0)
  have hn : z.2 ≠ 0 := len_pos.mp hz.freq_pos
  evt [hle, he, hw.sndC.neC hn, hw.fstC.lenC.lt_constC hx] with hu e hn hx
  have seg := h.world.backward hx.le hn hu
  by_contra! ha
  exact (h.tide_backward seg hu ha).ne (h.tide_pole e)

lemma len_in (ha : tide S u z ≤ 0) : len z.1 < 1 := by
  have b := (h.world.hor .inner).range (event u z) trivial
  change len z.1 - S.H .inner (event u z) ≤ 0 at ha
  price only [ha, b]

lemma crew_of_label (hz : S.zoom.Basin u z) (ha : tide S u z ≤ 0)
    (hl : (S.zoom.label r u z).1 = 0) :
    Crew S u z := by
  have hx := h.len_in ha
  obtain ⟨t, ht⟩ := exists_lt u
  have hs := h.world.backward hx.le (len_pos.mp hz.freq_pos) ht.le
  have k : tide S t (glide S u t z) ≤ 0 := by
    by_contra! b
    have k := h.tide_pos hs.symm ht.le b
    exact not_lt_of_ge ha (by simpa only [glide, hs.flows.flow_symm] using k)
  refine h.tide_crew hs ht.ne' (ha.antisymm (h.tide_of_label hz hx hl)) (k.antisymm ?_)
  apply h.tide_of_label (r := r) (hz.flow hs.flows) (h.len_in k)
  rw [hz.label_flow hs.flows]
  exact hl

lemma pole_of_label (hz : S.zoom.Basin u z) (ha : tide S u z ≤ 0)
    (hf : freq z = 1) (hl : (S.zoom.label r u z).1 = 0) :
    z = pole S u := by
  have k := h.crew_of_label hz ha hl
  have g := h.gen u
  have e := k.lift.trans (dir_of_freq hf)
  have p : _ = pole S u := g.lift
  have b := h.basin_pole u
  have a := (h.winds.horY_inj r k.fst g.fst (e.symm ▸ hz) (p.symm ▸ b)).mp (by
    unfold Station.horY
    rw [e, p, hl, h.label_pole, h.read_fst])
  rw [← e, ← p]
  rw [← (h.world.hor _).lift_ang, a, (h.world.hor _).lift_ang]

end Calm

lemma Calm.y_diff (h : Calm S)
    {t : ℝ} {p : Phase 3} (hb : S.zoom.Basin t p) (r : ℝ) (v : Phase 3) :
    fderiv ℝ (yLabel S.zoom r t) p v =
      X.tail (fderiv ℝ (S.zoom.label r t) p v).1 := by
  have a := (h.decodes.label_reg hb r).differentiableAt (by decide)
  have e := ((X.tailL 2).hasFDerivAt.comp p a.hasFDerivAt.fst).fderiv
  exact DFunLike.congr_fun e v

lemma raw_neg {z : Phase 3} (hf : 0 < freq z) (hn : (dir z).2 0 < 0) :
    z.2 0 < 0 := by
  rw [← dil_dir z]
  exact mul_neg_of_pos_of_neg hf hn

lemma raw_read_neg {z : Phase 3} (Z : Zoom) (r t : ℝ) (hf : 0 < freq z)
    (hn : (Z.read t t (dir z)).2 0 < 0) : (Z.read r t z).2 0 < 0 := by
  rw [Z.read_change r t, ← dil_dir z, Z.read_dil]
  simp only [dilPhase, dil_first]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (depth_pos ..))
    (mul_neg_of_pos_of_neg hf hn)

end

/-! ### Dilation and reset

Suppose we read a phase far in the past, with reference the late slice.
To rebase (to the early slice itself), we dilate by depth; also restore
the natural frequency scale by another factor depth. This contracts
everything except the first momentum coordinate: see `reset`.
-/

open Station.Winds.Blowdown

namespace Reset

variable {b : Rates} {d : ℋ ℝ} {p : ℋ (Phase 3)} {p₀ : Phase 3}

lemma axis_cv {x : ℋ ℝ} {x₀ : ℝ} (h : Cv x x₀) : Cv (coreQ x) (coreQ x₀) :=
  (Cv.constC 0).pairC (h.consC (Cv.constC 0))

lemma power (hd : Cv d 0) {a : ℝ} (ha : 0 < a) :
    Cv (d ^ a) 0 := by
  simpa only [Real.zero_rpow ha.ne'] using hd.rpow_const (.inr ha.le)

variable {r a : ℋ ℝ} {x v : X 3} {w : X 2}

lemma sq_zero (y : ℋ ℝ) (h : Cv (y ^ 2) 0) : Cv y 0 := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h.sqrt

lemma cv_order_one {Y : ℋ (X 3)} (hr : Cv r 0)
    (hx : Cv (r⁻¹ ^ 2 • Y) x) : Cv (r⁻¹ • Y) 0 := by
  have g := hr.smulC hx
  rw [zero_smul] at g
  refine g.congr_ev (Ev.all ?_)
  intro _
  rw [smul_smul, show r * r⁻¹ ^ 2 = r⁻¹ by price only]

/-- Scalar power count (Y = one coordinate of the position, P = one
transverse momentum component). -/
lemma count (hd : Cv d 0) (hd' : Ev (0 < d))
    {α β v w x p : ℝ} (hm : α < β + β) {Y P : ℋ ℝ}
    (hx : Cv (r⁻¹ ^ 2 * (d ^ α * Y)) x)
    (hv : Cv (a * Y) v) (hn : v ≠ 0)
    (hw : Cv (a * P) w) (hp : Cv P p) :
    Cv (r⁻¹ * (d ^ β * P)) 0 := by
  have g := ((((power hd (sub_pos.mpr hm)).mulC hx).mulC hw).mulC hp).divC hv hn
  simp only [zero_mul, zero_div] at g
  apply sq_zero
  refine g.congr_ev ?_
  evt [hd', hv.neC hn] with h he
  apply (div_eq_iff he).2
  have k : d ^ (β + β - α) * d ^ α = d ^ β * d ^ β := by
    rw [← Real.rpow_add h, sub_add_cancel, Real.rpow_add h]
  rw [mul_left_comm (r⁻¹ ^ 2), ← mul_assoc (d ^ (β + β - α)), k]
  price only

/-- Parabolic comparison across a very long time. If in units at the
late epoch the position is nonzero to leading order (including relative
to transverse momentum), in early units position controls transverse
momentum in the following sense: if position is O(r²), transverse
momentum is o(r). In fact the whole phase is within o(r) of the axis.

Here r is the angular miss. We stipulate also that the whole late-units
measurement p has a macroscopic limit, and use a to extract its finer
signal. In the componentwise count above, `a*Y` has nonzero limit;
with d the depth and α, β the weights for Y, P, use

    (d^β P / r)² = d^(2β-α) * (d^α Y / r²) * (a P) * P / (a Y).
-/
lemma reset_small (hb : Weights b)
    (hd : Cv d 0) (hd' : Ev (0 < d))
    (hp : Cv p p₀) (hr : Cv r 0)
    (hx : Cv (r⁻¹ ^ 2 • (reset b d p).1) x)
    (hv : Cv (a • p.1) v) (hw : Cv (a • X.tail p.2) w) (hn : v ≠ 0) :
    Cv (r⁻¹ • (reset b d p - coreQ (p.2 0))) 0 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have k : Cv (r⁻¹ • ((reset b d p).1 - 0)) 0 := by
    simpa only [sub_zero] using cv_order_one hr hx
  apply k.pairC
  refine tendsto_pi_nhds.2 (Fin.cases ?_ ?_)
  · change Cv (r⁻¹ * ((reset b d p).2 0 - p.2 0)) 0
    refine (Cv.constC 0).congr_ev ?_
    evt [hd'] with h
    rw [reset_keep h, sub_self, mul_zero]
  · intro j
    change Cv (r⁻¹ * ((reset b d p).2 j.succ - 0)) 0
    have hm : wt b i < (1 - αs b j) + (1 - αs b j) := by
      price only [hb j, hb.wt_mem i]
    have g := count (Y := p.1 i) (P := p.2 j.succ) (a := a) (r := r)
      hd hd' hm (hx.coordC i) (hv.coordC i) hi (hw.coordC j) (hp.sndC.coordC j.succ)
    refine g.congr_ev ?_
    evt [hd'] with h
    rw [reset_tail h, sub_zero]

end Reset
open Reset

public section

/-- Infinitely far in the past of a converging launch (with limit in
the zoom basin), directions are infinitesimally close to the pole. -/
lemma Drifts.tail_approach (d : Drifts S T B)
    {u t : ℋ ℝ} {u₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3}
    (hu : Cv (u - B) u₀) (hz : Cv z z₀) (hx : len z₀.1 < 1)
    (hb : S.zoom.Basin u₀ z₀) (ht : Follows (t - B) atBot) :
    Cv (dist (tack T u t z) (pole T t)) 0 := by
  obtain ⟨A, t₀, f, ht₀⟩ := d.anchor t
  let a := (S.zoom.label u₀ u₀ z₀).2 0
  have hs := (d.tail hu hu hz ht hx hb).val
  have hd' : Ev (0 < depth T.v u t) := Ev.all (depth_pos ..)
  have k := reset_cv d.base.winds.rates.weights (d.tail_depth hu ht) hd' hs
  have hc : Cv (reset T.v (depth T.v u t) (T.zoom.sample u u z t)) (coreQ a) := by
    refine k.congr_ev ?_
    evt [d.v] with e
    exact congrArg (fun b => reset b (depth T.v u t) (T.zoom.sample u u z t)) e.symm
  obtain ⟨hn, he⟩ := axis_emit d.base.winds t₀ t₀ (hb.label_neg u₀)
  have g := (f.emit ht₀ ht₀ hc).val.dirC hn
  rw [he] at g
  have v : Cv (tack T u t z) (pole S t₀) :=
    g.congr_ev (d.calm.mono fun h => reset_emit h.charted u t _)
  simpa only [dist_self] using v.distC (f.pole_cv ht₀)

/-! ### Coast -/

/-- Position offset requirements, as in `Dry.region`. -/
@[expose] def Slip (S : Station c) (C σ u : ℝ) (x : X 3) : Prop :=
  offset S u x ≤ C * σ ^ 2 ∧
  σ ^ 2 / C ≤ (S.mark.z u).2 ⬝ᵥ (x - (S.mark.z u).1)

/-- The ray avoids the marked generator and stays near until crossing. -/
structure Floats (S : Station c) (near u : ℝ) (z : Phase 3) : Prop where
  basin : S.zoom.Basin u z
  y_ne : yLabel S.zoom u u z ≠ 0
  floats {t} : Track S u t z →
    (S.zoom.sample u u z t).1 ≠ 0 ∧
    (tide S t (glide S u t z) ≤ 0 →
      offset S t (glide S u t z).1 < near ∧
      (glide S u t z).2 0 < 0 ∧ (S.zoom.sample u u z t).2 0 < 0)

structure Coast (S : Station c) (C near a : ℝ) : Prop where
  region {σ u x} : σ ∈ Ioc 0 a → Slip S C σ u x →
    len x < 0.4 ∧ gap (S.H .inner) (X.cons u x) < 0 ∧ offset S u x < near
  launch {σ u} {z : Phase 3} : σ ∈ Ioc 0 a → Slip S C σ u z.1 → freq z = 1 →
    miss S u z.2 ∈ Icc (σ / C) a →
    Floats S near u z

/-! ### Launch secants -/

namespace Drifts
variable (d : Drifts S T @B)
  {u t : ℋ ℝ} {u₀ : ℝ} {x y : ℋ (X 3)} {x₀ : X 3}
  (hu : Cv (u - B) u₀) (ht : Cv (t - B) u₀)
  (hx : Cv x x₀) (hy : Cv y x₀) (hn : x₀ ≠ 0)
  {a : ℋ ℝ} {b : ℝ} {v : X 3}
  (hc : Cv (a * (t - u)) b) (hv : Cv (a • (y - x)) v)
include d hu ht hx hy hc hv

/-- Step for an echo-periodic observable. -/
lemma echo_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} (hf : CAt 1 f (X.cons u₀ x₀)) (p : Periodic f S.L) :
    Cv (f (X.cons u x)) (f (X.cons u₀ x₀)) ∧
    Cv (a • (f (X.cons t y) - f (X.cons u x)))
      (fderiv ℝ f (X.cons u₀ x₀) (X.cons b v)) := by
  have hw : Cv (a • (X.cons (t - B) y - X.cons (u - B) x)) (X.cons b v) := by
    simpa only [← X.cons_sub, sub_sub_sub_cancel_right, ← X.cons_smul] using hc.consC hv
  have k := CvJet.secant (fun _ h => CvJet.fixed hf h) (hu.consC hx) (ht.consC hy) hw
  have c := (hu.consC hx).post hf.continuousAt
  obtain ⟨n, rfl⟩ := d.shift
  simp only [sub_eq_add_neg, fun n => (p.int_mul n).neg.cons] at c k ⊢
  exact ⟨c, k⟩

include hn in
lemma gap_step :
    Cv (a * (gap (S.H .inner) (X.cons t y) - gap (S.H .inner) (X.cons u x)))
      (fderiv ℝ (gap (S.H .inner)) (X.cons u₀ x₀) (X.cons b v)) := by
  have hreg : CAt 1 _ (X.cons u₀ x₀) :=
    ((d.base.world.hor .inner).reg_gap (x := X.cons u₀ x₀)
      trivial (len_pos.mpr hn)).of_le (by decide)
  refine (d.echo_step hu ht hx hy hc hv hreg ?_).2
  intro z
  unfold gap rad
  rw [d.base.opt.horPeriodic _ z]
  simp

end Drifts

lemma Calm.pole_in (h : Calm S) {u : ℝ} {v : X 3}
    (hv : 0 < (pole S u).2 ⬝ᵥ v) :
    fderiv ℝ (gap (S.H .inner)) (event u (pole S u)) (X.cons 0 v) < 0 := by
  have g := h.genPole u
  obtain ⟨b, hb, e⟩ := g.prop_normal
  rw [(h.world.hor .inner).fderiv_gap (x := event u (pole S u)) (by decide) trivial g.pos,
    ← X.cons_tail (normal _ _ _), X.dot_cons, e, smul_dotProduct]
  change -1 * (_ * 0 + b * _) < 0
  price only [hb, hv]

end

/- Auxiliary arguments on a single infinitesimal launch.
 * Offset: the launch position x at time u, infinitesimally close
   to the pole with leading part of the offset directed inside.
 * Floe: also choose a direction; r is the angular miss, nonzero
   infinitesimal. Position offset is O(r²).
 * The anchor B is chosen so u - B has limit u₀. In the return
   argument we also use a second anchor A for t.
-/

variable {u : ℋ ℝ} {u₀ : ℝ}

structure Offset (S : Station c) (B u : ℋ ℝ) (u₀ : ℝ) (x : ℋ (X 3)) : Prop where
  d : Drifts S S B
  time : Cv (u - B) u₀
  pos : Cv x (pole S u₀).1
  inward : ∃ a : ℋ ℝ, ∃ v : X 3, Ev (0 < a) ∧ 0 < (pole S u₀).2 ⬝ᵥ v ∧
    Cv (a • (x - (pole S u).1)) v

namespace Offset
variable {x : ℋ (X 3)} (f : Offset S B u u₀ x)
include f

lemma h : Calm S := f.d.base

lemma g : Crew S u₀ (pole S u₀) := f.h.genPole u₀

lemma poleCv : Cv (pole S u) (pole S u₀) := f.d.pole_cv f.time

lemma inside : Ev (gap (S.H .inner) (X.cons u x) < 0) := by
  obtain ⟨a, v, ha, hn, hv⟩ := f.inward
  have k := f.d.gap_step f.time f.time f.poleCv.fstC f.pos f.g.fst
    (show Cv (a * (u - u)) 0 by simp only [sub_self, mul_zero]; exact Cv.constC _) hv
  evt [ha, k.lt_constC (f.h.pole_in hn)] with ha k
  have e : gap (S.H .inner) (X.cons u (pole S u).1) = 0 := f.h.zero u
  price only [ha, k, e]

lemma region {near : ℝ} (hn : 0 < near) :
    Ev (len x < 0.4 ∧ gap (S.H .inner) (X.cons u x) < 0 ∧ offset S u x < near) := by
  have a := f.pos.lenC.lt_constC (show _ < 0.4 by price only [f.g.range])
  have k : Cv (offset S u x) 0 := by
    simpa only [dist_self] using! f.pos.distC f.poleCv.fstC
  exact a.and (f.inside.and (k.lt_constC hn))

omit f in
lemma cv_scaled {a : ℋ ℝ} {C : ℝ} (ha : Ev (0 ≤ a))
    (hk : Ev (a * offset S u x ≤ C)) :
    ∃ v, Cv (a • (x - (pole S u).1)) v := by
  have k : Ev (a • (x - (pole S u).1) ∈ Metric.closedBall 0 C) := by
    evt [ha, hk] with ha hk
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ha, ← dist_eq_norm]
    exact hk
  obtain ⟨v, _, hv⟩ := exists_cv_mem (isCompact_closedBall ..) k
  exact ⟨v, hv⟩

omit f in
lemma of_slip (d : Drifts S S B) (hu : Cv (u - B) u₀)
    {a σ : ℋ ℝ} {C : ℝ} (hC : 1 < C) (ha : Cv a 0)
    (hn : Ev (σ ∈ Ioc 0 a)) (hs : Ev (Slip S C σ u x)) :
    Offset S B u u₀ x := by
  have hp : Ev (0 < (σ ^ 2)⁻¹) := hn.mono fun h => by price only [h]
  have hσ : Cv σ 0 :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (Cv.constC 0) ha
      (hn.mono fun h => h.1.le) (hn.mono fun h => h.2)
  have hb : Ev ((σ ^ 2)⁻¹ * offset S u x ≤ C) := by
    evt [hn, hs] with hn hs
    rw [inv_mul_le_iff₀ (by price only [hn])]
    price only [hs.1]
  obtain ⟨v, hv⟩ := cv_scaled (hp.mono fun h => h.le) hb
  refine ⟨d, hu, (d.pole_cv hu).fstC.nearC ?_, _, v, hp, ?_, hv⟩
  · have w := (hσ.mulC hσ).smulC hv
    rw [zero_mul, zero_smul] at w
    refine w.congr_ev ?_
    evt [hn] with hn
    rw [← sq, smul_smul, mul_inv_cancel₀ (by price only [hn]), one_smul]
  · have k : 1 / C ≤ (S.mark.z u₀).2 ⬝ᵥ v := by
      apply (Cv.constC _).leC ((d.mark_base hu).sndC.dotC hv)
      evt [hn, hs] with hn hs
      rw [dotProduct_smul, smul_eq_mul]
      rw [le_inv_mul_iff₀ (by price only [hn]), mul_one_div]
      exact hs.2
    change 0 < ((freq (S.mark.z u₀))⁻¹ • (S.mark.z u₀).2) ⬝ᵥ v
    rw [smul_dotProduct, smul_eq_mul]
    price only [hC, k, (d.base.gen u₀).freqPos]

end Offset

/-- Infinitesimal launch hypotheses. -/
structure Floe (S : Station c) (B u : ℋ ℝ) (u₀ : ℝ) (z : ℋ (Phase 3)) : Prop
    extends Offset S B u u₀ z.1 where
  unit : Ev (freq z = 1)
  tiny : Cv (miss S u z.2) 0
  ne : Ev (0 < miss S u z.2)
  quad : ∃ w, Cv ((miss S u z.2)⁻¹ ^ 2 • (z.1 - (pole S u).1)) w

namespace Floe
variable {z : ℋ (Phase 3)}

lemma of_slip (d : Drifts S S B) (hu : Cv (u - B) u₀)
    {a σ : ℋ ℝ} {C : ℝ} (hC : 1 < C) (ha : Cv a 0)
    (hn : Ev (σ ∈ Ioc 0 a)) (hs : Ev (Slip S C σ u z.1))
    (hf : Ev (freq z = 1)) (hm : Ev (miss S u z.2 ∈ Icc (σ / C) a)) :
    Floe S B u u₀ z := by
  have hp : Ev (0 < miss S u z.2) := by
    evt [hn, hm] with hn hm
    price only [hC, hn, hm]
  have hr := tendsto_of_tendsto_of_tendsto_of_le_of_le' (Cv.constC 0) ha
    (hp.mono fun h => h.le) (hm.mono fun h => h.2)
  refine ⟨Offset.of_slip d hu hC ha hn hs, hf, hr, hp, ?_⟩
  refine Offset.cv_scaled (C := C ^ 3) (Ev.all (sq_nonneg _)) ?_
  evt [hs, hm, hn, hp] with hs hm hn hp
  rw [inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hp)]
  have c : 0 < C := zero_lt_one.trans hC
  have k := (div_le_iff₀ c).mp hm.1
  refine hs.1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.1.le k 2) c.le).trans ?_)
  exact le_of_eq (by price only)

variable (f : Floe S B u u₀ z)
include f

lemma cv : Cv z (pole S u₀) :=
  f.pos.pairC (f.poleCv.sndC.dist_zeroC f.tiny)

lemma variation :
    ∃ v : X 3, v ≠ 0 ∧ (pole S u₀).2 ⬝ᵥ v = 0 ∧
      Cv ((miss S u z.2)⁻¹ • (z - pole S u)) (0, v) := by
  obtain ⟨w, hw⟩ := f.quad
  obtain ⟨v, hn, hd, hv⟩ := exists_cv_sky f.cv.sndC f.poleCv.sndC f.unit
    (Ev.all (f.h.freq_pole _)) (f.ne.mono fun h => dist_pos.mp h)
  exact ⟨v, hn, hd, (cv_order_one f.tiny hw).pairC hv⟩

lemma tide_neg : Ev (tide S u z < 0) := f.inside

lemma basin : Ev (S.zoom.Basin u z) :=
  f.d.basin f.time f.cv f.g.lt (f.h.basin_pole _)

lemma y_ne : Ev (yLabel S.zoom u u z ≠ 0) := by
  obtain ⟨v, hn, hd, hv⟩ := f.variation
  have j : ∀ w : ℋ (Phase 3), Cv w (pole S u₀) →
      CvJet 1 (yLabel S.zoom u u) w (yLabel S.zoom u₀ u₀) (pole S u₀) :=
    fun _ hw => (f.d.y f.time f.time hw f.g.lt (f.h.basin_pole _)).right.right
  have k := (CvJet.secant j f.poleCv f.cv hv).neC
    (fun e => hn (f.h.y_rank _ _ hd e))
  evt [k] with k
  intro e
  apply k
  rw [f.h.y_pole, e, sub_self, smul_zero]

lemma read_pos {p : ℋ (Phase 3)} (he : Ev (dir (S.zoom.emit u u p) = z)) :
    ∃ x, Cv ((miss S u z.2)⁻¹ ^ 2 • p.1) x := by
  obtain ⟨w, hw⟩ := f.quad
  have k := CvJet.secant (fun _ h =>
    (f.d.read f.time f.time (h.pairC f.poleCv.sndC)).right.right.left.fst)
    f.poleCv.fstC f.pos hw
  refine ⟨_, k.congr_ev ?_⟩
  evt [he] with he
  have e : (z.1, (pole S u).2).1 = (S.zoom.emit u u p).1 := by rw [← he]; rfl
  change _ • ((S.zoom.read u u _).1 - (S.zoom.read u u (pole S u)).1) = _
  rw [f.h.read_fst, sub_zero, read_spatial _ _ _ e, f.h.charted.read_emit]

/-- The key incompatibility. A late-reference sampled phase p whose
reset emits our launch direction cannot have nonzero position to
leading order with transverse momentum not dominant: resetting would
lose all deviation from the axis at scale r. -/
lemma reset_detect {d : ℋ ℝ} {p : ℋ (Phase 3)} {p₀ : Phase 3}
    {a : ℋ ℝ} {v : X 3} {w : X 2}
    (hd : Cv d 0) (hd' : Ev (0 < d))
    (hp : Cv p p₀) (hn : p₀.2 0 < 0)
    (he : Ev (dir (S.zoom.emit u u (reset S.v d p)) = z))
    (hv : Cv (a • p.1) v) (hw : Cv (a • X.tail p.2) w) :
    v = 0 := by
  by_contra h
  obtain ⟨x, hx⟩ := f.read_pos he
  have hb := f.h.winds.rates.weights
  have k := reset_small hb hd hd' hp f.tiny hx hv hw h
  have hc := hp.sndC.coordC 0
  let q := coreQ (p₀.2 0)
  have hg : (S.zoom.emit u₀ u₀ q).2 ≠ 0 := (axis_emit f.h.winds u₀ u₀ hn).1
  have j : ∀ s : ℋ (Phase 3), Cv s q →
      CvD (fun w => dir (S.zoom.emit u u w)) s
        (fun w => dir (S.zoom.emit u₀ u₀ w)) q := by
    intro s hs
    have a := (f.d.emit f.time f.time hs).right.right
    exact a.toCvD.post (CvJet.fixed ((dir_reg hg).of_le (by decide)) a.val).toCvD
  have b := CvD.secant j (axis_cv hc) (reset_cv hb hd hd' hp) k
  rw [ContinuousLinearMap.map_zero] at b
  obtain ⟨v', hvn, _, hcv⟩ := f.variation
  have e : Cv ((miss S u z.2)⁻¹ • (z - pole S u)) 0 := by
    refine b.congr_ev ?_
    evt [he, hc.lt_constC hn] with e n
    rw [e, (axis_emit f.h.winds _ _ n).2]
  exact hvn (tendsto_nhds_unique hcv.sndC e.sndC)

variable {t : ℋ ℝ} {t₀ : ℝ}

/-! ### The return argument

Compare the launch and the late current phase, by looking back from
the latter. Reset detection says the sampled position vanishes to
leading order. First, at macroscopic order this ensures we do not
leave the vicinity of the pole until strictly outside.
-/

omit f in
private lemma endpoint_ne {S : Station c} (h : Calm S)
    {u t : ℝ} {z : Phase 3} (hs : Track S u t z) (hn : tide S u z < 0) :
    tack S u t z ≠ pole S t := by
  intro e
  have k : tack S t u (tack S u t z) = dir z := hs.flows.dflow_symm
  rw [e, tack, h.dflow] at k
  have e := congrArg Prod.fst k.symm
  exact hn.ne (h.tide_pole e)

lemma future {A : ℋ ℝ} {q₀ : Phase 3}
    (hs : Ev (Track S u t z)) (ha : Ev (tide S t (glide S u t z) ≤ 0))
    (hf : Follows (u - t) atBot)
    (k : Drifts S S A) (ht : Cv (t - A) t₀)
    (hq : Cv (tack S u t z) q₀) (b : S.zoom.Basin t₀ q₀) :
    q₀ = pole S t₀ ∧ Ev ((tack S u t z).1 ≠ (pole S t).1) := by
  let q : ℋ (Phase 3) := tack S u t z
  let σ : ℋ (Phase 3) := S.zoom.sample t t q u
  have hu := bot_right' hf ht
  have hunit : Ev (freq q = 1) := hs.mono fun g => g.flows.freq_dflow
  have hn : tide S t₀ q₀ ≤ 0 := k.frost.gap_nonpos .inner ht hq.fstC (Cv.constC 0) ha
  have j : ∀ p : ℋ (Phase 3), Cv p q₀ →
      CvJet 1 (fun w => S.zoom.sample t t w u) p (S.zoom.label t₀ t₀) q₀ :=
    fun _ hp => (k.tail ht ht hp hu (f.h.len_in hn) b).right.right
  have p := (j q hq).val
  have detect {a : ℋ ℝ} {v : X 3} {w : X 2}
      (hv : Cv (a • σ.1) v) (hw : Cv (a • X.tail σ.2) w) : v = 0 := by
    refine f.reset_detect (k.tail_depth ht hu) (Ev.all (depth_pos ..))
      p (b.label_neg t₀) ?_ hv hw
    evt [hs, f.unit] with g e
    exact (reset_emit f.h.charted t u (glide S t u q)).trans
      (g.flows.dflow_symm.trans (dir_of_freq e))
  -- Detection 1: at unit scale.
  have eq : q₀ = pole S t₀ := by
    have v := (Cv.constC (1 : ℝ)).smulC p.fstC
    rw [one_smul] at v
    exact f.h.pole_of_label b hn (hq.freqC.eq_constC hunit)
      (detect v ((Cv.constC (1 : ℝ)).smulC p.sndC.tailC))
  subst q₀
  refine ⟨rfl, Ev.not_iff.mpr fun he => ?_⟩
  -- Detection 2: at a hit on Γ take a secant on the sky.
  have ne : Ev (q.2 ≠ (pole S t).2) := by
    evt [he, hs, f.tide_neg] with he hs ht
    exact fun e => endpoint_ne f.h hs ht (Prod.ext he e)
  obtain ⟨v, vn, hd, cv⟩ := exists_cv_sky hq.sndC (k.pole_cv ht).sndC hunit
    (Ev.all (f.h.freq_pole _)) ne
  let a : ℋ ℝ := (dist q.2 (pole S t).2)⁻¹
  have hv : Cv (a • (q - pole S t)) (0, v) := by
    refine ((Cv.constC 0).pairC cv).congr_ev ?_
    evt [he] with he
    exact Prod.ext (by simp only [q, Prod.smul_fst, Prod.fst_sub, he, sub_self, smul_zero]) rfl
  let w := fderiv ℝ (S.zoom.label t₀ t₀) (pole S t₀) (0, v)
  have c := CvJet.secant j (k.pole_cv ht) hq hv
  have cx : Cv (a • σ.1) w.1 := by
    simpa only [Prod.smul_fst, Prod.fst_sub, f.h.sample_pole, f.h.read_fst, sub_zero] using c.fstC
  have cw : Cv (a • X.tail σ.2) (X.tail w.2) := by
    refine c.sndC.tailC.congr_ev (Ev.all ?_)
    intro _
    obtain ⟨s, _, e⟩ := f.h.axis t t
    rw [f.h.sample_pole, e]
    change a • (X.tail σ.2 - 0) = _
    rw [sub_zero]
  refine vn (f.h.y_rank t₀ t₀ hd ?_)
  rw [f.h.y_diff b, detect cx cw]
  rfl

/-! ### Bounded duration -/

section Bounded

lemma pole_flow (ht : Cv (t - B) t₀)
    {p : ℋ (Phase 3)} (hp : Cv p (pole S u₀)) :
    CvJet 1 (glide S u t) p (glide S u₀ t₀) (pole S u₀) := by
  have seg := f.g.seg t₀
  have hs := f.d.frost.segment_ev .inner f.time hp ht seg f.g.lt (f.g.along _).lt
  exact (f.d.flow_jet .inner f.time hp ht f.g.snd hs).right.right

lemma limited_near (ht : Cv (t - B) t₀) :
    Cv (dist (tack S u t z) (pole S t)) 0 := by
  have k : Cv (tack S u t z) (tack S u₀ t₀ (pole S u₀)) :=
    (f.pole_flow ht f.cv).val.dirC (f.g.along _).snd
  simpa only [tack, f.h.dflow, dist_self] using k.distC (f.d.pole_cv ht)

lemma finite_disjoint (ht : Cv (t - B) t₀) (he : t₀ ≠ u₀)
    (ha : Ev ((glide S u t z).1 = (pole S t).1)) : False := by
  obtain ⟨v, hn, hd, hv⟩ := f.variation
  have k := (CvJet.secant (fun _ => f.pole_flow ht) f.poleCv f.cv hv).fstC
  refine hn ((vert_iff (f.g.seg t₀).flows).mp (f.g.vert he) v hd (k.eq_constC ?_))
  evt [ha] with ha
  simp only [Prod.smul_fst, Prod.fst_sub, ha, glide, f.h.pos_pole]
  change _ • ((pole S t).1 - (pole S t).1) = (0 : X 3)
  rw [sub_self, smul_zero]

/-- For infinitesimal elapsed time: the launch position offset
would have to be canceled by the difference in steps to the current
slice. But to leading order that difference is tangential. -/
lemma tiny_disjoint (ht : Cv (t - B) u₀) (hle : Ev (u < t))
    (ha : Ev ((glide S u t z).1 = (pole S t).1)) : False := by
  obtain ⟨v, hn, hd, hv⟩ := f.variation
  obtain ⟨a, w, _, hp, hw⟩ := f.inward
  have hsc := cv_inv_span (hle.mono fun h => h.ne')
  let v' := fderiv ℝ (heading (S.G .inner) u₀) (pole S u₀) (0, v)
  have k := f.d.step_pair f.time ht f.cv f.g.lt f.g.snd hsc f.poleCv hv
  rw [one_smul] at k
  have k' : Cv ((-((t - u)⁻¹ * (miss S u z.2)⁻¹)) • (z.1 - (pole S u).1)) v' := by
    refine k.congr_ev ?_
    evt [ha] with ha
    have e : (glide S u t z).1 = (glide S u t (pole S u)).1 :=
      ha.trans (f.h.pos_pole u t).symm
    unfold glide at e
    rw [e, sub_self, zero_sub, smul_smul, smul_neg, neg_smul]
  have e := scaled_pair hw k' (pole S u₀).2
  have hg : GoodAt 2 _ (event u₀ (pole S u₀)) :=
    (f.h.world.side2 .inner).good _ f.g.lt.le
  have he : (pole S u₀).2 ⬝ᵥ v' = 0 := steer_tangent hg f.g.snd v
  rw [he, zero_smul] at e
  exact (steer_ne hg f.g.snd hd hn) ((smul_eq_zero.mp e).resolve_left hp.ne')

end Bounded

omit f in
lemma aperture (h : Calm S) :
    ∃ a > (0 : ℝ), ∀ (t : ℝ) (p : Phase 3),
      dist p (pole S t) ≤ a → S.zoom.Basin t p := by
  apply exists_small
  intro a ha _
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro t p hk
  obtain ⟨A, t₀, k, ht⟩ := h.soft.anchor t
  have hc : Cv (dist p (pole S t)) 0 :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (Cv.constC _) ha
      (Eventually.of_forall fun _ => dist_nonneg) hk
  exact k.basin ht ((k.pole_cv ht).dist_zeroC hc) (h.genPole t₀).lt (h.basin_pole _)

/-! ### First exit -/

section Along

variable (hs : Ev (Track S u t z)) (ha : Ev (tide S t (glide S u t z) ≤ 0))
include hs ha

lemma within {e : ℝ}
    (hb : ∀ t p, dist p (pole S t) ≤ e → S.zoom.Basin t p)
    (he : Ev (dist (tack S u t z) (pole S t) ≤ e)) :
    Cv (dist (tack S u t z) (pole S t)) 0 ∧ Ev ((glide S u t z).1 ≠ (pole S t).1) := by
  have before (h : Ev (t ≤ u)) : Ev ((glide S u t z).1 ≠ (pole S t).1) := by
    evt [hs, h, f.tide_neg] with hs h n
    exact fun e => (f.h.tide_backward hs h n).ne (f.h.tide_pole e)
  rcases time_cases t u with ⟨s, hv⟩ | hv | hv
  · have ht := f.time.elapsedC hv
    refine ⟨f.limited_near ht, ?_⟩
    by_cases eq : s + u₀ = u₀
    · rcases Ev.or_iff.mp (Ev.all (le_or_gt t u)) with h | h
      · exact before h
      · exact Ev.not_iff.mpr (f.tiny_disjoint (eq ▸ ht) h)
    · exact Ev.not_iff.mpr (f.finite_disjoint ht eq)
  · exact ⟨f.d.tail_approach f.time f.cv f.g.lt (f.h.basin_pole _) (bot_right' hv f.time),
      before ((bot_lt hv).mono fun h => h.le)⟩
  obtain ⟨A, t₀, k, ht⟩ := f.h.soft.anchor t
  obtain ⟨q, _, hq⟩ := exists_cv_mem ((ball_compact 1).prod (ball_compact 1))
    (show Ev (tack S u t z ∈ _) from (ha.and hs).mono fun h =>
      ⟨(f.h.len_in h.1).le, h.2.flows.freq_dflow.le⟩)
  have d := hq.distC (k.pole_cv ht)
  obtain ⟨rfl, ne⟩ := f.future hs ha hv k ht hq (hb _ _ (d.leC cv_const he))
  rw [dist_self] at d
  exact ⟨d, ne⟩

lemma close :
    Cv (dist (tack S u t z) (pole S t)) 0 ∧ Ev ((glide S u t z).1 ≠ (pole S t).1) := by
  obtain ⟨a, hp, hb⟩ := aperture f.h
  refine f.within hs ha hb ?_
  by_contra nh
  have m : Ev (∃ s : ℝ, Track S u s z ∧ tide S s (glide S u s z) ≤ 0 ∧
      dist (tack S u s z) (pole S s) = a) := by
    evt [Ev.not_iff.mpr nh, hs, ha, f.tide_neg, (f.limited_near f.time).lt_constC hp]
      with nk hs ha n k
    have hc : ContinuousOn (fun s => dist (tack S u s z) (pole S s)) (uIcc u t) := by
      intro s hv
      have w : ContinuousAt (pole S) s :=
        (dir_reg (f.h.gen s).snd).continuousAt.comp f.h.mark_cont.continuousAt
      apply ContinuousAt.continuousWithinAt
      exact (hs.mono hv).flows.deriv_dflow.continuousAt.dist w
    obtain ⟨s, hv, e⟩ := intermediate_value_uIcc hc
      (mem_uIcc_of_le k.le (not_le.mp nk).le)
    refine ⟨s, hs.mono hv, ?_, e⟩
    rcases mem_uIcc.mp hv with h | h
    · exact f.h.tide_before (hs.mono hv) hs h.2 ha
    · exact (f.h.tide_backward (hs.mono hv) h.2 n).le
  simp only [Ev.exists_iff, Ev.and_iff] at m
  obtain ⟨s, g, h, k⟩ := m
  exact hp.ne ((f.within g h hb (k.mono fun e => e.le)).1.eq_constC k)

end Along

lemma floats {near : ℝ} (hn : 0 < near) : Ev (Floats S near u z) := by
  refine Ev.imp_iff.mp (f.y_ne.mp (f.basin.mp (Ev.all Floats.mk))) ?_
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun hs => Ev.and_iff.mpr ⟨?_, Ev.imp_iff.mpr ?_⟩
  · apply Ev.not_iff.mpr
    intro he
    have e : Ev ((glide S u t z).1 = (pole S t).1) := he.mono fun h => f.h.sample_zero_iff.mp h
    exact Ev.not_iff.mp (f.close hs (e.mono fun h => (f.h.tide_pole h).le)).2 e
  intro ha
  obtain ⟨A, t₀, k, ht⟩ := f.h.soft.anchor t
  have hp := k.pole_cv ht
  have hq := hp.dist_zeroC (f.close hs ha).1
  have hc : Cv (offset S t (glide S u t z).1) 0 := by
    simpa only [dist_self] using! hq.fstC.distC hp.fstC
  have h1 := (hq.sndC.coordC 0).lt_constC (f.h.neg t₀)
  have h2 := ((k.read ht ht hq).val.sndC.coordC 0).lt_constC (f.h.read_neg t₀ t₀)
  evt [hc.lt_constC hn, h1, h2, hs] with p n n' g
  exact ⟨p, raw_neg g.flows.freq_pos n, raw_read_neg S.zoom u t g.flows.freq_pos n'⟩

end Floe

/-- Uniform launch and coasting estimates. -/
public theorem Calm.coast (h : Calm S) {C near : ℝ}
    (hC : 1 < C) (hn : 0 < near) :
    ∃ a > 0, Coast S C near a := by
  apply exists_small
  intro a ha _
  refine Ev.imp_iff.mp (Ev.imp_iff.mp (Ev.all Coast.mk) ?_) ?_
  · simp only [Ev.forall_iff, Ev.imp_iff]
    intro σ u x hp hs
    obtain ⟨B, u₀, d, hu⟩ := h.soft.anchor u
    exact (Offset.of_slip d hu hC ha hp hs).region hn
  · simp only [Ev.forall_iff, Ev.imp_iff]
    intro σ u z hp hs hf hm
    obtain ⟨B, u₀, d, hu⟩ := h.soft.anchor u
    have f := Floe.of_slip d hu hC ha hp hs hf hm
    exact f.floats hn

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

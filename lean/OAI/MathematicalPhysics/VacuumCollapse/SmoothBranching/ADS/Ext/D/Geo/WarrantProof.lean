module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Sextant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Wind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.StubsReturn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsPulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Knot

/-!
# Checking ordinary annular pens

We verify the placements, gear, solver geometry and weather
criteria; and also facing (across motions and crops). This is a
packaging of the short-chord geometry.

We then check illumination, for the actuator hard apertures at
the relevant poses and angular probes (`AngleTheory`). We show
transversality with the leading common null velocity, and use the
pitch geometry to conclude clearance.

First we prove the pitch estimates along actual short chords,
after rescaling (`Wind`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false

noncomputable section
open scoped Shore

/-!
# Pitch on short chords

The rescaled Jacobian estimate on a chord is for **reading** labels.
Invert to get the velocity estimate in the meridian null frame.
-/

section
namespace Vane
open ZoomCalc DSL T.Glide Matrix

variable [Zoom]

/-! ## Inverting pitch estimates -/

/-- Model coordinates of the velocity. -/
private def tip (k : K) : Vec K := ![1, k^2/2, -k, 0]

private def back (k : K) : Mat K :=
  !![0, 0, 0, 1; 1, -k, 0, k^2/2; 0, 1, 0, -k; 0, 0, 1, 0]

private def lin (x : Vec K) (a b c d : K) :=
  a*x 0 + b*x 1 + c*x 2 + d*x 3

private theorem row (A : Mat K) (x : Vec K) (i) :
    (A *ᵥ x) i = lin x (A i 0) (A i 1) (A i 2) (A i 3) :=
  Fin.sum_univ_four (fun j => A i j * x j)

private theorem back_yaw (k : K) (x : Vec K) :
    back k *ᵥ Chord.yawModel k *ᵥ x = x := by
  let y := Chord.yawModel k *ᵥ x
  have a : y 0 = lin x (k^2/2) 1 k 0 := row _ x 0
  have b : y 1 = lin x k 0 1 0 := row _ x 1
  have c : y 2 = lin x 0 0 0 1 := row _ x 2
  have d : y 3 = lin x 1 0 0 0 := row _ x 3
  funext i
  rw [row]
  fin_cases i
  · change lin y 0 0 0 1 = x 0
    simp only [lin, zero_mul, one_mul, d, zero_add, add_zero]
  · change lin y 1 (-k) 0 (k^2/2) = x 1
    simp only [lin, a, b, d]
    ring
  · change lin y 0 1 0 (-k) = x 2
    simp only [lin, b, d]
    ring
  · change lin y 0 0 1 0 = x 3
    simp only [lin, zero_mul, one_mul, c, zero_add, add_zero]

private theorem back_price {k : K} (hk : Price 0 k) : Price 0 (back k) := by
  rw [back]
  zprice [hk]

private theorem tip_price {k : K} (hk : Price 0 k) : Price 0 (tip k) := by
  rw [tip]
  zprice [hk]

private theorem solve {k : K} (hk : Price 0 k)
    {Y : Mat K} {r : ℝ} (hr : 0 < r) (hy : Price r (Y - Chord.yawModel k)) :
    ∃ x : Vec K, Price r (x - tip k) ∧ Y *ᵥ x = Pi.single 3 1 := by
  have error {x : Vec K} {p : ℝ} (hx : Price p x) :
      Price (r+p) (back k *ᵥ Y *ᵥ x - x) := by
    have h := (back_price hk).mulVec (hy.mulVec hx)
    rwa [zero_add, sub_mulVec, mulVec_sub,
      back_yaw] at h
  have reflects {x : Vec K} {p} (hx : ExactPrice p x) :
      ExactPrice p (back k *ᵥ Y *ᵥ x) := by
    have h := hx.add ((error hx.price).high (lt_add_of_pos_left p hr))
    rwa [add_sub_cancel] at h
  have onto : Function.Surjective Y.mulVecLin := by
    apply LinearMap.surjective_of_injective
    intro x y hxy
    by_contra h
    obtain ⟨p, hp⟩ := exists_exact (sub_ne_zero.mpr h)
    apply (reflects hp).ne_zero
    change Y *ᵥ x = Y *ᵥ y at hxy
    rw [mulVec_sub, hxy, sub_self, mulVec_zero]
  obtain ⟨x, hx⟩ := onto (Pi.single 3 1)
  change Y *ᵥ x = _ at hx
  have hb : back k *ᵥ Y *ᵥ x = tip k := by
    rw [hx, mulVec_single_one]
    funext i
    fin_cases i <;> rfl
  have hp : Price 0 x := by
    by_cases h : x = 0
    · exact h.symm ▸ .zero
    obtain ⟨p, hp⟩ := exists_exact h
    exact hp.price_iff.mpr <| (reflects hp).price_iff.mp (hb.symm ▸ tip_price hk)
  refine ⟨x, ?_, hx⟩
  have := (error hp).neg
  rwa [hb, neg_sub, add_zero] at this

/-! ## Velocity in pocket coordinates -/

private def pen (π : K) (x : Vec K) : Vec K :=
  ![x 0, π ^ 2 * x 1, π * x 2, π * x 3]

private theorem pen_eq (π : K) (x : Vec K) :
    diagonal ![1, π^2, π, π] *ᵥ x = pen π x := by
  funext i
  rw [mulVec_diagonal]
  fin_cases i
  · exact one_mul _
  all_goals rfl

private theorem unscale {π : K} (hp : π ≠ 0) {x : Vec K}
    (hx : diagonal ![(π^2)⁻¹, π⁻¹, π⁻¹, 1] *ᵥ x = Pi.single 3 1) :
    x = Pi.single 3 1 := by
  have h' : diagonal ![(π^2)⁻¹, π⁻¹, π⁻¹, 1] *ᵥ Pi.single 3 1 = Pi.single 3 1 := by
    rw [diagonal_mulVec_single, mul_one]
    rfl
  funext i
  have := congrFun (hx.trans h'.symm) i
  rw [mulVec_diagonal, mulVec_diagonal] at this
  refine mul_left_cancel₀ ?_ this
  fin_cases i
  · exact inv_ne_zero (pow_ne_zero _ hp)
  · exact inv_ne_zero hp
  · exact inv_ne_zero hp
  · exact one_ne_zero

private theorem chord {p : Pattern} (h : p.Valid) {q : Chord K} {k y}
    (hq : q.Safe p y k) (hk : Price 0 k) {a} (ha : p.wavy y a) :
    ∃ x, Price (0.5 * p.pitch) (x - tip k) ∧
      q.vel a = frame (p.b.gPocket (q.pos a)) false *ᵥ pen p.d.pi x := by
  obtain ⟨x, hx, eq⟩ := solve hk (mul_pos (by norm_num) h.pitch_pos)
    (hq.yaw (hq.short ha))
  unfold Chord.yaw at eq
  simp only [← mulVec_mulVec, pen_eq] at eq
  have link : q.jac a *ᵥ Pi.single 3 1 = q.vel a := by
    rw [mulVec_single_one]
    change difZ q.pos a (Wing.unit 3) = _
    rw [Knot.unit_last]
    rfl
  refine ⟨x, hx, ?_⟩
  rw [← link, ← unscale h.pi_pos.ne' eq, mulVec_mulVec,
    mul_eq_one_comm.mpr (hq.inverse (h.window ha)), one_mulVec]

/-! ## Consequences for pitch -/

section Consequences
variable {p : ℝ} {k π : K} {x : Vec K}
variable (hp : 0 < p) (hk : Price 0 k) (hπ : Price p π)
  (hx : Price (0.5*p) (x-tip k))

include hp hx in
private theorem tip_head : High 0 (x 0 - 1) :=
  (hx.apply 0).high (mul_pos (by norm_num) hp)

include hp hk hx in
private theorem stem : Price 0 x := by
  have h := (hx.mono (mul_nonneg (by norm_num) hp.le)).add (tip_price hk)
  rwa [sub_add_cancel] at h

include hp hk hπ hx

private theorem pen_head : High 0 (pen π x - Pi.single 0 1) := by
  have h := stem hp hk hx
  apply high_pi_iff.mpr
  intro i
  rw [Pi.sub_apply]
  fin_cases i
  · change High 0 (x 0 - 1)
    exact tip_head hp hx
  · change High 0 (π ^ 2 * x 1 - 0)
    zprice [hp, hπ, h.apply 1]
  · change High 0 (π * x 2 - 0)
    zprice [hp, hπ, h.apply 2]
  · change High 0 (π * x 3 - 0)
    zprice [hp, hπ, h.apply 3]

private theorem pen_dot {w : ℝ} {q : Vec K}
    (h0 : ExactPrice w (q 0)) (h1 : High (w-2*p) (q 1))
    (h2 : High (w-p) (q 2)) (h3 : High (w-p) (q 3)) :
    ExactPrice w (q ⬝ᵥ pen π x) := by
  have h := stem hp hk hx
  have one : ExactPrice 0 (x 0) := by
    have := ExactPrice.one.add (tip_head hp hx)
    rwa [add_sub_cancel] at this
  rw [dotProduct, Fin.sum_univ_four]
  change ExactPrice w (q 0 * x 0 + q 1 * (π ^ 2 * x 1) + q 2 * (π * x 2) + q 3 * (π * x 3))
  refine ExactPrice.add (.add (.add (add_zero w ▸ h0.mul one) ?_) ?_) ?_
  · simpa using h1.mul_price ((hπ.pow 2).mul (h.apply 1))
  · simpa using h2.mul_price (hπ.mul (h.apply 2))
  · simpa using h3.mul_price (hπ.mul (h.apply 3))

end Consequences

/-! ## Sign at a reversal -/

private def d : Mat K := diagonal ![-1, -1, 1, -1]

private theorem dd : d * d = 1 := by
  rw [d, diagonal_mul_diagonal]
  convert diagonal_one (n := Fin 4) (α := K) using 1
  congr 1
  funext i
  fin_cases i <;> simp

private def j : Mat K := diagonal ![1, 1, 1, -1]

private theorem j_price : Price 0 j := by
  intro a b
  rw [j, diagonal_apply]
  split
  · fin_cases a
    · exact Price.one
    · exact Price.one
    · exact Price.one
    · exact Price.one.neg
  · exact .zero

private theorem j_tip (k : K) : j *ᵥ tip k = tip k := by
  funext i
  rw [j, mulVec_diagonal]
  fin_cases i
  · exact one_mul _
  · exact one_mul _
  · exact one_mul _
  · exact mul_zero _

private theorem j_pen (π : K) (x : Vec K) :
    j *ᵥ pen π x = pen π (j *ᵥ x) := by
  rw [← pen_eq, ← pen_eq, mulVec_mulVec, mulVec_mulVec,
    j, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [mul_comm]

private theorem signs_j : Mer.signs = -j := by
  rw [Mer.signs, j, diagonal_neg]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem signsSq : (Mer.signs : Mat K) * Mer.signs = 1 := by
  rw [Mer.signs, diagonal_mul_diagonal]
  convert diagonal_one (n := Fin 4) (α := K) using 1
  congr 1
  funext i
  fin_cases i <;> simp

private theorem d_frame {b : Ann K} {w} (h : Mer.Line b w) {u}
    (hu : u ∈ b.pocketBand) :
    d * frame (b.gPocket u) false =
      frame (b.gPocket (T.Glide.flip u)) false * Mer.signs := by
  have hf : T.Glide.flip u ∈ b.pocketBand := hu
  have det : (Mer.N b (T.Glide.flip u)).det ≠ 0 := by
    have hdet := (h.staff hf false).det
    rw [mer, det_mul] at hdet
    exact left_ne_zero_of_mul hdet
  apply (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det) |>.mul_left_cancel
  rw [← mul_assoc _ _ Mer.signs]
  change _ = mer b (T.Glide.flip u) false * Mer.signs
  rw [(h.staff hu false).flip, mul_assoc _ Mer.signs, signsSq, mul_one, (h.bars hu).flip]
  change (_ * _ * d) * _ = _
  rw [mul_assoc, ← mul_assoc d, dd, one_mul, mul_assoc]
  rfl

/-- Change frame across a possible reversal. -/
private theorem unflip {c : Coil} (h : Mer.Line c.b c.cost) {u}
    (hu : u ∈ c.b.pocketBand) {x : Vec K} {r : ℝ} (hx : Price r (x - tip c.k)) :
    ∃ x', Price r (x' - tip c.k) ∧
      c.place (frame (c.b.gPocket u) false *ᵥ pen c.d.pi x) =
        (Meridian.sign c.rev : K) •
          (frame (c.b.gPocket (c.place u)) false *ᵥ pen c.d.pi x') := by
  unfold Coil.place
  cases c.rev
  · exact ⟨x, hx, (one_smul K _).symm⟩
  refine ⟨j *ᵥ x, ?_, ?_⟩
  · have hp := j_price.mulVec hx
    rwa [zero_add, mulVec_sub, j_tip] at hp
  · have flip (v : Vec K) : T.Glide.flip v = d *ᵥ v := by
      funext i
      rw [d, mulVec_diagonal]
      fin_cases i <;> simp [T.Glide.flip]
    change T.Glide.flip _ = (-1 : K) • (frame (c.b.gPocket (T.Glide.flip u)) _ *ᵥ _)
    rw [flip, mulVec_mulVec, d_frame h hu, ← mulVec_mulVec,
      signs_j, neg_mulVec, j_pen, mulVec_neg, neg_one_smul]

/-! ## Windage from pitch -/

private theorem close {b : Ann K} {w} (h : b.Regular w) {u} (hu : u ∈ b.pocketBand) :
    Meridian.Close (b.gPocket u) where
  symm := h.pocket_symm hu
  bound i j := by
    rw [show Meridian.mink = keta 4 by ext a b; fin_cases a <;> fin_cases b <;> rfl]
    exact (h.close hu i j).trans (by norm_num)

private theorem bottom [MeridianTheory] {b : Ann K} {w}
    (hb : b.Regular w) (h : Mer.Line b w) {u} (hu : u ∈ b.pocketBand) :
    3/2 ≤ mer b u false 0 0 := by
  have f := (MeridianTheory.isFrame (close hb hu) false).bound 0 0
  change |_ - 1| ≤ _ at f
  have f' : 0.99 ≤ frame (b.gPocket u) false 0 0 := by
    kshore [f]
  have t : 1.6 ≤ b.red := by
    apply le_of_sq_le_sq _ hb.red_pos.le
    rw [hb.red, K.sq_sqrt (by norm_num)]
    norm_num
  change _ ≤ Mer.N b u 0 ⬝ᵥ (frame (b.gPocket u) false).col 0
  rw [(h.bars hu).time, single_dotProduct]
  exact le_trans (by norm_num)
    (mul_le_mul t f' (by norm_num) hb.red_pos.le)

private theorem sign_exact (e : Bool) : ExactPrice 0 (Meridian.sign e : K) := by
  cases e
  · exact .one
  · exact ExactPrice.one.neg

private theorem windage [MeridianTheory] {c : Coil} (hv : c.toPattern.Valid)
    (hk : Price 0 c.k) (h : Mer.Line c.b c.cost) {u} (hu : u ∈ c.b.pocketBand)
    {x} (hx : Price (0.5*c.pitch) (x-tip c.k)) {v}
    (eq : v = (Meridian.sign c.rev : K) • (mer c.b u false *ᵥ pen c.d.pi x)) :
    Windage c u v := by
  have pm := (h.staff hu false).price
  have sg := sign_exact c.rev
  have pm0 : Price 0 ((Meridian.sign c.rev : K) • (mer c.b u false).col 0) := by
    have f : Price 0 ((mer c.b u false).col 0) := fun i => pm i 0
    simpa only [zero_add] using sg.price.smul f
  have head : High 0 (v - (Meridian.sign c.rev : K) • (mer c.b u false).col 0) := by
    rw [eq, ← smul_sub, ← mulVec_single_one, ← mulVec_sub]
    obtain ⟨r, rp, p⟩ := pen_head hv.pitch_pos hk hv.pi.price hx
    exact (sg.price.smul (pm.mulVec p)).high (by rw [zero_add, zero_add]; exact rp)
  have t : 1 ≤ |v 0| := by
    have head₀ : High 0 (v 0 - Meridian.sign c.rev * mer c.b u false 0 0) := head.apply 0
    have low : ExactPrice 0 (1/2 : K) := by zprice []
    have d := head₀.abs_lt low.low
    unfold Meridian.sign at d
    split at d <;> kshore [d, bottom hv.regular h hu]
  refine ⟨⟨x, hx, eq⟩, t, ⟨?_, ?_⟩, head, ?_⟩
  · have := head.price.add pm0
    rwa [sub_add_cancel] at this
  · intro e
    have := (e.apply 0).abs_lt ExactPrice.one.low
    rw [abs_one] at this
    exact t.not_gt this
  · intro ξ w q a b e f
    rw [eq, dotProduct_smul, dotProduct_mulVec, ← mulVec_transpose]
    exact zero_add w ▸ sg.smul (pen_dot hv.pitch_pos hk hv.pi.price hx a b e f)

/-! ## Applying the estimates when the chart is lit -/

/-- Depth extent in the original coil. -/
private theorem depth [Jump] {c : Coil} (h : c.Tuned)
    {a} (ha : 0 < c.wing.chart.light a) :
    c.taper.lo < c.depth a ∧
      c.depth a ≤ (Signals.M c.roof + 0.01) * c.diam ∧
      Price (2 * c.fee) (c.depth a) := by
  have f := (Jump.coil h).glint ha
  have hy := f.center
  have lower : c.taper.lo < c.depth a := by
    rw [h.lit.light (h.lit.wavy ha)] at ha
    exact (Signals.light_support h.taper ha).2
  have u := h.safe hy
  have b := (Jump.chord c.toThread h.pattern h.thread.k
    (h.thread.ribbon.pocket hy) u).bend.1
  have n := mul_nonneg ((by norm_num : (0 : K) ≤ 0.499).trans b)
    (sq_nonneg (c.relY a))
  have d : c.relX a ≤ Signals.M c.roof + 0.01 := by
    kshore [n, f.parabola, f.launch.2, Signals.fuzz_small]
  refine ⟨lower, (div_le_iff₀ h.pattern.diam_pos).mp d, ?_⟩
  rw [h.depth_eq hy f.wavy]
  exact (u.short f.wavy).1

private theorem lamp {w : Wing K} (h : w.chart.Legal) {x} {i : Rotate.Iso}
    (hx : 0 < (Breeze.wing i w).chart.pad x) :
    ∃ a, 0 < w.chart.light a ∧ (Breeze.wing i w).chart.pos a = x := by
  change 0 < w.chart.pad (i.pos x) at hx
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((h.sum_share hx).trans_ne one_ne_zero)
  have hp := lt_of_le_of_ne (h.share _ _).1 hj.symm
  refine ⟨_, (h.light_back hx hp).symm ▸ hx, ?_⟩
  change i.symm.pos (w.chart.pos _) = x
  rw [h.pos_back hx hp, Rotate.Iso.pos_symm_pos]

private theorem k_price {k : K} (hk : k ∈ Set.Icc 0 5) : Price 0 k :=
  (Price.real 5).of_abs_le (by rw [abs_of_nonneg hk.1, map_ofNat]; exact hk.2.trans (le_abs_self _))

private theorem gust [Jump] {c : Coil} (h : c.Tuned) {t z a}
    (ha : 0 < c.wing.chart.light a) :
    Gust c ((Breeze.wing (.az t z) c.wing).chart.pos a) := by
  have hw : Knot.Held c (Breeze.wing (.az t z) c.wing) := ⟨t, z, rfl⟩
  have f := h.lit.wavy ha
  obtain ⟨u, hu, eq⟩ := Knot.reach h hw f
  have lev := (congrArg c.b.level eq).trans <|
    (Cove.level h.pattern.regular hu).trans <|
      (Knot.peer h hw f hu eq).depth.trans (c.pocket_depth a)
  obtain ⟨l, s, p⟩ := depth h ha
  exact { lower := l.trans_eq lev.symm
          bottom := h.taper.lo.trans (l.le.trans_eq lev.symm)
          upper := lev.trans_le s
          price := lev.symm ▸ p
          band := ⟨u, hu, eq.symm⟩
          read := fun hu e => ((Cove.level h.pattern.regular hu).symm.trans
            (congrArg c.b.level e)) }

private theorem breezed [Jump] [ArcTheory] [T.Glide.PocketTheory] [StaffTheory] [MeridianTheory]
    {c : Coil} (h : c.Tuned) (t z : K) :
    Weathercock c (Breeze.wing (.az t z) c.wing) where
  gust ha := gust h ha
  band ha := (gust h ha).band
  pad hx := by
    obtain ⟨_, h', rfl⟩ := lamp h.chart_legal hx
    exact gust h h'
  windage {a u} ha hu eq := by
    have hw : Knot.Held c (Breeze.wing (.az t z) c.wing) := ⟨t, z, rfl⟩
    have r := h.pattern.regular
    have f := h.lit.wavy ha
    have g := (Knot.peer h hw f hu eq.symm).metric r (h.band f)
    obtain ⟨y, hy, b⟩ := f
    rw [Coil.pocket, (h.place hy b).play] at g
    have s := h.safe hy
    have hk := k_price h.thread.k
    obtain ⟨x, hx, hv⟩ := chord h.pattern s hk b
    have m := StaffTheory.line r
    obtain ⟨y', hy', eq'⟩ := unflip (c := c) m
      (h.pattern.band_region (s.region (h.pattern.window b))) hx
    apply windage h.pattern hk m hu hy'
    rw [Knot.difZ_pos h hw hy b hu eq.symm,
      inv_smul_smul₀ r.pocketUnit_pos.ne', ← Chord.vel, hv, eq',
      mulVec_smul, mulVec_mulVec, ← g]
    rfl

end Vane

open ZoomCalc

public theorem provideWind [MeridianTheory] [Jump] [StaffTheory] [ArcTheory] [T.Glide.PocketTheory] :
    Wind where
  breeze := Vane.breezed

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.provideWind

end

/-! # Pen checks -/

section

open ZoomCalc DSL T.Glide Rotate Wing Silo Silo.Passport Silo.Tabs

variable [Request] [Design] [Forecast] [Zoom] [Widget] {v : Vintage}

namespace Check

/-! ## Widths and distinguishability -/

variable (w : Wiring v)
include w

section
variable (crop : Bool) {a : Year.Cell} (ha : a ∈ v.cells)
include ha

theorem spun (e) : (w.skein crop a e).Spun where
  __ := w.tuned crop ha e
  ζ_lo := w.fresh.seq.yaw_bounds.1
  ζ_hi := w.fresh.seq.yaw_bounds.2
  cut_ge := (w.fresh.seq.cut_bounds (row a) crop).1
  gap := (w.fresh.seq.taper _ crop).gap
  narrow := (w.fresh.seq.taper _ crop).narrow

private theorem present : (row a).Present v.ann := by
  intro h
  rw [row] at h
  split at h
  · split at h
    · rename_i l k
      rw [w.fresh.orient,ite_eq_left (lip_main ha (isLip_iff.mpr ⟨Fin.ext l,k⟩))]
    · contradiction
  · split at h <;> contradiction

private theorem sectors (e : Bool)
    {b} (hb : b ∈ v.cells) (hab : a ≠ b) (hr : row b = row a) (f)
    {y z} (hy : (w.ribbon a e).Shows v.ann e y) (hz : (w.ribbon b f).Shows v.ann f z) :
    Low ((row a).fee v.slip) (y - z) := by
  have h := w.grid (row a)
  have d := h.display (present w ha)
  have ha' : v.Has (row a) (a,e) := ⟨ha,rfl⟩
  have hb' : v.Has (row a) (b,f) := ⟨hb,hr⟩
  by_contra hn
  have hs := (ExactPrice.real (by unfold fineness; positivity : fineness ≠ 0)).mul
    (v.slip.ℓ_price (row a))
  rw [zero_add] at hs
  have hp := mul_pos (show 0 < K.real fineness by
      simpa using K.real_strictMono (by unfold fineness; positivity : 0 < fineness)) (v.slip.ℓ_pos (row a))
  have hh := (not_low_iff.mp hn).abs_lt hs.low
  rw [abs_of_pos hp] at hh
  have eq := h.sep (d.tooth ha' hy) (d.tooth hb' hz) (hh.trans_le h.v_bounds.1)
  subst z
  exact hab (Prod.mk.inj (d.unique ha' hb' hy hz)).1

end

omit [Widget] w in
private theorem rows {s : Slip} (h : s.Sequence) (i j : Row)
    (e : i.fee s = j.fee s) (ne : i ≠ j) :
    Low (i.fee s) (i.k * s.dial.pi - j.k * s.dial.pi) := by
  have k : (i.k : ℝ) ≠ j.k := by
    cases i <;> cases j <;> try exact False.elim (ne rfl)
    all_goals try solve | norm_num [Row.k]
    · rw [Row.fee,Row.fee,s.prices_a] at e
      linarith only [e,h.delta_lt_x,s.pos]
    · rw [Row.fee,Row.fee,s.prices_a] at e
      linarith only [e,h.delta_lt_x,s.pos]
  have p := ((ExactPrice.real (sub_ne_zero.mpr k)).mul s.dial_pi).low
  have map (r : Row) : K.real r.k = r.k := by
    cases r <;> simp only [Row.k,map_zero,map_ofNat,map_one]
  rw [zero_add,map_sub,map,map,sub_mul] at p
  exact p.mono (by linarith only [h.pitch_fee i,h.pitch_pos])

theorem distinct (crop crop') {a b} (ha : a ∈ v.cells) (hb : b ∈ v.cells)
    (hab : a ≠ b) (e f) :
    (w.skein crop a e).Distinct (w.skein crop' b f) where
  same := rfl
  split fee := by
    by_cases hr : row a = row b
    · right
      intro y z hy hz t ht
      rw [sub_add_eq_add_sub]
      apply sectors w ha e hb hab hr.symm f
      · exact ⟨y,t/v.ann.a,hy,ht,by rw [mul_div_cancel₀ _ w.fresh.regular.a.pos.ne']; rfl⟩
      · exact ⟨z,0,hz,by rw [Turn,zero_div]; exact .zero,by rw [mul_zero,add_zero]; rfl⟩
    · exact .inl (rows w.fresh.seq (row a) (row b) fee hr)

/-! ## Comparing light patterns across observers -/

end Check
end

section
namespace Check
open ZoomCalc DSL Rotate Stave

variable [Zoom]
private theorem positive {x : K} : Bright x → 0 < x :=
  fun ⟨_,p,l⟩ => lt_of_lt_of_le (by simpa using K.real_strictMono p) l

variable [Return]

-- Comparing slope heights: one side bright there suffices.

private theorem twin_one {c : Coil} (h : c.Tuned)
    (t z t' z') {a b}
    (ha : 0 < c.wing.chart.light a)
    (hb : 0 < c.wing.chart.light b)
    (hx : (Iso.az t z).symm.pos (c.wing.chart.pos a) =
      (Iso.az t' z').symm.pos (c.wing.chart.pos b)) (y) :
    let s := c.wing.warp.aff (a.1,y)
    let s' := c.wing.warp.aff (b.1,y)
    Bright (c.wing.chart.light (a.1,s)) →
      Bright (c.wing.chart.light (b.1,s')) ∧
      (Iso.az t z).symm.pos (c.wing.chart.pos (a.1,s)) =
        (Iso.az t' z').symm.pos (c.wing.chart.pos (b.1,s')) := by
  obtain ⟨u,v,e⟩ := h.exists_az (-t+t') (-z+z')
  rw [Iso.az_add, ← Iso.symm_az] at e
  -- Moving forward across observers puts us on a deck transform.
  have r := h.roll (h.lit.wavy ha) u v
  have d : c.wing.chart.Same (c.move a u v) b :=
    ⟨r.light.symm ▸ ha,hb,by rw [r.pos,e,Iso.pos_trans,hx,Iso.pos_pos_symm]⟩
  intro s s' hi
  have R := h.roll (h.lit.wavy (positive hi)) u v
  have l : Bright (c.wing.chart.light ((c.move a u v).1,s)) := R.light.symm ▸ hi
  have p := h.chart_legal.deck_pos d (positive l)
  have r : Bright (c.wing.chart.light (b.1,s)) := h.chart_legal.deck_light d s ▸ l
  have de : c.wing.chart.Same (c.move (a.1,s) u v) (b.1,s) := ⟨positive l,positive r,p⟩
  have eq : s' = s := by
    apply (h.warp_legal.strictMono_slope b.1).injective
    dsimp only
    rw [← h.warp_legal.deck_slope de,R.slope]
    exact (h.warp_legal.slope_aff ..).trans (h.warp_legal.slope_aff ..).symm
  rw [eq]
  refine ⟨r,?_⟩
  rw [← de.pos,R.pos,e,Iso.pos_trans,Iso.pos_symm_pos]

theorem twin {c : Skein} (h : c.Tuned) {f g} (hf : c.Holds f) (hg : c.Holds g) :
    Room.Marshal.TwinDeck f g := by
  obtain ⟨t,z,rfl⟩ := hf
  obtain ⟨t',z',rfl⟩ := hg
  intro a b ha hb e y
  have f := twin_one h t z t' z' (positive ha) (positive hb) e y
  have b := twin_one h t' z' t z (positive hb) (positive ha) e.symm y
  exact ⟨⟨fun u => (f u).1,fun u => (b u).1⟩,fun u => (f u).2⟩

theorem legal {c : Skein} (h : c.Tuned) {f} (hf : c.Holds f) :
    f.chart.Legal := by
  obtain ⟨_,_,rfl⟩ := hf
  obtain ⟨_,hr⟩ := h.gear_exists
  exact (h.breeze_legal hr (fun _ _ => rfl) _).chart

theorem light [ArcTheory] {c : Skein} (h : c.Tuned) {f g} (hf : c.Holds f) (hg : c.Holds g)
    (t z : K) :
    LightMatch (Iso.az t z) Set.univ f.chart g.chart := by
  obtain ⟨u,v,rfl⟩ := hf
  obtain ⟨u',v',rfl⟩ := hg
  obtain ⟨r,hr⟩ := h.gear_exists
  have hol (x) : HolAt c.wing.chart.pos x := by
    have hh : HolAt (fun z : (Unit → K) × Coord K => c.wing.chart.pos z.2) (0,x) :=
      ⟨_,(h.quality hr Unit).chart.pos.hol _⟩
    exact hh.comp ((HolAt.const 0).pair .id)
  have m := (h.light_az (-u+t+u') (-v+z+v')).breeze (Iso.az u v) (Iso.az u' v') hol hol
  rw [Iso.symm_az,← Iso.az_add,← Iso.az_add] at m
  rw [show u+(-u+t+u') + -u' = t by abel, show v+(-v+z+v') + -v' = z by abel] at m
  exact m

end Check
end

section
namespace Check
open ZoomCalc DSL T.Glide Stave Rotate Silo Silo.Passport

variable [Zoom]

/-! ## Comparing crops: closure at H depth -/

private theorem closed [Jump] {c : Coil} (h : c.Tuned)
    (w : K) {d} (hd : d ≤ c.floor) :
    c.Closed {x | Lap w d (c.b.level x)} := by
  rintro ⟨l,t⟩ s ha hu ht
  change Lap w d (c.b.level _) at hu ⊢
  have hp : 0 < c.wing.canvas (l,t) := lt_of_lt_of_le (by norm_num) ha.canvas
  have lit (t) (h' : 0 < c.wing.canvas (l,t)) : c.Wavy (l,t) :=
    h.lit.wavy (by rw [h.canvas_implies_lit h']; exact one_pos)
  rw [h.level (lit t hp)] at hu
  have pure := (lit t hp).isPure
  have r := Jump.coil h
  have hs : s ∈ Signals.behind c.toPattern (c.switch l) t := by
    rw [Signals.behind_iff h.pattern]
    rcases ht with ⟨h1,h2⟩|⟨h1,h2⟩
    · right
      refine ⟨?_,h1⟩
      have g : ¬ c.switch l + Signals.half c.toPattern ≤ s :=
        fun i => h2.ne (r.hinge_right pure i)
      kshore [lt_of_not_ge g, r.half_pos]
    · left
      refine ⟨?_,h1⟩
      have g : ¬ s ≤ c.switch l - Signals.half c.toPattern :=
        fun i => h2.ne' (r.hinge_left pure i)
      kshore [lt_of_not_ge g, r.half_pos]
  obtain ⟨p,b⟩ := r.behind hp hs
  rw [h.level (lit s (hp.trans_le p))]
  rcases min_le_iff.mp b with i|i
  · exact Lap.of_le (hd.trans i)
  · exact hu.trans (.of_le i)

private theorem safe {c : Coil} (h : c.Tuned) {w d : K} {tone : ℝ}
    (pw : 0 < w) (lw : Low tone (1e-8*w)) (hd : d ≤ 1e-8*w) :
    c.HighZone tone d {x | Lap w (1e-6*w) (c.b.level x)} := by
  intro a ha hx x high
  have l : Lap w (1e-6*w) (c.depth a) := by
    rw [← h.level (h.lit.wavy (positive ha))]
    exact hx
  have z := high.abs_lt lw
  rw [abs_of_pos (mul_pos (by norm_num) pw)] at z
  kshore [hd,l,pw,(abs_lt.mp z).1]

/-! ## Wings facing -/

variable [Request] [Design] [Forecast] [Widget]
  {v : Vintage} (w : Wiring v)
  (crop : Bool) {a : Year.Cell} (ha : a ∈ v.cells)
include w

private theorem tone (r : Row) (a : Year.Cell) :
    2 * r.fee v.slip ≤ v.slip.tone a := by
  refine le_trans ?_ (v.slip.year.width_bounds _ 20000).1
  eprice [v.slip.pos,(w.fresh.seq.fee_bounds r).2]

private abbrev faces (v : Vintage) (crop crop' : Bool) (a : Year.Cell)
    (U : Set K4) (i : Iso) (flip full : Bool) :=
  Facing (v.slip.tone a) (v.slip.leaflet.ratio a) U i flip full
    (v.stave crop a) (v.stave crop' a)
    (fun _ => bandK v.slip) (fun _ => bandK v.slip)

include ha

private theorem facing {crop' U i flip full}
    (h : ∀ e, (w.coil crop a e).Faces (w.coil crop' a (xor e flip)) (v.slip.tone a) U i full) :
    faces v crop crop' a U i flip full := by
  rw [faces,w.stave _ ha,w.stave _ ha]
  exact {
    stave := {
      tiled := rfl
      port := rfl
      wing e := (h e).wing _
      flag _ := rfl
      freq _ hp := ((lt_irrefl (0:K)) (positive hp)).elim
    }
    light e := (h e).light
    band _ _ := rfl
  }

theorem az [Return] {f : K} (hf : f ≠ 0) (hi : IntK f⁻¹) (μ : K) :
    FacingAz (v.slip.tone a) (v.slip.leaflet.ratio a) μ v.hall.mz f
      (fun _ => v.stave crop a) (fun _ _ => bandK v.slip) := by
  intro _ _ t z round hz
  have ht := hi.mul round.fast
  rw [← mul_div_assoc,inv_mul_cancel_left₀ hf] at ht
  apply facing w crop ha
  intro e
  rw [Bool.xor_false]
  exact (w.tuned crop ha e).faces_az (tone w (row a) _) ht hz

theorem flip [Return] (hv : v.lane = .main) :
    faces v crop crop a Set.univ Iso.rev true true := by
  apply facing w crop ha
  intro e
  rw [Bool.xor_true]
  refine (w.tuned crop ha e).faces_flip (w.tuned crop ha (!e))
    rfl ?_ (w.flip crop ha hv e) (tone w (row a) _) rfl (by change e ≠ (!e); cases e <;> decide)
  change w.thread a e = w.thread a (!e)
  have : w.ribbon a e = w.ribbon a (!e) := by
    have m := (w.grid (row a)).mirror ha rfl hv
    cases e
    · exact m
    · exact m.symm
  rw [Layout.thread,Layout.thread,this]

theorem crop_faces [Return] [Jump] (h : row a = .high) (crop') :
    faces v crop crop' a {x | Lap v.dial.W (1e-6 * v.dial.W) (v.ann.level x)}
      Iso.ident false false := by
  have pw := v.slip.dial_W_pos
  have lw : Low (v.slip.tone a) (1e-8*v.dial.W) := by
    have f := tone w .high a
    rw [Row.fee] at f
    have m := ((ExactPrice.real (by norm_num : (1e-8 : ℝ) ≠ 0)).mul v.slip.dial_W).low
    rw [zero_add,← Rat.cast_ofScientific,map_ratCast,Rat.cast_ofScientific] at m
    exact m.mono (by linarith only [f])
  apply facing w crop ha
  intro e
  rw [Bool.xor_false]
  have fl (b) : 1e-6 * v.dial.W ≤ (w.coil b a e).floor := by
    change _ ≤ (0.2 * 1e-6) * (v.slip.pattern _ (row a)).diam
    rw [v.slip.pattern_diam,h]
    change _ ≤ _ * ((c 42 : K)/2 * v.dial.W)
    have k : 10 ≤ (c 42 : K) := Nat.ofNat_le_cast.mpr (by eprice [])
    kshore [pw * k]
  have hi (b) : (w.coil b a e).taper.hi ≤ 1e-8*v.dial.W := by
    change ((row a).taper v.dial b).hi ≤ _
    rw [h]
    cases b
    · exact mul_le_mul (show (2e-20:K) ≤ 1e-8 by norm_num)
        (v.slip.L_lt_O.trans w.fresh.seq.O_lt_W).le v.slip.L_pos.le (by norm_num)
    · exact mul_le_mul_of_nonneg_right (show (0.9e-9:K) ≤ 1e-8 by norm_num) pw.le
  have m := max_le (hi crop) (hi crop')
  have t := w.tuned crop ha e
  have u := w.tuned crop' ha e
  exact t.faces_crop u rfl rfl (w.switch _ _ ha e) (tone w (row a) _) rfl
    (closed t _ (fl _)) (closed u _ (fl _))
    (safe t pw lw m) (safe u pw lw m)

/-! ## Extent and disjointness -/

omit ha in
private theorem ballast {e x} (g : Gust (w.coil crop a e) x) :
    v.ann.level x ∈ v.ballast a := by
  have eq : (w.coil crop a e).diam = (row a).diam v.dial :=
    v.slip.pattern_diam _ _
  rw [Vintage.ballast, ← eq]
  have p := eq.symm ▸ v.slip.diam_pos (row a)
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) p.le) g.bottom
  · exact le_trans g.upper (mul_le_mul_of_nonneg_right
      (show ((1:K)+0.01) ≤ 1.2 by norm_num) p.le)

theorem bound [Wind] {e f} (hf : (w.skein crop a e).Holds f)
    {x} (hx : 0 < f.chart.pad x) :
    v.ann.level x ∈ v.ballast a ∧
    ∃ q ∈ v.ann.pocketBand, v.ann.pocketChart q = x ∧ q 2 = v.ann.level x := by
  obtain ⟨t,z,rfl⟩ := hf
  have g := (Wind.breeze (w.tuned crop ha e) t z).pad hx
  obtain ⟨q,hq,e⟩ := g.band
  exact ⟨ballast w crop g,q,hq,e,g.read hq e⟩

theorem glint [Wind] {e u} (h : 0 < (w.coil crop a e).wing.chart.light u) :
    (w.coil crop a e).pocket u 2 ∈ v.ballast a := by
  have t := w.tuned crop ha e
  rw [Coil.pocket_depth,← t.level (t.lit.wavy h)]
  exact ballast w crop (t.weathercock.gust h)

end Check
end

section
namespace Check
open ZoomCalc DSL T.Glide Stave Rotate Silo Silo.Passport

variable [Zoom]

private theorem lamp {f : Chart K} (h : f.Legal) {x} (p : 0 < f.pad x) :
    ∃ u, 0 < f.light u ∧ f.pos u = x := by
  obtain ⟨j,g⟩ : ∃ j, 0 < f.share j x := by
    by_contra! bad
    exact not_le_of_gt one_pos ((h.sum_share p).symm.trans_le
      (Finset.sum_nonpos (fun j _ => bad j)))
  exact ⟨_,(h.light_back p g).symm ▸ p,h.pos_back p g⟩

private theorem around [Jump] {c : Coil} (h : c.Tuned) {x u}
    (p : 0 < c.wing.chart.pad x) (hu : u ∈ c.b.pocketBand) (eq : c.b.pocketChart u = x) :
    ∃ y, c.Shows y ∧ |u 3 - y| ≤ 3 * c.ℓ := by
  obtain ⟨a,ha,rfl⟩ := lamp h.chart_legal p
  have g := (Jump.coil h).glint ha
  have deck := (h.pattern.regular.chart_eq hu g.band).mp
    (eq.trans (h.place_at (h.lit.wavy ha)).pos)
  have t : Turn ((u 3-c.pocket a 3)/c.b.a) := by rw [sub_div]; exact deck.2.2.2
  let y := c.spindle.center a.1
  refine ⟨mirror c.rev y + (u 3-c.pocket a 3),
    ⟨y,_,g.center,t,by rw [mul_div_cancel₀ _ h.pattern.regular.a.pos.ne']⟩,?_⟩
  rw [add_comm,← sub_sub,sub_sub_cancel]
  rw [mirror,Coil.pocket,Coil.place]
  split
  · change |-c.Y a - -y| ≤ _
    rw [neg_sub_neg,abs_sub_comm]
    exact g.angle
  · exact g.angle

variable [Request] [Design] [Forecast] [Widget] {v : Vintage}
  (w : Wiring v) (crop : Bool) {a : Year.Cell} (ha : a ∈ v.cells)

include ha in
private theorem disjoint [Jump] [Wind] {x}
    (p : 0 < (w.coil crop a false).wing.chart.pad x)
    (q : 0 < (w.coil crop a true).wing.chart.pad x) : False := by
  obtain ⟨u,hu,e⟩ := ((w.tuned crop ha false).weathercock.pad p).band
  obtain ⟨y,hy,ly⟩ := around (w.tuned crop ha false) p hu e
  obtain ⟨z,hz,lz⟩ := around (w.tuned crop ha true) q hu e
  have := (w.grid (row a)).apart ha rfl ha rfl hy hz
  change |_ - _| ≤ 3 * (row a).ℓ v.slip.dial at ly lz
  change 1000 * (row a).ℓ v.slip.dial ≤ _ at this
  kshore [ly,lz,this,v.slip.ℓ_pos (row a)]

/-! ## Solver placements

We take as input a family of placements with the indicated
widths on chart and wing. We could assume they are the base
placement at every sample, or the changing-observer placement;
these are indeed the two uses below.
-/

variable {ρ : Type}
local notation "V" => (ρ → K)

section

omit [Request] [Design] [Forecast] [Widget]

private theorem not_bright : ¬Bright 0 :=
  fun h => (lt_irrefl _) (positive h)

private theorem nominal {r : Gear} (hr : r.Valid) {g} (hg : ∀ x, Healthy (g x)) :
    Nominal r g :=
  have e := hr.η_nonneg.trans hr.η_le
  { symm x := (hg x).symm
    price x := (hg x).price.mono (neg_nonpos.mpr e)
    inv_price x := (hg x).inv_price.mono (neg_nonpos.mpr e)
    det_neg x := (hg x).det_neg
    det_low x := (hg x).det_low.mono e }

private theorem sail (r g) : Sail.Legal r g ⟨0,0⟩ where
  flag _ := ⟨le_rfl,zero_le_one⟩
  freq h := (not_bright h).elim
  symbol_pos h := (not_bright h).elim
  symbol_low h := (not_bright h).elim
  untiled _ := ⟨rfl,rfl⟩

private theorem mast {r : Gear} (hr : r.tiled = false) (s : V → Stave K) :
    Mast.Quality r s (fun _ => ⟨0,0⟩) where
  legal _ := {
    mark _ := ⟨le_rfl,zero_le_one⟩
    flag h := (not_bright h).elim
    phase h := (not_bright h).elim
    pad _ _ h := Bool.noConfusion (hr.symm.trans h)
    tile _ _ _ h := Bool.noConfusion (hr.symm.trans h)
    untiled _ := rfl }
  mark := ⟨.const 0, fun _ => .const 0⟩
  tile _ := ⟨.const 0, fun _ => .const 0⟩

private theorem token {t : Toll} {r : V → Ruling}
    (hr : Tabs.Standard t.charge r) (hn : 0 ≤ t.η)
    {u} (h : Chart.Quality t.charge u (fun z => (r z).chart)) (hu : u ≤ t.η) :
    Token t r :=
  ⟨_,.refl _,{
    band := le_rfl
    nonneg := hr.nonneg
    fee := hn
    cost_nonneg := hr.nonneg
    chart _ := {
      dif_pos p _ k := (h.dif_pos p k).mono (neg_le_neg hu)
      dif_back p s _ k := (h.dif_back p s k).mono (neg_le_neg hu)
      __ := h }
    warp _ := hr.warp }⟩

open scoped Matrix in
private theorem toric {b : Ann K} {e} (h : b.Regular e)
    {x} (hx : x ∈ b.tube) (t z) :
    Breeze.base (Iso.az t z) b.gCart x = b.gCart x := by
  have r : AxK.rot z x ∈ b.tube := by
    change b.Wide (b.pitch _)
    rw [h.pitch_rot]
    exact hx
  rw [Breeze.base,Iso.pos_az_eq,(h.toric r).time,(h.toric hx).axial,
    ← Iso.azMat_eq_rotM,← Iso.m_az t z]
  rw [mul_assoc,mul_assoc,mul_assoc,(Iso.az t z).orth,mul_one,← mul_assoc,(Iso.az t z).orth,one_mul]

private theorem breeze [Return] [Wind]
    {c : Coil} (hc : c.Tuned) (hs : c.scale = c.b.pocketUnit) {r} (hr : c.Fits r)
    (t z : K) {g}
    (hg : ∀ x, Bright ((Breeze.wing (Iso.az t z) c.wing).chart.pad x) → g x = c.b.gCart x) :
    (Breeze.wing (Iso.az t z) c.wing).Legal r g := by
  rw [← Breeze.base_base_symm (Iso.az t z) g]
  apply hc.breeze_legal hr
  intro x hx
  obtain ⟨u,hu,e⟩ := (hc.weathercock.pad (positive hx)).band
  have tube : x ∈ c.b.tube := e ▸ hc.pattern.regular.toCharted.into hu
  have b := hg ((Iso.az t z).symm.pos x) (by
    change Bright (c.wing.chart.pad _)
    rw [Iso.pos_pos_symm]
    exact hx)
  rw [Coil.model,hs,div_self hc.pattern.regular.pocketUnit_pos.ne', one_pow,one_smul,
    Breeze.base,b,← Breeze.base,Iso.symm_az]
  exact toric hc.pattern.regular tube _ _

end

variable {crop}
include w

private theorem band {t} (p : v.slip.Paid t crop a) (s : V → Stave K) :
    Pen.Glass.GoodBand t.charge s (fun _ _ => bandK v.slip) where
  lifts := .const _
  ready _ _ _ _ := by
    have x := v.slip.dial_pi.pow 3
    rw [Nat.cast_ofNat] at x
    have l := w.fresh.seq.pitch_pos
    have u : 3 * v.slip.dialPrices.pi ≤ t.charge := by
      linarith only [l,p.charge,w.fresh.seq.pitch_fee (row a),
        (w.fresh.seq.cut_bounds (row a) crop).1]
    exact ⟨pow_pos v.slip.dial_pi_pos _,x.price.mono (by linarith only [l,u]),x.low.mono u,.const _⟩

private theorem fits {t} (p : v.slip.Paid t crop a) (e) :
    (w.coil crop a e).Fits (v.slip.dGear t a) where
  tiled := rfl
  ratio := rfl
  stitch := (w.fresh.leaflet.knob a 45000).inv
  fee := by
    have c := (w.fresh.seq.cut_bounds (row a) crop).1
    have u : (row a).cut v.slip crop ≤ t.charge - 1e8*v.slip.dialPrices.χ := by
      linarith only [c,p.charge,w.fresh.seq.yaw_bounds,w.fresh.seq.pitch_pos,
        w.fresh.seq.pitch_fee (row a)]
    exact ⟨c.trans u,(w.fresh.seq.taper (row a) crop).gap.low.mono u⟩
  η := p.η
  warp := p.gear.cost_nonneg
  offset := p.gear.offset_nonneg
  port := le_rfl

include ha

private theorem posted [Jump] [Return] [Wind] {f : V → Bool → Wing K}
    (place : ∀ z, ∃ t u, ∀ e, f z e = Breeze.wing (Iso.az t u) (w.coil crop a e).wing)
    (wing : ∀ e {r}, (w.coil crop a e).Fits r → Wing.Quality r (fun z => f z e))
    (chart : ∀ e {b}, (w.coil crop a e).Clear b →
      Chart.Quality b (1000 * v.slip.annulusFee) (fun z => (f z e).chart)) :
    Posted w.toLayout crop a (fun z => couple (f z)) := by
  let s := fun z => couple (f z)
  have holds (z e) : (w.skein crop a e).Holds ((s z).wing e) :=
    let ⟨_,_,eq⟩ := place z
    ⟨_,_,eq e⟩
  have equip {g t} (h : Tender w.toLayout crop a s g t) :
      Equipped t (v.slip.dGear t a) g s (fun _ _ => bandK v.slip) (fun _ => ⟨0,0⟩) := by
    have q : Stave.Quality (v.slip.dGear t a) g s := {
      legal z := {
        valid := h.paid.gear
        nominal := nominal h.paid.gear (h.healthy z)
        tiled := rfl
        port := rfl
        sail := sail _ _
        wing e := by
          obtain ⟨t,u,i⟩ := place z
          change (f z e).Legal _ _
          rw [i]
          exact breeze (w.tuned crop ha e) rfl (fits w h.paid e) _ _
            (by rw [← i]; exact h.agrees e z)
        disjoint {x} _ := by
          obtain ⟨_,_,eq⟩ := place z
          change Bright ((f z false).chart.pad x) → Bright ((f z true).chart.pad x) → False
          rw [eq,eq]
          exact fun p q => disjoint w crop ha (positive p) (positive q)
      }
      nominal := h.uniform
      nominal_inv := h.inv
      wing e := wing e (fits w h.paid e)
      flag := ⟨.const 0, fun _ => .const 0⟩
      freq := ⟨.const 0, fun _ => .const 0⟩ }
    exact {
      quality := q
      mast := mast rfl s
      good := band w h.paid s
      token e := token (Tabs.standard q e) h.paid.gear.η_nonneg
        (chart e (fits w h.paid e).fee) h.paid.η }
  exact {
    port _ := rfl
    tiled _ := rfl
    sail _ := rfl
    gear _ := rfl
    holds := holds
    equip := equip
    bill h p := {
      untiled := rfl
      quality := (equip h).quality
      mast := (equip h).mast
      nominal := p.nominal
      funded e := {
        spun := spun w crop ha e
        holds z := holds z e
        valid := p.valid
        width := p.width
        yaw := p.yaw
        limit := p.limit
        pays := h.paid.charge
        standard := Tabs.standard (equip h).quality e
        healthy z x hx := (h.agrees e z x hx) ▸ h.healthy z x
        fair := p.fair e
      }
    } }

variable (crop)

omit w ha [Request] [Design] [Forecast] [Widget] in
private theorem sky_eq (f : Bool → Wing K) :
    Passport.stave (fun _ => couple f) =
      fun z => couple (fun e => Breeze.wing (wind z) (f e)) := by
  funext z
  simp only [Passport.stave, Breeze.stave, couple, Breeze.sail, Pi.zero_apply, Matrix.mulVec_zero]
  rfl

theorem stamp [ArcTheory] [Jump] [Return] [Wind] :
    Stamp w.toLayout crop a where
  spun := spun w crop ha
  holds e := by
    rw [w.stave crop ha]
    exact (w.skein crop a e).holds
  dry _ _ := by
    rw [w.stave crop ha]
    exact posted w ha
      (fun _ => ⟨0,0,fun _ => by rw [Iso.az_zero,Breeze.wing_ident]⟩)
      (fun e _ h => (w.tuned crop ha e).quality h _)
      (fun e _ h => (w.tuned crop ha e).chart h _)
  sky := by
    rw [w.stave crop ha, sky_eq]
    exact posted w ha
      (fun z => ⟨z 0,z 1,fun _ => rfl⟩)
      (fun e _ h => (w.tuned crop ha e).breeze_quality h)
      (fun e _ h => (w.tuned crop ha e).breeze_chart h)
  az := az w crop ha
  flip := flip w crop ha
  crop := crop_faces w crop ha
  legal h := legal (w.tuned crop ha _) h
  bound h := bound w crop ha h
  glint h := glint w crop ha h
  light h := light (w.tuned crop ha _) h
  twin h := twin (w.tuned crop ha _) h

end Check
end

section
open ZoomCalc

public theorem makeWarrant [ArcTheory] [Jump] [Return] [Wind] : Warrant where
  stamp w crop _ ha := Check.stamp w crop ha
  distinct w crop crop' _ _ ha hb := Check.distinct w crop crop' ha hb

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.makeWarrant

/-! # Illumination -/

section
namespace Illuminate
open ZoomCalc DSL T.Glide Silo Act Wing Pen.Glass Matrix Filter

variable [Zoom]

/-! ## Hard aperture: cutoff criterion

We specialize the glass formulas. At price-zero momentum we want each velocity
pairing much larger than the cutoff band; we test this at one point and will
get it as a germ. It suffices to do so for active gates. As usual here, "active"
at a point only uses the gate there; continuity buys a germ.
-/

open Pen.Glass.Recipe
local notation "S" => K.smoothTransition

private theorem sat_ok {τ : K} (ht : τ ≠ 0) (ht' : Price 0 τ)
    {P : K} (hp : 0 ≤ P) (hp' : Price 0 P) :
    0 < sat S τ P ∧ Price 0 (sat S τ P) := by
  constructor
  · unfold sat
    rcases hp.eq_or_lt with h | h
    · rw [← h,mul_zero,zero_div,K.smoothTransition.zero_of_nonpos (by norm_num)]
      simpa using sq_pos_of_ne_zero ht
    · exact add_pos_of_pos_of_nonneg h
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (K.smoothTransition.le_one _)))
  · unfold sat
    apply hp'.add
    simpa using (ht'.pow 2).mul (Price.one.sub (Price.smoothTransition _))

section
variable [ArcTheory] {τ B : K} {b : ℝ} {x : K4 × K4}

private theorem cont {f : K4 × K4 → K} (h : HolAt f x) (r : ℝ) :
    ∀ᶠ y in nhdsZ x, High r (f y - f x) :=
  h.contAtZ r

private theorem tap_clear (ht : τ ≠ 0) (ht' : Price 0 τ)
    (hB : B ≠ 0) (hB' : High b B)
    (hp : Price 0 x.2) (a u : K4 × K4 → K) (ha : HolAt a x) (hu : HolAt u x)
    (low : 0 < a x → Low b (u x)) :
    ∀ᶠ y in nhdsZ x, tap S (a y) (u y) (B^2 * sat S τ (y.2 ⬝ᵥ y.2)) = 1 := by
  rcases le_or_gt (a x) 0 with h | h
  · filter_upwards [cont ha 0] with y hy
    have k : High 0 (8 * (a y - a x)) := by zprice [hy]
    have j := (le_abs_self _).trans_lt (k.abs_lt (ExactPrice.one (A := K)).low)
    rw [abs_one] at j
    rw [tap,Recipe.mask,K.smoothTransition.zero_of_nonpos (by linarith only [h,j]),zero_mul,sub_zero]
  · filter_upwards [cont hu b, disc_mem_nhdsZ 0] with y hy d
    have k := (low h).add hy
    rw [add_sub_cancel] at k
    have p : Price 0 y.2 := by
      have g := hp.add (show High 0 (y-x) from d).snd.price
      simpa using g
    obtain ⟨j,q⟩ := sat_ok ht ht' (P := y.2 ⬝ᵥ y.2)
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by zprice [p])
    have z : 1 ≤ (u y)^2 / (B^2 * sat S τ (y.2 ⬝ᵥ y.2)) - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ (mul_pos (sq_pos_of_ne_zero hB) j)]
      apply le_trans (le_abs_self _)
      apply le_of_lt
      nth_rw 1 [← abs_of_nonneg (sq_nonneg (u y))]
      exact High.abs_lt (by zprice [hB',q]) (k.pow 2)
    rw [tap,K.smoothTransition.one_of_one_le z,sub_self,mul_zero,sub_zero]

private theorem cutoff {g : K4 → M4} {s : Stave K}
    (ht : τ ≠ 0) (ht' : Price 0 τ) (hB : B ≠ 0) (hB' : High b B) (hp : Price 0 x.2)
    (ha : ∀ e, HolAt (fun z => Gate s (some e) z) x.1)
    (hv : ∀ e, HolAt (Pen.Glass.V τ g s (some e)) x.1)
    (low : ∀ e, 0 < Gate s (some e) x.1 → Low b (x.2 ⬝ᵥ Pen.Glass.V τ g s (some e) x.1)) :
    Act.White (make τ g s (fun _ => B)).χH x := by
  have t (e) := tap_clear ht ht' hB hB' hp (fun y => Gate s (some e) y.1)
    (fun y => y.2 ⬝ᵥ Pen.Glass.V τ g s (some e) y.1) ((ha e).comp HolAt.id.fst)
    (by
      unfold dotProduct
      exact .sum fun i _ => (HolAt.id.snd.apply i).mul (((hv e).comp HolAt.id.fst).apply i))
    (low e)
  change ∀ᶠ y in nhdsZ x, (make τ g s (fun _ => B)).χH y = 1
  filter_upwards [t false, t true] with y f g
  exact (congrArg₂ (· * ·) f g).trans (mul_one _)

end

/-! ## Wing computations -/

structure Smooth (c : Chart K) : Prop where
  pos (x) : HolAt c.pos x
  back (j x) : HolAt (c.back j) x
  share (j x) : HolAt (c.share j) x
  pad (x) : HolAt c.pad x

private theorem smoothV [ArcTheory] (τ : K) (g : K4 → M4) {s : Stave K} {e}
    (h : Smooth (s.wing e).chart) (x) :
    HolAt (Pen.Glass.V τ g s (some e)) x := by
  unfold Pen.Glass.V velocity
  exact .neg (.sum fun j _ =>
    (h.share j _).smul (((h.pos _).holAt_difZ_const _).comp (h.back ..)))

private theorem freeze [ArcTheory] {A D : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]
    {f : A → D} (x : A) (h : HolAt (fun z : (Unit → K) × A => f z.2) (0,x)) :
    HolAt f x :=
  h.comp ((HolAt.const 0).pair .id)

section
variable {c : Coil} (h : c.Tuned)
include h

private theorem hit (z a) : c.wing.hit z a = c.wing.chart.pos a := by
  simp [Wing.hit,Wing.enter,h.plain.skew]

variable [ArcTheory]

private theorem smooth : Smooth c.wing.chart := by
  obtain ⟨_,hr⟩ := h.gear_exists
  have q := (h.quality hr Unit).chart
  exact ⟨fun x => freeze x ⟨_,q.pos.hol _⟩, fun j x => freeze x ⟨_,(q.back j).hol _⟩,
    fun j x => freeze x ⟨_,(q.share j).hol _⟩, fun x => freeze x ⟨_,q.pad.hol _⟩⟩

private theorem opt (z a i) :
    c.wing.opt z a i = if i = 0 then c.scale ^ 2 else 0 := by
  have H := HolAt.id (x := (z,a))
  unfold Wing.opt
  rw [show (fun z : K × Coord K => c.wing.u z.1 z.2.1) = _
        from funext fun _ => (h.u ..).trans (smul_eq_mul ..).symm,
      (H.snd.fst.apply 0).difZ_const_smul, H.snd.fst.difZ_apply,
      H.snd.difZ_fst, H.difZ_snd, difZ_id]
  change c.scale ^ 2 * (if (0 : Fin 4) = i then 1 else 0) = _
  by_cases d : i = 0
  · simp [d]
  · simp [d, Ne.symm d]

private theorem plus (z a) :
    (c.wing.frame 0 z a).col 3 = difZ c.wing.chart.pos a (0,1) := by
  have e : (c.wing.adapt z a)⁻¹ =
      diagonal (fun i => if i = 0 then (c.scale^2)⁻¹ else 1) := by
    apply Matrix.inv_eq_left_inv
    ext i j
    rw [diagonal_mul, Matrix.one_apply, Wing.adapt, of_apply, opt h]
    by_cases m : i = 0
    · subst i
      by_cases d : j = 0
      · simp [d, pow_ne_zero _ h.thread.scale.pos.ne']
      · simp [d, Ne.symm d]
    · simp [m]
  funext i
  change c.wing.frame _ _ _ i 3 = _
  rw [Wing.frame,clipMat_zero_floor,e,mul_diagonal,ite_eq_right (by decide : (3:Fin 4) ≠ 0),mul_one]
  rw [Wing.jac,of_apply]
  have H := HolAt.id (x := (z,a))
  have H' : HolAt c.wing.chart.pos (z,a).2 := (smooth h).pos a
  have eq : unit 3 = (0,1) := Prod.ext (funext fun j => by fin_cases j <;> rfl) rfl
  rw [show (fun z : K × Coord K => c.wing.hit z.1 z.2) = (fun z => c.wing.chart.pos z.2)
      from funext fun _ => hit h .., H'.difZ_comp H.snd, H.difZ_snd, difZ_id,
      Wing.direction]
  dsimp only
  rw [eq]

end

/-! ## Transversality at the conjugate momentum -/

private theorem price_dt : Price 0 (dt : K4) := by
  intro i
  rw [dt,Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

/-- Send in scaled variables. -/
private theorem send {k : KnotFrame} (h : Healthy k.m)
    {v : K4} {r : K} (hr : r ≠ 0) (hv : k.plus = r • v) (ha : k.d ⬝ᵥ v ≠ 0) :
    k.send 0 = (2 : K) • k.d + (k.quad k.d / -(k.d ⬝ᵥ v)) • k.flat v := by
  have p : k.m *ᵥ k.sharp k.d = k.d := by
    rw [KnotFrame.sharp, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_neg.ne),
      one_mulVec]
  rw [KnotFrame.send,k.dir_zero]
  unfold KnotFrame.minus KnotFrame.rho KnotFrame.pair KnotFrame.flat KnotFrame.amp KnotFrame.quad
  dsimp only
  rw [hv,mulVec_add,mulVec_smul,mulVec_smul,mulVec_smul,p]
  rw [smul_add,smul_smul,smul_smul,smul_smul]
  rw [dotProduct_smul,smul_dotProduct,dotProduct_smul,dotProduct_comm (k.sharp k.d)]
  simp only [smul_eq_mul]
  apply congrArg₂
  · congr 1
    field_simp
  · congr 1
    field_simp

private theorem low_one {x : K} (h : 1 ≤ |x|) : Low 0 x :=
  ExactPrice.one.low.of_abs_le (by simpa using h)

private theorem col0_price {M : M4} (h : Price 0 M) : Price 0 (M.col 0) :=
  fun i => h i 0

private theorem transverse {k : KnotFrame} (h : Healthy k.m) (d : k.d = dt)
    {v : K4} (pv : Price 0 v) (tv : 1 ≤ |v 0|)
    {r : K} {b} (hr : Low b r) (plus : k.plus = r • v)
    {N : K4} (pn : Price 0 N) (tn : 1 ≤ N 0)
    (null : N ⬝ᵥ (k.m *ᵥ N) = 0)
    {σ : K} (lead : High 0 (v - σ • N)) :
    Low b (k.amp dt) ∧ ExactPrice 0 (k.send 0) ∧ Low 0 (N ⬝ᵥ k.send 0) := by
  have tv' : Low 0 (k.d ⬝ᵥ v) := by simpa [d,dt] using low_one tv
  have tn' : Low 0 (N ⬝ᵥ k.d) := by
    simpa [d,dt] using low_one (tn.trans (le_abs_self _))
  refine ⟨?_,?_⟩
  · rw [← d,KnotFrame.amp,plus,dotProduct_smul,smul_eq_mul]
    exact ((hr.mul tv').mono (by simp)).neg
  have o : High 0 (N ⬝ᵥ k.flat v) := by
    have z : High 0 (N ⬝ᵥ k.m *ᵥ (v - σ • N)) := by zprice [pn,h.price,lead]
    rwa [mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,null,smul_zero,sub_zero] at z
  have pd : Price 0 k.d := d.symm ▸ price_dt
  have q : Price 0 (k.quad k.d / -(k.d ⬝ᵥ v)) := by
    unfold KnotFrame.quad KnotFrame.sharp
    zprice [h.inv_price,pd,tv']
  have s : Low 0 (N ⬝ᵥ k.send 0) := by
    rw [send h hr.ne_zero plus tv'.ne_zero,dotProduct_add,dotProduct_smul,dotProduct_smul]
    zprice [tn',o,q]
  refine ⟨⟨?_,fun i => s (by zprice [i,pn])⟩,s⟩
  rw [send h hr.ne_zero plus tv'.ne_zero]
  unfold KnotFrame.flat
  zprice [pd,q,h.price,pv]

private theorem null {g M : M4} (basis : Mᵀ * g * M = Meridian.nullGram) :
    M.col 0 ⬝ᵥ g *ᵥ M.col 0 = 0 := by
  have e : Mᵀ * (g * M) = Meridian.nullGram := by rwa [← mul_assoc]
  exact congrArg (fun m => m 0 0) e

/-! ## Transversality at a shell query -/

private theorem unit_exact {p : Fin 3 → K} (hp : p ⬝ᵥ p = 1) : ExactPrice 0 p := by
  constructor
  · intro i
    have e : p i * p i ≤ p ⬝ᵥ p :=
      Finset.single_le_sum (f := fun j => p j * p j)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [hp] at e
    apply (Price.one (A := K)).of_abs_le
    exact sq_le_sq.mp (by simpa only [sq,mul_one] using e)
  · intro h
    have : High 0 (p ⬝ᵥ p) := by zprice [h]
    rw [hp] at this
    exact ExactPrice.one.low this

private theorem axis (x : K4) (p : Fin 3 → K) (t : K) :
    AxK.axis x ⬝ᵥ ktx t p = Hall.pPhi x p := by
  rw [dotProduct,Fin.sum_univ_four]
  change 0*t + -x 2*p 0 + x 1*p 1 + 0*p 2 = _
  rw [Hall.pPhi,zero_mul,zero_mul,zero_add,add_zero,neg_mul,add_comm,sub_eq_add_neg]

private theorem gram (q : K4) (h : q ⬝ᵥ Meridian.nullGram *ᵥ q = 0)
    (hp : Price 0 q) (hl : Low 0 (q 2)) : Low 0 (q 0) := by
  have e : (q 2)^2 + (q 3)^2 = 2 * q 0 * q 1 := by
    simp [dotProduct,mulVec,Fin.sum_univ_four,Meridian.nullGram] at h
    linarith only [h]
  intro k
  have p : High 0 (2 * q 0 * q 1) := by zprice [k,hp]
  have l : Low 0 (q 2 ^ 2) := by simpa using hl.pow 2
  have j : (q 2)^2 ≤ 2 * q 0 * q 1 := by rw [← e]; exact le_add_of_nonneg_right (sq_nonneg _)
  exact (p.abs_lt l).not_ge (by rw [abs_of_nonneg (sq_nonneg _)]; exact j.trans (le_abs_self _))

private theorem denom {a : K} (h : |a-1| ≤ 1/10000) :
    Low 0 ((3 * K.sqrt a)⁻¹) := by
  obtain ⟨l,u⟩ := abs_le.mp h
  have hp : 0 < a := by linarith only [l]
  have e : Price 0 a := (Price.ofNat 2).of_abs_le (by
    rw [abs_of_pos hp,abs_of_pos zero_lt_two]
    linarith only [u])
  have p := (Price.ofNat 3).mul (e.sqrt)
  simpa using p.inv (mul_ne_zero (by norm_num) (K.sqrt_pos.mpr hp).ne')

private theorem across [Warden.LowTheory]
    {b : Ann K} {r} (hb : b.Regular r) {u} (hu : u ∈ b.pocketBand)
    (s : Mer.Staff b u false)
    {g : M4} (hg : Healthy g) (eq : g = b.gCart (b.pocketChart u))
    {p : Fin 3 → K} (hp : p ⬝ᵥ p = 1)
    (hl : Low 0 (Hall.pPhi (b.pocketChart u) p)) :
    let x := ktx (-OpticK.root g p) p
    Price 0 x ∧ Low 0 ((mer b u false).col 0 ⬝ᵥ x) := by
  intro x
  let q := (mer b u false)ᵀ *ᵥ x
  have v := unit_exact hp
  have j : Price 0 x := (hg.root_exact v).price.neg.ktx v.price
  refine ⟨j,gram q ?_ ?_ ?_⟩
  · have e : x ⬝ᵥ (g⁻¹ *ᵥ x) = 0 := hg.root_quad p
    rw [eq,s.g_inv,← mulVec_mulVec,← mulVec_mulVec,
        dotProduct_mulVec,← mulVec_transpose] at e
    exact e
  · unfold q
    zprice [s.price,j]
  · change Low 0 ((mer b u false).col 2 ⬝ᵥ ktx _ _)
    rw [s.axis,smul_dotProduct,axis,smul_eq_mul]
    have k := hb.close hu 1 1
    exact ((denom k).mul hl).mono (by simp)

/-! ## Passage from a wing to clearance for glass -/

private theorem low_v {p : K4} (hp : Price 0 p)
    {v N : K4} (h : Low 0 (N ⬝ᵥ p)) {rev : Bool}
    (lead : High 0 (v - (Meridian.sign rev : K) • N)) :
    Low 0 (p ⬝ᵥ v) := by
  have d : High 0 ((v - (Meridian.sign rev : K) • N) ⬝ᵥ p) := by zprice [lead,hp]
  rw [sub_dotProduct] at d
  have k : Low 0 (((Meridian.sign rev : K) • N) ⬝ᵥ p) := by
    rw [smul_dotProduct,Meridian.sign]
    split
    · simpa using h.neg
    · simpa using h
  rw [dotProduct_comm]
  simpa only [add_sub_cancel] using k.add d

private theorem low_scale {c : Coil} (h : c.Tuned) : Low (10*c.cost) c.scale := by
  have p := h.thread.scale
  simpa only [inv_inv,neg_neg] using p.inv.inv (inv_ne_zero p.pos.ne')

section
variable [Request] [Design] [Forecast] [Widget]
variable {v : Vintage} {cut : Bool} {a : Year.Cell} {w : Actor} {nom}
  (h : Sighted v cut a w nom) (b : Wiring v) (ha : a ∈ v.cells)
include h b ha

private theorem wing (i e) : w.wing i e = (b.coil cut a e).wing := by
  rw [Actor.wing,h.stave,b.stave cut ha]; rfl

variable [Wind] [ArcTheory]

private theorem white {i : K} {x u} (hu : u ∈ v.ann.pocketBand)
    (eq : v.ann.pocketChart u = x) {p : K4} (hp : Price 0 p)
    (hl : Low 0 ((mer v.ann u false).col 0 ⬝ᵥ p)) :
    Act.White (w.glass i).χH (x,p) := by
  rw [h.glass]
  have t := b.fresh.leaflet.knob a 20000
  have post (e) : Weathercock (b.coil cut a e) (w.wing i e) :=
    (wing h b ha i e).symm ▸ (b.tuned cut ha e).weathercock
  have reg (e) : Smooth (w.wing i e).chart :=
    (wing h b ha i e).symm ▸ smooth (b.tuned cut ha e)
  have n := (b.tuned cut ha false).pattern
  have e := n.pi.pow 3
  refine cutoff (b := 10 * v.slip.annulusFee) t.ne_zero
    (t.price.mono (v.slip.year.width_pos _ _).le) e.ne_zero (e.price.high ?_) hp
    (fun e => (reg e).pad _) (fun e => smoothV _ _ (reg e) _) ?_
  · push_cast
    change 10 * (b.coil cut a false).cost < _
    linarith only [n.cost_pos,n.buffer_ge,n.room_ge,n.pitch_ge]
  · intro e he
    dsimp only
    have legal : ((w.stave i).wing e).chart.Legal :=
      show (w.wing i e).chart.Legal from
        (wing h b ha i e).symm ▸ (b.tuned cut ha e).chart_legal
    obtain ⟨y,hy,rfl⟩ := Check.lamp legal he
    rw [V_pos legal hy,dotProduct_neg]
    apply Low.neg
    have z := low_v hp hl ((post e).windage hy hu eq).leading
    have s : Low (10 * v.slip.annulusFee) (b.coil cut a e).b.pocketUnit :=
      low_scale (b.tuned cut ha e)
    have k := s.mul z
    rw [add_zero,dotProduct_smul,smul_eq_mul,mul_inv_cancel_left₀ s.ne_zero] at k
    exact k

variable [StaffTheory]

theorem clear [Warden.LowTheory] (i) {z : Plate.Pt K} (hp : z.2 ⬝ᵥ z.2 = 1)
    (hl : z.1 ∈ v.ann.tube → Low 0 (Hall.pPhi z.1 z.2)) :
    w.ClearAt i (Plate.shell (fun y => OpticK.root (nom i y.1) y.2) z) where
  hard e he := by
    obtain ⟨x,p⟩ := z
    have post : Weathercock (b.coil cut a e) (w.wing i e) :=
      (wing h b ha i e).symm ▸ (b.tuned cut ha e).weathercock
    change 0.24 ≤ w.pad i e x at he
    have agr := h.agrees i e x ⟨0.24,by norm_num,by rwa [Act.map_ofScientific]⟩
    have g := post.pad (lt_of_lt_of_le (by norm_num) he)
    obtain ⟨u,hu,rfl⟩ : ∃ u ∈ v.ann.pocketBand, v.ann.pocketChart u = x := g.band
    have r := b.fresh.regular
    obtain ⟨q,t⟩ := across r hu ((StaffTheory.line r).staff hu false)
      (h.healthy ..) agr hp (hl (r.toCharted.into hu))
    exact white h b ha hu rfl q t
  tile he := Bool.noConfusion (he.symm.trans h.tiled)

theorem focused : w.Focused nom := by
  intro i e z y lit k
  have t := b.tuned cut ha e
  have g := wing h b ha i e
  have pos : (w.wing i e).hit z y = (w.wing i e).chart.pos y := by rw [g,hit t]
  let x := (w.wing i e).chart.pos y
  have bright : (w.wing i e).chart.light y = 1 := by
    have c := lit.canvas
    rw [g] at c ⊢
    exact t.canvas_implies_lit (lt_of_lt_of_le (by norm_num) c)
  have legal : (w.wing i e).chart.Legal := g.symm ▸ t.chart_legal
  have light : 0 < (w.wing i e).chart.light y := bright.symm ▸ one_pos
  have pad : w.pad i e x = 1 := (legal.pad_at light).trans bright
  have agr := h.agrees i e x ⟨1,one_pos,by rw [map_one,pad]⟩
  have post : Weathercock (b.coil cut a e) (w.wing i e) := g.symm ▸ t.weathercock
  obtain ⟨u,hu,eq⟩ : ∃ u ∈ v.ann.pocketBand, v.ann.pocketChart u = x := post.band light
  have s := (StaffTheory.line b.fresh.regular).staff hu false
  have vel := post.windage light hu eq
  have unit : Low (10 * v.slip.annulusFee) v.ann.pocketUnit := low_scale t
  have basis := s.basis
  have m : k.m = v.ann.gCart (v.ann.pocketChart u) :=
    (congrArg (nom i) pos).trans (agr.trans (congrArg v.ann.gCart eq.symm))
  rw [← m] at basis
  have plus' : k.plus = v.ann.pocketUnit •
      v.ann.pocketUnit⁻¹ • difZ (w.wing i e).chart.pos y (0,1) := by
    rw [smul_inv_smul₀ unit.ne_zero]
    change ((w.wing i e).frame 0 z y).col 3 = _
    rw [g]
    exact plus t z y
  have healthy : Healthy k.m := h.healthy ..
  obtain ⟨a,p,l⟩ := transverse healthy rfl vel.price.price vel.time unit plus'
    (col0_price s.price) s.time (null basis) vel.leading
  exact ⟨a.mono (by linarith only [h.fee,b.fresh.regular.width]),p,
    white h b ha hu (eq.trans pos.symm) p.price l⟩

end
end Illuminate

open ZoomCalc

public theorem makeAngleTheory [ArcTheory] [Silo.Warden.LowTheory] [Wind] [StaffTheory] :
    AngleTheory where
  focused h b ha := Illuminate.focused h b ha
  clear h b ha i _ := Illuminate.clear h b ha i

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.makeAngleTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

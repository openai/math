module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationSubstitution
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Play.Pocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Syntax
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCoat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Writing polar voices on a ruling

Translate a voice, or two voices for polarization, to an auxiliary
marker on an otherwise unused solo. Only one lane of one cell; the
magnitude normalization is an input here. Widths, stationarity,
the exact silent-drive condition, and the application of the tile
averaging formula. See ADS `rell` (using the polar load) and `breact`.

* First, the tile average; see below.
* Then place the marker (`Marker.pen`) and verify its legality and
  width properties. `Page` is the relation between a stave and the
  core ray charts. We have the tile mean estimate precisely in terms
  of the rays in those charts (`Page.mean`).
* Finally, a criterion to show that stepping with the marker also
  steers moments of the actual effective equation (`Table.step`).
  For the quadratic part, it's enough to have absolute estimates
  with two different voices on the two signs of the marker. This is
  where we use the price control on the change in voice itself,
  along with prices on effective-load errors.

This does not yet include analyzing the effective equation.

# The tile average for booking a load

See ADS breact (*Full tiles and strips*). At a core position with
shine and canvas 1, integrate a ruling density over tile clock. The
change of variable from strip offset has derivative related to the
ratio between leaf and core position Jacobians. This yields a core
ruling density with a scalar factor from the strip port.

* `MaskResult.mean`: local estimate at a single spacetime point. Takes
  already mask-averaged, normalized real coupon response. Only needs
  such estimates on bright faces. Returns a product of voices at the
  point itself times a core ray and `fuel`. The latter is a positive
  scalar depending only on the port.
* Geometry: `slide` is the Jacobian of patch-to-core at fixed offset;
  close to the identity. But when differentiating on a leaf there's a
  further factor `spin`, a rank-one perturbation which needn't be
  close to the identity (`jac`). Its determinant is exactly the
  offset-to-clock `rate`. The rate is nonnegative; so even with
  density conventions one gets exact cancellation.
* Accuracy: optical, velocity, and voice factors can all be taken
  at the core, to precision comparable to the pitch; see `booking`.
* Off the chosen bright wing/port: the coupon could still be
  nonzero, say from meeting another wing. But at most one wing at
  the point has first voice nonzero, and on that wing one can reach
  a face only in the prescribed band of offsets. See `dark` and
  `daylight`. This avoids any need for global analysis of which
  rays are booked.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section
namespace Tile
open Ultra ZoomCalc DSL Stave Wing
open scoped Matrix

variable [Zoom]

/-! ## Exact Jacobian identity -/

def vector (d : Coord K) : K4 :=
  Fin.snoc (α := fun _ => K) d.1 d.2

theorem split (d : Coord K) : ∑ i, vector d i • unit i = d := by
  ext
  · simp [Prod.fst_sum, Finset.sum_apply, unit, vector]
  · simp [Prod.snd_sum, unit, vector]
    rfl

variable (f : Wing K)

def core (b : Coord K) : M4 :=
  Matrix.of fun i j => difZ f.chart.pos b (unit j) i

def slide (z : K) (a : Coord K) : M4 :=
  Matrix.of fun i j =>
    vector (difZ (Function.uncurry f.enter) (z, a) (0, unit j)) i

def phase (a : Coord K) : K4 :=
  fun i => difZ f.theta a.1 (unit i).1

def pitch (z : K) (b : Coord K) : Coord K :=
  difZ (fun t => f.leave t b) z 1

def spin (z : K) (b a : Coord K) : M4 :=
  1 - Matrix.vecMulVec (vector (pitch f z b)) (phase f a)

def rate (z : K) (b : Coord K) : K :=
  difZ (fun t => f.send t b) z 1

variable {f} {r : Gear} {g : K4 → M4} {z : K} {b a : Coord K}

section
variable [ArcTheory] (q : f.Rich r g)
include q

theorem dif_leave (z : K) (b : Coord K) :
    HasDifZ (fun t => f.leave t b) z 1 (pitch f z b) :=
  (((q.smooth.leave.hol z b).atZ (.prod (.disc ..) (.disc ..))).comp
    (f := fun t => (t, b)) (HolAt.id.pair (.const b))).hasDifZ 1

/-- As we slide the patch keeping the core point fixed, there is
no variation of the target point. -/
theorem dif_hit_pitch (ha : a = f.leave z b) :
    difZ (Function.uncurry f.hit) (z, a) (1, pitch f z b) = 0 := by
  subst a
  rw [← ((HasDifZ.id.pair (dif_leave q z b)).comp
    ((q.smooth.hit.hol _ _).atZ (.prod (.disc ..) (.disc ..)))).difZ]
  simp [hit, q.diagram.enter_leave]

theorem dif_core (b d : Coord K) (i) :
    difZ f.chart.pos b d i = ∑ j, core f b i j * vector d j := by
  have hp : HolAt f.chart.pos b := ⟨_, q.smooth.chart_pos.hol _⟩
  conv => lhs; rw [← split d, hp.difZ_dir_sum]
  simp only [hp.difZ_dir_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem dif_hit (ha : a = f.leave z b) (i j) :
    difZ (Function.uncurry f.hit) (z, a) (0, unit j) i = (core f b * slide f z a) i j := by
  have he := (q.smooth.enter.hol z a).atZ (.prod (.disc ..) (.disc ..))
  have hp (c) : HolAt f.chart.pos c := ⟨_, q.smooth.chart_pos.hol _⟩
  change difZ (fun p => f.chart.pos (Function.uncurry f.enter p)) _ _ i = _
  rw [(hp _).difZ_comp he,
    show Function.uncurry f.enter (z, a) = b by rw [ha]; exact q.diagram.enter_leave ..]
  exact dif_core q ..

theorem jac (ha : a = f.leave z b) :
    f.jac z a = core f b * slide f z a * spin f z b a := by
  have hh := (q.smooth.hit.hol z a).atZ (.prod (.disc ..) (.disc ..))
  ext i j
  have h : f.direction a j =
      phase f a j • (1, pitch f z b) + ∑ k, spin f z b a k j • (0, unit k) := by
    apply Prod.ext
    · simp [Prod.fst_sum, direction, phase]
    · simp [Prod.snd_sum, spin, Matrix.one_apply, sub_smul, Finset.sum_sub_distrib,
        Matrix.vecMulVec_apply,
        mul_comm _ (phase f a j), mul_smul, ← Finset.smul_sum, split, direction]
  change difZ (Function.uncurry f.hit) _ (f.direction a j) i = _
  rw [h, hh.difZ_dir_add, hh.difZ_dir_smul, dif_hit_pitch q ha, smul_zero, zero_add,
    hh.difZ_dir_sum, Finset.sum_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [hh.difZ_dir_smul, Pi.smul_apply, smul_eq_mul, dif_hit q ha, mul_comm]

theorem det_spin (hb : f.Lit b) (ha : a = f.leave z b) :
    (spin f z b a).det = rate f z b := by
  have ht : HolAt f.theta (f.leave z b).1 := ⟨_, q.smooth.theta.hol _⟩
  have hr : rate f z b = 1 - difZ f.theta a.1 (pitch f z b).1 := by
    rw [rate, show (fun t => f.send t b) =
      (fun t => (t + f.theta b.1) - f.theta (f.leave t b).1) from funext fun _ => by
        rw [send, q.diagram.drift hb, add_sub_assoc], ha,
      ((HasDifZ.id.add (.const _)).sub ((dif_leave q z b).fst.comp ht)).difZ, add_zero]
  rw [spin, hr]
  rw [show Matrix.vecMulVec (vector (pitch f z b)) (phase f a) =
    Matrix.replicateCol (Fin 1) (vector (pitch f z b)) * Matrix.replicateRow _ (phase f a) by
      ext; simp [Matrix.mul_apply, Matrix.vecMulVec_apply],
    Matrix.det_one_sub_mul_comm, Matrix.det_unique]
  subst a
  conv => rhs; rw [← split (pitch f z b)]
  simp only [Prod.fst_sum, ht.difZ_dir_sum, Prod.smul_fst, ht.difZ_dir_smul,
    Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem det_jac (hb : f.Lit b) (ha : a = f.leave z b) :
    (f.jac z a).det = (core f b).det * (slide f z a).det * rate f z b := by
  rw [jac q ha, Matrix.det_mul, Matrix.det_mul, det_spin q hb ha]

theorem vel (ha : a = f.leave z b) :
    (f.jac z a).col 3 = (core f b * slide f z a).col 3 := by
  have u : (unit 3).1 = (0 : Launch K) := by
    ext j
    fin_cases j <;> rfl
  have d : f.direction a 3 = (0, unit 3) := by rw [direction, u, difZ_dir_zero]
  funext i
  change difZ (Function.uncurry f.hit) _ (f.direction a 3) i = _
  rw [d, dif_hit q ha]
  rfl

end

/-! ## Accuracy -/

section

variable [ArcTheory] (q : f.Rich r g)
include q

theorem has_rate (z : K) (b : Coord K) :
    HasDifZ (fun t => f.send t b) z 1 (rate f z b) :=
  (((q.smooth.send.hol z b).atZ (.prod (.disc ..) (.disc ..))).comp
    (f := fun t => (t, b)) (HolAt.id.pair (.const b))).hasDifZ 1

theorem price_rate (z : K) (b : Coord K) : Price (-r.offset) (rate f z b) :=
  (has_rate q z b).limZ.price <| Filter.Eventually.of_forall fun t => by
    simpa [div_eq_inv_mul] using q.diagram.send_sec (z + t) z b

theorem rate_nonneg (z : K) (b : Coord K) : 0 ≤ rate f z b := by
  by_contra! h
  obtain ⟨p, hp⟩ := exists_low h.ne
  obtain ⟨t, ht⟩ := ((has_rate q z b).limZ.high p).exists
  have l := (le_abs_self _).trans_lt (ht.abs_lt hp)
  rw [abs_of_neg h, sub_lt_iff_lt_add, neg_add_cancel, smul_eq_mul, smul_eq_mul, mul_one] at l
  apply l.not_ge
  rcases le_total 0 t with e|e
  · exact mul_nonneg (inv_nonneg.2 e)
      (sub_nonneg.2 ((q.diagram.mono b).monotone (le_add_of_nonneg_right e)))
  · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 e)
      (sub_nonpos.2 ((q.diagram.mono b).monotone (add_le_of_nonpos_right e)))

omit [ArcTheory] q in
theorem unit_price (i) : Price 0 (Wing.unit i : Coord K) :=
  Price.pair (price_pi_iff.mpr fun _ => by split <;> first | exact .one | exact .zero)
    (by split <;> first | exact .one | exact .zero)

theorem price_core (hb : f.Lit b) : Price (-r.b) (core f b) := by
  have hh := q.smooth.chart_pos.hol b
  have hp (c) (hc : c ∈ disc r.b b) : Price 0 (f.chart.pos c - f.chart.pos b) := by
    simpa only [sub_self] using (q.motion hb hc (High.price hc)).pos
  refine price_matrix_iff.mpr fun i j => ?_
  have h := (hh.sub (.const _)).price_difZ_disc hp mem_disc_self (unit_price j)
  rw [(hh.atZ (.disc ..)).difZ_sub (.const _), difZ_const, sub_zero,
    add_zero, zero_sub] at h
  exact h.apply i

theorem slide_eye (z : K) (a : Coord K) :
    Price (r.pitch - r.b - r.b) (slide f z a - 1) := by
  have h := (q.smooth.skew.hol z a).mono (show disc r.b (z, a) ⊆ _ from fun y hy =>
    ⟨(High.fst hy).mono q.valid.offset_le, High.snd hy⟩)
  refine price_matrix_iff.mpr fun i j => ?_
  let d := difZ (Function.uncurry f.skew) (z, a) (0, unit j)
  have l : Price (r.pitch - r.b - r.b) d := by
    simpa only [add_zero] using h.price_difZ_disc (fun y _ => q.diagram.skew y.1 y.2)
      mem_disc_self (.pair .zero (unit_price j))
  have e : difZ (Function.uncurry f.enter) (z, a) (0, unit j) = unit j + d :=
    ((HasDifZ.id (x := (z, a)) (v := (0, unit j))).snd.add ((h.atZ (.disc ..)).hasDifZ _)).difZ
  rw [Matrix.sub_apply, slide, Matrix.of_apply, e, vector, unit, Matrix.one_apply]
  induction i using Fin.lastCases with
  | cast k =>
    rw [Fin.snoc_castSucc]
    simpa using l.fst.apply k
  | last =>
    rw [Fin.snoc_last]
    change Price _ ((if 3 = j then _ else _) + d.2 - (if 3 = j then _ else _))
    rw [add_sub_cancel_left]
    exact l.snd

end

/-- Keeping track of relative precision in a product. -/
structure Couple (e p : ℝ) (x y : K) : Prop where
  left : Price p x
  right : Price p y
  sub : Price (p + e) (x - y)

theorem Couple.mul {e p q} {x y u v : K} (h : Couple e p x y) (k : Couple e q u v) :
    Couple e (p + q) (x * u) (y * v) where
  left := h.left.mul k.left
  right := h.right.mul k.right
  sub := by
    rw [← sub_add_sub_cancel (x*u) (x*v) (y*v), ← mul_sub, ← sub_mul]
    exact ((h.left.mul k.sub).mono (by karith)).add ((h.sub.mul k.right).mono (by karith))

theorem Couple.abs {e p} {x y : K} (h : Couple e p x y) : Couple e p |x| |y| :=
  ⟨h.left.abs, h.right.abs, h.sub.of_abs_le (abs_abs_sub_abs_le_abs_sub _ _)⟩

theorem bounds (h : r.Valid) : 0 ≤ r.b ∧ 10^6 * r.b < r.pitch :=
  ⟨h.offset_nonneg.trans h.offset_le, h.lt_pitch⟩

/-- Scalar inputs for the average: regularity even on physical
spacetime scales much wider than the tile. -/
structure Quiet (r : Gear) (w : K4 → K) : Prop where
  price (x) : Price 0 (w x)
  hol (x) : Hol w (disc (r.pitch / 1000) x)

section
variable [ArcTheory] (q : f.Rich r g)
include q

theorem pair_det (z : K) (a : Coord K) :
    Couple (9 / 10 * r.pitch) 0 1 |(slide f z a).det| := by
  have bound (m : M4) (hm : m ∈ disc 0 1) : Price 0 m.det := by
    have p : Price 0 m := by
      simpa only [sub_add_cancel] using (High.price hm).add .one
    simpa only [mul_zero] using p.detZ
  have pd := slide_eye q z a
  have md : slide f z a ∈ disc 0 1 := pd.high (by karith [bounds q.valid])
  have h := Hol.id.detZ.price_sub_disc bound md mem_disc_self pd
  rw [Matrix.det_one] at h
  have e : Couple (9 / 10 * r.pitch) 0 1 (slide f z a).det :=
    ⟨.one, bound _ md, by
      rw [← neg_sub]
      exact h.neg.mono (by karith [bounds q.valid])⟩
  simpa only [abs_one] using e.abs

theorem pair_vel (hb : f.Lit b) (ha : a = f.leave z b) (hz : z ∈ r.band (-1) 1) (i) :
    Couple (9 / 10 * r.pitch) (-r.b) ((f.jac z a).col 3 i) ((core f b).col 3 i) := by
  have pp := (q.posed hz (ha ▸ (q.lit_leave z b).mpr hb)).jac
  have pc := price_core q hb
  refine ⟨price_matrix_iff.mp pp i 3, price_matrix_iff.mp pc i 3, ?_⟩
  rw [vel q ha]
  have pd := pc.mul (slide_eye q z a)
  rw [mul_sub, mul_one] at pd
  exact (price_matrix_iff.mp pd i 3).mono (by karith [bounds q.valid])

omit [ArcTheory] in
theorem step (ha : a = f.leave z b) :
    Price (r.pitch - r.b) (a - b) ∧ a ∈ disc r.b b := by
  have p : Price (r.pitch - r.b) (a - b) := by
    rw [ha, leave, add_sub_cancel_left]
    exact q.diagram.unskew ..
  exact ⟨p, p.high (by karith [bounds q.valid])⟩

theorem pair_voice {w} (hw : Quiet r w) (hb : f.Lit b) (ha : a = f.leave z b) :
    Couple (9 / 10 * r.pitch) 0 (w (f.chart.pos a)) (w (f.chart.pos b)) := by
  have p := (q.motion hb (step q ha).2 (step q ha).1).pos
  exact ⟨hw.price _, hw.price _, ((hw.hol _).price_sub_disc (fun x _ => hw.price x)
    (p.high (by karith [bounds q.valid])) mem_disc_self p).mono (by karith [bounds q.valid])⟩

theorem pair_opt (hb : f.Lit b) (ha : a = f.leave z b) (hz : z ∈ r.band (-1) 1)
    (ho : f.opt 0 b 0 = 1) :
    Couple (9 / 10 * r.pitch) (-r.b) |f.opt z a 0| 1 := by
  have bound (c) (hc : c ∈ disc r.b b) := (q.posed hz (q.lit_disc hb hc)).opt
  have hol : Hol (f.opt z) (disc r.b b) :=
    (q.smooth.opt.hol z b).comp (f := fun c => (z, c)) (Hol.pair (.const z) .id)
      (fun _ hc => ⟨mem_disc_self, hc⟩)
  have x := (hol.price_sub_disc bound (step q ha).2 mem_disc_self (step q ha).1).apply 0
  have y := (q.posed hz hb).opt_small.apply 0
  rw [Pi.sub_apply] at x y
  rw [ho] at y
  rw [← abs_one (α := K)]
  refine Couple.abs ⟨(bound _ (step q ha).2).apply _, Price.one.mono (by karith [bounds q.valid]),
    ?_⟩
  rw [← sub_add_sub_cancel _ (f.opt z b 0) _]
  exact (x.mono (by karith [bounds q.valid])).add (y.mono (by karith [bounds q.valid]))

end

/-- Ruling density (one matrix entry). -/
def ray (m : M4) (i j : Fin 4) : K :=
  |m.det|⁻¹ * (m.col 3 i * m.col 3 j)

/-- Density coefficient after mask averaging, omitting scalar and
glow factors. -/
def leafRay (f : Wing K) (u v : K4 → K) (z : K) (a : Coord K) (i j : Fin 4) : K :=
  |f.opt z a 0| * (u (f.chart.pos a) * v (f.chart.pos a)) * ray (f.jac z a) i j

def coreRay (f : Wing K) (u v : K4 → K) (b : Coord K) (i j : Fin 4) : K :=
  (u (f.chart.pos b) * v (f.chart.pos b)) * ray (core f b) i j

theorem cancel {d p q t x y v w : K} (eqn : d = p * q * t) (ne : d ≠ 0) :
    t * (x * (d⁻¹ * v)) - y * (p⁻¹ * w) = (t * d⁻¹) * (x * v - q * (y * w)) := by
  subst d
  obtain ⟨⟨hp, hq⟩, ht⟩ := show (p ≠ 0 ∧ q ≠ 0) ∧ t ≠ 0 by simpa using ne
  field_simp

section
variable [ArcTheory]

theorem booking (q : f.Rich r g) {u v} (hu : Quiet r u) (hv : Quiet r v)
    (hb : f.Lit b) (ha : a = f.leave z b) (hz : z ∈ r.band (-1) 1)
    (ho : f.opt 0 b 0 = 1) (i j) :
    Price (r.pitch / 2) (rate f z b * leafRay f u v z a i j - coreRay f u v b i j) := by
  have o := pair_opt q hb ha hz ho
  have w := (pair_voice q hu hb ha).mul (pair_voice q hv hb ha)
  have v' := pair_vel q hb ha hz
  have delta := ((pair_det q z a).mul ((o.mul w).mul ((v' i).mul (v' j)))).sub
  rw [one_mul, one_mul] at delta
  have jac := (q.posed hz (ha ▸ (q.lit_leave z b).mpr hb)).jac_low.abs
  have eqn := congrArg abs (det_jac q hb ha)
  rw [abs_mul, abs_mul, abs_of_nonneg (rate_nonneg q ..)] at eqn
  rw [leafRay, coreRay, ray, ray, cancel eqn jac.ne_zero]
  exact (((price_rate q z b).mul jac.inv).mul delta).mono
    (by karith [bounds q.valid, q.valid.offset_le])

end

/-! ## Changing the clock -/

def clock (f : Wing K) (e : Bool) (b : Coord K) (z : K) : K :=
  Wing.sign e * (f.send z b - f.theta b.1)

theorem send_reg (q : f.Rich r g) (b : Coord K) :
    UniformZ r.offset (fun z => f.send z b) where
  lifts := q.smooth.send.lifts.comp (f := fun z => (z, b)) (.pair .id (.const b))
    (Set.mapsTo_univ ..)
  hol z := (q.smooth.send.hol z b).comp (f := fun z => (z, b)) (.pair .id (.const b))
    (fun _ h => ⟨h, mem_disc_self⟩)

theorem lift_clock (q : f.Rich r g) (e b) : Lifts (clock f e b) :=
  (LiftsOn.const _).mul ((send_reg q b).lifts.sub (.const _))

theorem lift_rate [TransferTheory] [FilterTheory] (q : f.Rich r g) (b : Coord K) :
    Lifts (fun z => rate f z b) :=
  ((send_reg q b).lifts.difZ_local (fun z _ => ⟨Set.subset_univ _, (send_reg q b).hol z⟩)).comp
    (f := fun z => (z, 1)) (.pair .id (.const _)) (fun _ _ => ⟨trivial, trivial⟩)

theorem has_clock [ArcTheory] (q : f.Rich r g) (e b z) :
    HasDifZ (clock f e b) z 1 (Wing.sign e * rate f z b) := by
  simpa only [sub_zero, smul_eq_mul] using!
    ((has_rate q z b).sub (.const (f.theta b.1))).const_smul (Wing.sign e)

section
variable [TransferTheory] [FilterTheory] [IntegrationTheory] [ArcTheory]

theorem dial (q : f.Rich r g) (e b) {F : K → K} (hF : Lifts F) :
    ∃ w, (∫ᶻ z in w..(w+1), rate f z b * F (clock f e b z)) = integralZ unitZ F := by
  let w := f.recv (f.theta b.1 - (if e then 1 else 0)) b
  have h0 : clock f e b w = if e then 1 else 0 := by
    unfold clock w
    rw [q.diagram.send_recv]
    cases e <;> simp [Wing.sign]
  have h1 : clock f e b (w+1) = if e then 0 else 1 := by
    have h : clock f e b (w+1) = clock f e b w + Wing.sign e := by
      rw [clock, clock, send, send, q.periods.drift w 1 .one]
      ring
    rw [h, h0]
    cases e <;> simp [Wing.sign]
  have h := boxZ_subst (a := w) (b := w+1) hF
    ((lift_clock q e b).mono (Set.subset_univ _))
    ((LiftsOn.const _).mul ((lift_rate q b).mono (Set.subset_univ _)))
    (fun z _ => has_clock q e b z)
  rw [h0, h1] at h
  refine ⟨w, ?_⟩
  cases e
  · simpa [Wing.sign] using! h
  · have hswap : integralZ (boxZ 1 0) F = -integralZ unitZ F :=
      boxZ_symm_k (hF.mono (Set.subset_univ _))
    simpa [Wing.sign, integralZ_neg, hswap] using h

theorem dial_price [GenericAPI.BoundTheory] (q : f.Rich r g) (e b)
    {F P : K → K} (hF : Lifts F) (hP : Lifts P) (hp : PeriodicZ P)
    {a : K} {s : ℝ} (h : ∀ z, Price s (rate f z b * F (clock f e b z) - P z * a)) :
    Price s (integralZ unitZ F - integralZ unitZ P * a) := by
  obtain ⟨w, hw⟩ := dial q e b hF
  have hper : integralZ unitZ P = integralZ (boxZ w (w+1)) P := by
    simpa only [zero_add, add_comm 1 w] using!
      ((unitZ_translate w hp hP).symm.trans
        (boxZ_translate (a := 0) (b := 1) (hP.mono (Set.subset_univ _))))
  rw [←hw, hper, ←integralZ_mul_const, ←integralZ_sub, ← zero_add s]
  exact price_integralZ_finite
    (by rw [boxZ_mass_k, add_sub_cancel_left]; exact .one)
    ((((lift_rate q b).mul (hF.comp (lift_clock q e b) (Set.mapsTo_univ ..))).sub
      (hP.mul (.const a))).mono (Set.subset_univ _)) (fun z _ => h z)

end

/-! ## Port factor -/

open SlotAperture

def stripe (p z : K) : K :=
  (SlotAperture.cap 0.10 0.15 (cfrac (z - p / 2) / p))^2

def fuel (p : K) : K := integralZ unitZ (stripe p)

theorem periodic (p) : PeriodicZ (stripe p) := by
  intro x z hz
  rw [stripe, stripe, cfrac_int (y := x - p / 2)]
  rwa [sub_sub_sub_cancel_right, add_sub_cancel_left, ← cartInt_k]

theorem stripe_price (p z) : Price 0 (stripe p z) :=
  price_of_mem (by rw [stripe, sq]; exact SlotAperture.mul_mem (cap_mem ..) (cap_mem ..))

section
variable [ElemTheory]

theorem lift_stripe (p) : Lifts (stripe p) := by
  let B := fun x => (SlotAperture.cap 0.10 0.15 (x / p))^2
  have h : Lifts B := by
    simp only [B, div_eq_mul_inv, sq]
    have hl : Lifts (fun x => SlotAperture.cap 0.10 0.15 (x * p⁻¹)) :=
      (uniform_cap (Bright.milli (by karith)).low).lifts.comp (f := fun x => x * p⁻¹)
        (LiftsOn.id.mul (.const _)) (Set.mapsTo_univ ..)
    exact hl.mul hl
  have e : B (-(1/2)) = B (1/2) := by dsimp only [B]; rw [neg_div, cap_neg]
  exact (lifts_comp_cfrac h e).comp (f := fun x => x - p / 2)
    (LiftsOn.id.sub (.const _)) (Set.mapsTo_univ ..)

variable [IntegrationTheory] [GenericAPI.BoundTheory]

theorem fuel_lower {p : K} (hp : 0 < p) (hp' : p ≤ 1) : 0.10 * p ≤ fuel p := by
  let a := p / 2
  let c := a + 0.10 * p
  have ac : a ≤ c := by unfold c; karith [hp]
  have nz (s t : K) (hst : s ≤ t) :
      0 ≤ integralZ (boxZ s t) (stripe p) := by
    simpa only [integralZ_const, smul_zero] using
      integralZ_mono_finite (μ := boxZ s t) (by rw [boxZ_mass_k]; exact sub_nonneg.2 hst)
        (.const 0) ((lift_stripe p).mono (Set.subset_univ _)) (fun _ _ => sq_nonneg _)
  have lo : 0.10 * p ≤ integralZ (boxZ a c) (stripe p) := by
    have ml : (∫ᶻ _x : K in a..c, (1 : K)) = 0.10 * p := by
      rw [integralZ_const, boxZ_mass_k, smul_eq_mul]; unfold c; karith
    rw [← ml]
    apply integralZ_mono_finite (by rw [boxZ_mass_k]; exact sub_nonneg.2 ac)
      (.const _) ((lift_stripe p).mono (Set.subset_univ _))
    intro z hz
    rw [boxZ_set_k, Set.uIcc_of_le ac] at hz
    have hz' : 0 ≤ z - a ∧ z - a ≤ 0.10 * p := by
      obtain ⟨l, u⟩ := hz; unfold c at u; constructor <;> karith [l, u]
    have cf : cfrac (z-a) = z-a :=
      cfrac_eq' (by rw [abs_of_nonneg hz'.1]; karith [hz', hp']) (by rw [sub_self]; exact .zero)
    have v : |(z - a) / p| ≤ 0.10 := by
      rw [abs_of_nonneg (div_nonneg hz'.1 hp.le)]
      exact (div_le_iff₀ hp).mpr hz'.2
    rw [stripe, cf, cap_eq_one (by karith) v, one_pow]
  change 0.10*p ≤ integralZ (boxZ 0 1) (stripe p)
  rw [← boxZ_add_k (b := a) ((lift_stripe p).mono (Set.subset_univ _)),
    ← boxZ_add_k (a := a) (b := c) ((lift_stripe p).mono (Set.subset_univ _))]
  exact le_add_of_nonneg_of_le (nz 0 a (by unfold a; karith [hp]))
    (le_add_of_le_of_nonneg lo (nz c 1 (by unfold c a; karith [hp'])))

theorem fuel_good {p : K} (hp : 0 < p) (hp' : p ≤ 1) (hl : Low 0 p) :
    0 < fuel p ∧ ExactPrice 0 (fuel p) := by
  have lb := fuel_lower hp hp'
  have pos : 0 < 0.10*p := by karith [hp]
  refine ⟨pos.trans_le lb, ?_, ?_⟩
  · simpa only [fuel, add_zero] using
      (price_integralZ_finite (μ := unitZ) (p := 0)
        (by rw [unitZ_mass]; exact .one)
        ((lift_stripe p).mono (Set.subset_univ _)) (fun z _ => stripe_price _ z))
  · have low : Low 0 (0.10*p) := by
      simpa only [add_zero] using (Bright.milli (x := 0.10) (by karith)).low.mul hl
    exact low.of_abs_le (by rw [abs_of_pos pos]; exact lb.trans (le_abs_self _))

end

/-! ## The mean formula -/

/-- A placement up to periods on a stave face. -/
structure Visit (s : Stave K) (x : K4) (t : K) (e : Bool) (z : K) (a : Coord K) :
    Prop where
  hit : (s.wing e).hit z a = x
  slot : IntK (t - Wing.sign e * (z - (s.wing e).theta a.1))
  face : s.Face e z a

/-- Data for one matrix entry of the normalized (sign reversed)
coupon. If the entry is nonzero there is a visited face; on each
visited face we have the result of mask averaging. The input voices
need only be quiet and the first one (`u`) locate a unique core bright
position when nonzero. -/
structure MaskResult (s : Stave K) (x : K4) (r : Gear) (u v : Bool → K4 → K)
    (seat : Bool → Coord K) (i j : Fin 4) (p : ℝ) (F : K → K) : Prop where
  tiled : s.tiled = true
  offset : r.offset = 0
  toll : p ≤ r.pitch / 4
  left (e) : Quiet r (u e)
  right (e) : Quiet r (v e)
  seat_pos {e} : u e x ≠ 0 → (s.wing e).chart.pos (seat e) = x
  canvas {e} : u e x ≠ 0 → (s.wing e).canvas (seat e) = 1
  shine {e} : u e x ≠ 0 → (s.wing e).shine (seat e).1 = 1
  opt {e} : u e x ≠ 0 → (s.wing e).opt 0 (seat e) 0 = 1
  unique {e e'} : u e x ≠ 0 → u e' x ≠ 0 → e = e'
  lifts : Lifts F
  visit {t} : F t ≠ 0 → ∃ e z a, Visit s x t e z a
  estimate {t e z a} : Visit s x t e z a →
    Price p (F t - (s.glow e z a.1)^2 * leafRay (s.wing e) (u e) (v e) z a i j)

variable {s : Stave K} {x : K4} {t : K} {e : Bool}

theorem Visit.lit (h : Visit s x t e z a) (q : s.Rich r g) : (s.wing e).Lit a := by
  have pos := h.face.canvas.pos (.milli (by karith))
  rw [Lit, (q.pen e).aperture.light pos]
  exact bright_one

theorem Visit.band (h : Visit s x t e z a) (q : s.Rich r g) : z ∈ r.band (-1) 1 := by
  rw [Gear.band, ← q.tiled]
  split
  case isFalse => trivial
  rename_i ht
  have hs : |s.offset z| ≤ 0.25 := (h.face.offset.lt (.milli (by karith))).le
  rw [Stave.offset, ite_eq_left ht, q.port, abs_div, abs_of_pos q.valid.port_pos,
    div_le_iff₀ q.valid.port_pos] at hs
  refine ⟨_, int_sub_cfrac (z - r.port/2), ?_, ?_⟩ <;>
    karith [abs_le.mp hs, q.valid.port_pos]

theorem Visit.offset_matches (h : Visit s x t e z a) (q : s.Rich r g)
    {z' a'} (p : (s.wing e).Places e t x z' a') : s.offset z' = s.offset z := by
  let k := t - Wing.sign e * (z - (s.wing e).theta a.1)
  let j := Wing.sign e * k
  have hj : IntK j := by
    have hk : IntK k := h.slot
    unfold j
    cases e
    · rwa [Wing.sign, one_mul]
    · rw [Wing.sign, neg_one_mul]
      exact hk.neg
  have hp : (s.wing e).Places e t x (z+j) a := by
    refine ⟨h.lit q, ?_, ?_⟩
    · rw [leaf]; unfold j k
      cases e <;> rw [Wing.sign] <;> karith
    · rw [Wing.hit, enter, (q.pen e).periods.skew z j (cartInt_k.mpr hj)]
      exact h.hit
  exact (s.offset_int ((q.pen e).mate p hp).2).trans
    (s.offset_int (by rw [add_sub_cancel_left]; exact hj))

theorem places (q : f.Rich r g) (hb : f.Lit b) (hx : f.chart.pos b = x)
    (ha : a = f.leave z b) (ht : t = clock f e b z) :
    f.Places e t x z a := by
  subst a t
  refine ⟨(q.lit_leave z b).mpr hb, ?_, ?_⟩
  · rw [clock, send, q.diagram.drift hb, leaf]
    cases e <;> rw [Wing.sign] <;> karith
  · rw [hit, q.diagram.enter_leave, hx]

theorem visit_slot (p : f.Places e t x z a) :
    IntK (t - Wing.sign e * (z - f.theta a.1)) := by
  have : t - Wing.sign e * (z - f.theta a.1) = 0 := by
    rw [← p.leaf, leaf]; cases e <;> rw [Wing.sign] <;> karith
  rw [this]
  exact .zero

variable [ArcTheory]

theorem margins (q : f.Rich r g) (hc : f.canvas b = 1) (hs : f.shine b.1 = 1)
    (ha : a = f.leave z b) :
    0.9 ≤ f.canvas a ∧ 0.9 ≤ f.shine a.1 := by
  obtain ⟨pd, md⟩ := step q ha
  have c := (q.smooth.canvas.hol b).price_sub_disc
    (fun d _ => price_of_mem (q.aperture.canvas d)) md mem_disc_self pd
  have s := (q.smooth.shine.hol b.1).price_sub_disc
    (fun l _ => price_of_mem (q.aperture.shine l))
    (y := a.1) (High.fst md) mem_disc_self pd.fst
  rw [hc] at c
  rw [hs] at s
  have marg {m : K} (hm : High 0 (m - 1)) : 0.9 ≤ m :=
    (show ShadeLE 1 m from (ShadeLE.refl _).of_high_right hm).gt
      (z := 0.9) (.milli (by karith)) |>.le
  exact ⟨marg (c.high (by karith [bounds q.valid])), marg (s.high (by karith [bounds q.valid]))⟩

namespace MaskResult

variable {u v : Bool → K4 → K} {seat : Bool → Coord K}
  {i j : Fin 4} {p : ℝ} {F : K → K}
  (h : MaskResult s x r u v seat i j p F)
include h

theorem dark (q : s.Rich r g) (w : Visit s x t e z a) (hu : u e x = 0) :
    Price p (F t) := by
  have lit := w.lit q
  have lit' := ((q.pen e).lit_enter z a).mpr lit
  have l := (pair_voice (q.pen e) (h.left e) lit'
    ((q.pen e).diagram.leave_enter z a).symm).sub
  change Price _ (_ - u e ((s.wing e).hit z a)) at l
  rw [w.hit, hu, sub_zero] at l
  have r' := (h.right e).price ((s.wing e).chart.pos a)
  have pose := (q.pen e).posed (w.band q) lit
  have jac (i) : Price (-r.b) (((s.wing e).jac z a).col 3 i) :=
    price_matrix_iff.mp pose.jac i 3
  have g' : Price 0 ((s.glow e z a.1)^2) := by
    rw [sq]
    exact price_of_mem (SlotAperture.mul_mem (glow_mem ..) (glow_mem ..))
  have c := g'.mul (((pose.opt.apply 0).abs.mul (l.mul r')).mul
    (pose.jac_low.abs.inv.mul ((jac i).mul (jac j))))
  have cp : Price p ((s.glow e z a.1)^2 * leafRay (s.wing e) (u e) (v e) z a i j) :=
    c.mono (by karith [bounds q.valid, h.toll])
  simpa only [sub_add_cancel] using (h.estimate w).add cp

/-- Comparison, after changing the clock at an occupied seat.
Outside the stripe the estimated term will just be zero. -/
theorem daylight (q : s.Rich r g) (hu : u e x ≠ 0)
    (ht : t = clock (s.wing e) e (seat e) z) :
    Price p (rate (s.wing e) z (seat e) * F t -
      stripe s.port z * coreRay (s.wing e) (u e) (v e) (seat e) i j) := by
  have lit : (s.wing e).Lit (seat e) := by
    rw [Lit, (q.pen e).aperture.light (by rw [h.canvas hu]; exact zero_lt_one)]
    exact bright_one
  let a := (s.wing e).leave z (seat e)
  obtain ⟨ca, sh⟩ := margins (q.pen e) (h.canvas hu) (h.shine hu) (a := a) rfl
  have pl := places (q.pen e) lit (h.seat_pos hu) (a := a) rfl ht
  have gl : (s.glow e z a.1)^2 = stripe s.port z := by
    rw [glow, ramp_eq_one (by karith) sh, one_mul, Stave.offset, ite_eq_left h.tiled, stripe]
  have pr := price_rate (q.pen e) z (seat e)
  rw [h.offset, neg_zero] at pr
  by_cases wc : s.Face e z a
  · -- Both the posed estimate and Jacobian compensation are available.
    have w : Visit s x t e z a := ⟨pl.hit, visit_slot pl, wc⟩
    have l := pr.mul (h.estimate w)
    have r' := (stripe_price s.port z).mul
      (booking (q.pen e) (h.left e) (h.right e) lit (a := a) rfl (w.band q) (h.opt hu) i j)
    rw [gl, zero_add, mul_sub, mul_left_comm _ (stripe s.port z)] at l
    rw [mul_sub] at r'
    simpa only [sub_add_sub_cancel] using
      l.add (r'.mono (by karith [h.toll, bounds q.valid]))
  · -- Stripe absent. A nonvanishing output now meets an unoccupied wing.
    have wo : ¬ s.Open e z a.1 := fun wo =>
      wc ⟨wo, .of_le ((by karith : (0.2:K) ≤ 0.9).trans ca)⟩
    have gz : s.glow e z a.1 = 0 := by
      by_contra yn
      exact wo (open_of_glow yn)
    rw [← gl, gz, sq, zero_mul, zero_mul, sub_zero]
    have pt : Price p (F t) := by
      by_cases zero : F t = 0
      · rw [zero]; exact .zero
      obtain ⟨e', z', a', w⟩ := h.visit zero
      refine h.dark q w ?_
      by_contra hu'
      obtain rfl := h.unique hu hu'
      refine wo ⟨.of_le (le_trans (by karith) sh), ?_⟩
      rw [w.offset_matches q pl]
      exact w.face.offset
    simpa only [zero_add] using pr.mul pt

/-- Tile-clock average: core rays with the common strip fuel. -/
theorem mean [TransferTheory] [FilterTheory] [IntegrationTheory]
    [GenericAPI.BoundTheory] [ElemTheory] (q : s.Rich r g) :
    Price p (integralZ unitZ F - fuel s.port *
      ∑ e, (u e x * v e x) * ray (core (s.wing e) (seat e)) i j) := by
  by_cases dark' : ∀ e, u e x = 0
  · simp only [dark', zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
    rw [← zero_add p]
    refine price_integralZ_finite (by rw [unitZ_mass]; exact .one)
      (h.lifts.mono (Set.subset_univ _)) (fun t _ => ?_)
    by_cases zero : F t = 0
    · rw [zero]; exact .zero
    obtain ⟨e, _, _, w⟩ := h.visit zero
    exact h.dark q w (dark' e)
  push Not at dark'
  obtain ⟨e, he⟩ := dark'
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · have d := dial_price (q.pen e) e (seat e) h.lifts (lift_stripe s.port)
      (periodic s.port) (fun _ => h.daylight q he rfl)
    rw [coreRay, h.seat_pos he] at d
    exact d
  · intro e' _ ne
    rw [show u e' x = 0 from by_contra (fun hn => ne (h.unique hn he)), zero_mul, zero_mul]

end MaskResult

end Tile
end

section
open Ultra ZoomCalc Cal Polaris DSL
open scoped Matrix

variable [Zoom]
variable {P : Pier} {V : Vega P}

/-! ## Roles -/

/-- Enough width budget for using voices at a particular scale. -/
def Width (P : Pier) (a : ℝ) : Prop :=
  ∀ x, disc a x ⊆ P.box P.T x

/-- Auxiliary voices. We work with this ball to polarize the
quadratic calculation in arbitrary difference directions. -/
structure Soft (V : Vega P) (w : Voice) : Prop where
  price : Price 0 w
  lifts (b) : Lifts (w b)
  wide (b x) : Hol (w b) (P.box P.T x)
  support {b x} : w b x ≠ 0 → x ∈ V.win b

/-- Qualification of one snapshot of the stave. -/
structure Page (V : Vega P) (s : Stave K) (r : Stave.Gear) : Prop
    extends V.Ready s, Play.Safe V where
  rich : ∃ g, s.Rich r g
  width : Width P (r.pitch / 1000)
  forward {b x} : x ∈ V.win b → V.pos b (V.addr b x) = x

variable {a t : ℝ}

theorem Width.of_budget [AxK.Theory] (h : Low t P.s) (h₁ : P.T ≤ a)
    (h₂ : P.T ≤ a - t) : Width P a := by
  intro x y hy
  refine ⟨(High.mono hy h₁), ?_⟩
  rw [Pier.R, Pier.R, ← sub_div, sub_sub_sub_cancel_right, div_eq_mul_inv]
  have hr : High a (AxK.srad y - AxK.srad x) := by
    obtain ⟨_, hq, hxy⟩ := hy
    exact ⟨_, hq, AxK.price_srad_sub hxy⟩
  exact (hr.mul_price h.inv).mono (by simpa [sub_eq_add_neg] using h₂)

variable {s : Stave K} {r : Stave.Gear}
variable {b : Bool} {u v w : Voice} {h : ℝ} {x : KV 4}

theorem Soft.zero (V : Vega P) : Soft V 0 where
  price := Price.zero
  lifts _ := LiftsOn.const 0
  wide _ _ := Hol.const 0
  support n := (n rfl).elim

theorem Vocal.soft (hw : Vocal V h w) : Soft V w :=
  { hw with }

theorem Vocal.zero (V : Vega P) (h : ℝ) : Vocal V h 0 where
  time _ _ _ := rfl
  pale _ _ := difZ_const 0 _ _
  heats := by
    have e : heat V h 0 = 0 := by funext x; simp [heat]
    rw [e]
    exact LiftsOn.const 0
  __ := Soft.zero V

theorem Soft.uniform (hw : Soft V w) (wa : Width P a) (b) : UniformZ a (w b) where
  lifts := hw.lifts b
  hol x := (hw.wide b x).mono (wa x)

/-- Rescale a change of voices to unit price budget. -/
theorem Soft.split {p} (hu : Soft V u) (hv : Soft V v) (he : Price p (v - u)) :
    ∃ w, Soft V w ∧ v - u = mon p • w := by
  refine ⟨mon (-p) • (v - u), ?_, ?_⟩
  · exact {
      price := by simpa using (Price.mon (-p)).smul he
      lifts := fun b => (LiftsOn.const (mon (-p))).mul ((hv.lifts b).sub (hu.lifts b))
      wide := fun b x => (Hol.const (mon (-p))).mul ((hv.wide b x).sub (hu.wide b x))
      support := fun {b x} hne => by
        by_contra h
        obtain hu0 : u b x = 0 := not_ne_iff.mp (mt hu.support h)
        obtain hv0 : v b x = 0 := not_ne_iff.mp (mt hv.support h)
        apply hne
        change mon (-p) * (v b x - u b x) = 0
        rw [hu0, hv0, sub_zero, mul_zero]
    }
  · rw [smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul]

namespace Page
variable (hp : Page V s r)
include hp

theorem quiet (hw : Soft V w) (b) : Tile.Quiet r (w b) where
  price := (hw.price.apply b).apply
  hol := (hw.uniform hp.width b).hol

theorem center (hx : x ∈ V.win b) :
    (s.wing b).chart.pos (V.seat b x) = x := by
  rw [Vega.seat, ← hp.pos, hp.forward hx]

theorem reg (b a) : HolAt (s.wing b).chart.pos a := by
  obtain ⟨_, q⟩ := hp.rich
  exact ⟨_, (q.pen b).smooth.chart_pos.hol a⟩

theorem smooth (hw : Soft V w) (b x) : HolAt (w b) x :=
  ⟨_, (hp.quiet hw b).hol x⟩

/-! ## Ray formula -/
variable [ArcTheory]

theorem spot (b x j) :
    HasDifZ (V.pos b) (V.addr b x) (Pi.single j 1)
      (difZ (s.wing b).chart.pos (V.seat b x) (Wing.unit j)) := by
  rw [show V.pos b = (fun a => (s.wing b).chart.pos (unpack a)) from funext (hp.pos b)]
  refine HasDifZ.comp (a := Wing.unit j) (f := unpack) ?_ (hp.reg b _)
  have d := HasDifZ.id (x := V.addr b x) (v := Pi.single j 1)
  have p (i) := d.apply i
  simp only [Pi.single_apply] at p
  exact (hasDifZ_pi_iff.mpr (fun i : Fin 3 => p i.castSucc)).pair (p 3)

theorem jac (b x) :
    Jac (V.pos b) (V.addr b x) = Tile.core (s.wing b) (V.seat b x) := by
  ext i j
  exact ((hp.spot b x j).apply i).difZ

theorem ray (b x i j) :
    V.ray b x i j = Tile.ray (Tile.core (s.wing b) (V.seat b x)) i j := by
  rw [Vega.ray, hp.jac]
  rfl

/-! ## Pale test -/

/-- Differentiating on the core ruling. Use silence in a decoded
seat and deck agreement there. Outside the window the voice is
zero in a neighborhood. -/
theorem silent (hw : Vocal V h w) {a} (ha : (s.wing b).Lit a)
    (hx : (s.wing b).chart.pos a ∉ tip P) :
    difZ (w b) ((s.wing b).chart.pos a)
      (difZ (s.wing b).chart.pos a (Wing.unit 3)) = 0 := by
  let x := (s.wing b).chart.pos a
  by_cases m : x ∈ V.win b
  · obtain ⟨_, q⟩ := hp.rich
    have same : (s.wing b).chart.Same a (V.seat b x) :=
      ⟨ha.pos, by rw [(q.pen b).aperture.light (by rw [hp.canvas m]; exact zero_lt_one)]
                  exact zero_lt_one, (hp.center m).symm⟩
    have d := ((hp.spot b x 3).comp (hp.smooth hw.soft b _)).difZ
    rw [show (fun z => w b (V.pos b z)) = w b ∘ V.pos b from rfl, hw.pale m hx,
      hp.forward m] at d
    rw [(q.pen b).chart.deck_dif same]
    exact d.symm
  · have h0 : w b =ᶠ[nhdsZ x] (fun _ => 0) := by
      filter_upwards [disc_mem_nhdsZ (r.pitch / 1000)] with y hy
      by_contra h
      exact m (hp.win (hw.support h) (hp.width _ (by simpa [disc] using (High.neg hy))))
    rw [difZ_congr h0, difZ_const]

/-- Exact condition even though the criterion tests the location at
a patch hit: the center and patch positions agree to sufficient
precision that we can always apply core ruling silence. -/
theorem pale (hw : Vocal V h w) {z a} (hc : s.Face b z a)
    (hx : (s.wing b).hit z a ∉ tip P) :
    HasDifZ (fun t => w b ((s.wing b).chart.pos (a.1, t))) a.2 1 0 := by
  let u := Wing.sign b * (z - (s.wing b).theta a.1)
  have hv : Tile.Visit s ((s.wing b).hit z a) u b z a := ⟨rfl, by rw [sub_self]; exact .zero, hc⟩
  obtain ⟨_, q⟩ := hp.rich
  have p := ((q.pen b).posed (hv.band q) (hv.lit q)).hit_small
  have h0 : (s.wing b).chart.pos a ∉ tip P := fun m =>
    hx (hp.tip m (hp.width _ (p.high (by karith [Tile.bounds q.valid]))))
  have d : HasDifZ (fun t => (a.1, t)) a.2 1 (Wing.unit 3) := by
    have f : Wing.unit 3 = ((0, 1) : Coord K) := Prod.ext
      (funext fun i => by fin_cases i <;> rfl) rfl
    rw [f]
    exact (HasDifZ.const _).pair .id
  rw [← hp.silent hw (hv.lit q) h0]
  exact (d.comp (hp.reg _ _)).comp (hp.smooth hw.soft _ _)

end Page

/-- Leading mixed ray expression before sign and scale. -/
def chord (V : Vega P) (u v : Voice) (x : KV 4) : KMat 4 4 :=
  ∑ b, (u b x * v b x) • V.ray b x

theorem chord_apply (x : KV 4) (i j) : chord V u v x i j =
    ∑ b, (u b x * v b x) * V.ray b x i j := by
  rw [chord, Matrix.sum_apply]
  rfl

theorem heat_chord (V : Vega P) (w : Voice) (h x) :
    heat V h w x = (-mon h) • chord V w w x := by
  simp only [heat, sq, chord]

theorem chord_sub {c : K} (e : v - u = c • w) (x : KV 4) :
    chord V v v x - chord V u u x = c • (chord V w v x + chord V u w x) := by
  simp only [chord, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← sub_smul, ← add_smul, smul_smul, mul_add, ← mul_assoc, mul_left_comm c]
  rw [← show v b x - u b x = c * w b x from congrFun (congrFun e b) x]
  congr 1
  rw [sub_mul, mul_sub, sub_add_sub_cancel]

theorem Vega.Good.price_chord {g : Layer} {W d}
    (hg : V.Good g W d) (hu : Soft V u) (hv : Soft V v) (x : KV 4) :
    Price 0 (chord V u v x) := by
  unfold chord
  apply Price.sum
  intro b _
  by_cases hb : u b x = 0
  · rw [hb, zero_mul, zero_smul]; exact Price.zero
  · simpa using (((hu.price.apply b).apply x).mul ((hv.price.apply b).apply x)).smul
      (hg.cost (hu.support hb))

theorem Vega.Good.price_heat_sub {g : Layer} {W d p}
    (hg : V.Good g W d) (hu : Soft V u) (hv : Soft V v)
    (hp : Price p (v-u)) (h x) :
    Price (h+p) (heat V h v x - heat V h u x) := by
  obtain ⟨w, hw, e⟩ := hu.split hv hp
  rw [heat_chord, heat_chord, ← smul_sub, chord_sub e]
  rw (occs := .pos [1]) [← add_zero p]
  exact (Price.mon h).neg.smul
    ((Price.mon p).smul ((hg.price_chord hw hv x).add (hg.price_chord hu hw x)))

/-- Passing from entrywise estimates of a normalized real response
to the ideal chord formula. -/
theorem Page.mean [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [GenericAPI.BoundTheory] [ElemTheory]
    (hp : Page V s r) (hu : Soft V u) (hv : Soft V v)
    {i j} {p : ℝ} {F : K → K} (offset : r.offset = 0) (toll : p ≤ r.pitch / 4)
    (hf : Lifts F) (visit : ∀ {t}, F t ≠ 0 → ∃ e z a, Tile.Visit s x t e z a)
    (estimate : ∀ {t e z a}, Tile.Visit s x t e z a →
      Price p (F t - (s.glow e z a.1)^2 * Tile.leafRay (s.wing e) (u e) (v e) z a i j)) :
    Price p (integralZ unitZ F - Tile.fuel s.port * chord V u v x i j) := by
  have mr : Tile.MaskResult s x r u v (V.seat · x) i j p F :=
    ⟨hp.tiled, offset, toll, hp.quiet hu, hp.quiet hv,
      fun n => hp.center (hu.support n), fun n => hp.canvas (hu.support n),
      fun n => hp.shine (hu.support n), fun n => hp.opt (hu.support n),
      fun n m => hp.unique (hu.support n).1 (hu.support m).1, hf, visit, estimate⟩
  simp only [chord_apply, hp.ray]
  obtain ⟨_, q⟩ := hp.rich
  exact mr.mean q

/-! ## The marker -/
open Crown Silo Marshal
variable [Request] [Design]

/-- Address on the drums. -/
structure Marker where
  cell : Year.Cell
  lane : ℕ
  /-- Raw factor on the voice. -/
  rate : K

namespace Marker
variable (m : Marker)

def coeff (i : Stand) (a : Year.Cell) (l : ℕ) : K :=
  if i = .now ∧ a = m.cell ∧ l = m.lane then m.rate else 0

/-- Two signs (false = positive). -/
def pen (c : Bool → Voice) : Ink :=
  fun _ i a l b n z => (m.coeff i a l * c n b z.2 : K)

abbrev mark (w : Voice) : Ink :=
  m.pen (fun _ => w)

theorem written (c v b n z) :
    m.pen c v .now m.cell m.lane b n z = (m.rate : KC) * c n b z.2 := by
  simp [pen, coeff]

theorem mark_zero : m.mark 0 = 0 := by
  funext v i a l b n z
  simp [mark, pen]

variable {c : Bool → Voice} {i : Stand} {a : Year.Cell} {l : ℕ} {t : K}

theorem mute (c v) (hn : ¬ (i = .now ∧ a = m.cell ∧ l = m.lane)) :
    m.pen c v i a l = 0 := by
  unfold pen
  rw [coeff, ite_eq_right hn]
  funext b n z
  simp

theorem blank (c v) (hn : ¬ (i = .now ∧ a = m.cell)) :
    m.pen c v i a = 0 :=
  funext fun _ => m.mute c v fun h => hn ⟨h.1, h.2.1⟩

theorem band (hw : Vocal V h w) {z n} (e : m.mark w t i a l b n (z, x) ≠ 0) :
    x ∈ band P :=
  (hw.support (b := b) (x := x) fun hx => e (by simp [mark, pen, hx])).1.1

theorem conj (w : Voice) (t i a l b n z) :
    m.mark w t i a l b (!n) z = star (m.mark w t i a l b n z) := by
  simp [mark, pen]

theorem shift (hw : Vocal V h w) (t t' i a l b n z x s) :
    m.mark w t' i a l b n (z, AxK.shiftT s x) = m.mark w t i a l b n (z, x) := by
  simp only [mark, pen, hw.time b x s]

theorem price_coeff {p} (hp : Price p m.rate) (i a l) : Price p (m.coeff i a l) := by
  rw [coeff]
  split
  · exact hp
  · exact Price.zero

theorem price {p} (hp : Price p m.rate)
    (hc : ∀ n, Soft V (c n)) (t i a l b n z) :
    Price p (m.pen c t i a l b n z) := by
  simpa only [pen, add_zero] using
    ((m.price_coeff hp i a l).mul (((hc n).price.apply b).apply z.2)).ofK

theorem price_sub {p q} (hp : Price p m.rate)
    (hq : Price q (v-u)) (t i a l b n z) :
    Price (p+q) (m.mark v t i a l b n z - m.mark u t i a l b n z) := by
  rw [mark, pen, mark, pen, ← KC.ofK_sub, ← mul_sub]
  exact ((m.price_coeff hp _ _ _).mul ((hq.apply b).apply z.2)).ofK

theorem calm [ArcTheory] (hw : Vocal V h w) (hp : Page V s r)
    {b z a} (hf : s.Face b z a) (hx : (s.wing b).hit z a ∉ tip P)
    (t l n) :
    let f := fun y => m.mark w t .now m.cell l b n
        (z, (s.wing b).chart.pos (a.1, y))
    HolAt f a.2 ∧ difZ f a.2 1 = 0 := by
  let F (y) := w b ((s.wing b).chart.pos (a.1, y))
  let G (t : K) := ((m.coeff .now m.cell l * t : K) : KC)
  have hF : HolAt F a.2 :=
    (hp.smooth hw.soft _ _).comp ((hp.reg b _).comp ((HolAt.const _).pair .id))
  have hG : HolAt G (F a.2) :=
    ⟨0, fun _ h _ => ((Arc.const _).mul h).ofK⟩
  refine ⟨hG.comp hF, ?_⟩
  exact ((hp.pale hw hf hx).comp hG).difZ.trans (difZ_dir_zero _ _)

/-! ## Widths and charges -/

theorem lifts (hc : ∀ n, Soft V (c n)) (i a l b n) :
    Lifts ((m.pen c).joint i a l b n) :=
  ((LiftsOn.const _).mul (((hc n).lifts b).comp
    LiftsOn.id.snd.snd (Set.mapsTo_univ ..))).ofK

theorem hol {p} (hc : ∀ n, Soft V (c n)) (wp : Width P p)
    (i a l b n z x d) :
    Hol ((m.pen c).joint i a l b n) (disc d z ×ˢ disc p x) :=
  fun _ ha hs =>
    ((Arc.const _).mul ((hc n).wide b x.2 ha.snd.snd
      (fun _ ht => wp _ (High.snd (hs ht).2)))).ofK

theorem narrow {p} (hc : ∀ n, Soft V (c n)) (wp : Width P p)
    (i a l b n z) :
    UniformZ p ((m.pen c).sheet i a l b n z) where
  lifts := (m.lifts hc ..).comp ((LiftsOn.const z).pair LiftsOn.id) (Set.mapsTo_univ ..)
  hol x _ ha hs :=
    m.hol hc wp i a l b n z x p ((Arc.const z).pair ha)
      (fun _ ht => ⟨mem_disc_self, hs ht⟩)

theorem probes (hc : ∀ n, Soft V (c n)) (i a l b n z) :
    On P.lines.probes ((m.pen c).sheet i a l b n z) := by
  rintro f ⟨hf, _, h⟩
  refine ((Arc.const _).mul ((hc n).wide b (f 0).2 hf.snd ?_)).ofK
  intro t ht
  obtain ⟨⟨pc, hr⟩, _⟩ := h t ht
  constructor
  · exact pc.snd
  · rw [Pier.R, Pier.R, ← sub_div, sub_sub_sub_cancel_right]
    exact hr

variable [Forecast]

theorem worn (hw : Vocal V h w) (d : Docket) : d.Worn (m.mark w) P.lines.probes :=
  fun _ _ _ _ _ _ _ => m.probes (fun _ => hw.soft) _ _ _ _ _ _

theorem thin {p} (hw : Vocal V h w) (wp : Width P p) (d : Docket) :
    d.Thin (m.mark w) p :=
  fun _ _ _ _ _ _ _ => m.narrow (fun _ => hw.soft) wp ..

structure Valid (P : Pier) (d : Docket) : Prop where
  solo (l : (d.staff .now).Lane) : l.val = m.lane → (d.staff .now).solo l = true
  width : Width P d.top
  price : Price d.fare m.rate

variable {m} {d : Docket}

theorem Valid.usable (hm : m.Valid P d) (hc : ∀ n, Soft V (c n)) :
    d.Usable (m.pen c) where
  funded i a _ t l :=
    { bound := m.price hm.price hc t i a l
      txn := fun hn => m.mute c t (by
        rintro ⟨rfl, _, e⟩
        rw [hm.solo l e] at hn
        contradiction)
      periodic := fun _ _ _ _ _ _ => rfl
      plain := by intros; rfl }
  lifts _ _ _ _ _ _ := m.lifts hc ..
  hol _ _ _ _ _ _ _ _ := m.hol hc hm.width ..

theorem Valid.charged (hm : m.Valid P d) (hw : Vocal V h w) :
    d.Charged (m.mark w) where
  toUsable := hm.usable (fun _ => hw.soft)
  real _ _ _ _ _ _ _ _ := m.conj ..

variable (m) in
theorem coat (hw : Vocal V h w) (y : Year)
    (wc : Width P (Coat.width y)) (pp : Price (Coat.fee y) m.rate)
    (st : Pen.Staff) (tiled) (i a) :
    Coat.Ready st y tiled (fun v => m.mark w v i a) where
  lifts l b n := m.lifts (fun _ => hw.soft) i a l b n
  hol l b n p := m.hol (fun _ => hw.soft) wc i a l b n p.1 p.2 _
  price t l b n z := m.price pp (fun _ => hw.soft) t i a l b n z
  conj _ _ _ _ _ := (m.conj ..).symm
  periodic := by intros; rfl
  flat := by intros; rfl

end Marker

end

/-! ## Transferring ideal steering

Still independent of the WKB solver. Suppose the response admits
a leading term quadratic in the marker, with an *absolute*
price of agreement with the mixed ray expression. And suppose the
higher terms obey Lipschitz bounds. This is strong enough for
incremental steering. -/

section
open Ultra ZoomCalc Polaris

variable [Zoom] {P : Pier}

structure Readout (V : Vega P) (h earn : ℝ) (F : Voice → Layer)
    (lead : Voice → Voice → Layer) : Prop where
  high {u v p} : Vocal V h u → Vocal V h v → 0 ≤ p → Price p (v - u) →
    Price (h + earn + p) ((F v - F u) - (lead v v - lead u u))
  expand {u v w c} : Soft V u → Soft V v → Soft V w → v - u = c • w →
    lead v v - lead u u = (c : K) • (lead w v + lead u w)
  match_ray {u v} : Soft V u → Soft V v → ∀ x ∈ P.hall 17,
    Price (h + earn) (lead u v x - (-mon h) • chord V u v x)

structure Output (V : Vega P) (h earn : ℝ) (pre : Layer) (F : Voice → Layer) : Prop where
  before : Lifts pre
  after {u} : Vocal V h u → Lifts (F u)
  start : Price (h + earn) (F 0 - pre)
  quad : ∃ lead, Readout V h earn F lead

variable {V : Vega P} {h earn : ℝ} {pre : Layer} {F : Voice → Layer} {u v : Voice}

theorem Output.echo (hr : Output V h earn pre F)
    (hu : Vocal V h u) (hv : Vocal V h v) {p} (hp : 0 ≤ p) (he : Price p (v - u))
    {x} (hx : x ∈ P.hall 17) :
    Price (h + earn + p) (((F v - F u) - (heat V h v - heat V h u)) x) := by
  obtain ⟨lead, hl⟩ := hr.quad
  obtain ⟨w, hw, e⟩ := hu.soft.split hv.soft he
  rw [← sub_add_sub_cancel _ (lead v v - lead u u) _, Pi.add_apply]
  refine ((hl.high hu hv hp he).apply x).add ?_
  rw [hl.expand hu.soft hv.soft hw e, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    heat_chord, heat_chord, ← smul_sub, chord_sub e, smul_comm _ (mon p),
    ← smul_sub, smul_add (-mon h), add_sub_add_comm, add_comm _ p]
  exact (Price.mon p).smul
    ((hl.match_ray hw hv.soft x hx).add (hl.match_ray hu.soft hw x hx))

theorem heat_zero_voice (V : Vega P) (h) : heat V h 0 = 0 := by
  funext x; simp [heat]

theorem Output.first (hr : Output V h earn pre F) (hu : Vocal V h u)
    {x} (hx : x ∈ P.hall 17) :
    Price (h + earn) (((F u - pre) - heat V h u) x) := by
  rw [← sub_add_sub_cancel (F u) (F 0), add_sub_right_comm, Pi.add_apply]
  have e := hr.echo (.zero V h) hu le_rfl (by rw [sub_zero]; exact hu.price) hx
  rw [add_zero, heat_zero_voice, sub_zero] at e
  exact e.add (hr.start.apply _)

def Shows (P : Pier) (b : Bool) (z : KV 2) : Prop :=
  ∀ r ∈ P.band, P.here b 0 z r ∈ P.hall 17

/-- Elementary moment costs. -/
structure Window (P : Pier) : Prop where
  diff {p b z} {D E : Layer} : z ∈ disk P → Shows P b z → Lifts D → Lifts E →
    (∀ x ∈ P.hall 17, Price p ((D - E) x)) →
    ∀ i ≤ 1, Price p (P.moment b D i z - P.moment b E i z)
  lower {p z T} : z ∈ disk P → Price p T → Price p (Two.lower z T)

theorem Offer.inside {k t} (o : Offer P k t) : Two.disk o.ρ ⊆ disk P :=
  fun _ hz => le_trans hz (pow_le_pow_left₀ o.radius.1 o.radius.2 _)

theorem lower_sub (z : KV 2) (A B : KMat 3 3) :
    Two.lower z (A - B) = Two.lower z A - Two.lower z B := by
  simp only [Two.lower, mul_sub, sub_mul, smul_sub]

theorem through {n} {p} {A B : KMat n n} (h : Price p A) (d : Price p (B - A)) :
    Price p B := by
  simpa only [sub_add_cancel] using d.add h

theorem Window.move {k t} {o : Offer P k t} {b a a' p} {D E : Layer}
    (m : Window P) (fit : ∀ z ∈ Two.disk o.ρ, Shows P b z)
    (hd : Lifts D) (he : Lifts E) (d : ∀ x ∈ P.hall 17, Price p ((E - D) x))
    (ha : a' ≤ a) (met : o.Met b a p D) :
    o.Met b a' p E := by
  obtain ⟨h0, X, f, hx, hf, h1⟩ := met
  constructor
  · intro z hz
    apply through (h0 z hz)
    rw [add_sub_add_left_eq_sub]
    exact m.diff (o.inside hz) (fit _ hz) he hd d 0 (by decide)
  · refine ⟨X, f, { hx with price := fun x => (hx.price x).mono ha },
      { hf with price := fun x => (hf.price x).mono ha }, fun z hz => ?_⟩
    apply through (h1 z hz)
    rw [sub_sub_sub_cancel_right, ← lower_sub, add_sub_add_left_eq_sub]
    exact m.lower (o.inside hz) (m.diff (o.inside hz) (fit _ hz) he hd d _ le_rfl)

structure Table {P : Pier} (V : Vega P) (r : Rates) (g : Layer) (h : ℝ)
    (J : Layer) (S : Set Voice) : Prop where
  window : Window P
  good : V.Good g r.w r.model
  pos : 0 ≤ r.gain ∧ r.gain ≤ r.extra
  game : Game V r g h J S

variable {r : Rates} {g J : Layer} {S : Set Voice}

theorem Table.init (t : Table V r g h J S)
    (hr : Output V h (2 * r.extra) pre F) :
    ∃ w ∈ S,
      (∀ x ∈ P.hall 17, Price h ((F w - pre) x)) ∧
      ∀ b z, z ∈ disk P → Shows P b z → ∀ i ≤ 1,
        Price (h + r.extra) (P.moment b ((F w - pre) - J) i z) := by
  obtain ⟨w, hw, m⟩ := t.game.init
  have voice := t.game.vocal hw
  refine ⟨w, hw, fun x hx => ?_, fun b z hz showZ i hi => ?_⟩
  · have ph := t.good.price_heat_sub (.zero V) voice.soft
      (p := 0) (by rw [sub_zero]; exact voice.price) h x
    rw [heat_zero_voice, Pi.zero_apply, sub_zero, add_zero] at ph
    exact through ph ((hr.first voice hx).mono (by karith [t.pos]))
  · apply through (m b z hz i hi)
    have l := t.game.reserved.lifts
    refine t.window.diff hz showZ (((hr.after voice).sub hr.before).sub l)
      (voice.heats.sub l) (fun x hx => ?_) i hi
    rw [Pi.sub_apply, sub_sub_sub_cancel_right]
    exact (hr.first voice hx).mono (by karith [t.pos])

theorem Table.step (t : Table V r g h J S)
    (hr : Output V h (2 * r.extra) pre F)
    {w} (hw : w ∈ S) {k} (hk : h + r.gain ≤ k)
    (o : Bool → Offer P k r.extra)
    (fit : ∀ b, ∀ z ∈ Two.disk (o b).ρ, Shows P b z) :
    ∃ w' ∈ S,
      (∀ x ∈ P.hall 17, Price (k - r.gain / 100) ((F w' - F w) x)) ∧
      ∀ b, (o b).Met b (k - r.gain / 100) (k + r.extra) (F w' - F w) := by
  obtain ⟨w', hw', p, met⟩ := t.game.steer hw hk o
  have vu := t.game.vocal hw
  have vv := t.game.vocal hw'
  have d (x) (hx : x ∈ P.hall 17) : Price (k + r.extra)
      (((F w' - F w) - (heat V h w' - heat V h w)) x) :=
    (hr.echo vu vv (by karith [hk, t.pos]) p hx).mono (by karith [t.pos])
  refine ⟨w', hw', fun x hx => ?_, fun b => ?_⟩
  · exact through ((t.good.price_heat_sub vu.soft vv.soft p h x).mono (by karith [t.pos]))
      ((d x hx).mono (by karith [t.pos]))
  · exact t.window.move (fit b) (vv.heats.sub vu.heats) ((hr.after vv).sub (hr.after vu))
      d (by karith [t.pos]) (met b)

end

/-! ## Window cost -/

open Ultra ZoomCalc Cal Polaris
open scoped Matrix

namespace Window

variable [Zoom] {P : Pier}

private structure Size (P : Pier) : Prop where
  p : Price 0 P.p
  ep : Price 0 P.ep
  nonneg : 0 ≤ P.ep
  spin : High 0 P.s

private theorem chart {z : KV 2} (h : Size P) (hz : z ∈ disk P) : Price 0 z := by
  have r : Price 0 ((0.27 : K) * P.p) := by
    simpa using (Price.one.of_abs_le (a := (0.27 : K)) (by norm_num)).mul h.p
  refine price_pi_iff.mpr fun i => r.of_abs_le (sq_le_sq.mp (le_trans ?_ hz))
  rw [sq]
  exact Finset.single_le_sum (f := fun j => z j * z j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

private theorem gamma {z : KV 2} (hz : Price 0 z) : Price 0 (Two.gamma z) := by
  have d : Low 0 (Two.den z) :=
    ExactPrice.one.low.of_abs_le (by
      rw [abs_one, Two.den]
      exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
        (le_abs_self _))
  refine price_matrix_iff.mpr fun i j => ?_
  cases i using Fin.cases with
  | zero => exact (Price.one.neg.ktx .zero).apply j
  | succ i =>
    exact (Price.zero.ktx (price_pi_iff.mpr fun l => by
      have p : Price 0 (if i = l then (1 : K) else 0) := by
        split <;> [exact Price.one; exact Price.zero]
      have q : Price 0 (z i * z l / Two.den z) := by
        simpa using ((hz.apply i).mul (hz.apply l)).div d
      simpa using (p.sub q).div d)).apply j

private theorem edges (h : Size P) :
    Price 0 P.lowEdge ∧ Price 0 P.highEdge := by
  have s : Price 0 rp := Price.one.of_abs_le (by norm_num [rp])
  have p : Price 0 (0.605 * P.ep) := by
    simpa using (Price.one.of_abs_le (a := (0.605 : K)) (by norm_num)).mul h.ep
  exact ⟨s.sub p, s.add p⟩

private theorem rod (h : Size P) {v : K} (hv : v ∈ (boxZ P.lowEdge P.highEdge).set) :
    v ∈ P.band ∧ Price 0 v ∧ ExactPrice 0 (3 + P.s * v) := by
  have l : P.lowEdge ≤ P.highEdge :=
    (sub_le_self _ (by karith [h.nonneg])).trans (le_add_of_nonneg_right (by karith [h.nonneg]))
  rw [boxZ_set_k, Set.uIcc_of_le l] at hv
  have p : Price 0 v := by
    rcases le_total 0 v with h0|h0
    · exact (edges h).2.of_abs_le ((abs_of_nonneg h0).le.trans (hv.2.trans (le_abs_self _)))
    · exact (edges h).1.of_abs_le (by
        rw [abs_of_nonpos h0]; exact (neg_le_neg hv.1).trans (neg_le_abs _))
  refine ⟨?_, p, ?_⟩
  · obtain ⟨lo, hi⟩ := hv
    unfold Pier.lowEdge Pier.highEdge at *
    rintro ⟨c, hc, le⟩
    exact (show (0 : K) < K.real c by simpa using K.real_strictMono hc).not_ge
      (le.trans (sub_nonpos.mpr (abs_le.mpr ⟨by karith [lo], by karith [hi]⟩)))
  · have t : ExactPrice 0 (3 : K) := by
      simpa only [map_ofNat] using ExactPrice.real (by norm_num : (3 : ℝ) ≠ 0)
    exact t.add (by simpa using h.spin.mul_price p)

private def loc (P : Pier) (z : KV 2) (v : K) : KV 4 :=
  pt 0 z (3 + P.s * v)

private theorem loc_price (h : Size P) {z} (hz : Price 0 z) {v}
    (hv : v ∈ (boxZ P.lowEdge P.highEdge).set) : Price 0 (loc P z v) := by
  refine price_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact Price.zero
  · exact hz.apply 0
  · exact hz.apply 1
  · exact (rod h hv).2.2.price

private theorem loc_lifts (P : Pier) (z) : Lifts (loc P z) := by
  refine LiftsOn.pi fun i => ?_
  fin_cases i
  · exact .const 0
  · exact .const (z 0)
  · exact .const (z 1)
  · exact (LiftsOn.const 3).add ((LiftsOn.const P.s).mul .id)

variable [Book]

theorem lower_price {z : KV 2} {p T} (hz : Price 0 z) (h : Price p T) :
    Price p (Two.lower z T) := by
  have q : Low 0 (Two.vol z) := by
    simpa only [mul_zero] using! (Book.low_factor hz).pow 3
  simpa only [neg_zero, zero_add, add_zero] using! q.inv.smul (((gamma hz).mul h).mul (gamma hz))

private theorem inject (h : Size P) {D : Layer} (hd : Lifts D) (b z) :
    LiftsOn (fun v => Pier.density b D (loc P z v)) (boxZ P.lowEdge P.highEdge).set := by
  let S := (boxZ P.lowEdge P.highEdge).set
  let J (v) := Jac (embed b) (loc P z v)
  have hl := (loc_lifts P z).mono (Set.subset_univ S)
  have nd (v) (hv : v ∈ S) : (J v).det ≠ 0 := by
    unfold J
    rw [Book.det_embed]
    have s : sign b ≠ 0 := by cases b <;> simp [sign]
    have r : loc P z v 3 ≠ 0 := (rod h hv).2.2.low.ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero s
      (K.sqrt_pos.mpr (by norm_num)).ne') (pow_ne_zero _ r))
      (pow_ne_zero _ (Book.factor_pos _).ne')
  have j : LiftsOn J S := (Book.lifts_jac_embed b).comp hl (Set.mapsTo_univ ..)
  have det : LiftsOn (fun v => (J v).det) S :=
    ⟨fun x => (j.model x).det, fun _ hv _ hx => (j.models hv hx).det⟩
  have inv : LiftsOn (fun v => (J v)⁻¹) S :=
    ⟨fun x => (j.model x)⁻¹, fun _ hv _ hx => (j.models hv hx).inv_mat (nd _ hv)⟩
  have u := hd.comp ((Book.lifts_embed b).comp hl (Set.mapsTo_univ ..)) (Set.mapsTo_univ ..)
  exact det.abs.smul ((inv.matMul u).matMul (.matrix fun i j => inv.entry j i))

private theorem see (h : Size P) {p z} (hz : Price 0 z) {b} {D E : Layer}
    {v} (hv : v ∈ (boxZ P.lowEdge P.highEdge).set)
    (hd : Price p ((D - E) (P.here b 0 z v))) :
    Price p (Pier.density b D (loc P z v) - Pier.density b E (loc P z v)) := by
  simp only [Pier.density, ← smul_sub, ← sub_mul, ← mul_sub]
  have u := loc_price h hz hv
  have c := Book.price_inv_jac_embed b u.ksp (rod h hv).2.2.low
  simpa only [mul_zero, zero_add, add_zero] using!
    (Book.price_jac_embed b (u.apply 3)).detZ.abs.smul ((c.mul hd).mul c.transposeZ)

theorem open_of_climate [IntegrationTheory] [GenericAPI.BoundTheory] {r : Rates} {g : Layer}
    (c : Climate P r g) : Window P := by
  have h : Size P := by
    obtain ⟨p, hp, _, _, q, e⟩ := c.grain
    exact ⟨q ▸ Price.real _, e ▸ Price.real _, by
      rw [e]
      simpa only [map_zero] using K.real_strictMono.monotone
        (mul_nonneg (Real.sqrt_nonneg p) hp.le), c.spin.2⟩
  refine ⟨?_, fun hz => lower_price (chart h hz)⟩
  intro p b z D E hz fit d e gap i _
  have q : Price p (∫ᶻ v in P.lowEdge..P.highEdge, v ^ i •
      (Pier.density b D (loc P z v) - Pier.density b E (loc P z v))) := by
    rw [← zero_add p]
    refine price_integralZ_finite ?_ ?_ ?_
    · rw [boxZ_mass_k]
      exact (edges h).2.sub (edges h).1
    · exact (LiftsOn.id.pow i).smul ((inject h d b z).sub (inject h e b z))
    · intro v hv
      simpa only [mul_zero, zero_add] using ((rod h hv).2.1.pow i).smul
        (see h (chart h hz) hv (gap _ (fit _ (rod h hv).1)))
  simp only [smul_sub, integralZ_sub] at q
  exact price_matrix_iff.mpr fun i j =>
    price_matrix_iff.mp q i.castSucc j.castSucc

end Window

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs

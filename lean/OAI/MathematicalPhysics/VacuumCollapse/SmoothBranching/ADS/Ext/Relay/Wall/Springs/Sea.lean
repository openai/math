module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Limit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Pier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Kettle

/-!
# Secants for the wall

For reading the waist condition, once we have the single-point
information about poses (including which copy is favored), we
don't need any further derivative information on the perturbed
trajectories. We care about
comparisons only up to errors much smaller than the sleeve width.
So it suffices to compare two poses (meridional angles, radial positions,
etc.) **algebraically**, even with small errors, using inequalities for
secants of the *leading* functions. We get radial non-growth of depth in
either aperture, going both ways from the specified waist, except in
a region where we can charge the other wing instead.

Compare ADS `rgeo`, `rell`. In particular:

* `Tiny.waist`: the secant inequality.
* `Harbor.hall`: read the meter geometry at the polar pier.
* `Tiny.guard`: latitudinal comparisons along a ruling (for these
  we additionally control variations of the error).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Springs

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith

section

open ZoomCalc

variable [Zoom]

/-! ## Simple chords -/

section

variable {x y : K}

theorem cos_abs (x : K) : K.cos |x| = x.cos := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, K.cos_neg]

theorem cosine {b : K} (h : |x| ≤ b) :
    1 - b^2 / 2 ≤ x.cos := by
  karith [sq_le_sq.mpr (h.trans (le_abs_self _)),
    (abs_le.mp x.abs_one_sub_cos_le).2]

theorem cosine_safe (h : |x| ≤ 1.2) : 0.25 ≤ x.cos :=
  le_trans (by karith) (cosine h)

theorem sine (pos : 0 ≤ x) : x.sin ≤ x := by
  simpa only [abs_of_nonneg pos] using (le_abs_self _).trans x.abs_sin_le_abs

theorem sine_ratio {b : K} (pos : 0 ≤ x) (h : x ≤ b) :
    (1 - b^2/6) * x ≤ x.sin := by
  have a := (abs_le.mp x.abs_sub_sin_le).2
  rw [abs_of_nonneg pos] at a
  karith [a, pow_le_pow_left₀ pos h 2 * pos]

theorem sine_safe (pos : 0 ≤ x) (h : x ≤ 1.2) : 0.7 * x ≤ x.sin :=
  le_trans (by karith [pos]) (sine_ratio pos h)

theorem sine_fine (pos : 0 ≤ x) (h : x ≤ 1e-4) : (1 - 1e-8) * x ≤ x.sin :=
  le_trans (by karith [pos]) (sine_ratio pos h)

private theorem cos_add (h : 0 ≤ x.cos) (d : K) :
    x.sin * d.sin ≤ x.cos - (x+d).cos := by
  rw [K.cos_add]
  karith [h * d.cos_le_one]

theorem chord (lo : 0 ≤ x) (ord : x ≤ y) (hi : y ≤ 1.2) :
    0.4 * x * (y-x) ≤ x.cos - y.cos ∧ x.cos - y.cos ≤ y * (y-x) := by
  have nonneg {t : K} (l : 0 ≤ t) (r : t ≤ 1.2) : 0 ≤ t.cos :=
    (by karith : (0:K) ≤ 0.25).trans (cosine_safe (by rwa [abs_of_nonneg l]))
  have p := sub_nonneg.mpr ord
  have s := sine_safe p (by karith [lo, hi])
  have d : 0 ≤ (y-x).sin := by karith [s, p]
  constructor
  · have a := cos_add (nonneg lo (ord.trans hi)) (y-x)
    rw [add_sub_cancel] at a
    karith [a, d * sine_safe lo (ord.trans hi), lo * s, lo * p]
  · have a := cos_add (nonneg (lo.trans ord) hi) (-(y-x))
    rw [K.sin_neg, show y + -(y-x) = x by karith] at a
    karith [a, sine (lo.trans ord) * d, lo.trans ord * sine p]

theorem cos_anti (lo : 0 ≤ x) (ord : x ≤ y) (hi : y ≤ 1.2) : y.cos ≤ x.cos := by
  karith [(chord lo ord hi).1, lo * ord]

end

/-! ## Hyperbolic chords on short intervals -/

section

variable {x y : K}

private theorem exp_ok (h : x ≤ 1) : ExpOK x :=
  (ExpOK.real 1).of_le (by rwa [map_one])

private theorem exp_slope (hx : x ≤ 1) (d : y-x ≤ 1) :
    x.exp * (y-x) ≤ y.exp - x.exp := by
  have i := K.exp_add (exp_ok hx) (exp_ok d)
  rw [add_sub_cancel] at i
  karith [i, K.exp_nonneg (exp_ok hx) * K.add_one_le_exp (exp_ok d)]

-- Use 2-sided bounds in the arithmetic.

private theorem exp_near (l : -1e-10 ≤ x) (r : x ≤ 1e-10) :
    -1e-8 ≤ x.exp - 1 ∧ x.exp - 1 ≤ 1e-8 := by
  have o : x ≤ 1 := by karith [r]
  have i := exp_slope o (y := 0) (by karith [l])
  rw [K.exp_zero] at i
  constructor
  · karith [K.add_one_le_exp (exp_ok o), l]
  · karith [i, r * K.exp_nonneg (exp_ok o)]

/-- Endpoint convention: absolute bounds. -/
private theorem abs_prod {u v : K} (h : |x| ≤ u) (g : |y| ≤ v) :
    -(u*v) ≤ x*y ∧ x*y ≤ u*v :=
  abs_le.mp (by
    rw [abs_mul]
    exact mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h))

private theorem times {u v : K} (h : |x| ≤ u) (g : |y| ≤ v) :
    |x*y| ≤ u*v := abs_le.mpr (abs_prod h g)

private theorem plus {u v : K} (h : |x| ≤ u) (g : |y| ≤ v) :
    |x+y| ≤ u+v := (abs_add_le ..).trans (add_le_add h g)

variable {d : K}

private theorem exp_lower (hx : |x| ≤ 1e-10) (hy : |y| ≤ 1e-10)
    (gap : |y-x| ≤ d) :
    y-x - 1e-8*d ≤ y.exp - x.exp := by
  obtain ⟨l, r⟩ := abs_le.mp hx
  have o : x ≤ 1 := by karith [r]
  have g : y-x ≤ 1 := by karith [l, (abs_le.mp hy).2]
  karith [exp_slope o g, (abs_prod (abs_le.mpr (exp_near l r)) gap).1]

private theorem exp_bounds (hx : |x| ≤ 1e-10) (hy : |y| ≤ 1e-10)
    (gap : |y-x| ≤ d) :
    y-x - 1e-8*d ≤ y.exp - x.exp ∧ y.exp - x.exp ≤ y-x + 1e-8*d :=
  ⟨exp_lower hx hy gap, by
    rw [abs_sub_comm] at gap
    karith [exp_lower hy hx gap]⟩

private theorem hyperbolic (hx : |x| ≤ 1e-10) (hy : |y| ≤ 1e-10)
    (gap : |y-x| ≤ d) :
    |Ops.sh y - Ops.sh x - (y-x)| ≤ 1e-8*d ∧ |Ops.ch y - Ops.ch x| ≤ 1e-8*d := by
  have h := exp_bounds hx hy gap
  have g := exp_bounds (x := -x) (y := -y) (d := d)
    (by rwa [abs_neg]) (by rwa [abs_neg])
    (by rwa [show -y - -x = -(y-x) by karith, abs_neg])
  simp only [Ops.sh, Ops.ch]
  constructor <;> apply abs_le.mpr <;> constructor <;> karith [h, g]

private theorem sh_zero : Ops.sh (0:K) = 0 := by
  simp [Ops.sh]

private theorem ch_zero : Ops.ch (0:K) = 1 := by
  simp only [Ops.ch, neg_zero, K.exp_zero]
  karith

private theorem hyper_size (hy : |y| ≤ 1e-10) :
    |Ops.sh y| ≤ 2*|y| ∧ |Ops.ch y - 1| ≤ 0.1 := by
  have b := hyperbolic (x := 0) (by rw [abs_zero]; karith) hy le_rfl
  rw [sh_zero, ch_zero, sub_zero, sub_zero] at b
  constructor
  · apply abs_le.mpr
    have a := abs_le.mp b.1
    constructor <;> karith [a, abs_le.mp (le_refl |y|)]
  · exact b.2.trans (by karith [hy])

end

/-! ## Scales -/

/-- Tiny angular aperture `p`, with `e = p^(3/2)`. Most numbers
don't matter here; the estimates have ample numerical slack. -/
structure Tiny (p e : K) : Prop where
  pos : 0 < p
  size : p ≤ 1e-40
  formula : e = p.sqrt * p

variable {p e : K}

namespace Tiny

variable (k : Tiny p e)
include k

theorem root_pos : 0 < p.sqrt := K.sqrt_pos.mpr k.pos

theorem root_small : p.sqrt ≤ 1e-20 := by
  apply (sq_le_sq₀ k.root_pos.le (by karith)).mp
  rw [K.sq_sqrt k.pos.le]
  exact k.size.trans (by karith)

theorem one : p ≤ 1 := k.size.trans (by karith)

theorem e_pos : 0 < e := k.formula.symm ▸ mul_pos k.root_pos k.pos

theorem e_size : e ≤ 1e-20 * p :=
  k.formula.trans_le (mul_le_mul_of_nonneg_right k.root_small k.pos.le)

theorem sq_le : p^2 ≤ 1e-20 * e := by
  have : p^2 = p.sqrt * e := by
    rw [k.formula, ← mul_assoc, ← sq, K.sq_sqrt k.pos.le, sq]
  exact this.trans_le (mul_le_mul_of_nonneg_right k.root_small k.e_pos.le)

theorem pow_le_sq {n : ℕ} (h : 2 ≤ n) : p^n ≤ p^2 :=
  pow_le_pow_of_le_one k.pos.le k.one h

theorem ten : 0 < p^10 ∧ p^10 ≤ 1e-20 * e :=
  ⟨pow_pos k.pos _, (k.pow_le_sq (by decide)).trans k.sq_le⟩

theorem eighteen : 0 < p^18 ∧ p^18 ≤ 1e-20 * p :=
  ⟨pow_pos k.pos _, (k.pow_le_sq (by decide)).trans (by karith [k.sq_le, k.e_size, k.pos])⟩

theorem low_bd (w : Copy) : 0.25 * p ≤ low p w ∧ low p w ≤ 0.25000001 * p := by
  unfold low
  split
  · constructor <;> karith [k.eighteen]
  · constructor <;> karith [k.pos]

theorem high_bd (w : Copy) : p ≤ high p w ∧ high p w ≤ 1.00000001 * p := by
  unfold high
  split
  · constructor <;> karith [k.eighteen]
  · constructor <;> karith [k.pos]

theorem tip_bd (w : Copy) : 0.116 - p^10 ≤ tip p w ∧ tip p w ≤ 0.116 := by
  unfold tip
  split <;> constructor <;> karith [k.ten.1]

theorem tip_safe (w : Copy) : 0 ≤ tip p w ∧ tip p w ≤ 1 :=
  ⟨(le_trans (by karith [k.ten.2, k.e_size, k.one]) (k.tip_bd w).1),
   (k.tip_bd w).2.trans (by karith)⟩

private theorem hoist_form (w : Copy) (a : K) :
    hoist p w a = w.sign * 6600 * e *
      (K.smoothTransition (10 * (a/p - 0.75)) -
        K.smoothTransition (50 * (0.38 - a/p))) := by
  rw [k.formula]; rfl

theorem hoist_size (w : Copy) (a : K) : |hoist p w a| ≤ 6600 * e := by
  have t (x y : K) : |K.smoothTransition x - K.smoothTransition y| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · karith [K.smoothTransition.nonneg x, K.smoothTransition.le_one y]
    · karith [K.smoothTransition.nonneg y, K.smoothTransition.le_one x]
  have b : |w.sign * 6600 * e| ≤ 6600 * e := by
    unfold Copy.sign
    split <;> apply abs_le.mpr <;> constructor <;> karith [k.e_pos]
  rw [k.hoist_form, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (t _ _)).trans b

theorem hoist_zero (w : Copy) {a : K}
    (l : 0.38*p ≤ a) (h : a ≤ 0.75*p) :
    hoist p w a = 0 := by
  rw [k.hoist_form, K.smoothTransition.zero_of_nonpos,
    K.smoothTransition.zero_of_nonpos, sub_zero, mul_zero]
  · karith [(le_div_iff₀ k.pos).mpr l]
  · karith [(div_le_iff₀ k.pos).mpr h]

theorem hoist_plus {a : K} (h : a ≤ 0.36*p) :
    hoist p .plus a = -6600*e := by
  rw [k.hoist_form, K.smoothTransition.zero_of_nonpos,
    K.smoothTransition.one_of_one_le]
  · rw [Copy.sign, ite_eq_left rfl]
    karith
  · karith [(div_le_iff₀ k.pos).mpr h]
  · karith [(div_le_iff₀ k.pos).mpr h]

end Tiny

/-- Safe extent (room beyond both ends of both apertures). -/
abbrev Apert (p a : K) : Prop := 0.10*p ≤ a ∧ a ≤ 2*p

variable {a b t : K}

namespace Tiny

variable (k : Tiny p e)
include k

theorem colat_lo (h : Apert p a) : 0 ≤ a := le_trans (by karith [k.pos]) h.1

theorem colat_hi (h : Apert p a) : a ≤ 1e-4 :=
  h.2.trans (by karith [k.size])

theorem colat_sin (h : Apert p a) : (1-1e-8)*a ≤ a.sin ∧ a.sin ≤ a :=
  ⟨sine_fine (k.colat_lo h) (k.colat_hi h), sine (k.colat_lo h)⟩

theorem colat_cos (h : Apert p a) : 1-1e-8 ≤ a.cos :=
  le_trans (by karith) (cosine ((abs_of_nonneg (k.colat_lo h)).trans_le (k.colat_hi h)))

theorem colat_drop (h : Apert p a) (g : Apert p b) (ab : a ≤ b) :
    0.04 * p * (b-a) ≤ a.cos - b.cos :=
  le_trans (by karith [h.1 * ab])
    (chord (k.colat_lo h) ab ((k.colat_hi g).trans (by karith))).1

end Tiny

/-- Coordinates of a parallel: cosine of colatitude and transverse radius
(which we'll often express in units of `p`). -/
structure Parallel (n v : K) : Prop where
  north : 0 ≤ n
  radius : 0 ≤ v
  eqn : n^2 + v^2 = 1

namespace Parallel

variable {n m u v : K}

theorem one (h : Parallel n v) : n ≤ 1 :=
  (sq_le_sq₀ h.north zero_le_one).mp (by karith [h.eqn, sq_nonneg v])

theorem anti (h : Parallel n u) (g : Parallel m v) :
    u ≤ v ↔ m ≤ n := by
  rw [← sq_le_sq₀ h.radius g.radius, ← sq_le_sq₀ g.north h.north]
  constructor <;> intro hx <;> karith [hx, h.eqn, g.eqn]

theorem loss (h : Parallel n u) (g : Parallel m v) {r : K}
    (d : m-n ≤ r^2/2) (hr : 0 ≤ r) :
    u-v ≤ r := by
  by_cases h0 : v ≤ u
  · apply (sq_le_sq₀ (sub_nonneg.mpr h0) hr).mp
    have l : 0 ≤ m+n := add_nonneg g.north h.north
    have b : m+n ≤ 2 := by karith [g.one, h.one]
    karith [h.eqn, g.eqn, d * l, sq_nonneg r * b, h0 * g.radius]
  · karith [hr, h0]

end Parallel

/-- Measurements on a wall ruling in the extended aperture range. -/
structure Sight (p err n a t : K) : Prop where
  extent : Apert p a
  time : |t| ≤ 1.2
  height : |n - a.cos * t.cos| ≤ err

variable {err n u : K}

namespace Tiny

variable (k : Tiny p e)
include k

theorem parallel (h : Apert p a) : Parallel a.cos a.sin where
  north := le_trans (by karith) (k.colat_cos h)
  radius := le_trans (by karith [k.colat_lo h]) (k.colat_sin h).1
  eqn := by rw [add_comm]; exact K.sin_sq_add_cos_sq a

theorem lat_lo (m : Sight p err n a t) :
    n - a.cos ≤ err := by
  karith [(k.parallel m.extent).north * t.cos_le_one,
    (abs_le.mp m.height).2]

omit k in
theorem lat_hi (m : Sight p err n a t) {s : K} (h : t.cos ≥ 1 - s) :
    a.cos - n ≤ s + err := by
  karith [h, a.cos_le_one * t.cos_le_one, (abs_le.mp m.height).1]

theorem beacon_lo (small : err ≤ 1e-14 * p^2)
    (m : Sight p err n a t) (h : Parallel n (u*p)) :
    a ≤ (u + 1e-6) * p := by
  have z : 0 ≤ 5e-7 * p := by karith [k.pos]
  have g := (k.parallel m.extent).loss h
    ((k.lat_lo m).trans (by karith [small, sq_nonneg p])) z
  karith [g, (k.colat_sin m.extent).1, m.extent.2, k.pos]

theorem beacon_hi (small : err ≤ 1e-14 * p^2)
    (m : Sight p err n a t) (h : Parallel n (u*p))
    (near : |t| ≤ 0.001 * p) :
    (u - 0.01) * p ≤ a := by
  have z : 0 ≤ 0.01 * p := by karith [k.pos]
  have g := h.loss (k.parallel m.extent)
    ((lat_hi m (cosine near)).trans (by karith [small, sq_nonneg p])) z
  karith [g, (k.colat_sin m.extent).2]

end Tiny

/-! ## Comparing radial heights at two sights -/

/-- A generous range about the turn. -/
abbrev Trench (e t : K) := |t| ≤ 1e6 * e

private theorem center_bound (w : Copy) (a : K) :
    |center w a| ≤ 1 := by
  change |w.sign * a.sin| ≤ _
  have s : |(w.sign : K)| = 1 := by unfold Copy.sign; split <;> simp
  rw [abs_mul, s, one_mul]
  exact a.abs_sin_le_one

private theorem center_sub (w : Copy) (b a : K) :
    |center w b - center w a| ≤ |b-a| := by
  have s : |(w.sign : K)| = 1 := by unfold Copy.sign; split <;> simp
  rw [center, center, ← mul_sub, abs_mul, s, one_mul]
  exact K.abs_sin_sub_sin_le b a

namespace Tiny

variable (k : Tiny p e)
include k

theorem trench_p (h : Trench e t) : |t| ≤ 1e-14 * p :=
  h.trans (by karith [k.e_size])

private theorem trench_small (h : Trench e t) : |t| ≤ 1e-10 :=
  (k.trench_p h).trans (by karith [k.one])

private theorem velocity_close (ha : Apert p a) :
    |vel p a - 0.0001| ≤ 1e-10 := by
  change |0.0001 - a / p.sqrt - 0.0001| ≤ _
  rw [sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_nonneg (div_nonneg (k.colat_lo ha) k.root_pos.le)]
  apply (div_le_iff₀ k.root_pos).mpr
  karith [ha.2, K.sq_sqrt k.pos.le, k.root_small * k.root_pos, k.root_pos]

private theorem sh_scaled (h : Trench e t) :
    |Ops.sh t / p.sqrt| ≤ 0.1 := by
  rw [abs_div, abs_of_pos k.root_pos, div_le_iff₀ k.root_pos]
  refine (hyper_size (k.trench_small h)).1.trans ?_
  have f : |t| ≤ 1e6 * (p.sqrt * p) := by rw [← k.formula]; exact h
  karith [f, k.root_pos * k.size, k.root_pos]

private theorem arm (w : Copy) (a : K) :
    |tip p w - center w a| ≤ 2 := by
  have c := abs_le.mp (center_bound w a)
  have d := k.tip_safe w
  apply abs_le.mpr
  constructor <;> karith [c, d]

private theorem lateral (w : Copy) (h : Trench e t) (b a : K) :
    |radial p w b t - radial p w a t| ≤ |b-a| := by
  have identity :
      radial p w b t - radial p w a t =
        - ((center w b - center w a) * (Ops.ch t - 1) +
           (b-a) * (Ops.sh t / p.sqrt)) := by
    unfold radial vel
    change _ = - (_ + (b-a) * (Ops.sh t / Ops.sqrt p))
    karith
  rw [identity, abs_neg]
  refine (plus (times (center_sub w b a) (hyper_size (k.trench_small h)).2)
    (times le_rfl (k.sh_scaled h))).trans ?_
  karith [abs_nonneg (b-a)]

private theorem ahead {t₁ t₀ : K} (w : Copy) (ha : Apert p a)
    (h₁ : Trench e t₁) (h₀ : Trench e t₀) :
    |radial p w a t₁ - radial p w a t₀ - 0.0001*(t₁-t₀)| ≤ 1e-6*|t₁-t₀| := by
  have identity :
      radial p w a t₁ - radial p w a t₀ - 0.0001*(t₁-t₀) =
        (tip p w - center w a)*(Ops.ch t₁ - Ops.ch t₀) +
        vel p a * (Ops.sh t₁ - Ops.sh t₀ - (t₁-t₀)) +
        (vel p a - 0.0001)*(t₁-t₀) := by
    unfold radial; karith
  rw [identity]
  have v := k.velocity_close ha
  have r : |vel p a| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> karith [abs_le.mp v]
  obtain ⟨s, c⟩ := hyperbolic (k.trench_small h₀) (k.trench_small h₁) le_rfl
  refine (plus (plus (times (k.arm w a) c) (times r s)) (times v le_rfl)).trans ?_
  karith [abs_nonneg (t₁-t₀)]

end Tiny

/-- Accurate measurements near the turn. -/
structure Shot (p e err : K) (w : Copy) (n r a t : K) : Prop extends
    Sight p err n a t where
  trench : Trench e t
  position : |r - radial p w a t| ≤ err

variable {w : Copy} {r : K}

theorem Sight.err_nonneg (h : Sight p err n a t) : 0 ≤ err :=
  (abs_nonneg _).trans h.height

namespace Tiny

variable (k : Tiny p e)
include k

theorem through (h : Shot p e err w n r a t) :
    |r - tip p w - 0.0001*t| ≤ err + 1e-6*|t| := by
  have start : radial p w a 0 = tip p w := by
    rw [radial, sh_zero, ch_zero]; karith
  have f : Trench e 0 := by
    unfold Trench
    rw [abs_zero]; karith [k.e_pos]
  have g := plus h.position (k.ahead w h.extent h.trench f)
  rwa [sub_zero, start, ← add_sub_assoc, sub_add_sub_cancel] at g

theorem time_bound (h : Shot p e err w n r a t) :
    |t| ≤ 2e4 * (|r - tip p w| + err) := by
  have g := abs_le.mp (k.through h)
  have z := abs_le.mp (le_refl |r - tip p w|)
  rcases abs_cases t with ht | ht
  · karith [ht, z.2, g.1]
  · karith [ht, z.1, g.2]

variable {R v : K}

/-- Two accurate shots, in the same copy, at the same parallel. -/
private theorem radial_chord (i : Shot p e err w n r a t)
    (o : Shot p e err w n R b v) :
    |R-r - 0.0001*(v-t)| ≤ 1e-6*|v-t| + |b-a| + 2*err := by
  have x := abs_le.mp i.position
  have y := abs_le.mp o.position
  have f := abs_le.mp (k.lateral w i.trench b a)
  have g := abs_le.mp (k.ahead w o.extent o.trench i.trench)
  apply abs_le.mpr
  constructor
  · karith [x.2, y.1, f.1, g.1]
  · karith [x.1, y.2, f.2, g.2]

/-- If the angle gained appreciably, the absolute time would
have to decrease, by much more. -/
private theorem turns (i : Shot p e err w n r a t)
    (o : Shot p e err w n R b v)
    (bad : 1e3*err < p*(b-a)) :
    |v| < |t| ∧ |b-a| + 2*err < 1e-7*(|t| - |v|) := by
  have e0 := i.err_nonneg
  have pos : 0 < p*(b-a) := by karith [bad, e0]
  have ab : a < b := lt_of_not_ge (fun h => by karith [pos, k.pos * h])
  have drop := k.colat_drop i.extent o.extent ab.le
  have loss : 0 ≤ a.cos-b.cos := by karith [drop, pos]
  have lead : 0.008 * (p*(b-a)) ≤ b.cos * (v.cos - t.cos) := by
    -- Angular condition n = cos a cos t to small error.
    karith [cosine_safe i.time * loss, drop, bad,
      (abs_le.mp i.height).1, (abs_le.mp o.height).2]
  have rise : t.cos < v.cos := lt_of_not_ge fun h => by
    karith [lead, pos, (k.parallel o.extent).north * h]
  have shorten : |v| < |t| := by
    rw [← cos_abs, ← cos_abs v] at rise
    exact lt_of_not_ge (fun h => rise.not_ge (cos_anti (abs_nonneg t) h o.time))
  refine ⟨shorten, ?_⟩
  have upper := (chord (abs_nonneg v) shorten.le i.time).2
  rw [cos_abs, cos_abs] at upper
  rw [abs_of_pos (sub_pos.mpr ab)]
  apply (mul_lt_mul_iff_right₀ k.pos).mp
  karith [lead, bad, pos, rise * b.cos_le_one, upper, shorten * k.trench_p i.trench, k.one * e0]

/-- At fixed parallel, moving radially away from the waist
does not increase low-end depth, up to errors; only the minus
wing has an exception, strictly within the plus-favored region. -/
theorem waist (i : Shot p e err w n r a t)
    (o : Shot p e err w n R b v)
    (outer : 0.116 - p^10 ≤ r ∧ r ≤ R ∨ r ≤ 0.116 - p^10 ∧ R ≤ r) :
    p*(b-a) ≤ 1e3*err ∨ (w = .minus ∧ R ≤ 0.116 + 100 * p^10) := by
  refine or_iff_not_imp_left.mpr ?_
  rw [not_le]
  intro bad
  obtain ⟨shorten, loss⟩ := k.turns i o bad
  have start := abs_le.mp (k.through i)
  have both := abs_le.mp (k.radial_chord i o)
  have err_bd : err < 1e-7 * |t| := by
    karith [loss, shorten, abs_nonneg v, abs_nonneg (b-a)]
  rcases abs_cases t with ht | ht
  · have here : 0.116 - p^10 < r := by
      karith [start.1, ht, (k.tip_bd w).1, err_bd]
    have earlier : v < t := by karith [shorten, le_abs_self v, ht.1]
    have falls : R < r := by
      karith [both.2, loss, earlier, ht.1, le_abs_self v, abs_of_neg (sub_neg.mpr earlier)]
    exact (outer.elim (fun h => falls.not_ge h.2) (fun h => here.not_ge h.1)).elim
  · have later : t < v := by karith [shorten, neg_le_abs v, ht.1]
    have rises : r < R := by
      karith [both.1, loss, later, ht.1, neg_le_abs v, abs_of_pos (sub_pos.mpr later)]
    have boundary := (outer.resolve_right fun h => rises.not_ge h.2).1
    have close : 0.00009 * |t| < tip p w - (0.116 - p^10) := by
      karith [start.2, ht, boundary, err_bd]
    constructor
    · cases w
      · rw [tip, ite_eq_left rfl] at close
        exfalso; karith [close, abs_nonneg t]
      · rfl
    · karith [(abs_le.mp (k.through o)).2, shorten, err_bd,
        le_abs_self v, close, (k.tip_bd w).2, abs_nonneg v]

end Tiny

/-! ## Disk at the waist -/

abbrev Brow (p θ : K) : Prop := 0.24*p ≤ θ ∧ θ ≤ 0.26*p

namespace Tiny

variable {θ : K} (k : Tiny p e)
include k

theorem brow_extent (h : Brow p θ) : Apert p θ :=
  ⟨le_trans (by karith [k.pos]) h.1, h.2.trans (by karith [k.pos])⟩

theorem brow_sin (h : Brow p θ) :
    0.23*p ≤ θ.sin ∧ θ.sin ≤ 0.26*p := by
  obtain ⟨lo, hi⟩ := k.colat_sin (k.brow_extent h)
  exact ⟨le_trans (by karith [h.1, k.pos]) lo, hi.trans h.2⟩

theorem disk_radius (h : Brow p θ) :
    ∃ ρ ∈ Set.Icc (0.23*p) (0.265*p),
      ∀ {n x : K}, 0 ≤ n → n^2 * (1+x) = 1 →
        (x ≤ ρ^2 ↔ θ.cos ≤ n) := by
  have b := k.colat_cos (k.brow_extent h)
  have pos : 0 < θ.cos := lt_of_lt_of_le (by karith) b
  obtain ⟨lo, hi⟩ := k.brow_sin h
  refine ⟨θ.sin / θ.cos, ⟨(le_div_iff₀ pos).mpr (by karith [lo, k.pos * θ.cos_le_one]),
    (div_le_iff₀ pos).mpr (by karith [hi, k.pos * b, k.pos])⟩, ?_⟩
  intro n x nn hx
  have x1 : 0 < 1+x := lt_of_not_ge fun g => by karith [hx, g * sq_nonneg n]
  rw [div_pow, le_div_iff₀ (pow_pos pos _), ← sq_le_sq₀ pos.le nn,
    ← mul_le_mul_iff_left₀ x1 (b := θ.cos^2), hx]
  constructor <;> intro g <;> karith [g, θ.sin_sq_add_cos_sq]

private theorem angle_inv {z : K} (ha : Apert p a) (hb : Apert p b)
    (d : b.cos - a.cos ≤ z) (zn : 0 ≤ z) :
    p*(a-b) ≤ 25*z := by
  rcases le_total b a with h|h
  · karith [k.colat_drop hb ha h, d]
  · karith [k.pos * h, zn]

theorem disk_in (h : Brow p θ) (m : Sight p err n a t)
    (inside : θ.cos ≤ n) :
    p*(a - θ) ≤ 25*err :=
  k.angle_inv m.extent (k.brow_extent h)
    (by karith [inside, k.lat_lo m]) m.err_nonneg

theorem disk_out (h : Brow p θ) (m : Shot p e err w n r a t)
    (outside : n ≤ θ.cos) :
    p*(θ - a) ≤ 1e6 * (|r - tip p w| + err) := by
  have h0 : (0:K).cos = 1 := by simp
  have c : t.cos ≥ 1 - |t| := by
    have d := (abs_le.mp (K.abs_cos_sub_cos_le t 0)).1
    rw [sub_zero, h0] at d
    karith [d]
  refine (k.angle_inv (k.brow_extent h) m.extent ?_
    (add_nonneg (abs_nonneg t) m.err_nonneg)).trans ?_
  · karith [lat_hi m.toSight c, outside]
  · karith [k.time_bound m, abs_nonneg (r - tip p w), m.err_nonneg]

end Tiny

/-! ## Outgoing along a ruling -/

/-- Progress along a ruling in either direction away from launch,
allowing a small inaccuracy in launch time. -/
abbrev Outgoing (launch slack t v : K) : Prop :=
  launch - slack ≤ t ∧ t ≤ v ∨ t ≤ launch + slack ∧ v ≤ t

private theorem pushes {launch slack t v : K}
    (h : Outgoing launch slack t v)
    (far : |launch| + slack < |t|) :
    |v-t| = |v| - |t| := by
  have b := abs_le.mp (le_refl |launch|)
  rcases h with ⟨l, r⟩ | ⟨l, r⟩
  · have ht : 0 ≤ t := le_of_not_gt fun g =>
      by karith [far, abs_of_neg g, b.1, l]
    rw [abs_of_nonneg ht, abs_of_nonneg (ht.trans r),
      abs_of_nonneg (sub_nonneg.mpr r)]
  · have ht : t ≤ 0 := le_of_not_gt fun g =>
      by karith [far, abs_of_pos g, b.2, l]
    rw [abs_of_nonpos ht, abs_of_nonpos (r.trans ht),
      abs_of_nonpos (sub_nonpos.mpr r)]
    karith

private theorem launched {t v δ : K} (hn : 0 ≤ δ)
    (h : Outgoing 0 δ t v) (hv : |v| ≤ 1.2) :
    v.cos - t.cos ≤ δ := by
  rcases le_or_gt |t| δ with small | far
  · have i := (abs_le.mp (K.abs_cos_sub_cos_le t 0)).1
    simp only [sub_zero, K.cos_zero] at i
    karith [i, small, v.cos_le_one]
  · have k := pushes h (by rwa [abs_zero, zero_add])
    have g : |t| ≤ |v| := by karith [k, abs_nonneg (v-t)]
    rw [← cos_abs v, ← cos_abs t]
    exact (sub_nonpos.mpr (cos_anti (abs_nonneg t) g hv)).trans hn

namespace Tiny

variable (k : Tiny p e)
include k

theorem cushion (w : Copy) (a : K) {δ : K} (small : δ ≤ 1e-14 * p^2) :
    |hoist p w a| + δ ≤ 0.001*p := by
  karith [k.hoist_size w a, k.e_size, small, k.one * k.pos, k.pos]

variable {m s v δ : K}

private theorem recedes (ang : Apert p a) (hv : |v| ≤ 1.2)
    (sec : (m - a.cos * v.cos) - (n - a.cos * t.cos) ≤ 1e-6*p*|v-t|)
    (push : |v-t| = |v| - |t|)
    (late : 0.001*p ≤ |t|) :
    m ≤ n := by
  have ord : |t| ≤ |v| := by karith [push, abs_nonneg (v-t)]
  have drop := (chord (abs_nonneg t) ord hv).1
  have sign := cos_anti (abs_nonneg t) ord hv
  rw [cos_abs, cos_abs] at drop sign
  rw [push] at sec
  karith [sec, drop, late * ord, k.pos * ord, k.colat_cos ang * sign]

private theorem spin_drop (pi : Parallel n (u*p)) (po : Parallel m (s*p))
    (big : 0.599 ≤ u) (fall : s < u) :
    p^2 * (u-s) ≤ 4 * (m-n) := by
  have i : 0 ≤ s :=
    (mul_nonneg_iff_of_pos_right k.pos).mp po.radius
  have y : 0.5 ≤ u+s := by karith [big, i]
  have f : n ≤ m := (po.anti pi).mp (by karith [fall * k.pos])
  have g : n+m ≤ 2 := by karith [pi.one, po.one]
  karith [pi.eqn, po.eqn, g * f, sq_nonneg p * fall * y]

/-- Controlling a ruling going out from launch.
If the transverse radius (rescaled by `p`) falls across a guarded
latitude, it's only by an amount explained by the errors *and* we're
well within the aperture, far from either edge.

Here we also ask for an estimate on the *variation* of the error.
-/
theorem guard (i : Sight p err n a t) (o : Sight p err m a v)
    (pi : Parallel n (u*p)) (po : Parallel m (s*p))
    (progress : Outgoing (hoist p w a) δ t v)
    (cost : err ≤ δ) (small : δ ≤ 1e-14 * p^2)
    (sec : (m - a.cos * v.cos) - (n - a.cos * t.cos) ≤ 1e-6*p*|v-t|)
    (big : 0.599 ≤ u) (ub : s ≤ 0.64) (falls : s < u) :
    0.58*p ≤ a ∧ a ≤ 0.65*p ∧ p^2*(u-s) ≤ 12*δ := by
  have near : |t| ≤ 0.001*p := by
    refine le_of_not_gt fun late => ?_
    have push := pushes progress ((k.cushion w a small).trans_lt late)
    exact falls.not_ge ((mul_le_mul_iff_left₀ k.pos).mp
      ((pi.anti po).mpr (k.recedes i.extent o.time sec push late.le)))
  have lo : 0.58*p ≤ a :=
    le_trans (by karith [big * k.pos, k.pos]) (k.beacon_hi (cost.trans small) i pi near)
  have hi : a ≤ 0.65*p :=
    (k.beacon_lo (cost.trans small) o po).trans (by karith [ub * k.pos, k.pos])
  rw [k.hoist_zero w (by karith [lo, k.pos]) (by karith [hi, k.pos])] at progress
  refine ⟨lo, hi, (k.spin_drop pi po big falls).trans ?_⟩
  have d := i.err_nonneg.trans cost
  karith [(abs_le.mp i.height).1, (abs_le.mp o.height).2, cost,
    launched d progress o.time * (k.parallel i.extent).north, d * a.cos_le_one]

end Tiny

end

open scoped Kettle

open ZoomCalc Room Room.Polaris
local infix:50 " ≤ₛ " => LEstd

/-! ## Sleeve scores -/

variable [Zoom]

/-- Calibrated sleeve depth. -/
def tape (w d : K) := min 30 (max (-70) (d/w - 50))

section
variable {w x y z : K}

theorem tape_mem (w x : K) : tape w x ∈ Set.Icc (-70) 30 :=
  ⟨le_min (by karith) (le_max_left ..), min_le_left ..⟩

theorem tape_mono (pos : 0 < w) : Monotone (tape w) :=
  fun _ _ h => min_le_min_left _ (max_le_max_left _ (sub_le_sub_right
    ((div_le_div_iff_of_pos_right pos).mpr h) _))

theorem le_tape (pos : 0 < w) (top : z ≤ 30) (d : (50+z)*w ≤ x) :
    z ≤ tape w x :=
  le_min top (le_trans (by karith [(le_div_iff₀ pos).mpr d]) (le_max_right ..))

theorem tape_le (pos : 0 < w) (lo : -70 ≤ z) (d : x ≤ (50+z)*w) :
    tape w x ≤ z :=
  le_trans (min_le_right ..) (max_le lo (by karith [(div_le_iff₀ pos).mpr d]))

theorem of_le_tape (pos : 0 < w) (lo : -70 < z) (h : z ≤ tape w x) :
    (50+z)*w ≤ x :=
  (le_div_iff₀ pos).mp (by
    have g := (le_max_iff.mp (le_min_iff.mp h).2).resolve_left lo.not_ge
    karith [g])

theorem of_lt_tape (pos : 0 < w) (lo : -70 ≤ z) (h : z < tape w x) :
    (50+z)*w < x :=
  lt_of_not_ge (fun d => h.not_ge (tape_le pos lo d))

theorem of_tape_le (pos : 0 < w) (top : z < 30) (h : tape w x ≤ z) :
    x ≤ (50+z)*w :=
  (div_le_iff₀ pos).mp (by
    have g := (max_le_iff.mp ((min_le_iff.mp h).resolve_left top.not_ge)).2
    karith [g])

theorem tape_at (pos : 0 < w) (h : z ∈ Set.Icc (-70) 30) :
    tape w ((50+z)*w) = z :=
  (tape_le pos h.1 le_rfl).antisymm (le_tape pos h.2 le_rfl)

private theorem clip_mild {a b : K}
    (h : a ≤ₛ b) : min 30 (max (-70) a) ≤ₛ min 30 (max (-70) b) := by
  have g : max (-70) a ≤ₛ max (-70) b := by kettle [h]
  kettle [g]

theorem tape_mild (h : x/w ≤ₛ y/w) : tape w x ≤ₛ tape w y :=
  clip_mild (by kettle [h])

end

/-! ## Parallels in pier coordinates -/

open AxK
open scoped Matrix

/-- Axial height with hemisphere determined by position. -/
def ax (x : KV 4) : K := |Zones.ray x 3|

theorem axial (x : KV 4) :
    Zones.ray x 3 = (srad x)⁻¹ * x 3 :=
  rfl

private theorem dot_nn {n : ℕ} (x : KV n) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

private theorem sphere_eq (x : KV 4) :
    srad x ^ 2 = x 3 ^ 2 + cylrad x ^ 2 := by
  rw [srad, K.sq_sqrt (dot_nn _), cylrad,
    K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [dotProduct, Fin.sum_univ_three]
  change x 1 * x 1 + x 2 * x 2 + x 3 * x 3 = _
  karith

theorem parallel_u {x : KV 4} (hr : 0 < srad x) :
    Parallel (ax x) (u x) where
  north := abs_nonneg _
  radius := div_nonneg (K.sqrt_nonneg _) hr.le
  eqn := by
    rw [ax, sq_abs, axial, ← div_eq_inv_mul, Polaris.u, div_pow, div_pow, ← add_div,
      ← sphere_eq, div_self (pow_ne_zero _ hr.ne')]

private theorem factor_sphere [Book] (x : KV 2) :
    factor x ^ 2 * (1 + x ⬝ᵥ x) = 1 := by
  rw [Book.factor_sq]
  exact inv_mul_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one (dot_nn x)).ne'

private theorem coord (b : Bool) (x : KV 4) :
    |isom b x 3| = |x 3| := by
  cases b
  · rfl
  · exact abs_neg (x 3)

private theorem ax_pt [Book] (b : Bool) (t : K) (x : KV 2) {r : K} (hr : 0 < r) :
    ax (embed b (pt t x r)) = factor x := by
  rw [ax, axial, Book.srad_embed _ (by rw [pt_3]; exact hr.le), pt_3,
    embed, abs_mul, coord, q_pt, pt_3]
  change |r⁻¹| * |r * (factor x * 1)| = _
  rw [← abs_mul, mul_one, inv_mul_cancel_left₀ hr.ne', abs_of_pos (Book.factor_pos x)]

/-! ## Criterion at the pier

The last step of the secant argument. We ask just for shots in a
thin radial band. The meter is read off from depths at the **low**
aperture ends (`Berth.meter`). Crucially the plus wing has a
head start on the left (`beats`). The error allowance `δ` can also
cover a thin neighborhood of the waist; the whole allowance must be
affordable out of the sleeve width (`lost`).
-/

def gradation (p width : K) (a : Copy → K) (w : Copy) : K :=
  tape width (a w - low p w)

structure Berth (P : Pier) (width : K) (x : KV 4) (a : Copy → K) : Prop where
  meter : P.meter x =
    max (gradation P.p width a .plus) (gradation P.p width a .minus)
  shot (w : Copy) : ∃ t, Shot P.p P.ep P.δ w (ax x) (P.R x) (a w) t
  transverse : u x ≤ a .plus + 0.01*P.p
  beats : P.R x ≤ 0.116 + 100*P.p^10 →
    a .minus - low P.p .minus ≤ a .plus - low P.p .plus

structure Harbor (P : Pier) (width : K) : Prop where
  tiny : Tiny P.p P.ep
  spin : 0 < P.s
  waist : P.j = 0.116 - P.p^10
  pos : 0 < width
  thin : width ≤ 1e-6 * P.p
  delta : 0 ≤ P.δ
  lost : High 0 (P.δ / P.p / width)
  quiet (x : KV 4) : x ∈ P.slab → u x < 0.20*P.p → P.meter x ≤ 0
  awake (x : KV 4) : x ∈ P.slab → 0.20*P.p ≤ u x → ∃ a, Berth P width x a

namespace Harbor
open scoped D.Geo.Shore

variable {P : Pier} {w : K} (h : Harbor P w)
include h

private theorem band {r : K} (hr : r ∈ P.band) : 0 < 3 + P.s * r := by
  change |r - 0.116| ≤ₛ 0.605 * P.ep at hr
  have e : P.ep ≤ 1e-20 := by karith [h.tiny.e_size, h.tiny.one]
  have pos : 0 < r := by kettle [hr, e]
  karith [h.spin * pos]

private theorem at_pt [Book] {r : K} (hr : r ∈ P.band)
    (b : Bool) (t : K) (x : KV 2) :
    P.R (P.here b t x r) = r ∧
    ax (P.here b t x r) = factor x ∧
    Parallel (factor x) (u (P.here b t x r)) := by
  have d := h.band hr
  have axis := ax_pt b t x d
  unfold Pier.here
  have size := Book.srad_embed b (y := pt t x (3 + P.s*r)) (show 0 ≤ 3 + P.s*r from d.le)
  rw [pt_3] at size
  refine ⟨?_, axis, ?_⟩
  · rw [Pier.R, size, add_sub_cancel_left, mul_div_cancel_left₀ r h.spin.ne']
  · rw [←axis]
    exact parallel_u (size.symm ▸ d)

private theorem absorbs {x y : K} (f : P.p * (x-y) ≤ 2e6 * P.δ) :
    tape w x ≤ₛ tape w y := by
  apply tape_mild
  kettle (units := [h.tiny.pos, h.pos]) [h.lost, f]

variable {x y : KV 4} {a b : Copy → K}

omit h in
private theorem le_meter (i : Berth P w x a) (c : Copy) :
    gradation P.p w a c ≤ P.meter x := by
  rw [i.meter]
  cases c
  · exact le_max_left ..
  · exact le_max_right ..

omit h in
private theorem meter_le (i : Berth P w x a) {k : K}
    (g : ∀ c, gradation P.p w a c ≤ₛ k) :
    P.meter x ≤ₛ k := by
  rw [i.meter]
  rcases max_choice (gradation P.p w a .plus) (gradation P.p w a .minus) with e|e <;>
    rw [e] <;> apply g

private theorem extent (hx : x ∈ P.hall 17) : u x ≤ 0.33 * P.p := by
  refine le_of_not_gt fun f => ?_
  obtain ⟨a, i⟩ := h.awake x hx.1 (le_trans (by karith [h.tiny.pos]) f.le)
  have m : 30 ≤ gradation P.p w a .plus :=
    le_tape h.pos le_rfl (by
      karith [i.transverse, f, (h.tiny.low_bd .plus).2, h.thin, h.tiny.pos])
  kettle [m.trans (le_meter i .plus), hx.2]

/-- Apply the waist inequality copy-by-copy, allowing the lagging
copy to transfer control to the other one where necessary. -/
private theorem recede (i : Berth P w x a) (o : Berth P w y b)
    (same : ax y = ax x) (path : Pier.Outer P.j (P.R x) (P.R y)) :
    P.meter y ≤ₛ P.meter x := by
  rw [h.waist] at path
  have step (c : Copy) :
      (gradation P.p w b c ≤ₛ P.meter x) ∨
        (c = .minus ∧ gradation P.p w b c ≤ gradation P.p w b .plus) := by
    obtain ⟨_, f⟩ := i.shot c
    obtain ⟨_, g⟩ := o.shot c
    rw [same] at g
    rcases h.tiny.waist f g path with e|⟨rfl, wing⟩
    · left
      have ok : gradation P.p w b c ≤ₛ gradation P.p w a c :=
        h.absorbs (by rw [sub_sub_sub_cancel_right]; exact e.trans (by karith [h.delta]))
      kettle [ok, le_meter i c]
    · exact Or.inr ⟨rfl, tape_mono h.pos (o.beats wing)⟩
  have plus := (step .plus).resolve_right fun e => Copy.noConfusion e.1
  refine meter_le o fun c => (step c).elim id fun q => ?_
  kettle [q.2, plus]

variable {z z' : ℝ}

private theorem radial [Book] (hz : 16 ≤ z) (gap : z < z')
    {b : Bool} {t : K} {q : KV 2} {r R : K} (hr : r ∈ P.band) (hR : R ∈ P.band)
    (path : Pier.Outer P.j r R)
    (hx : P.here b t q r ∈ P.hall z) :
    P.here b t q R ∈ P.hall z' := by
  obtain ⟨ri, ai, pi⟩ := h.at_pt hr b t q
  obtain ⟨ro, ao, po⟩ := h.at_pt hR b t q
  have same := ((po.anti pi).mpr le_rfl).antisymm ((pi.anti po).mpr le_rfl)
  have hy : P.here b t q R ∈ P.slab :=
    ⟨by rwa [ro], by rw [same]; exact hx.1.2⟩
  refine ⟨hy, ?_⟩
  rcases lt_or_ge (u (P.here b t q R)) (0.20*P.p) with lo|hi
  · kettle [h.quiet _ hy lo, hz, gap]
  · obtain ⟨_, i⟩ := h.awake _ hx.1 (hi.trans_eq same)
    obtain ⟨_, o⟩ := h.awake _ hy hi
    have step := h.recede i o (ao.trans ai.symm) (by rwa [ri, ro])
    kettle [step, hx.2, gap]

variable {θ d : K}

/-- Full disk to score d. -/
private theorem filled (hd : d ∈ Set.Icc 16 17) (brow : Brow P.p θ)
    (score : tape w (θ - low P.p .plus) = d)
    (height : P.R x ∈ P.band) (pi : Parallel (ax x) (u x))
    (inside : θ.cos ≤ ax x) :
    x ∈ P.slab ∧ P.meter x ≤ₛ d := by
  have slab : x ∈ P.slab := by
    refine ⟨height, ?_⟩
    have l := h.tiny.parallel (h.tiny.brow_extent brow)
    have q := ((pi.anti l).mpr inside).trans (h.tiny.brow_sin brow).2
    kettle [q, h.tiny.pos]
  refine ⟨slab, ?_⟩
  rcases lt_or_ge (u x) (0.20*P.p) with lo|hi
  · kettle [h.quiet _ slab lo, hd.1]
  obtain ⟨a, i⟩ := h.awake _ slab hi
  refine meter_le i fun c => ?_
  obtain ⟨_, f⟩ := i.shot c
  have m := h.tiny.disk_in brow f.toSight inside
  have start : low P.p .plus ≤ low P.p c :=
    le_trans (by simp [low]) (h.tiny.low_bd c).1
  rw [← score]
  exact h.absorbs (by karith [m, start * h.tiny.pos, h.delta])

/-- Conversely, near the waist and beyond that disk, the meter
is at least d up to infinitesimal error. -/
private theorem full (brow : Brow P.p θ)
    (score : tape w (θ - low P.p .plus) = d)
    (hx : x ∈ P.slab) (pi : Parallel (ax x) (u x)) (near : |P.R x - P.j| ≤ P.δ)
    (outside : ax x ≤ θ.cos) :
    d ≤ₛ P.meter x := by
  have l := h.tiny.parallel (h.tiny.brow_extent brow)
  obtain ⟨a, i⟩ := h.awake x hx (le_trans (le_trans (by karith [h.tiny.pos])
    (h.tiny.brow_sin brow).1) ((l.anti pi).mpr outside))
  obtain ⟨_, f⟩ := i.shot .plus
  have m := h.tiny.disk_out brow f outside
  have origin : P.j = tip P.p .plus := h.waist
  rw [origin] at near
  have v : d ≤ₛ gradation P.p w a .plus := by
    rw [← score]
    exact h.absorbs (by rw [sub_sub_sub_cancel_right]; karith [m, near])
  kettle [v, le_meter i .plus]

private theorem edge (hd : d ∈ Set.Icc 16 17) :
    ∃ θ, Brow P.p θ ∧ tape w (θ - low P.p .plus) = d := by
  refine ⟨(50+d)*w + low P.p .plus, ⟨?_, ?_⟩, ?_⟩
  · karith [(h.tiny.low_bd .plus).1, hd.1 * h.pos, h.pos, h.tiny.pos]
  · karith [(h.tiny.low_bd .plus).2, hd.2 * h.pos, h.thin, h.tiny.pos]
  · rw [add_sub_cancel_right]
    exact tape_at h.pos ⟨by karith [hd.1], by karith [hd.2]⟩

/-- The harbor criterion supplies radial geometry of the polar meter. -/
theorem hall [Book] {A : ℝ} (meter_ok : P.Haze A P.meter) : P.HallOK A where
  waist := by
    change |P.j - 0.116| ≤ _
    rw [h.waist, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos h.tiny.ten.1]
    exact h.tiny.ten.2.trans (by karith [h.tiny.e_pos])
  meter := meter_ok
  extent := h.extent
  radial lo gap _ := h.radial lo gap
  disk {z z'} lo gap hi := by
    have ok : K.real z' ∈ Set.Icc 16 17 := by kshore [lo, gap, hi]
    obtain ⟨θ, brow, score⟩ := h.edge ok
    obtain ⟨ρ, size, rule⟩ := h.tiny.disk_radius brow
    refine ⟨ρ, size, ?_⟩
    intro b t q r band
    obtain ⟨height, axeq, pi⟩ := h.at_pt band b t q
    have test := rule pi.north (factor_sphere q)
    rw [← axeq] at pi test
    constructor
    · intro inside
      exact h.filled ok brow score (by rwa [height]) pi (test.mp inside)
    · intro near hx
      refine test.mpr (le_of_not_gt fun out => ?_)
      kettle [h.full brow score hx.1 pi (by rwa [height]) out.le, hx.2, gap]

end Harbor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Springs

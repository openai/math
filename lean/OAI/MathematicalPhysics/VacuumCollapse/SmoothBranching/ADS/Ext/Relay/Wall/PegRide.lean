module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Trench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address.Dial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Merlin.Merlin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.VBrace

/-!
# Through the trench

Near a pole where the two wall wedges traverse the thin polar
trench, ride one of the wall rays. Its sweep, even back to launch,
is nearly straight radial motion in scaled coordinates.
We give a quantitative statement, including derivative and secant
versions. Here we'll also prepare the chart transitions.

See especially `Voy`, `reach`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.Brace KArith
open Ultra ZoomCalc
open Set Course Merlin Pole
open ZoomCalc.Cart (size)

variable [Zoom]

namespace Ride

/-! ## Size parameters -/

structure Size (s p : K) : Prop where
  s_ok : s ∈ Ioc 0 1
  p_ok : p ∈ Ioc 0 1e-100

namespace Size
open Address
variable {s p : K} (r : Size s p) {x : V4 K}
include r

theorem pin : Brace.Initial 50 (K.sqrt p) := by
  have h := K.sqrt_pos.mpr r.p_ok.1
  refine ⟨h, (sq_le_sq₀ h.le (by positivity)).mp ?_⟩
  rw [K.sq_sqrt r.p_ok.1.le]
  karith [r.p_ok.2]

theorem width : p = K.sqrt p ^ 2 ∧ ep p = K.sqrt p * p :=
  ⟨(K.sq_sqrt r.p_ok.1.le).symm, rfl⟩

theorem ep_pos : 0 < ep p := by
  brace [r.width] r.pin

theorem measure (x : V4 K) : ratio p (level p x) = a x / sec p (y x) := by
  have id : 1 - (sec p (y x))⁻¹ ^ 2 = (p * a x / sec p (y x))^2 := by
    have h := sec_pos p (y x)
    field_simp
    rw [sec_a]
    karith
  rw [ratio, level_last, id, K.sqrt_sq
    (div_nonneg (mul_nonneg r.p_ok.1.le (show 0 ≤ a x from norm_nn _)) (sec_pos ..).le),
    mul_div_assoc, mul_div_cancel_left₀ _ r.p_ok.1.ne']

theorem flat (ha : a x ≤ 1) : sec p (y x) ∈ Icc 1 1.00000001 := by
  refine ⟨sec_ge .., le_of_sq_le_sq ?_ (by positivity)⟩
  rw [sec_a]
  brace [r.width, show 0 ≤ a x from norm_nn _, ha] r.pin

theorem sight (ha : a x ≤ 1) :
    |ratio p (level p x) - a x| ≤ 1e-7 := by
  rw [r.measure]
  have h : 0 ≤ a x := norm_nn _
  rw [div_eq_mul_inv, ← mul_sub_one]
  brace [ha, h, r.flat ha]

theorem span (hx : |x 1| ≤ 1) : |(level p x).2.2 - 0.116| ≤ 2 * ep p := by
  change |0.116 + ep p * x 1 - 0.116| ≤ _
  rw [add_sub_cancel_left]
  brace [r.width, hx] r.pin

end Size

/-! ## Sweep -/

/-- Data of one ready chart, with small numerical parameter,
physical spin width `s`, and some usable page. -/
structure Deck (s p : K) (c : Course K) (w : Copy) : Prop extends Size s p where
  atlas : ∃ d roof, FitChart p d w c ∧ Merlin.Atlas p d roof w c

namespace Deck
open scoped Pole.VBrace KArith.Vector
variable {s p : K} {c : Course K} {w : Copy}
variable (r : Deck s p c w)
include r

variable {z : Param K} {t : K}

theorem big (hz : z ∈ sheet p) : z ∈ band p := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> karith [hz.1.1, hz.1.2, hz.2, r.p_ok.1]

theorem exchange (hz : z ∈ sheet p) (ht : |t| ≤ 1e6 * ep p) : (z.1, t) ∈ sheet p :=
  ⟨hz.1, ht.trans (by brace [r.width] r.pin)⟩

theorem unit (hz : z ∈ sheet p) : (c z).2.1 ⬝ᵥ (c z).2.1 = 1 := by
  obtain ⟨_, _, ⟨_, _, _, q⟩, _⟩ := r.atlas
  exact q.unit _ (r.big hz)

theorem read (hz : z ∈ sheet p) : ∃ d H, Reading p d w c z (c z) H := by
  obtain ⟨_, _, _, q⟩ := r.atlas
  exact ⟨_, _, q.read hz⟩

theorem hol (hz : z ∈ sheet p) : HolAt c z := by
  obtain ⟨_, _, ⟨_, _, _, q⟩, _⟩ := r.atlas
  obtain ⟨_, m⟩ := q.temper
  exact (m z (r.big hz)).at_disc mem_disc_self

/-- Secant velocity through any portion of the polar pass.
Apply scalar MVT coordinatewise; in particular the radial
component is strictly positive. -/
private theorem forward [ArcTheory] [IntegrationTheory] [GenericTheory]
    (hz : z ∈ sheet p) (h : |z.2| ≤ 1e6 * ep p) (ht : |t| ≤ 1e6 * ep p)
    (hlt : z.2 < t) :
    ∃ v : State K, c (z.1, t) - c z = (t-z.2) • v ∧ size v ≤ 10 ∧
      v.2.2 ∈ Icc 0.000099 0.000101 := by
  have ne := (sub_pos.mpr hlt).ne'
  let v := (t-z.2)⁻¹ • (c (z.1, t) - c z)
  have span (u) (hu : u ∈ Icc z.2 t) : |u| ≤ 1e6 * ep p :=
    abs_le.mpr ⟨(abs_le.mp h).1.trans hu.1, hu.2.trans (abs_le.mp ht).2⟩
  have ss := fun u hu => r.exchange hz (span u hu)
  have lifts : LiftsOn (fun u => c (z.1, u)) (Icc z.2 t) := by
    obtain ⟨_, _, ⟨_, _, _, q⟩, _⟩ := r.atlas
    exact q.lifts.comp ((LiftsOn.const _).pair .id) (fun u hu => r.big (ss u hu))
  have hv (i) : ∃ u ∈ Icc z.2 t, Cart.coord v i = Cart.coord (c.speed (z.1, u)) i := by
    have dv (u) (hu : u ∈ Ioo z.2 t) :
        HasDifZ (fun u => c (z.1, u)) u 1 (c.speed (z.1, u)) :=
      ((HasDifZ.const _).pair .id).comp (r.hol (ss u (Ioo_subset_Icc_self hu)))
    obtain ⟨u, hu, e⟩ := mean_valueZ (f' := fun u => Cart.coord (c.speed (z.1, u)) i) hlt
      (lifts.coord.apply i)
      (fun u hu => ((dv u hu).linear Cart.coord.toLinearMap).apply i)
    refine ⟨u, Ioo_subset_Icc_self hu, ?_⟩
    dsimp only [v]
    rw [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    change _ - Cart.coord (c z) i = _ at e
    rw [e, mul_comm _ (t-z.2), inv_mul_cancel_left₀ ne]
  refine ⟨v, (smul_inv_smul₀ ne _).symm, Cart.size_le_iff.mpr ⟨by norm_num, fun i => ?_⟩, ?_⟩
  · obtain ⟨u, hu, e⟩ := hv i
    obtain ⟨_, _, j⟩ := r.read (ss u hu)
    rw [e]
    exact (Cart.abs_coord_le_size _ i).trans j.wing.speed
  · obtain ⟨u, hu, e⟩ := hv (.inr (.inr ()))
    obtain ⟨_, _, j⟩ := r.read (ss u hu)
    change v.2.2 = (c.speed _).2.2 at e
    rw [e]
    exact (j.turn (span u hu)).2

theorem stream [ArcTheory] [IntegrationTheory] [GenericTheory]
    (hz : z ∈ sheet p) (h : |z.2| ≤ 1e6 * ep p) (ht : |t| ≤ 1e6 * ep p) :
    ∃ v : State K, c (z.1, t) - c z = (t-z.2) • v ∧ size v ≤ 10 ∧
      v.2.2 ∈ Icc 0.000099 0.000101 := by
  rcases lt_trichotomy z.2 t with e|e|e
  · exact r.forward hz h ht e
  · obtain ⟨_, _, j⟩ := r.read hz
    exact ⟨_, by simp [← e], j.wing.speed, (j.turn h).2⟩
  · obtain ⟨v, hv, b⟩ := r.forward (r.exchange hz ht) ht h e
    exact ⟨v, by simpa only [neg_sub, ← neg_smul] using congrArg Neg.neg hv, b⟩

open Address

theorem radius (hz : z ∈ sheet p) : 3 + s*(c z).2.2 ∈ Icc 2 4 := by
  obtain ⟨_, _, j⟩ := r.read hz
  brace [j.radial, r.s_ok.1, r.s_ok.2]

theorem near (hz : z ∈ sheet p) : ∀ᶠ z' in nhdsZ z, Spherical (c z') := by
  obtain ⟨_, _, ⟨_, _, _, j⟩, _⟩ := r.atlas
  have pos : 0 < 0.001*p := by karith [r.p_ok.1]
  obtain ⟨d, h⟩ := exists_low pos.ne'
  refine ⟨d, fun z' m => j.unit z' ?_⟩
  change High d (z'-z) at m
  have a := (m.fst.apply 1).abs_lt h
  have b := m.snd.abs_lt h
  rw [abs_of_pos pos] at a b
  change |z'.1 1 - z.1 1| < _ at a
  change |z'.2 - z.2| < _ at b
  refine ⟨⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    karith [hz.1.1, hz.1.2, abs_le.mp hz.2, abs_lt.mp a, abs_lt.mp b,
      r.p_ok.1, r.p_ok.2]

variable {x : V4 K} {e : Bool}

/-! ## When the chart point lies in the trench -/

omit r in
theorem cart (m : c z = level p x) :
    c.place s e z = (cape p s e).cart gloss x := by
  rw [cape_cart, place, m]

theorem meet [AxK.Theory] (hz : z ∈ sheet p)
    (g : c.place s e z = (cape p s e).cart gloss x) (hx : |x 1| ≤ 1) :
    c z = level p x := by
  rw [← cape_level (e := e) r.s_ok _, ← g]
  · exact (Spherical.frame_cart (r.unit hz) r.s_ok.1.ne'
      (by karith [(r.radius hz).1]) e).symm
  · change 0 < 3 + s * (0.116 + ep p * x 1)
    brace [r.width, r.s_ok.1, r.s_ok.2, hx] r.pin

theorem velocity [ArcTheory] [AxK.Theory] (hz : z ∈ sheet p)
    (m : c z = level p x) (e) (u) :
    difZ ((cape p s e).cap gloss) (c.place s e z) (difZ (c.place s e) z u) =
      express p (y x) (difZ c z u) := by
  have hr : (cape p s e).r (x 1) ∈ Icc 2 4 := by
    have h := r.radius hz
    rw [m] at h
    exact h
  rw [Deck.cart m, dif_cap_through r.p_ok.1 r.s_ok hr, ← Deck.cart m,
    dif_frame_place (r.hol hz) r.s_ok.1.ne' (r.radius hz) (r.near hz)]

/-- Meeting the pass forces both time and aperture. -/
theorem fix (hz : z ∈ sheet p) (m : c z = level p x) (hx : |x 1| ≤ 1)
    (ha : a x ≤ 0.75) :
    |a x - z.1 1 / p| ≤ 2e-6 ∧ |z.2| ≤ 1e5 * ep p := by
  obtain ⟨_, _, j⟩ := r.read hz
  have q := r.sight (ha.trans (by norm_num))
  have s' := r.span hx
  rw [← m] at q s'
  have a' := j.alignment (by karith [abs_le.mp q, ha]) s'
  exact ⟨abs_le.mpr ⟨by karith [abs_le.mp q, abs_le.mp a'.aperture],
    by karith [abs_le.mp q, abs_le.mp a'.aperture]⟩, a'.time⟩

theorem line (hz : z ∈ sheet p) (m : c z = level p x) (ht : |z.2| ≤ 1e6 * ep p) :
    |x 1 - 0.0001*z.2/ep p| ≤ 1e-6 := by
  obtain ⟨_, _, j⟩ := r.read hz
  have f := (j.turn ht).1
  rw [m, level_R] at f
  rw [← mul_le_mul_iff_right₀ r.ep_pos, ← abs_of_pos r.ep_pos, ← abs_mul]
  simp only [abs_of_pos r.ep_pos, mul_sub, mul_div_cancel₀ _ r.ep_pos.ne']
  change |0.116 + ep p * x 1 - _ - _| ≤ _ at f
  rw [add_sub_cancel_left] at f
  exact f.trans (by karith [r.ep_pos])

/-! ## Sweep directions -/

/-- A vector going through the thin pass. -/
structure Swoop (p : K) (j : V4 K) : Prop where
  x : j 1 ∈ Icc (0.00001 / ep p) (0.001 / ep p)
  steep : size j ≤ 2*|j 1|
  yaw : size (y j) ≤ 1000 / p

/-- Differential of the change to trench coordinates.
Take here `q` the vertical direction cosine at the **target** point: with
this choice we have an exact secant formula too. -/
def beam (p : K) (x : V4 K) (q : K) (v : State K) : V4 K :=
  put v.1 (v.2.2 / ep p)
    ((q⁻¹ / p) • (Address.flat v.2.1 - (v.2.1 2*p) • y x))

open ZoomCalc.Cart hiding uIcc
open ZoomCalc.BigZ

variable {v : State K} {q : K}
variable [GenericTheory]

theorem swoop (ha : a x ≤ 0.75) (hq : 0.39 ≤ q)
    (hv : size v ≤ 11) (b : v.2.2 ∈ Icc 0.00009 0.00011) :
    Swoop p (beam p x q v) := by
  have b₁ := (size_fst_le _).trans hv
  have b₂ := (size_fst_le _).trans ((size_snd_le _).trans hv)
  constructor
  · change v.2.2 / ep p ∈ _
    brace [r.width, b] r.pin
  · vbrace expanding [beam, Address.flat] [r.width, ha, hq, b₁, b₂, b] r.pin
  · vbrace expanding [beam, Address.flat] [r.width, ha, hq, b₂] r.pin

theorem steep [ArcTheory] [AxK.Theory] (hz : z ∈ sheet p) (m : c z = level p x) (ha : a x ≤ 0.75)
    (ht : |z.2| ≤ 1e6 * ep p) (e) {h} (hh : size (h-(0, 1)) ≤ p^80) :
    Swoop p (difZ ((cape p s e).cap gloss) (c.place s e z) (difZ (c.place s e) z h)) := by
  obtain ⟨_, _, j⟩ := r.read hz
  let v := difZ c z h
  rw [r.velocity hz m, show express p (y x) v = beam p x ((c z).2.1 2) v by
    rw [m, level_last, beam, inv_inv]
    rfl]
  have d : size (v - c.speed z) ≤ p ^ 70 := by
    change size ((r.hol hz).difZLinear h - (r.hol hz).difZLinear (0, 1)) ≤ _
    rw [← map_sub]
    exact (j.dual _).upper.trans ((div_le_div_of_nonneg_right hh
      (pow_nonneg r.p_ok.1.le 6)).trans (by brace [r.width] r.pin))
  refine r.swoop ha j.vertical ?_ ?_
  · rw [← sub_add_cancel v (c.speed z)]
    exact (size_add_le ..).trans ((add_le_add d j.wing.speed).trans (by brace [r.width] r.pin))
  · have g := (size_snd_le _).trans ((size_snd_le _).trans d)
    rw [size_k] at g
    change |v.2.2 - (c.speed z).2.2| ≤ _ at g
    change v.2.2 ∈ _
    have b := (j.turn ht).2
    brace [r.width, b, g] r.pin

omit r [GenericTheory] in
theorem balance (p : K) (x : V4 K) : Address.flat (level p x).2.1 =
    ((level p x).2.1 2 * p) • y x := by
  rw [level_flat, level_last, smul_smul]

variable {x' : V4 K}

omit [GenericTheory] in
theorem secant {d : K} (h : level p x' - level p x = d • v) :
    x' - x = d • beam p x ((level p x').2.1 2) v := by
  refine ext4' (congrArg Prod.fst h) ?_ ?_
  · have b : 0.116 + ep p * x' 1 - (0.116 + ep p * x 1) = d * v.2.2 :=
      congrArg (fun x => x.2.2) h
    change x' 1 - x 1 = d * (v.2.2 / ep p)
    rw [← mul_div_assoc, eq_div_iff r.ep_pos.ne']
    karith [b]
  have b : (level p x').2.1 - (level p x).2.1 = d • v.2.1 :=
    congrArg (fun x => x.2.1) h
  have f := congrArg Address.flat b
  rw [flat_sub, balance, balance, flat_smul] at f
  have e : (level p x').2.1 2 - (level p x).2.1 2 = d * v.2.1 2 := congrFun b 2
  rw [y_sub, y_smul, beam, y_put]

  have nz : (level p x').2.1 2 ≠ 0 := by
    rw [level_last]; exact inv_ne_zero (sec_pos ..).ne'
  rw [div_eq_mul_inv, ← mul_inv, smul_comm d]
  apply (eq_inv_smul_iff₀ (mul_ne_zero nz r.p_ok.1.ne')).mpr
  rw [smul_sub d, ← f, smul_smul, ← mul_assoc d, ← e]
  kmodule K

/-- Result along a sweep. Sharp sign and radial domination.
The duration `d` can be signed as well. -/
structure Cruise (p : K) (x x' : V4 K) (d : K) : Prop where
  sign : (d ≤ 0 → x' 1 ≤ x 1) ∧ (0 ≤ d → x 1 ≤ x' 1)
  steep : size (x'-x) ≤ 2 * |x' 1 - x 1|
  fast : |d| ≤ size (x'-x)
  slow : size (x'-x) ≤ |d| / ep p
  angle : |a x' - a x| ≤ 1e-6

theorem cruise {d : K} (hd : |d| ≤ 2e6 * ep p)
    {j} (b : Swoop p j) (h : x' - x = d • j) :
    Cruise p x x' d := by
  have e : x' 1 - x 1 = d * j 1 := congrFun h 1
  have hj : 1 ≤ j 1 := by brace [r.width, b.x] r.pin
  have a1 := hj.trans (le_abs_self _)
  constructor
  · have i : 0 ≤ j 1 := zero_le_one.trans hj
    exact ⟨fun l => by karith [e, l*i], fun l => by karith [e, l*i]⟩
  · rw [h, size_smul, e, abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left b.steep (abs_nonneg _)
  · rw [h, size_smul]
    exact le_mul_of_one_le_right (abs_nonneg _) (a1.trans (abs_apply_le_size _ _))
  · rw [h, size_smul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (b.steep.trans (by brace [r.width, b.x] r.pin)) (abs_nonneg _)

  · have small : size (y x' - y x) ≤ 1e-15 := by
      rw [← y_sub, h, y_smul, size_smul]
      brace [r.width, hd, b.yaw, size_nonneg (y j)] r.pin
    have u : |a x' - a x| ^ 2 ≤ gloss.norm (y x' - y x) ^ 2 := by
      rw [sq_abs, sub_sq, a, a, norm_sq, norm_sq, norm_sq, sub_dotProduct,
        dotProduct_sub, dotProduct_sub, dotProduct_comm (y x) (y x')]
      karith [abs_le.mp (dot_bound (y x') (y x))]
    exact (le_of_sq_le_sq u (norm_nn _)).trans (by vbrace [small])

variable [ArcTheory] [IntegrationTheory]

/-- Secant bounds in trench coordinates, from the state-space
MVT and the change of coordinates. -/
theorem joint (hz : z ∈ sheet p) (m : c z = level p x) (ha : a x ≤ 0.75)
    (h : |z.2| ≤ 1e6 * ep p) (ht : |t| ≤ 1e6 * ep p)
    (m' : c (z.1, t) = level p x') : Cruise p x x' (t - z.2) := by
  obtain ⟨v, e, hv, b⟩ := r.stream hz h ht
  obtain ⟨_, _, j⟩ := r.read (r.exchange hz ht)
  have q := j.vertical
  rw [m, m'] at e
  rw [m'] at q
  refine r.cruise (by brace [r.width, h, ht] r.pin) ?_ (r.secant e)
  exact r.swoop ha q (by karith [hv]) (by brace [b])

theorem away (hz : z ∈ sheet p) (m : c z = level p x) (ha : a x ≤ 0.75)
    (h : |z.2| ≤ 1e6 * ep p) (ht : |t| ≤ 1e6 * ep p) :
    ∃ x', c (z.1, t) = level p x' ∧ Cruise p x x' (t - z.2) := by
  obtain ⟨_, _, j⟩ := r.read (r.exchange hz ht)
  have e := (level_dock r.p_ok.1 (r.unit (r.exchange hz ht))
    (by karith [j.vertical])).symm
  exact ⟨_, e, r.joint hz m ha h ht e⟩

/-! ## Sweep back to launch -/

omit [GenericTheory] [ArcTheory] [IntegrationTheory] in
theorem start (u) : |hoist p w u| ≤ 6600 * ep p := by
  have f (x : K) : Ops.rise x ∈ Icc 0 1 :=
    ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩
  have i : |(w.sign : K)| = 1 := by cases w <;> simp [Copy.sign]
  unfold hoist
  change |w.sign * 6600 * ep p * _| ≤ _
  brace [r.width, f (10 * (u/p-0.75)), f (50 * (0.38-u/p)), i] r.pin

theorem aboard (hz : z ∈ sheet p) (m : c z = level p x)
    (hx : |x 1| ≤ 1) (ha : a x ≤ 0.75)
    (ht : t ∈ uIcc z.2 (hoist p w (z.1 1))) :
    (z.1, t) ∈ sheet p ∧ ∃ x', c (z.1, t) = level p x' ∧
      Cruise p x x' (t-z.2) ∧ |x' 1| ≤ max |x 1| 0.67 := by
  have ht₀ := (r.fix hz m hx ha).2
  have i := r.start (z.1 1)
  have bound : |t| ≤ 1e6 * ep p := by
    rcases mem_uIcc.mp ht with h|h <;> brace [r.width, i, ht₀, h] r.pin
  have sheet := r.exchange hz bound
  obtain ⟨x', m', g⟩ := r.away hz m ha
    (ht₀.trans (by karith [r.ep_pos])) bound
  have l := r.line sheet m' bound
  change |x' 1 - 0.0001*t/ep p| ≤ _ at l

  refine ⟨sheet, x', m', g, abs_le.mpr ?_⟩
  rcases mem_uIcc.mp ht with h|h
  · refine ⟨(neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans
      (g.sign.2 (sub_nonneg.mpr h.1))), le_trans ?_ (le_max_right ..)⟩
    brace [r.width, i, ht₀, h, l] r.pin
  · refine ⟨(neg_le_neg (le_max_right ..)).trans ?_, (g.sign.1
      (sub_nonpos.mpr h.2)).trans ((le_abs_self _).trans (le_max_left ..))⟩
    brace [r.width, i, ht₀, h, l] r.pin

/-- Here the launch surface is hoisted to one side. -/
theorem lane (hz : z ∈ sheet p) (m : c z = level p x)
    (hx : |x 1| ≤ 0.53) (ha : a x ≤ 0.29)
    (ht : t ∈ uIcc z.2 (hoist p w (z.1 1))) :
    (z.1, t) ∈ sheet p ∧ ∃ x', c (z.1, t) = level p x' ∧
      Cruise p x x' (t-z.2) ∧ |x' 1| ≤ 0.67 ∧ w.sign * x' 1 ≤ w.sign * x 1 := by
  have hx' : |x 1| ≤ 1 := hx.trans (by norm_num)
  have ha' : a x ≤ 0.75 := ha.trans (by norm_num)
  obtain ⟨sheet, x', m', g, b⟩ := r.aboard hz m hx' ha' ht
  refine ⟨sheet, x', m', g, b.trans (max_le (hx.trans (by norm_num)) le_rfl), ?_⟩
  obtain ⟨a', b'⟩ := r.fix hz m hx' ha'
  have l := r.line hz m (b'.trans (by karith [r.ep_pos]))
  have q : |0.0001*z.2/ep p| ≤ 0.54 := by brace [hx, l]
  rw [_root_.abs_div, abs_of_pos r.ep_pos, div_le_iff₀ r.ep_pos] at q
  have f : Ops.rise (10*(z.1 1/p-0.75)) = 0 :=
    K.smoothTransition.zero_of_nonpos (by karith [abs_le.mp a', ha])
  have e : Ops.rise (50*(0.38-z.1 1/p)) = 1 :=
    K.smoothTransition.one_of_one_le (by karith [abs_le.mp a', ha])
  rw [hoist, f, e] at ht
  change t ∈ uIcc _ (w.sign * 6600 * ep p * _) at ht
  rcases show (w.sign : K) = 1 ∨ w.sign = (-1 : K) from by cases w <;> simp [Copy.sign]
    with i|i <;> rw [i] at ht ⊢
  · rw [uIcc_of_ge (by karith [abs_le.mp q, r.ep_pos])] at ht
    simpa only [one_mul] using g.sign.1 (sub_nonpos.mpr ht.2)
  · rw [uIcc_of_le (by karith [abs_le.mp q, r.ep_pos])] at ht
    karith [g.sign.2 (sub_nonneg.mpr ht.1)]

end Deck
end Ride

/-- A wall ray through trench point `x`, with control of its prefix
and nearby directions in trench coordinates. -/
structure Voy (s p : K) (c : Course K) (w : Copy) (e : Bool)
    (z : Param K) (x : V4 K) : Prop where
  pitch : |a x - z.1 1 / p| ≤ 2e-6
  time : |z.2| ≤ 1e5 * ep p
  turn : |x 1 - 0.0001*z.2 / ep p| ≤ 1e-6
  follows {t} : t ∈ uIcc z.2 (hoist p w (z.1 1)) → (z.1, t) ∈ sheet p ∧
    ∃ y, c.place s e (z.1, t) = Bay.cart ⟨s, p, K.sqrt p, e⟩ gloss y ∧
      |y 1| ≤ max |x 1| 0.67 ∧ |a y - a x| ≤ 1e-6
  steep {h} : size (h-(0, 1)) ≤ p^80 →
    let j := difZ (Bay.cap ⟨s, p, K.sqrt p, e⟩ gloss) (c.place s e z) (difZ (c.place s e) z h)
    size j ≤ 2*|j 1| ∧ j 1 ∈ Icc (0.00001 / ep p) (0.001 / ep p)

theorem reach [ArcTheory] [GenericTheory] [IntegrationTheory] [AxK.Theory]
    {s p : K} {w : Copy} {d : K} {c : Course K} {roof : K → K} {e : Bool} {z : Param K} {x : V4 K}
    (hs : s ∈ Ioc 0 1) (hp : p ∈ Ioc 0 1e-100)
    (chart : FitChart p d w c) (atlas : Merlin.Atlas p d roof w c)
    (hz : z ∈ sheet p) (hx : |x 1| ≤ 1) (ha : a x ≤ 0.75)
    (q : c.place s e z = Bay.cart ⟨s, p, K.sqrt p, e⟩ gloss x) : Voy s p c w e z x := by
  have r : Ride.Deck s p c w := ⟨⟨hs, hp⟩, _, _, chart, atlas⟩
  have m := r.meet hz q hx
  obtain ⟨a, b⟩ := r.fix hz m hx ha
  have h : |z.2| ≤ 1e6 * ep p := b.trans (by karith [r.ep_pos])
  refine ⟨a, b, r.line hz m h, fun {t} ht => ?_, fun {_} hh => ?_⟩
  · obtain ⟨sh, y, k, g, l⟩ := r.aboard hz m hx ha ht
    exact ⟨sh, y, Ride.Deck.cart k, l, g.angle⟩
  · have i := r.steep hz m ha h e hh
    exact ⟨i.steep, i.x⟩

open Address

/-- Coordinate bounds at quay and a little beyond. In particular
the physical vertical coordinate is separated from zero;
sine of the polar angle, in scaled units, matches the norm of
the transverse coordinate to good accuracy. -/
theorem quay_info [AxK.Theory] {h : Hall K} (hs : h.s ∈ Ioc 0 1)
    {p : K} (hp : p ∈ Ioc 0 1e-100) (b : Bool)
    {x : V4 K} (hx : |x 1| ≤ 1) (ha : a x ≤ 1) :
    let X := (cape p h.s b).cart gloss x
    h.R X = 0.116 + ep p * x 1 ∧
    |K.sqrt (1-((Hall.radius X)⁻¹ * X 3)^2)/p - a x| ≤ 1e-7 ∧
    2.1 ≤ bitSign b * X 3 := by
  intro X
  have r : Ride.Size h.s p := ⟨hs, hp⟩
  let R := 3 + h.s * (level p x).2.2
  have lo : 3 ≤ R := by
    dsimp [R]
    brace [r.span hx, hs.1, r.width] r.pin
  have rad : Hall.radius X = R := by
    dsimp only [X]
    rw [cape_cart]
    exact (level_spherical ..).srad_cart (le_trans (by norm_num) lo) _
  have v : X 3 = bitSign b * (R / sec p (y x)) := by
    cases b <;> simp only [bitSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] <;> rfl

  have bit : (bitSign b : K)^2 = 1 := by cases b <;> norm_num [bitSign]
  have nz : R ≠ 0 := by karith [lo]
  rw [Hall.R, rad, v]
  refine ⟨?_, ?_, ?_⟩
  · unfold R
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hs.1.ne']
    rfl
  · rw [mul_left_comm, div_eq_mul_inv R _, inv_mul_cancel_left₀ nz, mul_pow, bit, one_mul,
      ← level_last]
    exact r.sight ha
  · rw [← mul_assoc, ← sq, bit, one_mul]
    brace [lo, r.flat ha]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

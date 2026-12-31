module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorLight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorSlope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Rotation coordinates

Formulas in `Wheel`. These are regular coordinates also through
inclination one (equatorial orbit), linearizing the Hamiltonian
flow of total angular momentum and longitude rotation. In
particular the former has period 2π up to longitude deck shift.

We also give a contact form identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc
open scoped FastAdd

variable [Zoom]

namespace TS

/-- Disk constraint for (u,v). -/
structure Disk (x y : K) : Prop where
  pos : 0 < 1-x^2-y^2
  low : Low 0 (1-x^2-y^2)

/-- Inclination. -/
def cap (x y : K) : K := K.sqrt (1-x^2-y^2)

/-- Cos latitude. -/
def rim (x : K) : K := K.sqrt (1-x^2)

variable {x y : K} {z : TS K}

theorem Crown.disk (h : z.Crown) : Disk z.u z.v := by
  have e : 1 - z.u^2 - z.v^2 = z.c^2 := by karith [h.circle]
  refine ⟨e.symm ▸ pow_pos h.c_pos _, ?_⟩
  simpa only [e, mul_zero] using (h.c_exact.pow 2).low

theorem Crown.cap_eq (h : z.Crown) : cap z.u z.v = z.c := by
  rw [cap, show 1 - z.u^2 - z.v^2 = z.c^2 by karith [h.circle],
    K.sqrt_sq h.c_pos.le]

theorem Crown.rim_eq (h : z.Crown) : rim z.u = K.cos (z.2.1 2) := by
  rw [rim, u, ← K.sin_sq_add_cos_sq (z.2.1 2), add_sub_cancel_left,
    K.sqrt_sq h.cos_pos.le]

theorem dial_eq (t l x y p r q : K) :
    dial t l x y p r q =
      of t (l + twist (cap x y) x y) r (K.arctan (x / rim x))
        p q (-p * y / (cap x y * rim x)) :=
  rfl

/-- Reconstruction. -/
theorem Crown.dial_eq (h : z.Crown) :
    dial z.1 z.L z.u z.v (z.2.2 0) (z.2.1 1) (z.2.2 1) = z := by
  rw [TS.dial_eq, h.cap_eq, h.rim_eq, L, sub_add_cancel,
    show K.arctan (z.u / _) = _ from K.arctan_tan h.lat]
  have v : -z.2.2 0 * z.v / (z.c * K.cos (z.2.1 2)) = z.2.2 2 := by
    rw [← h.c_mul, div_eq_iff (mul_pos h.c_pos h.cos_pos).ne']
    karith [h.v_mul * z.c]
  rw [v, of_eta]

namespace Disk
variable (h : Disk x y)
include h

theorem rim_sq_pos : 0 < 1-x^2 := by karith [h.pos, sq_nonneg y]

theorem rim_sq : rim x ^ 2 = 1-x^2 := K.sq_sqrt h.rim_sq_pos.le

theorem cap_sq : cap x y ^ 2 = 1-x^2-y^2 := K.sq_sqrt h.pos.le

theorem rim_pos : 0 < rim x := K.sqrt_pos.mpr h.rim_sq_pos

theorem cap_pos : 0 < cap x y := K.sqrt_pos.mpr h.pos

theorem larger {u : K} (g : 1-x^2-y^2 ≤ u) : Low 0 u :=
  fun bad => h.low (bad.of_abs_le (by rw [abs_of_pos h.pos]; exact g.trans (le_abs_self _)))

theorem rim_sq_low : Low 0 (1-x^2) :=
  h.larger (sub_le_self _ (sq_nonneg _))

theorem rim_low : Low 0 (rim x) := by
  simpa only [rim, zero_div] using h.rim_sq_low.sqrt h.rim_sq_pos.le

theorem cap_low : Low 0 (cap x y) := by
  simpa only [cap, zero_div] using h.low.sqrt h.pos.le

theorem twist_low : Low 0 (1+cap x y-x^2) :=
  h.larger (by karith [sq_nonneg y, h.cap_pos])

omit h in
private theorem price {u : K} (k : u^2 ≤ 1) : Price 0 u :=
  Price.one.of_abs_le ((sq_le_sq.mp (by rw [one_pow]; exact k)))

theorem price_x : Price 0 x := price (by karith [h.rim_sq_pos])

theorem price_y : Price 0 y := price (by karith [h.pos, sq_nonneg x])

theorem cos : K.cos (K.arctan (x/rim x)) = rim x := by
  have e : 1+(x/rim x)^2 = (rim x)⁻¹^2 := by
    rw [div_pow, inv_pow, ← one_div, ← eq_sub_iff_add_eq,
      ← sub_div, ← h.rim_sq, div_self (pow_pos h.rim_pos _).ne']
  rw [K.cos_arctan, e, K.sqrt_sq (inv_pos.mpr h.rim_pos).le,
    one_div, inv_inv]

theorem sin : K.sin (K.arctan (x/rim x)) = x := by
  rw [K.sin_arctan', h.cos, div_mul_cancel₀ _ h.rim_pos.ne']

end Disk

structure Aimed (z : TS K) (l x y : K) : Prop where
  crown : z.Crown
  L : z.L = l
  u : z.u = x
  v : z.v = y

theorem Aimed.c {l : K} (h : Aimed z l x y) : z.c = cap x y := by
  rw [← h.u, ← h.v, h.crown.cap_eq]

theorem Disk.dial {p : K} (h : Disk x y) (hp : p < 0)
    (unit : ExactPrice 0 p) (t l r q : K) :
    (dial t l x y p r q).Aimed l x y := by
  let z := TS.dial t l x y p r q
  let d := cap x y
  let e := rim x
  change z.Aimed l x y
  have dp : 0 < d := h.cap_pos
  have ep : 0 < e := h.rim_pos
  have w : K.cos (z.2.1 2) = e := h.cos
  have a : e^2 = d^2 + y^2 := by
    rw [show d^2 = _ from h.cap_sq, sub_add_cancel]
    exact h.rim_sq
  have i : d * z.I = -p := by
    rw [← sq_eq_sq₀ (mul_nonneg dp.le z.I_nonneg) (neg_nonneg.mpr hp.le),
      mul_pow, I_sq, w, neg_sq]
    change d^2 * ((p/e)^2 + (-p*y/(d*e))^2) = p^2
    rw [show p/e = d*p/(d*e) from (mul_div_mul_left _ _ dp.ne').symm,
      div_pow, div_pow, ← add_div, mul_pow d e,
      ← mul_div_assoc, mul_div_mul_left _ _ (pow_pos dp _).ne',
      div_eq_iff (pow_pos ep _).ne']
    karith [a * p^2]
  have n : z.I ≠ 0 := fun eq => by
    rw [eq, mul_zero] at i
    exact (neg_pos.mpr hp).ne i
  have c : z.c = d := (div_eq_iff n).mpr i.symm
  have u : z.u = x := h.sin
  have v : z.v = y := by
    rw [TS.v, w, div_eq_iff n]
    change e * (-p*y/(d*e)) = _
    rw [← mul_div_assoc, div_eq_iff (mul_pos dp ep).ne']
    karith [i * (e*y)]
  refine ⟨⟨K.abs_arctan_lt _, hp, unit, by rw [c]; exact h.cap_low⟩, ?_, u, v⟩
  rw [TS.L, c, u, v]
  exact add_sub_cancel_right _ _

def rx (x y j : K) : K := x*K.cos j + y*K.sin j
def ry (x y j : K) : K := y*K.cos j - x*K.sin j

private theorem turn (x y j : K) :
    1 - rx x y j ^ 2 - ry x y j ^ 2 = 1 - x^2 - y^2 := by
  rw [rx, ry]
  karith [K.sin_sq_add_cos_sq j * (x^2+y^2)]

theorem Disk.turn (h : Disk x y) (j : K) : Disk (rx x y j) (ry x y j) :=
  ⟨by rw [TS.turn]; exact h.pos, by rw [TS.turn]; exact h.low⟩

namespace Crown

variable (h : z.Crown) (j k : K)
include h

theorem aim_rotor :
    (z.rotor j k).Aimed (z.L-j+k) (rx z.u z.v j) (ry z.u z.v j) :=
  (h.disk.turn j).dial h.west h.unit _ _ _ _

theorem crown_rotor : (z.rotor j k).Crown :=
  (h.aim_rotor j k).crown

theorem c_rotor : (z.rotor j k).c = z.c := by
  rw [(h.aim_rotor j k).c, cap, TS.turn]
  exact h.cap_eq

theorem I_rotor : (z.rotor j k).I = z.I := by
  have a := (h.crown_rotor j k).c_mul
  rw [h.c_rotor j k] at a
  exact mul_left_cancel₀ h.c_pos.ne' (a.trans h.c_mul.symm)

theorem rotor_zero : z.rotor 0 0 = z := by
  simp only [rotor, sub_zero, add_zero, K.cos_zero, K.sin_zero,
    mul_one, mul_zero, h.dial_eq]

theorem rotor_add (a b : K) :
    (z.rotor j k).rotor a b = z.rotor (j+a) (k+b) := by
  have f := h.aim_rotor j k
  have w (x y : K) :
      rx x y j * K.cos a + ry x y j * K.sin a = x*K.cos (j+a) + y*K.sin (j+a) ∧
      ry x y j * K.cos a - rx x y j * K.sin a = y*K.cos (j+a) - x*K.sin (j+a) := by
    rw [rx, ry, K.cos_add, K.sin_add]; constructor <;> karith
  rw [rotor, f.L, f.u, f.v, (w ..).1, (w ..).2,
    show z.L-j+k-a+b = z.L-(j+a)+(k+b) by karith]
  rfl

end Crown

namespace Drift

variable {d : TS K} (h : d.Drift)
include h

theorem dial_add (t l x y p r q : K) :
    dial (t+d.1) (l+d.2.1 0) x y p r q = dial t l x y p r q + d := by
  refine Prod.ext rfl (Prod.ext (funext (three ?_ (h.add_r _).symm (h.add_y _).symm))
    (h.add_p _).symm)
  exact add_right_comm _ _ _

theorem L_add (z : TS K) : L (z+d) = z.L + d.2.1 0 := by
  rw [L, L, h.c_add, u, v, h.add_y, h.add_p, h.I_add]
  exact add_sub_right_comm ..

theorem rotor_add (z : TS K) (j k : K) :
    rotor (z+d) j k = z.rotor j k + d := by
  rw [rotor, h.L_add, u, v, h.add_y, h.add_p, h.I_add, h.add_r,
    add_sub_right_comm, add_right_comm, Prod.fst_add, h.dial_add]
  rfl

end Drift

theorem dial_lon (t l x y p r q d : K) :
    dial t (l+d) x y p r q = dial t l x y p r q + slide 0 d := by
  simpa only [show (slide 0 d).1 = 0 from rfl, add_zero,
    show (slide 0 d).2.1 0 = d from rfl] using
    (slide_drift 0 d).dial_add t l x y p r q

theorem rotor_lon (z : TS K) (j k d : K) :
    z.rotor j (k+d) = z.rotor j k + slide 0 d := by
  rw [rotor, ← add_assoc, dial_lon]
  rfl

theorem rotor_period (z : TS K) (j k : K) {n : K} (hn : IntK n) :
    z.rotor (j+n*(2*K.pi)) k = z.rotor j k + slide 0 (-(n*(2*K.pi))) := by
  rw [rotor, K.cos_add_int_mul_two_pi _ hn, K.sin_add_int_mul_two_pi _ hn,
    ← sub_sub, sub_eq_add_neg _ (n*_),
    add_right_comm, dial_lon]
  rfl

theorem dial_foot (t l x y p r q : K) :
    (dial t l x y p r q).foot = dial t l x y p 3 0 :=
  rfl

theorem rotor_foot (z : TS K) (j k : K) :
    (z.rotor j k).foot = z.foot.rotor j k :=
  rfl

end TS

namespace Tor
open TS

variable [ArcTheory] [ElemTheory] {A A' : Type} [Reps A A'] {P : Pad A} {s : ℝ}

theorem Light.arctan {f : A → K} (h : Light P s f) (hs : 0 ≤ s) :
    Star P s (fun a => K.arctan (f a)) :=
  h.evaluate (k := K.arctan) hs (Set.mapsTo_univ ..)
    (.mesh (.arctan .id) (fun _ _ => Price.arctan _) (fun _ _ => hol_arctan _))
    Mesh.cozy_disc_univ

variable {x y p t l r q : A → K}

/-- Joint regularity in the two disk coordinates. -/
structure Beam (P : Pad A) (s : ℝ) (x y : A → K) : Prop where
  disk {a} : a ∈ P.s → Disk (x a) (y a)
  nn : 0 ≤ s
  x : Star P s x
  y : Star P s y

namespace Beam

omit [ArcTheory] [ElemTheory] in
theorem light (d : ∀ a ∈ P.s, Disk (x a) (y a))
    (hs : 0 ≤ s) (a : Light P s x) (b : Light P s y) : Beam P s x y :=
  ⟨d _, hs, a.star (fun u k => (d u k).price_x), b.star fun u k => (d u k).price_y⟩

variable (h : Beam P s x y)
include h

theorem cap : Star P s (fun a => cap (x a) (y a)) :=
  ((Star.one.sub (h.x.pow 2)).sub (h.y.pow 2)).sqrt h.nn
    fun _ k => (h.disk k).low

theorem rim : Star P s (fun a => rim (x a)) :=
  (Star.one.sub (h.x.pow 2)).sqrt h.nn fun _ k => (h.disk k).rim_sq_low

theorem twist : Star P s (fun a => twist (TS.cap (x a) (y a)) (x a) (y a)) :=
  ((h.x.mul h.y).div ((Star.one.add h.cap).sub (h.x.pow 2)) h.nn
    (fun _ k => (h.disk k).twist_low)).arctan h.nn

theorem latitude : Star P s (fun a => K.arctan (x a / TS.rim (x a))) :=
  (h.x.div h.rim h.nn (fun _ k => (h.disk k).rim_low)).arctan h.nn

theorem py (hp : Star P s p) :
    Star P s (fun a => -p a * y a / (TS.cap (x a) (y a) * TS.rim (x a))) :=
  (hp.neg.mul h.y).div (h.cap.mul h.rim) h.nn fun _ k => by
    simpa only [zero_add] using (h.disk k).cap_low.mul (h.disk k).rim_low

theorem dial (ht : Light P s t) (hl : Light P s l) (hp : Star P s p)
    (hr : Light P s r) (hq : Light P s q) :
    Light P s (fun a => dial (t a) (l a) (x a) (y a) (p a) (r a) (q a)) :=
  ht.pair (((hl.add h.twist.toLight).vector hr h.latitude.toLight).pair
    (hp.toLight.vector hq (h.py hp).toLight))

theorem turn {j : A → K} (hj : Light P s j) :
    Beam P s (fun a => rx (x a) (y a) (j a)) (fun a => ry (x a) (y a) (j a)) :=
  let c := hj.cos h.nn
  let d := hj.sin h.nn
  ⟨fun k => (h.disk k).turn _, h.nn,
    (h.x.mul c).add (h.y.mul d), (h.y.mul c).sub (h.x.mul d)⟩

end Beam

variable {z : A → TS K}

theorem Sky.beam (h : Sky P s z) :
    Beam P s (fun a => (z a).u) (fun a => (z a).v) :=
  ⟨fun k => (h.crown k).disk, h.nn, h.u, h.v⟩

section
variable {B B' : Type} [Reps B B'] [Prices B] [Arcs B] [Sub B]
variable {f g : A → B}

omit [ArcTheory] [ElemTheory] in
theorem Light.congr (h : Light P s f) (e : Set.EqOn f g P.s) : Light P s g :=
  ⟨h.lift.congr e, fun k => (h.arc k).congr fun _ ht => e (k.maps ht),
    fun k _ ht => by rw [← e (k.maps ht), ← e k.zero]; exact h.change k ht⟩

omit [ArcTheory] [ElemTheory] in
theorem Star.congr (h : Star P s f) (e : Set.EqOn f g P.s) : Star P s g :=
  ⟨h.toLight.congr e, fun k => (e k) ▸ h.price k⟩

end

theorem Sky.twist (h : Sky P s z) :
    Star P s (fun a => twist (z a).c (z a).u (z a).v) :=
  h.beam.twist.congr fun _ k => by dsimp only; rw [(h.crown k).cap_eq]

theorem Light.L (h : Light P s z) (k : Sky P s z) :
    Light P s (fun a => (z a).L) :=
  (h.snd.fst.apply 0).sub k.twist.toLight

theorem Light.rotor (h : Light P s z) (c : Sky P s z)
    {j k : A → K} (a : Light P s j) (b : Light P s k) :
    Light P s (fun u => (z u).rotor (j u) (k u)) :=
  (c.beam.turn a).dial h.fst (((h.L c).sub a).add b) c.pp
    (h.snd.fst.apply 1) (h.snd.snd.apply 1)

end Tor

theorem Tor.Light.holAt {A A' B B' : Type} [Reps A A'] [Prices A] [Arcs A] [Sub A]
    [Reps B B'] [Prices B] [Arcs B] [Sub B] {s : ℝ} {M : Mesh A} {f : A → B} {x : A}
    (h : Light M.pad s f) (m : M.Cozy) (k : x ∈ M.s) : HolAt f x :=
  ⟨_, fun _ a b => h.arc (m.path k a (fun _ t => m.disc k (b t)))⟩

/-- Derivative uniqueness for locally agreeing functions. -/
theorem same_slope {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {x v : X} {f g : X → K} {a b : K}
    (h : HasDifZ f x v a) (k : HasDifZ g x v b)
    (e : Filter.EventuallyEq (nhdsZ x) f g) : a = b :=
  (h.congr e).uniq k

theorem slope_sq {X : Type} [Add X] [SMul K X] {x v : X} {f : X → K} {a : K}
    (h : HasDifZ f x v a) : HasDifZ (fun y => f y ^ 2) x v (2 * f x * a) := by
  simp only [sq]
  exact (h.mul h).congr_value (by karith)

namespace TS
open Tor Filter

theorem Crown.eventually {z : TS K} (h : z.Crown) :
    ∀ᶠ y in nhdsZ z, y.Crown :=
  eventually_nhdsZ_iff.mpr ⟨1, fun _ k => h.near (k.high zero_lt_one)⟩

variable [ArcTheory] [ElemTheory]

namespace Crown
variable {z : TS K} (h : z.Crown)
include h

theorem holAt_u : HolAt u z :=
  sky_daylight.u.toLight.holAt cozy_daylight h

theorem holAt_v : HolAt v z :=
  sky_daylight.v.toLight.holAt cozy_daylight h

theorem holAt_L : HolAt L z :=
  (Light.id.L sky_daylight).holAt cozy_daylight h

variable (w : TS K)

set_option quotPrecheck false in
local notation "C" => K.cos (z.2.1 2)
local notation "X" => z.u
local notation "Y" => z.v
local notation "A" => z.c
local notation "J" => z.I
set_option quotPrecheck false in
local notation "p" => z.2.2 0
set_option quotPrecheck false in
local notation "q" => z.2.2 2
local notation:max "D" f:max => difZ f z w

omit h [ArcTheory] in
theorem du : D u = C * w.2.1 2 :=
  ((HasDifZ.id (x := z) (v := w)).snd.fst.apply 2).sin.difZ

theorem d_circle :
    X * D u + Y * D v + A * D c = 0 := by
  have e := same_slope
    (((slope_sq (h.holAt_u.hasDifZ w)).add (slope_sq (h.holAt_v.hasDifZ w))).add
      (slope_sq (h.holAt_c.hasDifZ w)))
    (HasDifZ.const 1)
    (h.eventually.mono fun _ a => a.circle)
  karith [e]

omit h [ArcTheory] [ElemTheory] in
private theorem slope_mul {f g : TS K → K} {a b : K}
    (hf : HasDifZ f z w a) (hg : HasDifZ g z w b) :
    HasDifZ (fun y => f y * g y) z w (a * g z + f z * b) :=
  hf.mul hg

omit h [ArcTheory] [ElemTheory] in
private theorem west_slope :
    HasDifZ (fun y : TS K => -y.2.2 0) z w (-w.2.2 0) :=
  ((HasDifZ.id (x:=z) (v:=w)).snd.snd.apply 0).neg

theorem d_c_mul : D c * J + A * D I = -w.2.2 0 :=
  same_slope (slope_mul w (h.holAt_c.hasDifZ w) (h.holAt_I.hasDifZ w))
    (west_slope w) (h.eventually.mono fun _ a => a.c_mul)

omit h [ArcTheory] in
private theorem dc :
    HasDifZ (fun y : TS K => K.cos (y.2.1 2)) z w (-X * w.2.1 2) :=
  ((HasDifZ.id (x := z) (v := w)).snd.fst.apply 2).cos

omit h [ArcTheory] in
private theorem dcq :
    HasDifZ (fun y : TS K => K.cos (y.2.1 2)*y.2.2 2) z w
      ((-X * w.2.1 2)*q+C*w.2.2 2) :=
  slope_mul w (dc w) ((HasDifZ.id (x := z) (v := w)).snd.snd.apply 2)

theorem d_v_mul :
    D v * J + Y * D I = (-X * w.2.1 2) * q + C * w.2.2 2 := by
  exact same_slope (slope_mul w (h.holAt_v.hasDifZ w) (h.holAt_I.hasDifZ w))
    (dcq w)
    (h.eventually.mono fun _ a => a.v_mul)

theorem dI :
    C^2 * D I = -A * w.2.2 0 + Y * C * w.2.2 2 +
      X * (J*C - Y*q) * w.2.1 2 := by
  have a := h.d_circle w
  rw [du] at a
  karith [h.d_c_mul w * A, h.d_v_mul w * Y, a * J, h.c_sq * difZ I z w]

omit h in
private theorem atan_det {f g : TS K → K} {a b : K}
    (hf : HasDifZ f z w a) (hg : HasDifZ g z w b) (n : g z ≠ 0) :
    HasDifZ (fun y => K.arctan (f y / g y)) z w
      ((a*g z - f z*b) / (g z ^ 2 + f z ^ 2)) := by
  refine (hf.div hg n).arctan.congr_value ?_
  rw [div_pow, div_div, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 n)]

local notation "B" => 1 + A - X*X

/-- Differentiate angle atan(uv/(1+c-u²)). -/
private theorem twist_deriv :
    HasDifZ (fun y => twist y.c y.u y.v) z w
      (((D u * Y + X * D v) * B - X*Y * (D c - (D u * X + X * D u))) /
        ((1+A)^2 * C^2)) := by
  have x := h.holAt_u.hasDifZ w
  have y := h.holAt_v.hasDifZ w
  have a := h.holAt_c.hasDifZ w
  have d := ((HasDifZ.const 1).add a).sub (slope_mul w x x)
  rw [zero_add] at d
  have e : X^2 + C^2 = 1 := K.sin_sq_add_cos_sq _
  have n : B ≠ 0 := (show 0 < B by karith [e, sq_nonneg C, h.c_pos]).ne'
  have k : B^2+(X*Y)^2 = (1+A)^2*C^2 := by
    karith [h.circle * X^2, e * (1+A)^2]
  rw [← k]
  refine (atan_det w (slope_mul w x y) d n).congr ?_
  exact .of_forall fun y => by dsimp only; rw [twist, sq]

omit h [ArcTheory] [ElemTheory] in
private theorem phi_slope :
    HasDifZ (fun y : TS K => y.2.1 0) z w (w.2.1 0) :=
  (HasDifZ.id (x:=z) (v:=w)).snd.fst.apply 0

private theorem turn_form :
    A*(1+A)*C^2*(w.2.1 0 - D L) = Y*(A+X^2)*D u + X*C^2*D v := by
  have l := same_slope (h.holAt_L.hasDifZ w)
    ((phi_slope w).sub (h.twist_deriv w)) (.of_forall fun _ => rfl)
  have one := add_pos zero_lt_one h.c_pos
  have pos := mul_pos (pow_pos one 2) (pow_pos h.cos_pos 2)
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff pos.ne'] at l
  apply mul_left_cancel₀ one.ne'
  have e : X^2 + C^2 = 1 := K.sin_sq_add_cos_sq _
  karith [l * A, h.d_circle w * (X*Y), e * ((1+A)*X*D v), h.circle * (X*D v)]

/-- Angular contact form, avoiding singular inclination coordinates. -/
theorem contact :
    (1+A)*(p*w.2.1 0 + q*w.2.1 2) =
      J*(-A*(1+A)*D L + Y*D u - X*D v) := by
  rw [show p = -(A*J) from by rw [h.c_mul, neg_neg]]
  apply mul_left_cancel₀ (pow_pos h.cos_pos 2).ne'
  have e : X^2 + C^2 = 1 := K.sin_sq_add_cos_sq _
  have k : Y*J*D u = C^2*q*w.2.1 2 := by
    rw [h.v_mul, du]
    karith
  karith [h.turn_form w * J, k * (1+A), e * (Y*J*D u)]

private theorem readI (w : TS K) (a b d : K)
    (ha : w.2.2 0 = a) (hb : w.2.2 2 = b) (hd : w.2.1 2 = d) :
    C^2 * difZ I z w = -A * a + Y * C * b + X * (J*C - Y*q)*d := by
  subst a b d; exact h.dI w

theorem flat (w : TS K)
    (ha : w.2.2 0 = 0) (hb : w.2.2 2 = 0) (hd : w.2.1 2 = 0) :
    difZ I z w = 0 := by
  have a := h.readI w _ _ _ ha hb hd
  rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero] at a
  exact (mul_eq_zero.mp a).resolve_left (pow_pos h.cos_pos 2).ne'

theorem r_U : z.U.2.1 1 = 0 := h.flat (ep 1) rfl rfl rfl

theorem pp_U : z.U.2.2 0 = 0 :=
  neg_eq_zero.mpr (h.flat (ex 0) rfl rfl rfl)

theorem pr_U : z.U.2.2 1 = 0 :=
  neg_eq_zero.mpr (h.flat (ex 1) rfl rfl rfl)

theorem longitude_U : C^2 * z.U.2.1 0 = -A := by
  have e := h.readI (ep 0) 1 0 0 rfl rfl rfl
  rw [mul_one, mul_zero, mul_zero, add_zero, add_zero] at e
  exact e

theorem y_U : C * z.U.2.1 2 = Y := by
  change C * difZ I z (ep 2) = Y
  apply mul_left_cancel₀ h.cos_pos.ne'
  karith [h.readI (ep 2) 0 1 0 rfl rfl rfl]

theorem py_U : C^2 * z.U.2.2 2 = -X * (J*C - Y*q) := by
  change C^2 * -difZ I z (ex 2) = _
  karith [h.readI (ex 2) 0 0 1 rfl rfl rfl]

theorem dI_U : difZ I z z.U = 0 := by
  have a := ham_skew h.holAt_I h.holAt_I
  unfold U
  karith [a]

theorem du_U : difZ u z z.U = Y := by rw [du, h.y_U]

theorem dv_U : difZ v z z.U = -X := by
  apply mul_left_cancel₀ (mul_pos h.I_pos h.cos_pos).ne'
  have a := h.d_v_mul z.U
  rw [h.dI_U, mul_zero] at a
  karith [a * C, h.y_U * (X*q), h.py_U]

theorem contact_U : p * z.U.2.1 0 + q * z.U.2.1 2 = J := by
  apply mul_left_cancel₀ (pow_pos h.cos_pos 2).ne'
  rw [mul_add, mul_left_comm _ p, h.longitude_U]
  karith [h.y_U * (q*C), h.v_mul * Y, h.c_mul * A, h.c_sq * J]

theorem dL_U : difZ L z z.U = -1 := by
  have a := h.contact z.U
  rw [h.contact_U, h.du_U, h.dv_U] at a
  apply mul_left_cancel₀
    (mul_pos (mul_pos h.I_pos h.c_pos) (add_pos zero_lt_one h.c_pos)).ne'
  karith [a, h.circle * J]

theorem ang_zero (hp : w.2.2 0 = 0) (hu : D u = 0) (hv : D v = 0) (hl : D L = 0) :
    w.2.1 0 = 0 ∧ w.2.1 2 = 0 ∧ w.2.2 2 = 0 := by
  have peel {x y : K} (pos : x ≠ 0) (e : x*y=0) : y = 0 :=
    (mul_eq_zero.mp e).resolve_left pos
  have yy := peel h.cos_pos.ne' ((du w).symm.trans hu)
  have b := h.contact w
  rw [yy, hl, hu, hv] at b
  simp only [mul_zero, add_zero, sub_zero] at b
  refine ⟨peel h.west.ne (peel (add_pos zero_lt_one h.c_pos).ne' b), yy, ?_⟩
  have a := h.d_circle w
  rw [hu,hv,mul_zero,mul_zero,zero_add,zero_add] at a
  have j := h.d_c_mul w
  rw [hp, neg_zero, peel h.c_pos.ne' a, zero_mul, zero_add] at j
  have t := (h.d_v_mul w).symm
  rw [hv, yy, peel h.c_pos.ne' j, mul_zero, zero_mul, zero_mul, mul_zero, zero_add,
    zero_add] at t
  exact peel h.cos_pos.ne' t

theorem tangent_unique {w' : TS K}
    (ht : w.1 = w'.1) (hr : w.2.1 1 = w'.2.1 1)
    (hp : w.2.2 0 = w'.2.2 0) (hn : w.2.2 1 = w'.2.2 1)
    (hu : D u = difZ u z w') (hv : D v = difZ v z w')
    (hl : D L = difZ L z w') :
    w = w' := by
  obtain ⟨a,b,d⟩ := h.ang_zero (w-w') (sub_eq_zero.mpr hp)
    (by rw [h.holAt_u.difZ_dir_sub, hu, sub_self])
    (by rw [h.holAt_v.difZ_dir_sub, hv, sub_self])
    (by rw [h.holAt_L.difZ_dir_sub, hl, sub_self])
  exact same ht (sub_eq_zero.mp a) hr (sub_eq_zero.mp b) hp hn (sub_eq_zero.mp d)

omit h [ArcTheory] in
theorem du_Z : difZ u z Z = 0 := (du _).trans (mul_zero _)

theorem dv_Z : difZ v z Z = 0 := by
  have t := h.d_v_mul Z
  have e : (Z : TS K).2.1 2 = 0 := rfl
  have f : (Z : TS K).2.2 2 = 0 := rfl
  rw [h.flat Z rfl f e, e, f] at t
  apply mul_left_cancel₀ h.I_pos.ne'
  karith [t]

theorem dL_Z : difZ L z Z = 1 := by
  have t := h.turn_form Z
  rw [show (Z : TS K).2.1 0 = 1 from rfl, du_Z, h.dv_Z, mul_zero, mul_zero, add_zero] at t
  exact (sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (by
    have := h.c_pos; have := h.cos_pos; positivity))).symm

end Crown

namespace Crown

variable {z : TS K} (h : z.Crown)
include h

theorem holAt_rotor (x : K × K) :
    HolAt (fun t : K × K => z.rotor t.1 t.2) x :=
  let i := Light.id (r := 0) (S := (Set.univ : Set (K × K)))
  ((Light.const z).rotor ((Light.const z).sky le_rfl (fun _ _ => h)) i.fst i.snd).holAt
    Mesh.cozy_disc_univ (Set.mem_univ x)

omit h [ArcTheory] in
private theorem rx_deriv (a b : K) (x w : K × K) :
    HasDifZ (fun t : K × K => rx a b t.1) x w (w.1 * ry a b x.1) :=
  let i := (HasDifZ.id (x := x) (v := w)).fst
  (((HasDifZ.const a).mul i.cos).add ((HasDifZ.const b).mul i.sin)).congr_value
    (by rw [ry]; karith)

omit h [ArcTheory] in
private theorem ry_deriv (a b : K) (x w : K × K) :
    HasDifZ (fun t : K × K => ry a b t.1) x w (w.1 * -rx a b x.1) :=
  let i := (HasDifZ.id (x := x) (v := w)).fst
  (((HasDifZ.const b).mul i.cos).sub ((HasDifZ.const a).mul i.sin)).congr_value
    (by rw [rx]; karith)

/-- Differentiating the two-angle flow in its parameters gives the
Hamiltonian vector of I and the longitude vector. -/
theorem difZ_rotor (x w : K × K) :
    difZ (fun t : K × K => z.rotor t.1 t.2) x w =
      w.1 • (z.rotor x.1 x.2).U + w.2 • Z := by
  have d := (h.holAt_rotor x).hasDifZ w
  have a := h.aim_rotor x.1 x.2
  have b := a.crown
  have flat' {g : K × K → K} {e n : K} (k : HasDifZ g x w e) (hn : n = 0)
      (r : K) (c : ∀ t, g t = r) : e = w.1*n + w.2*0 := by
    rw [hn, mul_zero, mul_zero, add_zero]
    exact same_slope k (HasDifZ.const r) (.of_forall c)
  apply b.tangent_unique
  · exact flat' d.fst (n := 0) rfl z.1 fun _ => rfl
  · exact flat' (d.snd.fst.apply 1) b.r_U (z.2.1 1) fun _ => rfl
  · exact flat' (d.snd.snd.apply 0) b.pp_U (z.2.2 0) fun _ => rfl
  · exact flat' (d.snd.snd.apply 1) b.pr_U (z.2.2 1) fun _ => rfl
  · rw [b.holAt_u.difZ_dir_add, b.holAt_u.difZ_dir_smul, b.holAt_u.difZ_dir_smul,
      b.du_U, du_Z, smul_zero, add_zero, a.v]
    exact same_slope (d.comp b.holAt_u) (rx_deriv z.u z.v x w)
      (.of_forall fun t => (h.aim_rotor t.1 t.2).u)
  · rw [b.holAt_v.difZ_dir_add, b.holAt_v.difZ_dir_smul, b.holAt_v.difZ_dir_smul,
      b.dv_U, b.dv_Z, smul_zero, add_zero, a.u]
    exact same_slope (d.comp b.holAt_v) (ry_deriv z.u z.v x w)
      (.of_forall fun t => (h.aim_rotor t.1 t.2).v)
  · rw [b.holAt_L.difZ_dir_add, b.holAt_L.difZ_dir_smul, b.holAt_L.difZ_dir_smul,
      b.dL_U, b.dL_Z, smul_eq_mul, smul_eq_mul, mul_one, mul_neg_one, ← zero_sub w.1]
    exact same_slope (d.comp b.holAt_L)
      (((HasDifZ.const z.L).sub (HasDifZ.id (x:=x) (v:=w)).fst).add
        (HasDifZ.id (x:=x) (v:=w)).snd)
      (.of_forall fun t => (h.aim_rotor t.1 t.2).L)

/-- Flow of total angular momentum. -/
theorem rotor_flow (k t : K) :
    HasDifZ (fun j => z.rotor j k) t 1 (z.rotor t k).U := by
  have a := ((HasDifZ.id (x := t) (v := 1)).pair (HasDifZ.const k)).comp
    (h.holAt_rotor (t,k))
  rw [h.difZ_rotor] at a
  simp only [one_smul, zero_smul, add_zero] at a
  exact a

end Crown
end TS

namespace Booth
open TS
variable [ArcTheory] [ElemTheory] {b : Booth K}
variable {Q : TS K → K} {z : TS K} (h : z.Crown)
variable (hf : HolAt b.freq (z.1,z.c)) (hq : HolAt Q z)
include h hf hq

theorem holAt_target : HolAt (b.target Q) z :=
  (h.holAt_I.mul (alongZ (HolAt.id.fst.pair h.holAt_c) hf)).add hq

theorem target_space (w : TS K) (ht : w.1 = 0) :
    difZ (b.target Q) z w =
      b.roundRate (z.1,z.c) * difZ I z w + b.yawRate (z.1,z.c) * w.2.2 0 +
        difZ Q z w := by
  have k := ((HasDifZ.id (x := z) (v := w)).fst.pair (h.holAt_c.hasDifZ w)).comp hf
  have e : (w.1, difZ TS.c z w) = difZ TS.c z w • ((0,1):K×K) :=
    Prod.ext (ht.trans (smul_zero _).symm) (mul_one _).symm
  rw [e,hf.difZ_dir_smul, smul_eq_mul] at k
  have d := ((h.holAt_I.hasDifZ w).mul k).add (hq.hasDifZ w)
  exact d.difZ.trans (by
    dsimp only [roundRate, yawRate]
    karith [h.d_c_mul w * difZ b.freq (z.1,z.c) (0,1)])

/-- At the foot (where Q has vanishing gradient), the full
advecting vector is the orbit field. -/
theorem foot_orbit (flat : ∀ v, difZ Q z v = 0) :
    tick + ham (b.target Q) z = b.orbit z := by
  rw [orbit, add_assoc]
  apply congrArg (tick + ·)
  let a := b.roundRate (z.1,z.c)
  let d := b.yawRate (z.1,z.c)
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · change 0 = a*0 + d*0
    rw [mul_zero, mul_zero, add_zero]
  · change difZ (b.target Q) z (ep i) = a*difZ I z (ep i) + d*Z.2.1 i
    have k : ∀ i, (ep i).2.2 0 = Z.2.1 i := three rfl rfl rfl
    rw [target_space h hf hq (ep i) rfl, k, flat, add_zero]
  · change -(difZ (b.target Q) z (ex i)) = a * -(difZ I z (ex i)) + d*Z.2.2 i
    have k : ∀ i, (Z : TS K).2.2 i = 0 := three rfl rfl rfl
    have m : (ex i).2.2 0 = 0 := rfl
    rw [target_space h hf hq (ex i) rfl, k, m, flat, mul_zero, add_zero, add_zero,
      add_zero, mul_neg]

end Booth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Covectors on the plane

In Penrose coordinates the two toric charges are `(b,q)`. Off the
axis `q = 0`, the pitch is `b / q`; the return discrepancy involves
`b^2 / q`, giving the third, cone coordinate.

The arithmetic constructions will use the quadratic cone identity
in several ways. A few to keep in mind:

* Sums: defect in the cone coordinate on adding two momenta
  (`Coord.cone_add`).
* Tangent vectors in the three-dimensional charge space: the
  linearized cone constraint and its normal depend only on the pitch.
* Secants: an exact two-pitch polarization of that linearization
  (`Coord.cone_secant`).

Here we also give valuation estimates with crude losses (e.g.,
if charges and inverse axial charges cost at most `d`, up to `3*d`
for variations of pitch).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

/-- Plane toric charges `(b,q)`. -/
abbrev Coord := K × K

namespace Coord
open scoped ZoomCalc.ZRead KArith

variable (x y : Coord)

abbrev b : K := x.1
abbrev q : K := x.2

abbrev pitch : K := x.b / x.q
def cone : K := x.b ^ 2 / x.q

/-- Cone coordinate after passing to a site of pitch `z`. -/
def ray (z : K) : K := x.cone - 2 * z * x.b + z ^ 2 * x.q

/-- Pass to the site. -/
def site (z : K) : Coord := (x.b - z * x.q, x.q)

def slope (z : K) (d : Coord) : K := 2*z*d.b - z^2*d.q

/-- Defect at difference: for a positively oriented bond,
`offset = q₁ q₂/(q₂−q₁) (pitch₂−pitch₁)^2`. -/
def offset : K := (y-x).cone - y.cone + x.cone

theorem cone_eq : x.cone = x.b * x.pitch := by
  unfold cone pitch
  rw [mul_div_assoc', ← sq]

theorem slope_sub (z : K) :
    slope z (x-y) = slope z x - slope z y := by
  unfold slope b q
  simp only [Prod.fst_sub, Prod.snd_sub]
  karith

theorem pitch_neg : (-x).pitch = x.pitch :=
  neg_div_neg_eq _ _

theorem cone_neg : (-x).cone = -x.cone := by
  rw [cone_eq, cone_eq, pitch_neg]
  exact neg_mul _ _

variable {x y}

theorem pitch_mul (h : x.q ≠ 0) : x.pitch * x.q = x.b :=
  div_mul_cancel₀ _ h

theorem cone_secant (hx : x.q ≠ 0) (hy : y.q ≠ 0) :
    x.cone - y.cone =
      (x.pitch + y.pitch) * (x.b - y.b) -
      x.pitch * y.pitch * (x.q - y.q) := by
  rw [cone_eq, cone_eq]
  karith [pitch_mul hx * y.pitch, pitch_mul hy * x.pitch]

theorem ray_eq (hx : x.q ≠ 0) (z : K) :
    x.ray z = x.q * (x.pitch - z)^2 := by
  rw [ray, cone_eq]
  karith [pitch_mul hx * (x.pitch - 2*z)]

theorem site_pitch (h : x.q ≠ 0) (z : K) :
    (x.site z).pitch = x.pitch - z := by
  change (x.b - z*x.q) / x.q = x.b / x.q - z
  rw [sub_div, mul_div_cancel_right₀ z h]

theorem site_cone (h : x.q ≠ 0) (z : K) :
    (x.site z).cone = x.ray z := by
  rw [ray_eq h, cone_eq, site_pitch h]
  change (x.b - z*x.q) * _ = _
  karith [pitch_mul h * (x.pitch - z)]

/-- Linearization with exact error. -/
theorem cone_linear (hx : x.q ≠ 0) (hy : y.q ≠ 0) :
    y.cone - x.cone - slope x.pitch (y-x) = y.q * (y.pitch - x.pitch)^2 := by
  rw [← ray_eq hy, ray, slope_sub, slope, slope, cone_eq x]
  karith [pitch_mul hx * x.pitch]

theorem cone_add (hx : x.q ≠ 0) (hy : y.q ≠ 0) (h : x.q + y.q ≠ 0) :
    x.cone + y.cone - (x+y).cone =
      x.q * y.q / (x.q + y.q) * (x.pitch - y.pitch)^2 := by
  rw [cone_eq, cone_eq y]
  change _ + _ - (x.b + y.b)^2 / (x.q + y.q) = _
  rw [div_mul_eq_mul_div, sub_eq_iff_eq_add, ← add_div, eq_div_iff h,
    ← pitch_mul hx, ← pitch_mul hy]
  karith

theorem offset_eq (hx : x.q ≠ 0) (hy : y.q ≠ 0) (h : y.q - x.q ≠ 0) :
    x.offset y = x.q * y.q / (y.q - x.q) * (y.pitch - x.pitch)^2 := by
  rw [offset, sub_eq_add_neg y, sub_eq_add_neg y.q]
  rw [sub_eq_add_neg] at h
  have h' := cone_add (y := -x) hy (neg_ne_zero.mpr hx) h
  rw [pitch_neg, cone_neg, show (-x).q = -x.q from rfl,
    mul_comm y.q, neg_mul, neg_div] at h'
  karith [h']

theorem offset_site (hx : x.q ≠ 0) (hy : y.q ≠ 0) (h : y.q - x.q ≠ 0) (z : K) :
    (x.site z).offset (y.site z) = x.offset y := by
  rw [offset_eq (x := x.site z) (y := y.site z) hx hy h,
    offset_eq hx hy h, site_pitch hx, site_pitch hy, sub_sub_sub_cancel_right]
  rfl

theorem slope_eq_iff (d : Coord) (a b : K) (h : a ≠ b) :
    slope a d = slope b d ↔ d.b = (a+b)/2 * d.q := by
  unfold slope
  rw [← mul_right_inj' (sub_ne_zero.mpr h) (b := d.b)]
  constructor <;> intro H <;> karith [H]

theorem lifts_cone :
    LiftsOn cone {x | x.q ≠ 0} := by
  unfold cone
  zread
  exact fun _ h => h

theorem lifts_pitch :
    LiftsOn pitch {x | x.q ≠ 0} := by
  unfold pitch
  zread
  exact fun _ h => h

theorem lifts_offset :
    LiftsOn (fun p : Coord × Coord => p.1.offset p.2)
      {p | p.1.q ≠ 0 ∧ p.2.q ≠ 0 ∧ p.2.q - p.1.q ≠ 0} := by
  unfold offset
  zread [lifts_cone]
  · exact fun _ h => h.2.2
  · exact fun _ h => h.2.1
  · exact fun _ h => h.1

/-! ## Costs -/

/-- Rough control at scale `d` away from the axis. -/
structure Bounded (x : Coord) (d : ℝ) : Prop where
  price : Price (-d) x
  low : Low d x.q

namespace Bounded

variable {d e : ℝ}

theorem nonneg (hx : x.Bounded d) : 0 ≤ d := by
  zprice [hx.price, hx.low]

theorem ne (hx : x.Bounded d) : x.q ≠ 0 := by
  zprice [hx.low]

theorem pitch_price (hx : x.Bounded d) : Price (-2*d) x.pitch := by
  zprice [hx.price, hx.low]

theorem cone_price (hx : x.Bounded d) : Price (-3*d) x.cone := by
  rw [cone_eq]
  zprice [hx.price, hx.pitch_price]

theorem mono (hx : x.Bounded d) (h : d ≤ e) : x.Bounded e := by
  exact ⟨by zprice [hx.price, h], by zprice [hx.low, h]⟩

theorem neg (hx : x.Bounded d) : (-x).Bounded d := by
  refine ⟨by zprice [hx.price], ?_⟩
  change Low d (-x.q)
  zprice [hx.low]

theorem near (hx : x.Bounded d) (h : d < e) (h' : Price e (y-x)) :
    y.Bounded d := by
  refine ⟨by zprice [hx.price, hx.nonneg, h, h'], ?_⟩
  zprice [hx.low, h, show Price e (y.q - x.q) from h'.snd]

theorem pitch_lip (hx : x.Bounded d) (hy : y.Bounded d) (h : Price e (x-y)) :
    Price (e - 3*d) (x.pitch - y.pitch) := by
  have t : x.pitch - y.pitch =
      ((x.b-y.b) - y.pitch * (x.q-y.q)) / x.q := by
    rw [eq_div_iff hx.ne]
    karith [pitch_mul hx.ne, pitch_mul hy.ne]
  rw [t]
  have hb : Price e (x.b-y.b) := h.fst
  have hq : Price e (x.q-y.q) := h.snd
  zprice [hb, hq, hx.low, hy.pitch_price, hx.nonneg]

theorem cone_lip (hx : x.Bounded d) (hy : y.Bounded d) (h : Price e (x-y)) :
    Price (e - 4*d) (x.cone - y.cone) := by
  rw [cone_secant hx.ne hy.ne]
  zprice [show Price e (x.b-y.b) from h.fst, show Price e (x.q-y.q) from h.snd,
    hx.pitch_price, hy.pitch_price, hx.nonneg]

theorem quadratic (hx : x.Bounded d) (hy : y.Bounded d) (h : Price e (y-x)) :
    Price (2*e - 7*d) (y.cone - x.cone - slope x.pitch (y-x)) := by
  rw [cone_linear hx.ne hy.ne]
  zprice [hy.price, hy.pitch_lip hx h]

end Bounded

structure Two (x y : Coord) (d : ℝ) : Prop where
  fst : x.Bounded d
  snd : y.Bounded d
  low : Low d (y.q - x.q)

namespace Two

variable {d e : ℝ}

theorem diff (h : Two x y d) : (y-x).Bounded d :=
  ⟨by zprice [h.fst.price, h.snd.price], h.low⟩

theorem mono (h : Two x y d) (le : d ≤ e) : Two x y e :=
  ⟨h.fst.mono le, h.snd.mono le, (h.diff.mono le).low⟩

theorem symm (h : Two x y d) : Two y x d :=
  ⟨h.snd, h.fst, by zprice [h.low]⟩

theorem offset_price (h : Two x y d) : Price (-3*d) (x.offset y) := by
  unfold offset
  zprice [h.fst.cone_price, h.snd.cone_price, h.diff.cone_price]

variable {a b : Coord}

private theorem near_aux (ha : Price e (a-x)) (hb : Price e (b-y)) :
    Price e ((b-a)-(y-x)) := by
  rw [sub_sub_sub_comm]
  zprice [ha, hb]

theorem near (h : Two x y d) (lt : d < e)
    (ha : Price e (a-x)) (hb : Price e (b-y)) : Two a b d :=
  ⟨h.fst.near lt ha, h.snd.near lt hb, (h.diff.near lt (near_aux ha hb)).low⟩

theorem offset_lip (h : Two a b d) (h' : Two x y d)
    (ha : Price e (a-x)) (hb : Price e (b-y)) :
    Price (e - 4*d) (a.offset b - x.offset y) := by
  rw [offset, offset, add_sub_add_comm, sub_sub_sub_comm]
  zprice [h.fst.cone_lip h'.fst ha, h.snd.cone_lip h'.snd hb,
    h.diff.cone_lip h'.diff (near_aux ha hb)]

theorem low_pitch (h : Two x y d) (ho : Low e (x.offset y)) :
    Low ((e + 3*d)/2) (y.pitch - x.pitch) := by
  rw [offset_eq h.fst.ne h.snd.ne h.diff.ne] at ho
  zprice [ho, h.fst.price, h.snd.price, h.low]

end Two

end Coord

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab

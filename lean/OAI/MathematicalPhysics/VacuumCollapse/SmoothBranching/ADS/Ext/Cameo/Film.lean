module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo.Knot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OFocusCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year

/-!
# Optical knots through the aperture

Finite DD operations on homogeneous degree-two functions of null
momenta. As in ADS bchirp's angular interpolation, dividing into the
mesh doesn't actually degrade the price: the function extends
analytically to screen angles at normalized scale (here it suffices
to have apertures arbitrarily close). Also, we get to recover values
on the inner aperture with a very large gain, limited only by degree
and mesh fineness.

Here the degree suffices for gain equal to mesh price, before
accounting for amplitude normalization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped XPay

open ZoomCalc

variable [Request] [Design]

/-- Film coordinates. -/
abbrev Framelet := Channel (c 175)

variable [Forecast]

/-- Shot spacing (valuation) in normalized angle variables. -/
abbrev grain (y : Year) := y.x * c 175

lemma grain_pos (y : Year) : 0 < grain y := by xpay y.pos []

variable [Zoom]

/-- A knot momentum. -/
def knot (y : Year) (L : K) (f : KnotFrame) (d : Framelet) (i : Fin (d.k+1)) : K4 :=
  f.send (L • d.sample (grain y) i)

/-- Sampling near zero transverse velocity on the null cone. -/
def film (y : Year) (L : K) (f : KnotFrame) (Y : K4 → KC) (d : Framelet) : KC :=
  dd _ (grain y) (fun z => Y (f.send (L • z))) d
section
variable (y : Year) (L : K) (f : KnotFrame)

lemma film_eq (Y : K4 → KC) (d : Framelet) :
    film y L f Y d = ∑ i, d.scale (grain y) i • Y (knot y L f d i) := rfl

lemma film_congr {Y Y' : K4 → KC} {d : Framelet}
    (h : ∀ i, Y (knot y L f d i) = Y' (knot y L f d i)) :
    film y L f Y d = film y L f Y' d :=
  dd_congr h

lemma film_zero (d : Framelet) : film y L f (fun _ => 0) d = 0 :=
  dd_zero _ d

lemma film_add (Y Y' : K4 → KC) (d : Framelet) :
    film y L f (fun p => Y p + Y' p) d = film y L f Y d + film y L f Y' d :=
  dd_add ..

lemma film_sub (Y Y' : K4 → KC) (d : Framelet) :
    film y L f (fun p => Y p - Y' p) d = film y L f Y d - film y L f Y' d :=
  dd_sub ..

lemma film_sum {ι : Type} (s : Finset ι) (Y : ι → K4 → KC) (d : Framelet) :
    film y L f (fun p => ∑ i ∈ s, Y i p) d = ∑ i ∈ s, film y L f (Y i) d :=
  dd_sum ..

lemma film_mul (u : KC) (Y : K4 → KC) (d : Framelet) :
    film y L f (fun p => u * Y p) d = u * film y L f Y d :=
  dd_const_smul _ u ..

lemma film_smul (u : K) (Y : K4 → KC) (d : Framelet) :
    film y L f (fun p => u • Y p) d = u • film y L f Y d :=
  dd_const_smul _ u ..

lemma film_crude {Y : K4 → KC} {p : ℝ} {d : Framelet}
    (h : ∀ i, Price p (Y (knot y L f d i))) :
    Price (p - d.k * grain y) (film y L f Y d) :=
  price_dd_raw h

end

variable {y : Year} {L : K} {f : KnotFrame} {Y : K4 → KC} {w : ℝ} {ok : Set K4}

lemma knot_amp (hf : f.Laws) (d : Framelet) (i) :
    f.amp (knot y L f d i) ≠ 0 := by
  rw [knot,hf.amp_send]
  exact hf.rho_ne

lemma knot_quad (hf : f.Laws) (d : Framelet) (i) :
    f.quad (knot y L f d i) = 0 := hf.quad_send _

lemma knot_screen (hf : f.Laws) (hl : L ≠ 0) (d : Framelet) (i) :
    f.screenArg L (knot y L f d i) = d.sample (grain y) i := by
  rw [knot,KnotFrame.screenArg,hf.angle_send,inv_smul_smul₀ hl]

lemma knot_factor (hf : f.Laws) (d : Framelet) (i) :
    f.factor (knot y L f d i) = 1 := by
  rw [knot,KnotFrame.factor,hf.amp_send,div_self hf.rho_ne]

/-- Restrict a single wide extension to knots and (when applicable)
another momentum, dividing out homogeneity. -/
lemma film_ext (wide : Capsule.Wide L f ok w Y) (hf : f.Laws) (hl : L ≠ 0)
    (hk : ∀ d i, knot y L f d i ∈ ok)
    {s} (hs : 0 < s) (he : s < grain y) :
    ∃ U : Screen → KC, Hol U (disc s 0) ∧ (∀ z ∈ disc s 0, Price w (U z)) ∧
      (∀ d, film y L f Y d = dd _ (grain y) U d) ∧
      ∀ p ∈ ok, f.quad p = 0 → f.amp p ≠ 0 → Price s (f.screenArg L p) →
        ((f.factor p)^2)⁻¹ • Y p = U (f.screenArg L p) := by
  obtain ⟨U,_,hol,price,eq⟩ := wide.extend s hs
  have sub : disc s 0 ⊆ Capsule.angles s := by
    intro z hz; rw [mem_disc, sub_zero] at hz
    exact hz.price
  refine ⟨U,hol.mono sub,fun z hz => price z (sub hz),fun d => dd_congr (fun i => ?_),
    fun p hp q a z => ?_⟩
  · change Y (knot y L f d i) = _
    rw [eq _ (hk ..) (knot_quad hf ..) (knot_amp hf d i),
      knot_factor hf,knot_screen hf hl, one_pow,one_smul]
    rw [knot_screen hf hl]
    exact sub (d.sample_mem i he)
  · rw [eq _ hp q a z, KnotFrame.factor,inv_smul_smul₀ (pow_ne_zero _ (div_ne_zero a hf.rho_ne))]
lemma film_price [KnotTheory] (wide : Capsule.Wide L f ok w Y)
    (hf : f.Laws) (hl : L ≠ 0)
    (hk : ∀ d i, knot y L f d i ∈ ok) (d : Framelet) :
    Price w (film y L f Y d) := by
  refine KnotTheory.aperture_price d (grain_pos y) (fun s hs he => ?_)
  obtain ⟨U,a,b,c,_⟩ := film_ext wide hf hl hk hs he
  exact ⟨U,a,b,c d⟩

/-- If all film entries are small, we recover values with a mesh gain
when normalized angles have price at least `y.x`. -/
lemma film_reveal [KnotTheory] (wide : Capsule.Wide L f ok w Y)
    (hf : f.Laws) (hl : L ≠ 0) (hk : ∀ d i, knot y L f d i ∈ ok)
    {r : ℝ} (hr : r ≤ grain y)
    (h : ∀ d, Price (w+r) (film y L f Y d))
    {p : K4} (hp : p ∈ ok) (hq : f.quad p = 0) (ha : f.amp p ≠ 0)
    (hz : Price y.x (f.screenArg L p)) :
    Price (w+r) (((f.factor p)^2)⁻¹ • Y p) := by
  have b : r ≤ ((c 175 : ℝ)+1) * y.x := hr.trans (by xpay y.pos [])
  refine KnotTheory.aperture_recover (grain_pos y) y.pos hz (by gcongr)
    (add_le_add le_rfl b) (fun s hs he hx => ?_)
  obtain ⟨U,a,d,e,g⟩ := film_ext wide hf hl hk hs he
  exact ⟨U,a,d,fun d => e d ▸ h d, g p hp hq ha (hz.mono hx.le)⟩
/-! ## Year allowances -/

variable {a : Year.Cell} {b : ℝ}

/-- Aperture valuation for angular displacement divided by Penrose
scale. Large aperture, hence negative valuation. -/
abbrev aperture (y : Year) (a : Year.Cell) := y.pen a 160000 - y.pen a 400000

section

omit [Zoom]

lemma pen_pos (y : Year) (a : Year.Cell) (i : ℕ) :
    0 < y.pen a i :=
  y.width_pos ..

lemma x_le_pen (y : Year) (a : Year.Cell) (i : ℕ) :
    y.x ≤ y.pen a i :=
  le_trans (by xpay y.pos []) (y.width_bounds _ _).1

lemma pen_large (y : Year) (a : Year.Cell) (i j : ℕ)
    (h : i < j := by decide) (k : i < 1048575 := by decide) :
    10^12 * y.pen a i ≤ y.pen a j :=
  le_trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by xpay []) (pen_pos y a i).le)
      (y.width_gap (Year.penPage a) i j h k)

end

lemma knot_tiny (hl : Price (aperture y a) L)
    (d : Framelet) (i : Fin (d.k+1)) :
    Price (y.pen a 700000) (L • d.sample (grain y) i) := by
  let p := Year.penPage a
  have big (j : ℕ) : y.pen a j ≤ y.x * c 150 := (y.width_bounds p j).2.le
  have g : y.x * c 150 * 2 ≤ grain y := by xpay y.pos []
  refine (hl.smul (d.price_sample _ _)).mono ?_
  unfold aperture
  linarith only [g, big 400000, big 700000, pen_pos y a 160000]
lemma film_angle (hf : f.Valid b) (hb : b ≤ y.pen a 100000)
    (hl : ExactPrice (aperture y a) L) {p : K4}
    (ha : Low (y.pen a 100000) (f.amp p))
    (hs : Price (-y.pen a 100000) p) :
    Price y.x (f.screenArg L p) := by
  apply (hl.inv.price.smul (hf.angle (pen_pos ..).le hs ha)).mono
  unfold aperture KnotFrame.fee
  linarith only [hb, pen_large y a 100000 400000, pen_large y a 160000 400000,
    x_le_pen y a 100000, y.pos]

/-- Quantitative recovery through actual null momenta: in year scales
the loss on undoing the homogeneous normalization is at most a pen
width allowance. -/
lemma film_recover [KnotTheory] (wide : Capsule.Wide L f ok w Y)
    (hf : f.Valid b) (hb : b ≤ y.pen a 100000)
    (hl : ExactPrice (aperture y a) L)
    (hk : ∀ d i, knot y L f d i ∈ ok)
    {r : ℝ} (hr : r ≤ grain y)
    (h : ∀ d, Price (w+r) (film y L f Y d))
    {p : K4} (hp : p ∈ ok) (hq : f.quad p = 0)
    (ha : Low (y.pen a 100000) (f.amp p))
    (hs : Price (-y.pen a 100000) p) :
    Price (w+r - y.pen a 150000) (Y p) := by
  have reveal := film_reveal wide hf.toLaws hl.ne_zero hk hr h hp hq ha.ne_zero
    (film_angle hf hb hl ha hs)
  have v : f.factor p ≠ 0 := div_ne_zero ha.ne_zero hf.rho_ne
  have g := ((hf.factor hs).pow 2).smul reveal
  rw [smul_inv_smul₀ (pow_ne_zero _ v)] at g
  apply g.mono
  unfold KnotFrame.fee
  push_cast
  linarith only [hb, pen_large y a 100000 150000, pen_pos y a 100000]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo

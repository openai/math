module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Flat estimates for private disk rays

In ADS `tprivate`, the target geometry over which we perturb is a
pencil covering a belt. In this file we analyze

* numeric control of where these rays go, and of microscopic
  padding of the regions,
* rough pair budgets for motion along and between these rays
  and for the optical pole,
* flat identities along these rays.

The regions include horizontal parameter boxes and vertical
beam corridors. Corridors have enough room for perturbations,
while remaining compatible with gauge estimates.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped KSolve ZoomCalc.KRing KArith
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]

open Set ZoomCalc.BigZ

/-! ## Scales -/

/-- Tuned smallness. -/
structure Tuned (w : ℝ) (g : Grade) (m : Mount K) : Prop extends
    ready : m.Ready w g.ε

/-- Ray width. -/
def width (w : ℝ) := 10^20 * w

variable {w : ℝ} {g : Grade} {m : Mount K}

namespace Tuned
variable (h : Tuned w g m)
include h

theorem wide : w ≤ width w := by
  unfold width; karith [h.nonneg]

theorem nn : 0 ≤ width w := h.nonneg.trans h.wide

theorem eps : Low (width w) g.ε := h.low.mono h.wide

theorem key : Low (width w) (g.pow 5000) := by
  rw [show g.pow 5000 = g.ε ^ (5000 : ℕ) from g.nat _]
  apply (h.low.pow 5000).mono
  rw [Nat.cast_ofNat, width]
  karith [h.nonneg]

theorem pitch : -0.08 ≤ m.b ∧ m.b ≤ -0.07 := h.b

theorem length : 0 < m.ℓ ∧ m.ℓ ≤ 0.001 := ⟨g.pos.trans_le h.small, h.radius⟩

theorem speed_sq : m.speed ^ 2 = 1 - m.b ^ 2 :=
  K.sq_sqrt (by ksolve [h.pitch])

theorem speed : 0.996 ≤ m.speed ∧ m.speed ≤ 1 := by
  have h₁ : 0 ≤ m.speed := K.sqrt_nonneg _
  ksolve [h₁,h.pitch,h.speed_sq]

theorem speed_pos : 0 < m.speed := by karith [h.speed.1]

theorem speed_basic : |m.speed| ≤ 10^20 := by ksolve [h.speed]

theorem b_basic : |m.b| ≤ 10^20 := by ksolve [h.pitch]

end Tuned

theorem Grade.thin (g : Grade) {i : ℤ} (hi : 1 ≤ i) : g.pow i ≤ 1 / 10^30 :=
  (g.mono hi).trans (g.one.trans_le g.tiny)

/-! ## Meridional radius and depth -/

variable {a x y : Space K}

theorem mer_sq (x) : mer x ^ 2 = x 2 ^ 2 + x 3 ^ 2 :=
  K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem mer_nn (x) : 0 ≤ mer x := K.sqrt_nonneg _

theorem mer_box {d} (hx : mer x ≤ d) : |x 2| ≤ d ∧ |x 3| ≤ d := by
  have hl := mer_nn x
  have hs := mer_sq x
  have h₂ : |x 2| ≤ mer x :=
    le_of_sq_le_sq (by rw [sq_abs, hs]; exact le_add_of_nonneg_right (sq_nonneg _)) hl
  have h₃ : |x 3| ≤ mer x :=
    le_of_sq_le_sq (by rw [sq_abs, hs]; exact le_add_of_nonneg_left (sq_nonneg _)) hl
  exact ⟨h₂.trans hx,h₃.trans hx⟩

theorem mer_le {b c d} (h₂ : |x 2| ≤ b) (h₃ : |x 3| ≤ c) (h : b^2+c^2 ≤ d^2) (hd : 0 ≤ d) :
    mer x ≤ d :=
  le_of_sq_le_sq ((mer_sq x).trans_le
    ((add_le_add (sq_le_sq' (abs_le.mp h₂).1 (abs_le.mp h₂).2)
      (sq_le_sq' (abs_le.mp h₃).1 (abs_le.mp h₃).2)).trans h)) hd

theorem mer_add (x y) : mer (x+y) ≤ mer x + mer y := by
  have h : x 2 * y 2 + x 3 * y 3 ≤ mer x * mer y := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (mer_nn _) (mer_nn _))
    rw [mul_pow, mer_sq, mer_sq]
    karith [sq_nonneg (x 2 * y 3 - x 3 * y 2)]
  refine le_of_sq_le_sq ?_ (add_nonneg (mer_nn _) (mer_nn _))
  rw [mer_sq, Pi.add_apply, Pi.add_apply]
  karith [h, mer_sq x, mer_sq y]

theorem mer_move [GenericTheory] (x y) :
    mer x ≤ mer y + 2 * size (x-y) := by
  refine ((show mer x = mer (y+(x-y)) by rw [add_sub_cancel]).trans_le
    (mer_add ..)).trans (add_le_add le_rfl ?_)
  apply mer_le (abs_apply_le_size ..) (abs_apply_le_size ..)
  · karith [sq_nonneg (size (x-y))]
  · karith [Cart.size_nonneg (x-y)]

/-- Depth from the focal point. -/
def depth (x : Space K) : K := K.sqrt ((1000 + x 2)^2 + x 3 ^ 2)

theorem depth_sq (x) : depth x ^ 2 = (1000 + x 2)^2 + x 3 ^ 2 :=
  K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- A rough box for depth estimates. -/
def Front (x : Space K) : Prop := |x 2| ≤ 10 ∧ |x 3| ≤ 10

namespace Front
variable (hx : Front x)
include hx

theorem box : |x 2| ≤ 10 ∧ |x 3| ≤ 10 := hx

theorem bound : 990 ≤ depth x ∧ depth x ≤ 1011 := by
  unfold depth; ksolve [hx.box]

theorem sq : 0.01 ≤ (1000 + x 2)^2 + x 3 ^ 2 := by
  rw [← depth_sq]; ksolve [hx.bound.1]

theorem safe : 0.01 ≤ depth x := by karith [hx.bound.1]

theorem low : Low 0 (depth x) :=
  low_of_pos (by karith [hx.safe])

theorem nz : depth x ≠ 0 := hx.low.ne_zero

end Front

theorem mer_launch (a) : mer (launch a) = |a 2| := by
  change K.sqrt (0^2 + a 2 ^ 2) = _
  rw [show (0:K)^2 = 0 by simp, zero_add, ← sq_abs, K.sqrt_sq (abs_nonneg _)]

theorem depth_launch (a) : depth (launch a) = radius (a 2) := by
  change K.sqrt ((1000 + (0:K)) ^ 2 + a 2 ^ 2) = _
  rw [add_zero]
  rfl

theorem radius_sq (y : K) : radius y ^ 2 = 1000^2 + y ^ 2 :=
  K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem radius_lower (y) : 1000 ≤ radius y := by
  unfold radius; ksolve []

theorem radius_pos (y) : 0 < radius y := by karith [radius_lower y]

theorem low_radius (y) : Low 0 (radius y) :=
  low_of_pos (by karith [radius_lower y])

theorem radius_bound {y} (hy : |y| ≤ 10) :
    1000 ≤ radius y ∧ radius y ≤ 1000.1 := by
  refine ⟨radius_lower y, ?_⟩
  ksolve [hy,radius_sq y]

/-! ## Direction and optical pole -/

theorem eta_vec (x : Space K) :
    keta 4 *ᵥ x = ![-x 0, x 1, x 2, x 3] := by
  funext i
  rw [keta, Matrix.mulVec_diagonal]
  revert i
  exact four (neg_one_mul _) (one_mul _) (one_mul _) (one_mul _)

namespace Mount
variable (m)

/-- Momentum at flat launch. -/
def dart (a : Space K) : Space K := m.pole (launch a)

theorem pole_vec (x) :
    m.pole x =
      ![1, -m.b, -m.speed * (1000 + x 2) / depth x, -m.speed * x 3 / depth x] := rfl

theorem dart_setTime (a s) :
    m.dart (setTime a s) = m.dart a := rfl

theorem dart_vec (a) :
    m.dart a = ![1, -m.b, -(m.vel a 2), -(m.vel a 3)] := by
  rw [dart, pole_vec, depth_launch,
    show 1000 + launch a 2 = 1000 from add_zero _,
    neg_mul, neg_mul, neg_div, neg_div]
  rfl

theorem vel_vec (a) :
    m.vel a =
      ![1, m.b, m.speed * 1000 / radius (a 2), m.speed * a 2 / radius (a 2)] := rfl

theorem vel_setTime (a s) : m.vel (setTime a s) = m.vel a := rfl

theorem vel_eq (a) : m.vel a = -(keta 4 *ᵥ m.dart a) := by
  rw [eta_vec, dart_vec]
  exact funext (four (neg_neg _).symm (neg_neg _).symm (neg_neg _).symm (neg_neg _).symm)

theorem flat_setTime (a s) :
    m.flat (setTime a s) = launch a + s • m.vel a := rfl

theorem flat_start (a) :
    m.flat (setTime a 0) = launch a := by rw [flat_setTime, zero_smul, add_zero]

theorem flat₀ (a) : m.flat a 0 = a 0 + a 3 :=
  congrArg (a 0 + ·) (mul_one _)

theorem flat₁ (a) : m.flat a 1 = a 1 + a 3 * m.b := rfl

theorem flat₂ (a) : m.flat a 2 = a 3 * m.vel a 2 := zero_add _

/-- Ratio of depths along a flat ray. -/
def ratio (a : Space K) := 1 + a 3 * m.speed / radius (a 2)

theorem x_ray (a) : 1000 + m.flat a 2 = m.ratio a * 1000 := by
  rw [flat₂]
  change 1000 + a 3 * (m.speed * 1000 / radius (a 2)) = _
  unfold ratio
  karith

theorem y_ray (a) : m.flat a 3 = m.ratio a * a 2 := by
  change a 2 + a 3 * (m.speed * a 2 / radius (a 2)) = _
  unfold ratio
  karith

end Mount

theorem eta_dot (x y : Space K) :
    x ⬝ᵥ (keta 4 *ᵥ y) = x 0 * -y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [eta_vec]; exact dot_four ..

theorem eta_sq (x : Space K) :
    x ⬝ᵥ (keta 4 *ᵥ x) = -(x 0 ^ 2) + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [eta_dot]; karith

namespace Tuned
variable (h : Tuned w g m)
include h

theorem pole_null (hx : Front x) :
    m.pole x ⬝ᵥ (keta 4 *ᵥ m.pole x) = 0 := by
  rw [eta_sq]
  change -(1 ^ 2) + (-m.b)^2 + (-m.speed * (1000 + x 2) / depth x)^2 +
      (-m.speed * x 3 / depth x)^2 = 0
  kring [h.speed_sq,hx.nz,depth_sq x]

theorem vel_squares (a) :
    m.b ^ 2 + (m.vel a 2)^2 + (m.vel a 3)^2 = 1 := by
  change m.b ^ 2 + (m.speed * 1000 / radius (a 2))^2 +
      (m.speed * a 2 / radius (a 2))^2 = 1
  kring [h.speed_sq,(radius_pos (a 2)).ne',radius_sq (a 2)]

theorem vel_box (a) :
    |m.vel a 2| ≤ 1 ∧ |m.vel a 3| ≤ 1 := by
  ksolve [h.vel_squares a]

theorem vel_x (ha : |a 2| ≤ 10) : 0.995 ≤ m.vel a 2 := by
  change _ ≤ m.speed * 1000 / radius (a 2)
  ksolve [radius_bound ha,h.speed]

theorem vel_size [GenericTheory] (a) : size (m.vel a) ≤ 1 :=
  size_vector_le_iff.mpr (four abs_one.le (show |m.b| ≤ 1 by ksolve [h.pitch])
    (h.vel_box a).1 (h.vel_box a).2)

theorem pole_size [GenericTheory] (hx : Front x) : size (m.pole x) ≤ 1 := by
  have e := h.pole_null hx
  rw [eta_sq, show m.pole x 0 = 1 from rfl] at e
  exact size_vector_le_iff.mpr (four abs_one.le (by ksolve [e])
    (by ksolve [e]) (by ksolve [e]))

theorem ratio (ha : |a 3| ≤ 3) : 0.997 ≤ m.ratio a ∧ m.ratio a ≤ 1.003 := by
  unfold Mount.ratio
  ksolve [radius_lower (a 2),h.speed,ha]

theorem ratio_pos (ha : |a 3| ≤ 3) : 0 < m.ratio a := by karith [(h.ratio ha).1]

theorem depth_flat (ha : |a 3| ≤ 3) :
    depth (m.flat a) = m.ratio a * radius (a 2) := by
  unfold depth
  rw [m.x_ray, m.y_ray, show _ + _ = (m.ratio a * radius (a 2)) ^ 2 by
      rw [mul_pow (m.ratio a) (radius (a 2)), radius_sq]; karith]
  exact K.sqrt_sq (mul_pos (h.ratio_pos ha) (radius_pos _)).le

theorem pole_flat (ha : |a 3| ≤ 3) :
    m.pole (m.flat a) = m.dart a := by
  rw [m.pole_vec, m.x_ray, m.y_ray, h.depth_flat ha, Mount.dart, m.pole_vec,
    depth_launch, show 1000 + launch a 2 = 1000 from add_zero _]
  have h₁ (z : K) :
      -m.speed * (m.ratio a * z) / (m.ratio a * radius (a 2)) =
        -m.speed * z / radius (a 2) := by
    rw [mul_left_comm, mul_div_mul_left _ _ (h.ratio_pos ha).ne']
  rw [h₁, h₁]
  rfl

end Tuned

/-! ## Footprints -/

namespace Mount
variable (m)

theorem band_inner (hm : m.inner = true) {i o r y} :
    m.Band i o r y ↔ |y| ≤ i * m.ℓ := by rw [Band, ite_eq_left hm]

theorem band_outer (hm : m.inner = false) {i o r y} :
    m.Band i o r y ↔ o * m.ℓ ≤ -y ∧ -y ≤ r := by
  rw [Band, hm, ite_eq_right Bool.false_ne_true, mem_Icc]

/-- An allowance for footprint buffers. -/
def allowance := 0.00001 * m.ℓ

/-- Rectangular label region. -/
def stamp (i o r s : K) : Set (Space K) :=
  {a | m.Band i o r (a 2) ∧ |a 3| ≤ s}

/-- A broad box for shooting, leaving working margins to the declared
range. -/
def broad : Set (Space K) :=
  m.stamp 0.58 1.48 0.92 2.4

/-- Shooting region with microscopic pad. -/
def station (w : ℝ) : Set (Space K) :=
  core (width w) m.broad

/-- A local corridor in positions, covering one flat ray and nearby. -/
def box (t z : K) : Set (Space K) :=
  {x | |x 0 - t| ≤ 20 ∧ |x 1 - z| ≤ 20 ∧ |x 2| ≤ 3 ∧ m.Band 0.59 1.3 1 (x 3)}

def zone (w : ℝ) (t z : K) : Set (Space K) :=
  core (width w) (m.box t z)

end Mount

section
variable {i o r s i' o' r' s' t z : K}

private theorem convex_coord {S : Set K} (h : Convex K S) (i : Fin 4) :
    Convex K {x : Space K | x i ∈ S} :=
  fun _ hx _ hy _ _ ha hb hab => h hx hy ha hb hab

private theorem convex_abs (s : K) : Convex K {x : K | |x| ≤ s} := by
  have e : {x : K | |x| ≤ s} = Icc (-s) s := Set.ext fun _ => abs_le
  rw [e]
  exact convex_Icc ..

private theorem convex_shift (t s : K) : Convex K {x : K | |x - t| ≤ s} := by
  intro x hx y hy a b ha hb hab
  change |a*x+b*y-t| ≤ s
  rw [show a*x+b*y-t = a*(x-t)+b*(y-t) by karith [hab * t]]
  exact convex_abs s hx hy ha hb hab

theorem convex_band : Convex K {y | m.Band i o r y} := by
  cases he : m.inner
  · intro x hx y hy a b ha hb hab
    rw [mem_ofPred, m.band_outer he] at hx hy ⊢
    rw [neg_add, ← smul_neg, ← smul_neg]
    exact convex_Icc (𝕜 := K) _ _ hx hy ha hb hab
  · simp only [m.band_inner he]
    exact convex_abs _

theorem convex_stamp : Convex K (m.stamp i o r s) :=
  (convex_coord convex_band 2).inter (convex_coord (convex_abs _) 3)

theorem convex_box : Convex K (m.box t z) :=
  (convex_coord (convex_shift ..) 0).inter <|
    (convex_coord (convex_shift ..) 1).inter <|
      (convex_coord (convex_abs _) 2).inter (convex_coord convex_band 3)

theorem station_convex : Convex K (m.station w) := core_convex convex_stamp

theorem station_pad : Pad (width w) (m.station w) := core_pad

theorem station_broad : m.station w ⊆ m.broad := core_subset

theorem zone_convex : Convex K (m.zone w t z) := core_convex convex_box

theorem zone_pad : Pad (width w) (m.zone w t z) := core_pad

theorem zone_box : m.zone w t z ⊆ m.box t z := core_subset

theorem zone_inner (hm : m.inner = true) : m.zone w t z ⊆ m.corridor t z := by
  intro x hx
  obtain ⟨h₀,h₁,h₂,h₃⟩ := zone_box hx
  exact ⟨h₀,h₁,h₂,(m.band_inner hm).mp h₃⟩

theorem zone_outer (hm : m.inner = false) (hx : x ∈ m.zone w t z) :
    1.3 * m.ℓ ≤ |x 3| :=
  ((m.band_outer hm).mp (zone_box hx).2.2.2).1.trans (neg_le_abs _)

namespace Tuned
variable (h : Tuned w g m)
include h

theorem allowance : 0 < m.allowance ∧ m.allowance ≤ 0.00001 := by
  unfold Mount.allowance
  ksolve [h.length]

theorem band_mono {y} (hy : m.Band i o r y) (e : i ≤ i' ∧ o' ≤ o ∧ r ≤ r') :
    m.Band i' o' r' y := by
  cases he : m.inner
  · rw [m.band_outer he] at hy ⊢
    ksolve [hy,e,h.length.1]
  · rw [m.band_inner he] at hy ⊢
    ksolve [hy,e.1,h.length.1]

theorem band_more {y y'} (hy : m.Band i o r y) (hd : |y' - y| ≤ m.allowance)
    (e : i + 0.00001 ≤ i' ∧ o' + 0.00001 ≤ o ∧ r + 0.00001 ≤ r') :
    m.Band i' o' r' y' := by
  unfold Mount.allowance at hd
  cases he : m.inner
  · rw [m.band_outer he] at hy ⊢
    ksolve [hy,e.2,hd,h.length]
  · rw [m.band_inner he] at hy ⊢
    ksolve [hy,e.1,hd,h.length.1]

theorem band_abs {y} (hy : m.Band i o r y) (e : i ≤ 1 ∧ 0 ≤ o ∧ 0.001 ≤ r) :
    |y| ≤ r := by
  cases he : m.inner
  · ksolve [(m.band_outer he).mp hy,e,h.length]
  · ksolve [(m.band_inner he).mp hy,e,h.length]

theorem stamp_mono (ha : a ∈ m.stamp i o r s)
    (e : i ≤ i' ∧ o' ≤ o ∧ r ≤ r' ∧ s ≤ s') :
    a ∈ m.stamp i' o' r' s' :=
  ⟨h.band_mono ha.1 ⟨e.1,e.2.1,e.2.2.1⟩, ha.2.trans e.2.2.2⟩

theorem line_range (ha : m.Line a) : a ∈ m.range :=
  h.stamp_mono ha (by ksolve [])

theorem broad_bound (ha : a ∈ m.broad) :
    |a 2| ≤ 0.92 ∧ |a 3| ≤ 2.4 :=
  ⟨h.band_abs ha.1 (by ksolve []), ha.2⟩

theorem box_mer (hx : x ∈ m.box t z) : mer x ≤ 3.5 :=
  mer_le hx.2.2.1 (h.band_abs hx.2.2.2 (by ksolve [])) (by karith) (by karith)

/-- Where broad rays go in Y. -/
theorem flat_band (ha : a ∈ m.broad) :
    m.Band 0.583 1.45 0.95 (m.flat a 3) := by
  rw [m.y_ray]
  have hr := h.ratio (ha.2.trans (by karith))
  cases he : m.inner
  · rw [m.band_outer he]
    ksolve [hr,(m.band_outer he).mp ha.1,h.length.1]
  · rw [m.band_inner he]
    ksolve [hr,(m.band_inner he).mp ha.1,h.length.1]

theorem flat_shift (ha : a ∈ m.broad) :
    |m.flat a 0 - a 0| ≤ 2.4 ∧ |m.flat a 1 - a 1| ≤ 2.4 ∧ |m.flat a 2| ≤ 2.4 := by
  rw [m.flat₀, m.flat₁, m.flat₂, add_sub_cancel_left, add_sub_cancel_left]
  ksolve [ha.2,h.pitch,(h.vel_box a).1]

theorem flat_mer (ha : a ∈ m.broad) : mer (m.flat a) ≤ 2.7 :=
  mer_le (h.flat_shift ha).2.2 (h.band_abs (h.flat_band ha) (by ksolve []))
    (by karith) (by karith)

theorem front_launch (ha : a ∈ m.broad) : Front (launch a) :=
  ⟨(show |(0:K)| ≤ 10 by ksolve []), (h.broad_bound ha).1.trans (by karith)⟩

theorem small_pow {j : ℤ} (hj : 2 ≤ j) :
    g.pow j ≤ m.allowance / 10 := by
  unfold Mount.allowance
  karith [h.small,g.pos,g.one,g.drop (show 1 < j from hj)]

end Tuned

/-- A local label at corridor center. -/
structure Local (m : Mount K) (t z : K) (a : Space K) : Prop where
  broad : a ∈ m.broad
  here : |a 0 - t| ≤ 1 ∧ |a 1 - z| ≤ 1

namespace Local

theorem self (ha : a ∈ m.broad) : Local m (a 0) (a 1) a :=
  ⟨ha, by simp⟩

theorem set (ha : Local m t z a) (hs : |s| ≤ 2.4) :
    Local m t z (setTime a s) :=
  ⟨⟨ha.broad.1,hs⟩,ha.here⟩

theorem start (ha : Local m t z a) :
    Local m t z (setTime a 0) :=
  ha.set (by ksolve [])

theorem along (ha : Local m t z a) (hs : |s| ≤ 1) :
    Local m t z (setTime a (a 3 * s)) :=
  ha.set (by ksolve [hs,ha.broad.2])

end Local

variable [GenericTheory]

theorem close_coord {c} (h : size (x-y) ≤ c) (l) :
    |x l - y l| ≤ c :=
  (abs_apply_le_size (x-y) l).trans h

namespace Tuned
variable (h : Tuned w g m)
include h

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem disc_key {x y : A} (hy : y ∈ disc (width w) x) :
    size (y-x) ≤ g.pow 5000 := by
  karith [tiny_size (mem_disc.mp hy) h.key (g.nn _),g.nn 5000]

theorem micro {p : ℝ} (hp : w ≤ p) {x y : A} (hy : y ∈ disc p x) :
    size (y-x) ≤ m.allowance / 10 := by
  unfold Mount.allowance
  karith [tiny_size (mem_disc.mp hy) (h.low.mono hp) g.pos.le,h.small,g.pos]

theorem disc_small {x y : A} (hy : y ∈ disc (width w) x) :
    size (y-x) ≤ m.allowance :=
  (h.micro h.wide hy).trans (by karith [h.allowance.1])

theorem stamp_more (ha : a ∈ m.stamp i o r s) (hd : size (y-a) ≤ m.allowance)
    (e : i + 0.00001 ≤ i' ∧ o' + 0.00001 ≤ o ∧ r + 0.00001 ≤ r' ∧ s + 0.00001 ≤ s') :
    y ∈ m.stamp i' o' r' s' :=
  ⟨h.band_more ha.1 (close_coord hd 2) ⟨e.1,e.2.1,e.2.2.1⟩,
    by ksolve [close_coord hd 3,ha.2,e.2.2.2,h.allowance]⟩

theorem range_station : m.range ⊆ m.station w :=
  fun _ ha _ hy => h.stamp_more ha (h.disc_small hy) (by ksolve [])

theorem station_local (ha : a ∈ m.station w) (hy : y ∈ disc (width w) a) :
    Local m (a 0) (a 1) y :=
  have hd : size (y-a) ≤ 1 := (h.disc_small hy).trans (by karith [h.allowance.2])
  ⟨ha hy, close_coord hd 0, close_coord hd 1⟩

private theorem flat_box (ha : Local m t z a) (hx : size (x - m.flat a) ≤ m.allowance) :
    x ∈ m.box t z := by
  obtain ⟨h₀,h₁,h₂⟩ := h.flat_shift ha.broad
  refine ⟨?_,?_,?_,h.band_more (h.flat_band ha.broad) (close_coord hx 3) (by ksolve [])⟩
  · ksolve [close_coord hx 0,h.allowance.2,h₀,ha.here.1]
  · ksolve [close_coord hx 1,h.allowance.2,h₁,ha.here.2]
  · ksolve [close_coord hx 2,h.allowance.2,h₂]

theorem flat_zone (ha : Local m t z a) (hx : Bound g 2 (x - m.flat a)) :
    x ∈ m.zone w t z := by
  intro y hy
  refine h.flat_box ha ?_
  rw [← sub_add_sub_cancel y x]
  apply (Cart.size_add_le ..).trans
  karith [h.micro h.wide hy,hx.val.trans (h.small_pow le_rfl),h.allowance.1]

theorem flat_in (ha : Local m t z a) : m.flat a ∈ m.zone w t z :=
  h.flat_zone ha (by rw [sub_self]; exact .zero)

theorem launch_in (ha : Local m t z a) : launch a ∈ m.zone w t z := by
  rw [← m.flat_start a]
  exact h.flat_in ha.start

theorem flat_bound (ha : a ∈ m.broad) (hx : Bound g 2 (x - m.flat a)) :
    mer x ≤ 2.8 := by
  karith [mer_move x (m.flat a),h.flat_mer ha,hx.val.trans (g.thin (by decide))]

end Tuned

end

/-! ### The vertical segments in the station -/

private theorem disc_set {s} (hs : High w (s - a 3)) :
    setTime a s ∈ disc w a :=
  high_pi_iff.mpr (four (mem_disc.mp mem_disc_self) (mem_disc.mp mem_disc_self)
    (mem_disc.mp mem_disc_self) hs)

theorem station_time (ha : a ∈ m.station w) {s} (hs : |s| ≤ |a 3|) :
    setTime a s ∈ m.station w := by
  intro x hx
  let d := x - setTime a s
  have hd : High (width w) d := hx
  have h₁ := ha (show d + a ∈ disc (width w) a by rwa [mem_disc, add_sub_cancel_right])
  have h₂ := ha (show -d + a ∈ disc (width w) a by
    rw [mem_disc, add_sub_cancel_right]; exact hd.neg)
  rw [← sub_add_cancel x (setTime a s)]
  refine ⟨h₁.1,?_⟩
  have h₁' : |d 3 + a 3| ≤ 2.4 := h₁.2
  have h₂' : |-(d 3) + a 3| ≤ 2.4 := h₂.2
  change |d 3 + s| ≤ 2.4
  ksolve [h₁',h₂',hs]

theorem station_start (ha : a ∈ m.station w) :
    setTime a 0 ∈ m.station w :=
  station_time ha (abs_zero.trans_le (abs_nonneg _))

theorem station_prefix (ha : a ∈ m.station w) {s} (hs : s ∈ uIcc 0 (a 3)) :
    setTime a s ∈ m.station w :=
  station_time ha (abs_le.mpr (ordConnected_Icc.uIcc_subset
    (abs_le.mp (abs_zero.trans_le (abs_nonneg _))) (abs_le.mp le_rfl) hs))

/-- Can always run a bit longer. -/
theorem station_more (ha : a ∈ m.station w) :
    ∃ s, |a 3| < s ∧ setTime a s ∈ m.station w := by
  have ha' := station_time ha (abs_abs _).le
  refine ⟨|a 3| + mon (width w + 1), lt_add_of_pos_right _ (mon_pos _), ?_⟩
  rw [← setTime_setTime a |a 3|]
  refine station_pad ha' (disc_set ?_)
  change High (width w) (_ - |a 3|)
  rw [add_sub_cancel_left]
  exact (Price.mon _).high (lt_add_one _)

/-! ## Flat analyticity -/

variable {p : ℝ} {U : Set (Space K)}

theorem stable_launch : Stable p a launch :=
  .vec (Stable.id.apply 0) (Stable.id.apply 1) (.const _) (Stable.id.apply 2)

theorem gap_launch [GenericTheory] {δ i} (h : Gap g δ i a x) :
    Gap g δ i (launch a) (launch x) :=
  .vec (h.apply 0) (h.apply 1) (.self h.nn) (h.apply 2)

theorem lifts_pole (m) (h : ∀ x ∈ U, Front x) :
    LiftsOn (Mount.pole m) U := by
  have hx := (LiftsOn.const (1000:K)).add ((LiftsOn.id (U := U)).apply 2)
  have hy := (LiftsOn.id (U := U)).apply 3
  have hd : LiftsOn depth U := ((hx.pow 2).add (hy.pow 2)).sqrt
  have ne x (hx : x ∈ U) := (h x hx).nz
  exact lifts_vec (.const _) (.const _) (((LiftsOn.const _).mul hx).div hd ne)
    (((LiftsOn.const _).mul hy).div hd ne)

theorem lifts_vel (m) : LiftsOn (Mount.vel m) U := by
  have hy := (LiftsOn.id (U := U)).apply 2
  have hd : LiftsOn (fun a => radius (a 2)) U :=
    ((LiftsOn.const _).add (hy.pow 2)).sqrt
  have ne (a : Space K) (_ : a ∈ U) := (radius_pos (a 2)).ne'
  exact lifts_vec (.const _) (.const _) ((LiftsOn.const _).div hd ne)
    (((LiftsOn.const _).mul hy).div hd ne)

theorem lifts_launch : LiftsOn launch U :=
  lifts_vec (LiftsOn.id.apply 0) (LiftsOn.id.apply 1) (.const _) (LiftsOn.id.apply 2)

theorem lifts_flat (m) : LiftsOn (Mount.flat m) U :=
  lifts_launch.add ((LiftsOn.id.apply _).smul (lifts_vel m))

theorem soft_coord (hp : 0 ≤ p) {i} (h : |x i| ≤ 10) :
    Soft p x (fun a => a i) :=
  (Stable.id.apply i).soft hp (price_of_abs (h.trans (by karith)))

section
variable [ArcTheory] [ElemTheory]

theorem Soft.radius {X : Type} [AddCommGroup X] [Prices X] [Arcs X]
    {x : X} {f : X → K} (hf : Soft p x f) :
    Soft p x (fun t => radius (f t)) :=
  ((Soft.const hf.nonneg (price_of_abs (by ksolve []))).add hf.sq).sqrt
    (low_of_pos (by karith [sq_nonneg (f x)]))

namespace Tuned
variable (h : Tuned w g m)
include h

theorem soft_pole (hp : 0 ≤ p) (hx : Front x) : Soft p x m.pole := by
  have hu := (Soft.const hp (price_of_abs (show |(1000:K)| ≤ _ by ksolve []))).add
    (soft_coord hp hx.1)
  have hv := soft_coord hp hx.2
  have hd : Soft p x depth :=
    (hu.sq.add hv.sq).sqrt (low_of_pos (by karith [hx.sq]))
  have hs := (Soft.const (x := x) hp (price_of_abs h.speed_basic)).neg
  exact Soft.vec (.const hp Price.one) (.const hp (price_of_abs h.b_basic).neg)
    ((hs.mul hu).div hd hx.low) ((hs.mul hv).div hd hx.low)

theorem reg_pole (hp : 0 ≤ p) (hu : Pad p U) (hf : ∀ x ∈ U, Front x) :
    Reg p U m.pole :=
  ⟨hu, lifts_pole m hf, fun hx => (h.soft_pole hp (hf _ hx)).hol⟩

theorem soft_vel (hp : 0 ≤ p) (ha : Price 0 (a 2)) : Soft p a m.vel := by
  have hy := (Stable.id.apply 2).soft hp ha
  have hs := Soft.const (x := a) hp (price_of_abs h.speed_basic)
  exact Soft.vec (.const hp Price.one) (.const hp (price_of_abs h.b_basic))
    ((hs.mul (.const hp (price_of_abs (by ksolve [])))).div hy.radius (low_radius _))
    ((hs.mul hy).div hy.radius (low_radius _))

theorem broad_vel (ha : a ∈ m.broad) :
    Soft (width w) a m.vel :=
  h.soft_vel h.nn (price_of_abs ((h.broad_bound ha).1.trans (by karith)))

theorem broad_dart (ha : a ∈ m.broad) :
    Soft (width w) a m.dart :=
  (h.soft_pole h.nn (h.front_launch ha)).comp stable_launch

omit [ArcTheory] [ElemTheory] in
theorem broad_time (ha : a ∈ m.broad) :
    Soft (width w) a (fun a => a 3) :=
  soft_coord h.nn (ha.2.trans (by karith))

theorem broad_flat (ha : a ∈ m.broad) :
    Stable (width w) a m.flat :=
  stable_launch.add ((h.broad_time ha).smul (h.broad_vel ha)).stable

end Tuned

end

/-! ## Flat derivatives -/

section
variable {A : Type} [Add A] [SMul K A] {x v : A} {f g : A → K} {b c : K}

theorem has_mul_left (hf : HasDifZ f x v b) (k : K) :
    HasDifZ (fun y => k * f y) x v (k * b) := by
  simpa only [zero_mul,zero_add] using (HasDifZ.const k).mul hf

theorem has_sq (hf : HasDifZ f x v b) :
    HasDifZ (fun y => f y ^ 2) x v (2 * f x * b) := by
  simpa using hf.pow 2

variable [ElemTheory]

theorem has_hypot (hf : HasDifZ f x v b) (hg : HasDifZ g x v c)
    (hx : 0 < f x ^ 2 + g x ^ 2) :
    HasDifZ (fun y => K.sqrt (f y ^ 2 + g y ^ 2)) x v
      ((f x * b + g x * c) / K.sqrt (f x ^ 2 + g x ^ 2)) := by
  have e (d : K) :
      (f x * b + g x * c) / d = (2 * f x * b + 2 * g x * c) / (2 * d) := by kring
  rw [e]
  exact ((has_sq hf).add (has_sq hg)).sqrt hx

theorem has_radius (hf : HasDifZ f x v b) :
    HasDifZ (fun y => radius (f y)) x v ((f x * b) / radius (f x)) := by
  simpa only [radius,mul_zero,zero_add] using
    has_hypot (.const 1000) hf (by karith [sq_nonneg (f x)])

end

section
variable [ElemTheory]

namespace Mount
variable (m)

/-- Flat velocity derivative in impact. -/
def spread (y : K) : Space K :=
  let r := radius y
  let d := 1000 * m.speed / r ^ 2
  ![0,0,-(y/r)*d,(1000/r)*d]

theorem has_vel (a v) :
    HasDifZ m.vel a v (v 2 • m.spread (a 2)) := by
  let y := a 2
  let r := radius y
  have hy := (HasDifZ.id (x := a) (v := v)).apply 2
  have hd := has_radius hy
  have hr : r ≠ 0 := (radius_pos _).ne'
  have hp : (v 2 • m.spread (a 2)) =
      ![0,0,(0*r - m.speed * 1000 * (y * v 2 / r))/r^2,
        (m.speed * v 2 * r - m.speed * y * (y * v 2 / r))/r^2] := by
    have hs : r ^ 2 = 1000 ^ 2 + y ^ 2 := radius_sq y
    refine funext (four (mul_zero _) (mul_zero _) ?_ ?_)
    · change v 2 * (-(y/r)*(1000*m.speed/r^2)) =
        (0*r - m.speed * 1000 * (y * v 2 / r))/r^2
      kring
    · change v 2 * ((1000/r)*(1000*m.speed/r^2)) =
        (m.speed * v 2 * r - m.speed * y * (y * v 2 / r))/r^2
      kring [hs,hr]
  rw [hp]
  exact has_vec (.const _) (.const _)
    ((HasDifZ.const (x := a) (v := v) (m.speed * 1000)).div hd hr)
    ((has_mul_left hy m.speed).div hd hr)

theorem has_flat (a v) :
    HasDifZ m.flat a v (launch v + (v 3 • m.vel a + a 3 • (v 2 • m.spread (a 2)))) :=
  (has_launch a v).add (((HasDifZ.id (x := a) (v := v)).apply 3).smul (m.has_vel a v))

/-- Differential of the pole, explicit to estimate variation. -/
def swing (x v : Space K) : Space K :=
  let X := 1000 + x 2
  let Y := x 3
  let d := depth x
  let u := (X * v 2 + Y * v 3) / d
  let s := -m.speed
  ![0,0,(s * v 2 * d - s * X * u) / d^2, (s * v 3 * d - s * Y * u) / d^2]

theorem has_pole (hx : Front x) (v) :
    HasDifZ m.pole x v (m.swing x v) := by
  have hu : HasDifZ (fun x => 1000 + x 2) x v (v 2) := by
    simpa only [zero_add] using
      (HasDifZ.const 1000).add ((HasDifZ.id (x := x) (v := v)).apply 2)
  have hv := (HasDifZ.id (x := x) (v := v)).apply 3
  have hd := has_hypot hu hv (by karith [hx.sq])
  exact has_vec (.const _) (.const _)
    ((has_mul_left hu _).div hd hx.nz) ((has_mul_left hv _).div hd hx.nz)

theorem pd_pole (hx : Front x) (i) :
    pd i m.pole x = m.swing x (Pi.single i 1) :=
  (m.has_pole hx _).difZ

end Mount

end

/-- Consequence of flat eikonal identity. -/
theorem Tuned.pd_pole_dot [ArcTheory] [ElemTheory]
    (h : Tuned w g m) (hp : 0 ≤ p) (hu : Pad p U) (hf : ∀ x ∈ U, Front x)
    (hx : x ∈ U) (i) :
    pd i m.pole x ⬝ᵥ (keta 4 *ᵥ m.pole x) = 0 := by
  have hd := has_pd ((h.reg_pole hp hu hf).atZ hx) i
  have e := (hd.dotZ ((HasDifZ.const (keta 4)).mulVecZ hd)).difZ
  have e' := pd_zero (hu.near hx) (fun y hy => h.pole_null (hf y hy)) i
  have eq := e.symm.trans e'
  rw [Matrix.zero_mulVec, zero_add] at eq
  have swap (u v : Space K) : u ⬝ᵥ (keta 4 *ᵥ v) = v ⬝ᵥ (keta 4 *ᵥ u) := by
    rw [eta_dot,eta_dot]; karith
  rw [swap (m.pole x)] at eq
  karith [eq]

/-! ## Pair estimates -/

variable {δ : K}

namespace Gap
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {x y : A} {i j : ℤ}

theorem normalize (h : Gap g δ i x y) :
    Gap g (δ * g.pow i) 0 x y :=
  ⟨by rw [g.zero, mul_one]; exact h.diff⟩

theorem scale (h : Gap g (δ * g.pow i) j x y) :
    Gap g δ (i+j) x y :=
  ⟨by rw [← g.mul, ← mul_assoc]; exact h.diff⟩

theorem one (h : Bound g i (x-y)) : Gap g 1 i x y :=
  ⟨by rw [one_mul]; exact h.val⟩

theorem bound (h : Gap g 1 i x y) : Bound g i (x-y) :=
  ⟨h.diff.trans_eq (one_mul _)⟩

variable [GenericTheory]

theorem plus {u v : A} (hx : Gap g δ i x y) (hu : Gap g δ j u v) :
    Gap g δ (min i j - 1) (x+u) (y+v) :=
  (hx.weaken (min_le_left ..)).add (hu.weaken (min_le_right ..))

theorem small {a b : K} (h : Gap g δ 0 a b) (ha : |a| ≤ 10) (hb : |b| ≤ 10) :
    Pair g δ (-1) a b :=
  (h.weaken (by decide)).pair
    (.basic _ (ha.trans (by karith))) (.basic _ (hb.trans (by karith)))

end Gap

variable [GenericTheory]

private theorem pair_depth (hx : Front x) (hy : Front y) (hd : Gap g δ 0 x y) :
    Pair g δ (-2) (1000 + x 2) (1000 + y 2) ∧ Pair g δ (-2) (x 3) (y 3) ∧
    Pair g δ (-7) (depth x) (depth y) := by
  have hu : Pair g δ (-2) (1000 + x 2) (1000 + y 2) :=
    (Pair.basic g hd.nn (by ksolve [])).add ((hd.apply 2).small hx.1 hy.1)
  have hv := ((hd.apply 3).small hx.2 hy.2).weaken (show (-2:ℤ) ≤ -1 by decide)
  exact ⟨hu,hv,(hu.sq.add hv.sq).sqrt hx.sq hy.sq⟩

namespace Tuned
variable (h : Tuned w g m)
include h

theorem pair_pole (hx : Front x) (hy : Front y) (hd : Gap g δ 0 x y) :
    Pair g δ (-13) (m.pole x) (m.pole y) := by
  obtain ⟨hu,hv,hw⟩ := pair_depth hx hy hd
  have hs := (Pair.basic g hd.nn h.speed_basic).neg
  exact Pair.vec ((Pair.basic g hd.nn (by ksolve [])).weaken (by decide))
    ((Pair.basic g hd.nn h.b_basic).neg.weaken (by decide))
    ((hs.mul hu).div hw hx.safe hy.safe) ((hs.mul hv).div hw hx.safe hy.safe)

theorem gap_pole (hx : Front x) (hy : Front y) {i} (hd : Gap g δ i x y) :
    Gap g δ (i + -13) (m.pole x) (m.pole y) :=
  (h.pair_pole hx hy hd.normalize).toGap.scale

theorem pair_pd_pole [ElemTheory] (hx : Front x) (hy : Front y)
    (hd : Gap g δ 0 x y) (i) :
    Pair g δ (-36) (pd i m.pole x) (pd i m.pole y) := by
  rw [m.pd_pole hx, m.pd_pole hy]
  obtain ⟨hu,hv,hr⟩ := pair_depth hx hy hd
  have hz : Bound g 0 (Pi.single i 1 : Space K) := ⟨by rw [size_axis,g.zero]⟩
  have hp := (hz.self hd.nn).apply 2
  have hq := (hz.self hd.nn).apply 3
  have hs := (Pair.basic g hd.nn h.speed_basic).neg
  have hl := ((hu.mul hp).add (hv.mul hq)).div hr hx.safe hy.safe
  have hx' : 0.01 ≤ depth x ^ 2 := (depth_sq x).symm ▸ hx.sq
  have hy' : 0.01 ≤ depth y ^ 2 := (depth_sq y).symm ▸ hy.sq
  exact Pair.vec (.zero hd.nn) (.zero hd.nn)
    ((((hs.mul hp).mul hr).minus ((hs.mul hu).mul hl)).div hr.sq hx' hy')
    ((((hs.mul hq).mul hr).minus ((hs.mul hv).mul hl)).div hr.sq hx' hy')

variable {a b : Space K}

theorem pair_dart (ha : a ∈ m.broad) (hb : b ∈ m.broad) (hd : Gap g δ 0 a b) :
    Pair g δ (-13) (m.dart a) (m.dart b) :=
  h.pair_pole (h.front_launch ha) (h.front_launch hb) (gap_launch hd)

theorem pair_vel (ha : a ∈ m.broad) (hb : b ∈ m.broad) (hd : Gap g δ 0 a b) :
    Pair g δ (-15) (m.vel a) (m.vel b) := by
  rw [m.vel_eq a, m.vel_eq b]
  exact (((Bound.eta g).self hd.nn).mulVec (h.pair_dart ha hb hd)).neg

end Tuned

theorem pair_time {a b : Space K} (ha : a ∈ m.broad) (hb : b ∈ m.broad)
    (hd : Gap g δ 0 a b) : Pair g δ (-1) (a 3) (b 3) :=
  (hd.apply 3).small (ha.2.trans (by karith)) (hb.2.trans (by karith))

theorem Tuned.gap_flat (h : Tuned w g m) {a b : Space K} (ha : a ∈ m.broad)
    (hb : b ∈ m.broad) (hd : Gap g δ 0 a b) :
    Gap g δ (-18) (m.flat a) (m.flat b) :=
  (gap_launch hd).plus ((pair_time ha hb hd).smul (h.pair_vel ha hb hd)).toGap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OFocusKnot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stave.Glimmer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Knot kinematics and wages

Proof for `KnotFrame.Theory`, null-direction coordinates in the
posed geometry.

For the kinematics we use the ruling row of the metric in frame
coordinates (the Rosen rule). To see that our samples parametrize, we
can use a simple test: two null vectors equal in all but the ruling
component, and not orthogonal to the ruling, are equal.

Measure the motion in core position. To calculate, we can switch
from the actual pose to a twin, using a single branch of the chart
that remains valid over the movements. We can then apply the pose
motion estimates in anchor coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KnotFrame

set_option autoImplicit false

noncomputable section
open scoped Ultra.Auction

section
open ZoomCalc Wing
open scoped Matrix

variable [Zoom]

namespace Kinematics
variable {f : KnotFrame} {b : ℝ}

section Algebra
variable (f)

theorem pair_add_right (u v w : K4) :
    f.pair u (v + w) = f.pair u v + f.pair u w := by
  rw [pair, flat, Matrix.mulVec_add, dotProduct_add]; rfl

theorem pair_add_left (u v w : K4) :
    f.pair (u + v) w = f.pair u w + f.pair v w :=
  add_dotProduct ..

theorem pair_smul_right (a : K) (u v : K4) :
    f.pair u (a • v) = a * f.pair u v := by
  rw [pair, flat, Matrix.mulVec_smul, dotProduct_smul]; rfl

theorem pair_smul_left (a : K) (u v : K4) :
    f.pair (a • u) v = a * f.pair u v :=
  smul_dotProduct ..

theorem y_add (u v : K4) : f.y (u + v) = f.y u + f.y v := by
  unfold y
  rw [Matrix.mulVec_add]
  rfl

theorem sharp_smul (a : K) (v : K4) : f.sharp (a • v) = a • f.sharp v :=
  Matrix.mulVec_smul ..

open Matrix

theorem entry {ι : Type} (M : Matrix (Fin 4) ι K) (i j : ι) :
    f.pair (M.col i) (M.col j) = (Mᵀ * f.m * M) i j := by
  rw [Matrix.mul_assoc]
  rfl

theorem pair_mulVec {ι : Type} [Fintype ι]
    (M : Matrix (Fin 4) ι K) (x y : ι → K) :
    f.pair (M *ᵥ x) (M *ᵥ y) = x ⬝ᵥ ((Mᵀ * f.m * M) *ᵥ y) := by
  simp only [← mulVec_mulVec]
  rw [dotProduct_mulVec x, vecMul_transpose]; rfl

theorem screen_col (i) :
    f.screen.col i = f.F.col (ys i) + f.pair f.minus (f.F.col (ys i)) • f.plus := rfl

theorem screen_coord (ξ) :
    f.screen *ᵥ ξ = ξ 0 • f.screen.col 0 + ξ 1 • f.screen.col 1 := by
  funext j
  simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

variable {f} (h : f.Legible b)
include h

theorem comm (u v) : f.pair u v = f.pair v u := by
  unfold pair flat
  rw [dotProduct_mulVec, ← h.symm.eq, vecMul_transpose, h.symm.eq, dotProduct_comm]

theorem flat_sharp (u) : f.flat (f.sharp u) = u := by
  rw [flat, sharp, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.m_det),
    one_mulVec]

theorem sharp_flat (u) : f.sharp (f.flat u) = u := by
  rw [sharp, flat, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.m_det),
    one_mulVec]

theorem rebuild (u : K4) : f.F *ᵥ f.F⁻¹ *ᵥ u = u := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.F_det), one_mulVec]

theorem inv_col (i) : f.F⁻¹ *ᵥ f.F.col i = Pi.single i 1 := by
  have hh : f.F *ᵥ Pi.single i 1 = f.F.col i := by simp
  rw [← hh, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.F_det), one_mulVec]

theorem rho_ne : f.rho ≠ 0 :=
  mul_ne_zero two_ne_zero h.low.ne_zero

theorem plus_row (v) : f.pair f.plus v = -((f.F⁻¹ *ᵥ v) 0) := by
  have hh := pair_mulVec f f.F (Pi.single 3 1) (f.F⁻¹ *ᵥ v)
  rw [rebuild h, mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct,
    one_mul] at hh
  rw [plus, hh]
  change f.mF 3 ⬝ᵥ _ = _
  rw [show f.mF 3 = Pi.single 0 (-1) from funext fun i => by
    simp only [h.rosen i, Pi.single_apply],
    single_dotProduct, neg_one_mul]

theorem plus_null : f.pair f.plus f.plus = 0 := by
  rw [plus, entry]
  exact h.rosen 3

theorem plus_screen (i) : f.pair f.plus (f.F.col (ys i)) = 0 := by
  rw [plus, entry]
  fin_cases i
  · exact h.rosen _
  · exact h.rosen _

theorem plus_sharp (p) : f.pair f.plus (f.sharp p) = -f.amp p := by
  rw [amp, neg_neg, pair, flat_sharp h, dotProduct_comm]

theorem amp_sharp (p) : (f.F⁻¹ *ᵥ f.sharp p) 0 = f.amp p :=
  neg_injective ((plus_row h _).symm.trans (plus_sharp h _))

theorem ruling_self (u) (a : K) :
    f.pair (u + a • f.plus) (u + a • f.plus) =
      f.pair u u + 2 * a * f.pair f.plus u := by
  simp only [pair_add_right, pair_add_left, pair_smul_right, pair_smul_left, plus_null h,
    comm h u f.plus]
  ring

theorem plus_normal :
    f.pair f.plus ((f.amp f.d)⁻¹ • f.sharp f.d) = -1 := by
  rw [pair_smul_right, plus_sharp h, mul_neg, inv_mul_cancel₀ h.low.ne_zero]

theorem plus_minus : f.pair f.plus f.minus = -1 := by
  simp only [minus, pair_add_right, plus_normal h]
  rw [pair_smul_right, plus_null h, mul_zero, add_zero]

theorem minus_null : f.pair f.minus f.minus = 0 := by
  simp only [minus, ruling_self h, plus_normal h]
  ring

theorem plus_scr (i) : f.pair f.plus (f.screen.col i) = 0 := by
  rw [screen_col, pair_add_right, pair_smul_right, plus_screen h, plus_null h, mul_zero, add_zero]

theorem minus_scr (i) : f.pair f.minus (f.screen.col i) = 0 := by
  rw [screen_col, pair_add_right, pair_smul_right, comm h f.minus f.plus, plus_minus h,
    mul_neg_one, add_neg_cancel]

theorem screen_mat : f.screenᵀ * f.m * f.screen = f.G := by
  ext i j
  rw [← entry, screen_col, pair_add_left, pair_smul_left, plus_scr h, mul_zero, add_zero,
    screen_col, pair_add_right, pair_smul_right, comm h _ f.plus, plus_screen h, mul_zero,
    add_zero, entry]
  rfl

theorem plus_ortho (ξ) : f.pair f.plus (f.screen *ᵥ ξ) = 0 := by
  simp only [screen_coord, pair_add_right, pair_smul_right, plus_scr h, mul_zero, add_zero]

theorem minus_ortho (ξ) : f.pair f.minus (f.screen *ᵥ ξ) = 0 := by
  simp only [screen_coord, pair_add_right, pair_smul_right, minus_scr h, mul_zero, add_zero]

theorem y_plus : f.y f.plus = 0 := by
  funext i
  rw [y, plus, inv_col h]
  fin_cases i <;> rfl

theorem y_col (i) : f.y (f.screen.col i) = Pi.single i 1 := by
  rw [screen_col, y_add, y_smul, y_plus h, smul_zero, add_zero]
  funext j
  rw [y, inv_col h]
  fin_cases i <;> fin_cases j <;> rfl

theorem y_screen (ξ) : f.y (f.screen *ᵥ ξ) = ξ := by
  rw [screen_coord, y_add, y_smul, y_smul, y_col h, y_col h]
  funext j
  fin_cases j <;> simp

theorem y_dir (ξ) : f.y (f.dir ξ) = f.y f.minus + ξ := by
  rw [dir, y_add, y_add, y_smul, y_screen h, y_plus h, smul_zero, add_zero]

theorem plus_dir (ξ) : f.pair f.plus (f.dir ξ) = -1 := by
  simp only [dir, pair_add_right, plus_minus h, plus_ortho h, pair_smul_right, plus_null h,
    mul_zero, add_zero]

theorem pair_dir (ξ) : f.pair (f.dir ξ) (f.dir ξ) = 0 := by
  rw [dir, ruling_self h]
  simp only [pair_add_right, plus_minus h, plus_ortho h, add_zero, pair_add_left, minus_null h,
    comm h (f.screen *ᵥ ξ) f.minus, minus_ortho h, zero_add, pair_mulVec, screen_mat h, rise]
  ring

theorem quad (p) : f.quad p = f.pair (f.sharp p) (f.sharp p) := by
  rw [KnotFrame.quad, pair, flat_sharp h, dotProduct_comm]

theorem sharp_send (ξ) : f.sharp (f.send ξ) = f.rho • f.dir ξ := by
  rw [send, sharp_smul, sharp_flat h]

theorem quad_send (ξ) : f.quad (f.send ξ) = 0 := by
  rw [quad h, sharp_send h, pair_smul_left, pair_smul_right, pair_dir h, mul_zero, mul_zero]

theorem amp_send (ξ) : f.amp (f.send ξ) = f.rho := by
  apply neg_injective
  rw [← plus_sharp h, sharp_send h, pair_smul_right, plus_dir h, mul_neg_one]

theorem angle_send (ξ) : f.angle (f.send ξ) = ξ := by
  rw [angle, sharp_send h, amp_send h, y_smul, inv_smul_smul₀ (rho_ne h), y_dir h,
    add_sub_cancel_left]

theorem send_zero : f.send 0 = (2 : K) • f.d + (f.quad f.d / f.amp f.d) • f.flat f.plus := by
  rw [send, dir_zero, quad h]
  simp only [minus, pair_smul_left, pair_smul_right, flat, mulVec_add, mulVec_smul]
  rw [← flat, flat_sharp h, smul_add, smul_smul, smul_smul, rho]
  congr 2 <;> field_simp [h.low.ne_zero]

/-- Null-vector uniqueness test. -/
theorem null_eq_null {u v}
    (hu : f.pair u u = 0) (hv : f.pair v v = 0)
    (hne : f.pair f.plus v ≠ 0)
    (hp : f.pair f.plus u = f.pair f.plus v)
    (hy : f.y u = f.y v) : u = v := by
  rw [plus_row h, plus_row h, neg_inj] at hp
  let a := (f.F⁻¹ *ᵥ u) 3 - (f.F⁻¹ *ᵥ v) 3
  have he : f.F⁻¹ *ᵥ u = f.F⁻¹ *ᵥ (v + a • f.plus) := by
    rw [plus, mulVec_add, mulVec_smul, inv_col h]
    funext i
    fin_cases i
    · simpa using hp
    · simpa using! congrFun hy 0
    · simpa using! congrFun hy 1
    · simp [a]
  have he' := congrArg (f.F.mulVec ·) he
  rw [rebuild h, rebuild h] at he'
  rw [he', ruling_self h, hv, zero_add, mul_eq_zero_iff_right hne,
    mul_eq_zero_iff_left two_ne_zero] at hu
  rw [he', hu, zero_smul, add_zero]

theorem null_eq {p} (hq : f.quad p = 0) (ha : f.amp p ≠ 0) :
    p = f.factor p • f.send (f.angle p) := by
  suffices hs : f.sharp (f.factor p • f.send (f.angle p)) = f.sharp p by
    rw [← flat_sharp h (f.factor p • _), hs, flat_sharp h]
  rw [sharp_smul, sharp_send h, smul_smul, factor, div_mul_cancel₀ _ (rho_ne h)]
  apply null_eq_null h
  · rw [pair_smul_left, pair_smul_right, pair_dir h, mul_zero, mul_zero]
  · rwa [← quad h]
  · rwa [plus_sharp h, neg_ne_zero]
  · rw [plus_sharp h, pair_smul_right, plus_dir h, mul_neg_one]
  · rw [y_smul, y_dir h, angle, add_sub_cancel, smul_inv_smul₀ ha]

theorem laws : f.Laws where
  rho_ne := rho_ne h
  plus_null := plus_null h
  plus_row := plus_row h
  minus_null := minus_null h
  pair_null := (comm h _ _).trans (plus_minus h)
  plus_ortho := plus_ortho h
  minus_ortho := minus_ortho h
  screen := screen_mat h
  y_screen := y_screen h
  pair_dir := pair_dir h
  y_dir := y_dir h
  amp_sharp := amp_sharp h
  quad_send := quad_send h
  amp_send := amp_send h
  sharp_send := sharp_send h
  send_zero := send_zero h
  angle_send := angle_send h
  null_eq := null_eq h

end Algebra

/-! ## Prices

Temporarily require less than the Rosen and determinant conditions.
Thus we can still use the estimates even if we perturb the frame and
lose exact Rosen structure.
-/

structure Bounds (f : KnotFrame) (b : ℝ) : Prop extends f.Test b where
  nonneg : 0 ≤ b
  m : Price (-b) f.m
  mi : Price (-b) f.m⁻¹
  F : Price (-10 * b) f.F

theorem bounds (h : f.Legible b) : Bounds f b where
  mi := h.m_inv
  __ := h

namespace Bounds
variable (h : Bounds f b)
include h

theorem col (i) : Price (-10 * b) (f.F.col i) :=
  fun j => h.F.entry j i

theorem plus : Price (-10 * b) f.plus :=
  h.col 3

theorem amp {w p} (hp : Price w p) : Price (w - 10 * b) (f.amp p) := by
  unfold KnotFrame.amp
  zprice [hp, h.plus]

theorem rho_low : Low b f.rho := by
  unfold rho
  zprice [h.low]

theorem rho : Price (-11 * b) f.rho := by
  unfold KnotFrame.rho
  zprice [h.amp h.price]

theorem normal : Price (-3 * b) ((f.amp f.d)⁻¹ • f.sharp f.d) := by
  unfold sharp
  zprice [h.low, h.mi, h.price]

theorem square {v} (hv : Price (-3 * b) v) :
    Price (-7 * b) (f.pair v v) := by
  unfold pair flat
  zprice [hv, h.m]

theorem minus : Price (-17 * b) f.minus := by
  dsimp only [KnotFrame.minus]
  zprice [h.normal, h.square h.normal, h.plus, h.nonneg]

theorem scr_cancel (i) :
    Price (-28 * b) (f.pair f.minus (f.F.col i)) := by
  unfold pair flat
  zprice [h.minus, h.col i, h.m]

theorem screen : Price (-38 * b) f.screen := by
  have col (i) : Price (-38 * b) (f.screen.col i) := by
    rw [screen_col]
    zprice [h.col (ys i), h.scr_cancel (ys i), h.plus, h.nonneg]
  exact fun i j => (col j).apply i

theorem G : Price (-21 * b) f.G := by
  have hm : Price (-21 * b) f.mF := by
    unfold mF
    zprice [h.m, h.F]
  exact fun i j => hm.entry _ _

theorem rise {p ξ} (hx : Price (-p) ξ) :
    Price (-2 * p - 21 * b) (f.rise ξ) := by
  unfold KnotFrame.rise
  zprice [hx, h.G]

theorem dir {p ξ} (hp : 0 ≤ p) (hx : Price (-p) ξ) :
    Price (-2 * p - 38 * b) (f.dir ξ) := by
  unfold KnotFrame.dir
  zprice [hp, hx, h.minus, h.screen, h.rise hx, h.plus, h.nonneg]

theorem send {p ξ} (hp : 0 ≤ p) (hx : Price (-p) ξ) :
    Price (-2 * p - 50 * b) (f.send ξ) := by
  unfold KnotFrame.send flat
  zprice [h.rho, h.m, h.dir hp hx]

theorem factor {w p} (hp : Price w p) : Price (w - 11 * b) (f.factor p) := by
  unfold KnotFrame.factor
  zprice [h.amp hp, h.rho_low]

end Bounds

theorem Bounds.rise_lip {p q : ℝ} {ξ ζ : Y}
    (h : Bounds f b) (hx : Price (-p) ξ) (hz : Price (-p) ζ) (hΔ : Price q (ξ - ζ)) :
    Price (q - p - 21 * b) (f.rise ξ - f.rise ζ) := by
  have e :
      f.rise ξ - f.rise ζ = ((ξ - ζ) ⬝ᵥ (f.G *ᵥ ξ) + ζ ⬝ᵥ (f.G *ᵥ (ξ - ζ))) / 2 := by
    rw [KnotFrame.rise, KnotFrame.rise, ← sub_div, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
      sub_add_sub_cancel]
  rw [e]
  zprice [hx, hz, hΔ, h.G]

theorem Bounds.dir_lip {p q : ℝ} {ξ ζ : Y} (h : Bounds f b)
    (hp : 0 ≤ p) (hx : Price (-p) ξ) (hz : Price (-p) ζ) (hΔ : Price q (ξ - ζ)) :
    Price (q - p - 38 * b) (f.dir ξ - f.dir ζ) := by
  rw [KnotFrame.dir, KnotFrame.dir, add_sub_add_comm, add_sub_add_left_eq_sub,
    ← sub_smul, ← Matrix.mulVec_sub]
  zprice [hp, hΔ, h.screen, h.plus, h.rise_lip hx hz hΔ, h.nonneg]

theorem Bounds.send_lip {p q : ℝ} {ξ ζ : Y} (h : Bounds f b)
    (hp : 0 ≤ p) (hx : Price (-p) ξ) (hz : Price (-p) ζ) (hΔ : Price q (ξ - ζ)) :
    Price (q - p - 50 * b) (f.send ξ - f.send ζ) := by
  rw [KnotFrame.send, KnotFrame.send, ← smul_sub, flat, flat, ← Matrix.mulVec_sub]
  zprice [h.rho, h.m, h.dir_lip hp hx hz hΔ]

theorem price_angle {w p} (h : f.Legible b)
    (hw : 0 ≤ w) (hp : Price (-w) p) (hl : Low w (f.amp p)) :
    Price (-2 * w - 27 * b) (f.angle p) := by
  have hy {v t} (hv : Price t v) : Price (t - 10 * b) (f.y v) := by
    have hF : Price (t - 10 * b) (f.F⁻¹ *ᵥ v) := by zprice [h.F_inv, hv]
    exact fun i => hF.apply (ys i)
  unfold angle sharp
  zprice [hy (h.m_inv.mulVec hp), hl, hy (bounds h).minus, hw, h.nonneg]

theorem valid (h : f.Legible b) (hann : Hol f.send Set.univ) :
    f.Valid b where
  legible := h
  toLaws := laws h
  rho_low := (bounds h).rho_low
  rho := (bounds h).rho
  minus := (bounds h).minus.mono (by unfold fee; aprice [h.nonneg])
  screen_price := (bounds h).screen.mono (by unfold fee; aprice [h.nonneg])
  dir hp hx := ((bounds h).dir hp hx).mono (by unfold fee; aprice [h.nonneg])
  send hp hx := ((bounds h).send hp hx).mono (by unfold fee; aprice [h.nonneg])
  lip hp hx hz _ hΔ :=
    ((bounds h).send_lip hp hx hz hΔ).mono (by unfold fee; aprice [h.nonneg])
  angle hw hp hl := (price_angle h hw hp hl).mono (by unfold fee; aprice [h.nonneg])
  factor hp := ((bounds h).factor hp).mono (by unfold fee; aprice [h.nonneg])
  send_hol := hann

/-! ## Joint lifts -/

variable {A R : Type} [Reps A R]

structure LiftOK (f : A → KnotFrame) (S : Set A) : Prop where
  m : LiftsOn (fun t => (f t).m) S
  mi : LiftsOn (fun t => (f t).m⁻¹) S
  F : LiftsOn (fun t => (f t).F) S
  d : LiftsOn (fun t => (f t).d) S
  ne : ∀ t ∈ S, (f t).amp (f t).d ≠ 0

namespace LiftOK

variable {S : Set A}

theorem lift_dot {ι : Type} [Fintype ι] {u v : A → ι → K}
    (hu : LiftsOn u S) (hv : LiftsOn v S) :
    LiftsOn (fun t => u t ⬝ᵥ v t) S :=
  .sum fun i _ => (hu.apply i).mul (hv.apply i)

variable {f : A → KnotFrame} (h : LiftOK f S)
include h

theorem col (i) : LiftsOn (fun t => (f t).F.col i) S :=
  .pi fun j => h.F.entry j i

theorem plus : LiftsOn (fun t => (f t).plus) S := h.col _

theorem amp : LiftsOn (fun t => (f t).amp (f t).d) S := (lift_dot h.d h.plus).neg

theorem rho : LiftsOn (fun t => (f t).rho) S := .mul (.const _) h.amp

theorem rhoi : LiftsOn (fun t => (f t).rho⁻¹) S :=
  h.rho.inv fun t ht => mul_ne_zero two_ne_zero (h.ne t ht)

theorem pair {u v} (hu : LiftsOn u S) (hv : LiftsOn v S) :
    LiftsOn (fun t => (f t).pair (u t) (v t)) S :=
  lift_dot hu (h.m.mulVec hv)

theorem minus : LiftsOn (fun t => (f t).minus) S := by
  have v := (h.amp.inv h.ne).smul (h.mi.mulVec h.d)
  exact v.add (((h.pair v v).div (.const _) (fun _ _ => two_ne_zero)).smul h.plus)

theorem screen : LiftsOn (fun t => (f t).screen) S :=
  .matrix fun i j => (h.F.entry i _).add
    ((h.pair h.minus (h.col (ys j))).mul (h.plus.apply i))

theorem G : LiftsOn (fun t => (f t).G) S :=
  .matrix fun i j => by
    show LiftsOn (fun t => ((f t).Fᵀ * (f t).m * (f t).F) (ys i) (ys j)) S
    simp only [← entry]
    exact h.pair (h.col _) (h.col _)

theorem send {ξ} (hx : LiftsOn ξ S) :
    LiftsOn (fun t => (f t).send (ξ t)) S := by
  have hr : LiftsOn (fun t => (f t).rise (ξ t)) S :=
    (lift_dot hx (h.G.mulVec hx)).div (.const _) (fun _ _ => two_ne_zero)
  have hd := (h.minus.add (h.screen.mulVec hx)).add (hr.smul h.plus)
  exact h.rho.smul (h.m.mulVec hd)

theorem joint : LiftsOn (fun z => (f z.1).send z.2) (S ×ˢ Set.univ) := by
  have fst : LiftOK (fun z : A × Y => f z.1) (S ×ˢ Set.univ) :=
    ⟨h.m.comp LiftsOn.id.fst (fun _ hx => hx.1), h.mi.comp LiftsOn.id.fst (fun _ hx => hx.1),
      h.F.comp LiftsOn.id.fst (fun _ hx => hx.1), h.d.comp LiftsOn.id.fst (fun _ hx => hx.1),
      fun _ hx => h.ne _ hx.1⟩
  exact fst.send LiftsOn.id.snd

end LiftOK

/-! ## Wages on an arc -/

theorem arc_dot {ι : Type} [Fintype ι] {u v : K → ι → K}
    (hu : Arc u) (hv : Arc v) : Arc (fun t => u t ⬝ᵥ v t) :=
  Arc.sum fun i _ => (hu.apply i).mul (hv.apply i)

theorem arc_mv {ι κ : Type} [Fintype κ] {M : K → Matrix ι κ K} {v : K → κ → K}
    (hM : Arc M) (hv : Arc v) : Arc (fun t => M t *ᵥ v t) :=
  fun i => arc_dot (hM i) hv

theorem half {u : K → K} (hu : Arc u) : Arc (fun t => u t / 2) := by
  simp only [div_eq_mul_inv]
  exact hu.mul (.const _)

theorem amp_arc {f : K → KnotFrame}
    (hF : Arc (fun t => (f t).F)) (hd : Arc (fun t => (f t).d)) :
    Arc (fun t => (f t).amp (f t).d) :=
  (arc_dot hd (fun j => hF.entry j 3)).neg

structure ArcOK (f : K → KnotFrame) : Prop where
  m : Arc (fun t => (f t).m)
  mi : Arc (fun t => (f t).m⁻¹)
  F : Arc (fun t => (f t).F)
  d : Arc (fun t => (f t).d)
  ampi : Arc (fun t => ((f t).amp (f t).d)⁻¹)

namespace ArcOK

variable {f : K → KnotFrame} (h : ArcOK f)
include h

theorem col (i) : Arc (fun t => (f t).F.col i) :=
  fun j => h.F.entry j i

theorem plus : Arc (fun t => (f t).plus) := h.col _

theorem rho : Arc (fun t => (f t).rho) := .mul (.const _) (amp_arc h.F h.d)

theorem rhoi : Arc (fun t => (f t).rho⁻¹) := by
  simp only [KnotFrame.rho, mul_inv_rev]
  exact h.ampi.mul (.const _)

theorem pair {u v} (hu : Arc u) (hv : Arc v) :
    Arc (fun t => (f t).pair (u t) (v t)) :=
  arc_dot hu (arc_mv h.m hv)

theorem minus : Arc (fun t => (f t).minus) := by
  have v := h.ampi.smul (arc_mv h.mi h.d)
  exact v.add ((half (h.pair v v)).smul h.plus)

theorem screen : Arc (fun t => (f t).screen) :=
  fun i j => (h.F.entry i _).add ((h.pair h.minus (h.col (ys j))).mul (h.plus.apply i))

theorem G : Arc (fun t => (f t).G) := by
  intro i j
  show Arc (fun t => ((f t).Fᵀ * (f t).m * (f t).F) (ys i) (ys j))
  simp only [← entry]
  exact h.pair (h.col _) (h.col _)

theorem send {ξ} (hx : Arc ξ) :
    Arc (fun t => (f t).send (ξ t)) := by
  have hr := half (arc_dot hx (arc_mv h.G hx))
  have hd := (h.minus.add (arc_mv h.screen hx)).add (hr.smul h.plus)
  exact h.rho.smul (arc_mv h.m hd)

end ArcOK

theorem valid_of_legible (h : f.Legible b) : f.Valid b := by
  have hf : ArcOK (fun _ => f) := ⟨.const _, .const _, .const _, .const _, .const _⟩
  exact valid h (fun _ hg _ => hf.send hg)

end Kinematics
end

/-! ## Pose movements -/

section
open ZoomCalc DSL Wing Stave
open scoped Matrix

variable [Zoom]

namespace Family

variable {σ : Type} {r : Gear} {u : Family σ}

structure Ground (u : Family σ) (r : Gear) : Prop where
  valid : r.Valid
  rich (v) : (u.wing v).Rich r (u.g v)
  varies : Varies r u.g u.wing
  chart : Chart.Quality r.b r.b (fun v => (u.wing v).chart)
  g : UniformZ r.b (Function.uncurry u.g)
  gi : UniformZ r.b (fun z : (σ → K) × K4 => (u.g z.1 z.2)⁻¹)

namespace Ground

theorem nn (h : Ground u r) : 0 ≤ r.b := h.valid.η_nonneg.trans h.valid.η_le

variable (h : Ground u r)
include h

theorem posed {q} (hq : q ∈ u.area r) :
    (u.wing q.2.1).Posed r (u.g q.2.1) q.1 q.2.2 :=
  (h.rich _).posed hq.1 hq.2

theorem legible {q} (hq : q ∈ u.region r) :
    (u.pose q).Legible r.b where
  toTest := hq.2
  nonneg := h.nn
  symm := (h.rich _).nominal.symm _
  rosen := (h.posed hq.1).rosen
  m_det := ((h.rich _).nominal.det_low _).ne_zero
  F_det := (h.posed hq.1).frame_low.ne_zero
  m := (h.rich _).nominal.price _
  m_inv := (h.rich _).nominal.inv_price _
  F := (h.posed hq.1).frame.mono (by aprice [h.nn])
  F_inv := (h.posed hq.1).frame_inv.mono (by aprice [h.nn])

end Ground

/-! ## Extra variables for knot calculation

We enlarge our set of frames, allowing perturbations of the position and
matrix as independent variables. This allows extracting movement prices
by Schwarz. The pointwise estimates in `Kinematics` apply.
-/

abbrev Inputs (σ : Type) := ((σ → K) × K4) × M4

def wide (u : Family σ) (x : Inputs σ) : KnotFrame :=
  ⟨x.2, u.g x.1.1 x.1.2, u.d⟩

def atPose (u : Family σ) (q : Site σ) : Inputs σ :=
  ((q.2.1, (u.wing q.2.1).hit q.1 q.2.2), (u.pose q).F)

namespace Ground
open Kinematics

variable {o : Site σ} {x : Inputs σ}
variable (h : Ground u r) (ho : o ∈ u.region r)
include h ho

omit h in
theorem amp (hx : x ∈ disc (2 * r.b) (u.atPose o)) :
    High r.b ((u.wide x).amp u.d - (u.pose o).amp u.d) := by
  have hz : High (2 * r.b) ((u.wide x).plus - (u.pose o).plus) := by
    obtain ⟨p, hp, hz⟩ := (mem_disc.mp hx).snd
    exact ⟨p, hp, fun i => hz.entry i 3⟩
  have hd : Price (-r.b) u.d := ho.2.price
  rw [KnotFrame.amp, KnotFrame.amp, ← neg_sub', ← dotProduct_sub]
  zprice [hd, hz]

theorem bounds (hx : x ∈ disc (2 * r.b) (u.atPose o)) :
    Bounds (u.wide x) r.b where
  price := ho.2.price
  low := by
    change Low _ ((u.wide x).amp u.d)
    have ho' : Low r.b ((u.pose o).amp u.d) := ho.2.low
    simpa only [add_sub_cancel] using ho'.add (amp ho hx)
  nonneg := h.nn
  m := (h.rich _).nominal.price _
  mi := (h.rich _).nominal.inv_price _
  F := by
    have hz : High (2 * r.b) ((u.wide x).F - (u.pose o).F) := (mem_disc.mp hx).snd
    rw [← sub_add_cancel (u.wide x).F (u.pose o).F]
    exact (hz.price.mono (by aprice [h.nn])).add (h.legible ho).F

variable [ArcTheory]

theorem arcOK {a : K → Inputs σ} (ha : Arc a)
    (hm : Set.MapsTo a delta (disc (2 * r.b) (u.atPose o))) :
    ArcOK (fun t => u.wide (a t)) := by
  have hm' : Set.MapsTo (fun t => (a t).1) delta (disc r.b (u.atPose o).1) :=
    fun _ ht => (mem_disc.mp (hm ht)).fst.mono (by aprice [h.nn])
  refine ⟨(h.g.hol _) ha.fst hm', (h.gi.hol _) ha.fst hm', ha.snd, .const _, ?_⟩
  have hamp : Arc (fun t => (u.wide (a t)).amp u.d) :=
    amp_arc (f := fun t => u.wide (a t)) ha.snd (.const _)
  have hn := hm zero_mem_delta
  exact hamp.inv_of_price_sub (fun _ ht =>
    ((amp ho (hm ht)).sub_trans (amp ho hn).sub_symm).price)
    (h.bounds ho hn).low

theorem send_move [Finite σ] {p : ℝ} (hp : 2 * r.b ≤ p)
    (hx : High p (x - u.atPose o)) {ξ} (hξ : Price 0 ξ) :
    High (p - 52 * r.b) ((u.wide x).send ξ - (u.pose o).send ξ) := by
  have hh : Hol (fun x => (u.wide x).send ξ) (disc (2 * r.b) (u.atPose o)) :=
    fun _ ha hm => (h.arcOK ho ha hm).send (.const _)
  have hy : Price (-0) ξ := by rwa [neg_zero]
  exact (hh.high_sub_disc (fun _ hx => (h.bounds ho hx).send le_rfl hy)
    (hx.mono hp) mem_disc_self hx).mono (by aprice [])

end Ground

/-! ## Wage from movements of posed data -/

structure Walks (u : Family σ) (r : Gear) (s : ℝ) (o : Site σ) : Prop where
  ground : Ground u r
  width : fee r.b ≤ s
  pitch : 2 * s ≤ r.pitch
  site : o ∈ u.region r
  window : o.1 ∈ r.window

namespace Walks
open Kinematics

variable {s : ℝ} {o : Site σ}

/-- Conditions on the posed data on the oval. -/
structure Good (u : Family σ) (r : Gear) (s : ℝ) (o : Site σ) : Prop where
  hol : Hol u.atPose (u.oval r s o)
  area : u.oval r s o ⊆ u.area r
  move {q} : q ∈ u.oval r s o → High (s - 200 * r.b) (u.atPose q - u.atPose o)

variable (w : Walks u r s o)
include w

theorem tenK : 10 ^ 4 * r.b ≤ s := w.width

theorem enough : 2 * r.b ≤ s - 200 * r.b := by aprice [w.tenK, w.ground.nn]

theorem wage_of_good [ArcTheory] [Finite σ] (g : Good u r s o) :
    u.Wage r s o := by
  have hs : Set.MapsTo u.atPose (u.oval r s o) (disc (2 * r.b) (u.atPose o)) :=
    fun _ hq => (g.move hq).mono w.enough
  have ok {p : K → Site σ} (ha : Arc p) (hm : Set.MapsTo p delta (u.oval r s o)) :
      ArcOK (fun t => u.pose (p t)) :=
    w.ground.arcOK w.site (g.hol ha hm) (fun _ ht => hs (hm ht))
  exact {
    sub := fun _ hq => ⟨g.area hq, (w.ground.bounds w.site (hs hq)).toTest⟩
    rho := fun _ ha hm => (ok ha hm).rho
    rho_inv := fun _ ha hm => (ok ha hm).rhoi
    minus := fun _ ha hm => (ok ha hm).minus
    screen := fun _ ha hm => (ok ha hm).screen
    send := fun _ ha hm => (ok ha.fst (fun _ ht => (hm ht).1)).send ha.snd
    move hq hx := (w.ground.send_move w.site w.enough (g.move hq) hx).mono
      (by unfold fee; aprice [w.ground.nn])
  }

/-! ## Walking -/

open Stave.Glimmer

variable {q : Site σ}

omit w in
theorem self : o ∈ u.oval r s o :=
  ⟨mem_disc_self, mem_disc_self, mem_disc_self, mem_disc_self⟩

theorem floor : r.b ≤ s := by aprice [w.tenK, w.ground.nn]

theorem xy (hq : q ∈ u.oval r s o) : q.2 ∈ disc r.b o.2 :=
  (mem_disc.mp (disc_anti w.floor hq.2.1)).pair (mem_disc.mp hq.2.2.1)

theorem area (hq : q ∈ u.oval r s o) : q ∈ u.area r :=
  ⟨window_disc w.ground.valid w.window hq.1,
   (w.ground.varies.motion w.site.1.2 (w.xy hq) (mem_disc.mp (w.xy hq)).price).lit⟩

theorem hit_small (hq : q ∈ u.oval r s o) :
    High s ((u.atPose q).1.2 - u.core q) :=
  (w.ground.posed (w.area hq)).hit_small.high (by
    aprice [w.pitch, w.ground.valid.lt_pitch, w.ground.nn])

theorem position_move (hq : q ∈ u.oval r s o) :
    High s ((u.atPose q).1 - (u.atPose o).1) :=
  (mem_disc.mp hq.2.1).pair
    (((w.hit_small hq).sub_trans (mem_disc.mp hq.2.2.2)).sub_trans
      (w.hit_small self).sub_symm)

theorem position_hol : Hol (fun q => (u.atPose q).1) (u.oval r s o) :=
  Hol.id.snd.fst.pair ((w.ground.varies.hit.hol o.1 o.2).mono
    (fun _ hq => ⟨hq.1, w.xy hq⟩))

/-! ### Changing to a twin anchor -/

def base (u : Family σ) (q : Site σ) := (q.2.1, u.core q)

def twin (u : Family σ) (j : Branch) (q : Site σ) :=
  (q.2.1, (u.wing q.2.1).chart.back j (u.core q))

omit w in
theorem base_s (hq : q ∈ u.oval r s o) : base u q ∈ disc s (base u o) :=
  (mem_disc.mp hq.2.1).pair (mem_disc.mp hq.2.2.2)

theorem base_b (hq : q ∈ u.oval r s o) : base u q ∈ disc r.b (base u o) :=
  disc_anti w.floor (base_s hq)

theorem base_hol : Hol (base u) (u.oval r s o) :=
  Hol.id.snd.fst.pair ((w.ground.chart.pos.hol o.2).comp Hol.id.snd (fun _ => w.xy))

theorem twin_hol (j) : Hol (twin u j) (u.oval r s o) :=
  let h := ((w.ground.chart.back j).hol (base u o)).comp w.base_hol (fun _ => w.base_b)
  (w.base_hol.fst.pair h : _)

theorem pad : Bright ((u.wing o.2.1).chart.pad (u.core o)) :=
  pad_lit (w.ground.chart.legal _) w.site.1.2

variable [ArcTheory] [Finite σ] {j : Branch}
variable (hj : Bright ((u.wing o.2.1).chart.share j (u.core o)))
include hj

theorem twin_move (hq : q ∈ u.oval r s o) :
    twin u j q ∈ disc (s - r.b) (twin u j o) := by
  have h := back_disc (x := base u o) (y := base u q)
    w.ground.chart w.pad hj w.floor (base_s hq)
  rw [disc_prod]
  exact ⟨disc_anti (sub_le_self _ w.ground.nn) hq.2.1, h⟩

theorem mate (hq : q ∈ u.oval r s o) :
    (u.wing q.2.1).Mate q.2.2 (twin u j q).2 :=
  mate_back (w.ground.chart.legal _) (w.area hq).2
    (move_share (x := base u o) (y := base u q) w.ground.chart hj (w.base_b hq))

theorem frame_eq (hq : q ∈ u.oval r s o) :
    (u.atPose q).2 = (u.wing q.2.1).frame 0 q.1 (twin u j q).2 :=
  ((w.ground.rich _).twins (w.mate hj hq)).frame 0 (by rw [sub_self]; exact IntK.zero)

omit hj [ArcTheory] [Finite σ] in
theorem twin_width : 100 * r.b ≤ s - r.b := by
  aprice [w.tenK, w.ground.nn]

theorem frame_hol : Hol (fun q => (u.atPose q).2) (u.oval r s o) := by
  have ht := (w.ground.varies.posed_hol w.window (w.mate hj self).right).frame
  have hh := ht.comp (Hol.id.fst.pair (w.twin_hol j))
    (fun _ hq => ⟨hq.1, disc_anti w.twin_width (w.twin_move hj hq)⟩)
  exact hh.congr (fun _ hq => (w.frame_eq hj hq).symm)

theorem frame_small (hq : q ∈ u.oval r s o) :
    High s ((u.atPose q).2 - (u.wing q.2.1).frame 0 0 (twin u j q).2) := by
  rw [w.frame_eq hj hq]
  exact ((w.ground.rich _).posed (w.area hq).1 (w.mate hj hq).right).frame_small.high
    (by aprice [w.pitch, w.ground.valid.lt_pitch, w.ground.nn])

theorem frame_move (hq : q ∈ u.oval r s o) :
    High (s - 200 * r.b) ((u.atPose q).2 - (u.atPose o).2) := by
  have hh := core_move_joint (x := twin u j o) w.ground.rich w.ground.varies
    (w.mate hj self).right w.twin_width (w.twin_move hj hq)
  have hl : s - 200 * r.b ≤ s := by aprice [w.ground.nn]
  exact ((w.frame_small hj hq).mono hl).sub_trans
    ((hh.mono (by aprice [w.ground.nn])).sub_trans ((w.frame_small hj self).mono hl).sub_symm)

omit hj in
theorem wage : u.Wage r s o := by
  obtain ⟨_, hj⟩ := exists_share (w.ground.chart.legal _) w.pad
  apply w.wage_of_good
  exact {
    hol := w.position_hol.pair (w.frame_hol hj)
    area := fun _ => w.area
    move hq :=
      have hl : s - 200 * r.b ≤ s := by aprice [w.ground.nn]
      ((w.position_move hq).mono hl).pair (w.frame_move hj hq)
  }

end Walks

/-! ## Assembly -/

open Kinematics

theorem Ground.frame_lifts [ArcTheory] (h : Ground u r) :
    LiftsOn (fun q => (u.pose q).F) (u.region r) :=
  (Glimmer.lifts_frame (r := r) (S := u.region r)
    (F := fun q => u.wing q.2.1) (Z := Prod.fst) (Y := fun q => q.2.2)
    (G := fun q => u.g q.2.1)
    (fun _ hq => h.posed hq.1) (h.varies.jac.lifts.restrict _) (h.varies.adapt.lifts.restrict _) : _)

theorem Ground.lifts [ArcTheory] (h : Ground u r) :
    LiftOK u.pose (u.region r) := by
  have hx : LiftsOn (fun q => (u.atPose q).1) (u.region r) :=
    LiftsOn.id.snd.fst.pair (h.varies.hit.lifts.restrict _)
  exact {
    m := (hx.post h.g.lifts : _)
    mi := (hx.post h.gi.lifts : _)
    F := h.frame_lifts
    d := .const _
    ne := fun _ hq => hq.2.low.ne_zero
  }

theorem Ground.ready [ArcTheory] [Finite σ] (h : Ground u r) : u.Ready r where
  valid hq := valid_of_legible (h.legible hq)
  rho := h.lifts.rho
  rho_inv := h.lifts.rhoi
  minus := h.lifts.minus
  screen := h.lifts.screen
  send := h.lifts.joint
  wage hw hp ho hz := Walks.wage ⟨h, hw, hp, ho, hz⟩

end Family

end

section
open ZoomCalc

public theorem theory [ArcTheory] [Stave.Theory] : Theory where
  valid := Kinematics.valid_of_legible
  ready quality e _ := Family.Ground.ready {
    valid := (quality.rich 0).valid
    rich v := (quality.rich v).pen e
    varies := quality.varies e
    chart := (quality.wing e).chart
    g := quality.nominal
    gi := quality.nominal_inv
  }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.KnotFrame.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KnotFrame

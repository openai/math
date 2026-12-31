module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitTrack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorRotor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The elementary canonical chart

Course of a great circle in polar coordinates. Proof of `TrackTheory`,
including estimates and analytic properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped KArith

open G ZoomCalc Set
open ZoomCalc.Cart (size)
open scoped FastAdd

variable [Zoom]

/-! Optional instance aliases for the concrete cylinder and phase shapes
used heavily below. Cache multi-step instance paths to save build time. -/

namespace CourseInstances

local macro "cache_shape " t:term : command =>
  `(
    @[reducible] scoped instance (priority := 1001) : AddCommGroup ($t) := inferInstance
    @[reducible] scoped instance (priority := 1001) : AddCommMonoid ($t) := inferInstance
    @[reducible] scoped instance (priority := 1001) : Module K ($t) := inferInstance
    @[reducible] scoped instance (priority := 1001) : Prices ($t) := inferInstance
    @[reducible] scoped instance (priority := 1001) : Arcs ($t) := inferInstance
    @[reducible] scoped instance (priority := 1001) : Cart ($t) := inferInstance)

cache_shape K
cache_shape K × K
cache_shape (K × K) × K
cache_shape K × (K × K) × K
cache_shape Label K
cache_shape Cylinder K
cache_shape Rolls K
cache_shape (Fin 3 → K)
cache_shape TS K

scoped instance (priority := 1001) : AddLeftMono K := inferInstance
scoped instance (priority := 1001) : AddRightMono K := inferInstance
scoped instance (priority := 1001) : PosMulMono K := inferInstance
scoped instance (priority := 1001) : MulPosMono K := inferInstance

end CourseInstances
open scoped CourseInstances

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {ι : Type} [Finite ι]
variable {b c : K}

/-- Elementwise absolute bound, for dot notation. -/
def Small (b : K) (x : A) := size x ≤ b

theorem Small.self (x : A) : Small (size x) x := le_rfl

theorem Small.mono {x : A} (h : Small b x) (g : b ≤ c) : Small c x := le_trans h g

variable [GenericAPI.SizeTheory]

namespace Small

theorem abs {x : K} (h : Small b x) : |x| ≤ b := Cart.size_k x ▸ (show size x ≤ b from h)

theorem k {x : K} (h : |x| ≤ b) : Small b x :=
  le_trans (Cart.size_k x).le h

theorem fst {x : A × B} (h : Small b x) : Small b x.1 :=
  let g := Cart.size_le_iff.mp h
  Cart.size_le_iff.mpr ⟨g.1, fun i => g.2 (Sum.inl i)⟩

theorem snd {x : A × B} (h : Small b x) : Small b x.2 :=
  let g := Cart.size_le_iff.mp h
  Cart.size_le_iff.mpr ⟨g.1, fun i => g.2 (Sum.inr i)⟩

theorem pair {x : A} {y : B} (h : Small b x) (g : Small b y) : Small b (x,y) := by
  refine Cart.size_le_iff.mpr ⟨(Cart.size_le_iff.mp h).1, ?_⟩
  rintro (i|j)
  · exact (Cart.size_le_iff.mp h).2 i
  · exact (Cart.size_le_iff.mp g).2 j

theorem app {x : ι → A} (h : Small b x) (i : ι) : Small b (x i) :=
  let g := Cart.size_le_iff.mp h
  Cart.size_le_iff.mpr ⟨g.1, fun j => g.2 ⟨i,j⟩⟩

theorem pi [Nonempty ι] {x : ι → A} (h : ∀ i, Small b (x i)) : Small b x :=
  Cart.size_le_iff.mpr ⟨(Cart.size_le_iff.mp (h (Classical.choice ‹_›))).1,
    fun ij => (Cart.size_le_iff.mp (h ij.1)).2 ij.2⟩

theorem vec {x : Fin 3 → K} (h : |x 0| ≤ b) (g : |x 1| ≤ b) (f : |x 2| ≤ b) : Small b x := by
  refine pi fun i => k ?_
  refine Fin.cases h (Fin.cases g (Fin.cases f (fun i => Fin.elim0 i))) i

theorem ts {x : TS K} (t : |x.1| ≤ b)
    (φ : |x.2.1 0| ≤ b) (r : |x.2.1 1| ≤ b) (y : |x.2.1 2| ≤ b)
    (pφ : |x.2.2 0| ≤ b) (pr : |x.2.2 1| ≤ b) (py : |x.2.2 2| ≤ b) : Small b x :=
  .pair (.k t) (.pair (.vec φ r y) (.vec pφ pr py))

end Small

end

/-! Paired estimates. -/

/-- At distance `d` the change is at most `L * d`. -/
structure Drift (d L x y : K) : Prop where
  nonneg : 0 ≤ d
  diff : |x-y| ≤ L * d

/-- Values also bounded by `b`. -/
structure Twin (d b L x y : K) : Prop extends Drift d L x y where
  one : |x| ≤ b
  two : |y| ≤ b

section

variable {d b L c M x y u v : K}

theorem bound_mul (hx : |x| ≤ b) (hy : |y| ≤ c) : |x*y| ≤ b*c :=
  (abs_mul x y).trans_le (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

namespace Drift

theorem mono (h : Drift d L x y) (g : L ≤ M) : Drift d M x y :=
  ⟨h.nonneg, h.diff.trans (mul_le_mul_of_nonneg_right g h.nonneg)⟩

theorem add (h : Drift d L x y) (g : Drift d M u v) :
    Drift d (L+M) (x+u) (y+v) := by
  refine ⟨h.nonneg, ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact le_trans (abs_add_le ..) (add_le_add h.diff g.diff)

theorem neg (h : Drift d L x y) : Drift d L (-x) (-y) := by
  refine ⟨h.nonneg, ?_⟩
  rw [neg_sub_neg, abs_sub_comm]
  exact h.diff

theorem sub (h : Drift d L x y) (g : Drift d M u v) :
    Drift d (L+M) (x-u) (y-v) :=
  by rw [sub_eq_add_neg, sub_eq_add_neg y]; exact h.add g.neg

theorem refl (hd : 0 ≤ d) (x : K) : Drift d 0 x x := ⟨hd, by rw [sub_self, abs_zero, zero_mul]⟩

theorem of_le (h : |x-y| ≤ d) : Drift d 1 x y :=
  ⟨(abs_nonneg _).trans h, by rwa [one_mul]⟩

theorem twin (h : Drift d L x y) (hx : |x| ≤ b) (hy : |y| ≤ b) : Twin d b L x y :=
  ⟨h, hx, hy⟩

theorem sin (h : Drift d L x y) : Twin d 1 L x.sin y.sin :=
  ⟨⟨h.nonneg, le_trans (K.abs_sin_sub_sin_le ..) h.diff⟩, K.abs_sin_le_one _, K.abs_sin_le_one _⟩

theorem cos (h : Drift d L x y) : Twin d 1 L x.cos y.cos :=
  ⟨⟨h.nonneg, le_trans (K.abs_cos_sub_cos_le ..) h.diff⟩, K.abs_cos_le_one _, K.abs_cos_le_one _⟩

theorem inv (h : Drift d L x y) (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y) :
    Twin d b⁻¹ (b⁻¹ * b⁻¹ * L) x⁻¹ y⁻¹ := by
  have aux {z : K} (hz : b ≤ z) : |z⁻¹| ≤ b⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (hb.trans_le hz))]
    exact (inv_le_inv₀ (hb.trans_le hz) hb).mpr hz
  refine ⟨⟨h.nonneg, ?_⟩, aux hx, aux hy⟩
  have ex := inv_mul_cancel₀ (hb.trans_le hx).ne'
  have ey := inv_mul_cancel₀ (hb.trans_le hy).ne'
  rw [show x⁻¹ - y⁻¹ = x⁻¹ * y⁻¹ * (y-x) by karith [ex * y⁻¹, ey * x⁻¹],
    mul_assoc _ L d]
  exact bound_mul (bound_mul (aux hx) (aux hy)) ((abs_sub_comm y x).trans_le h.diff)

/-- Smooth square-root through a pair of points with positive lower bound. -/
theorem root (h : Drift d L x y) (eu : u ^ 2 = x) (ev : v ^ 2 = y)
    (hb : 0 < b) (hu : b ≤ u) (hv : b ≤ v) : Drift d (b⁻¹ * L) u v := by
  refine ⟨h.nonneg, ?_⟩
  rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hb]
  apply le_trans (mul_le_mul_of_nonneg_left
    (show b ≤ |u+v| from le_trans (by karith [hb,hu,hv]) (le_abs_self (u+v))) (abs_nonneg _))
  rw [← abs_mul, show (u-v)*(u+v) = x-y by karith [eu,ev]]
  exact h.diff

end Drift

namespace Twin

theorem refl (hd : 0 ≤ d) (h : |x| ≤ b) : Twin d b 0 x x :=
  ⟨.refl hd _, h, h⟩

theorem single (hd : 0 ≤ d) : Twin d 1 0 1 1 := refl hd abs_one.le

theorem mono (h : Twin d b L x y) (i : b ≤ c) (j : L ≤ M) : Twin d c M x y :=
  ⟨h.toDrift.mono j, h.one.trans i, h.two.trans i⟩

theorem add (h : Twin d b L x y) (g : Twin d c M u v) :
    Twin d (b+c) (L+M) (x+u) (y+v) :=
  ⟨h.toDrift.add g.toDrift, le_trans (abs_add_le ..) (add_le_add h.one g.one),
    le_trans (abs_add_le ..) (add_le_add h.two g.two)⟩

theorem neg (h : Twin d b L x y) : Twin d b L (-x) (-y) :=
  ⟨h.toDrift.neg, by simpa using h.one, by simpa using h.two⟩

theorem sub (h : Twin d b L x y) (g : Twin d c M u v) :
    Twin d (b+c) (L+M) (x-u) (y-v) :=
  by rw [sub_eq_add_neg, sub_eq_add_neg y]; exact h.add g.neg

theorem mul (h : Twin d b L x y) (g : Twin d c M u v) :
    Twin d (b*c) (b*M + c*L) (x*u) (y*v) := by
  refine ⟨⟨h.nonneg, ?_⟩, bound_mul h.one g.one, bound_mul h.two g.two⟩
  rw [show x*u - y*v = x*(u-v) + v*(x-y) by karith, add_mul, mul_assoc, mul_assoc c]
  exact le_trans (abs_add_le ..) (add_le_add (bound_mul h.one g.diff) (bound_mul g.two h.diff))

theorem sq (h : Twin d b L x y) :
    Twin d (b*b) (b*L + b*L) (x^2) (y^2) := by rw [pow_two, pow_two]; exact h.mul h

end Twin
end

namespace Track

/-! Wider inclination band, no restrictions in transverse slots. -/

def Good (z : Rolls K) := z.1.1.c ∈ Icc 0.07 0.3

theorem good {z : Rolls K} (h : z ∈ belt) : Good z :=
  ⟨le_trans (by karith) h.1.1, h.1.2.trans (by karith)⟩

def A (z : Rolls K) := span z.1.1.c
def X (z : Rolls K) := A z * K.sin z.1.1.θ
def Y (z : Rolls K) := A z * K.cos z.1.1.θ
def C (z : Rolls K) := K.sqrt (1 - (X z)^2)
def den (z : Rolls K) := 1 + z.1.1.c - (X z)^2
def py (z : Rolls K) := (track z).2.2 2

namespace Good

variable {z : Rolls K} (h : Good z)
include h

theorem pos : 0 < z.1.1.c := by karith [h.1]

theorem abs : |z.1.1.c| ≤ 0.3 := (abs_of_pos h.pos).trans_le h.2

theorem sq_gap : 0.91 ≤ 1 - z.1.1.c ^ 2 := by
  have nonneg : -0.3 ≤ z.1.1.c := by karith [h.1]
  karith [h.2 * nonneg]

theorem gap_pos : 0 < 1 - z.1.1.c ^ 2 := by karith [h.sq_gap]

theorem A_sq : (A z)^2 = 1 - z.1.1.c ^ 2 := K.sq_sqrt h.gap_pos.le

theorem A_pos : 0 < A z := K.sqrt_pos.mpr h.gap_pos

theorem A_lo : 0.9 ≤ A z := le_of_sq_le_sq (by karith [h.A_sq,h.sq_gap]) h.A_pos.le

theorem A_hi : |A z| ≤ 1 := by
  rw [abs_of_pos h.A_pos]
  exact le_of_sq_le_sq (by karith [h.A_sq, sq_nonneg z.1.1.c]) zero_le_one

theorem disk : 1 - (X z)^2 - (Y z)^2 = z.1.1.c ^ 2 := by
  rw [X, Y]
  karith [h.A_sq, K.sin_sq_add_cos_sq z.1.1.θ * (A z)^2]

theorem cos_sq : z.1.1.c ^ 2 ≤ 1 - (X z)^2 := by karith [h.disk, sq_nonneg (Y z)]

theorem C_sq_pos : 0 < 1 - (X z)^2 := lt_of_lt_of_le (pow_pos h.pos 2) h.cos_sq

theorem C_sq : (C z)^2 = 1 - (X z)^2 := K.sq_sqrt h.C_sq_pos.le

theorem C_pos : 0 < C z := K.sqrt_pos.mpr h.C_sq_pos

theorem C_ge : z.1.1.c ≤ C z :=
  le_of_sq_le_sq (h.C_sq.trans_ge h.cos_sq) h.C_pos.le

theorem C_lo : 0.07 ≤ C z := h.1.trans h.C_ge

theorem den_lo : 0.07 ≤ den z := by rw [den]; karith [h.1,h.C_sq_pos]

theorem cap : K.sqrt (1 - (X z)^2 - (Y z)^2) = z.1.1.c := by
  rw [h.disk, K.sqrt_sq h.pos.le]

theorem longitude :
    (track z).2.1 0 =
      z.1.1.ψ - z.1.1.θ + K.arctan (X z * Y z / den z) := by
  change _ + TS.twist (K.sqrt (1-(X z)^2-(Y z)^2)) (X z) (Y z) = _
  rw [h.cap]
  rfl

theorem py_eq : py z = z.2 * Y z / C z := by
  change -(-z.1.1.c * z.2) * Y z / (K.sqrt (1-(X z)^2-(Y z)^2) * C z) = _
  rw [h.cap, div_eq_div_iff (mul_pos h.pos h.C_pos).ne' h.C_pos.ne']
  karith

end Good

theorem latitude (z : Rolls K) :
    (track z).2.1 2 = K.arctan (X z / C z) := rfl

/-! Differential data; identity for `φ` component is contact. -/

def dA (z w : Rolls K) := -(z.1.1.c * w.1.1.c) / A z
def dX (z w : Rolls K) := dA z w * K.sin z.1.1.θ + Y z * w.1.1.θ
def dY (z w : Rolls K) := dA z w * K.cos z.1.1.θ - X z * w.1.1.θ

structure Bearing (z w : Rolls K) (v : TS K) : Prop where
  t : v.1 = w.1.1.t
  r : v.2.1 1 = w.1.2.1
  pφ : v.2.2 0 = -w.1.1.c * z.2 + -z.1.1.c * w.2
  pr : v.2.2 1 = w.2 * z.1.2.2 + z.2 * w.1.2.2
  y : C z * v.2.1 2 = dX z w
  φ : -z.1.1.c * z.2 * v.2.1 0 + py z * v.2.1 2 =
    z.2 * (w.1.1.θ - z.1.1.c * w.1.1.ψ)
  lat : dY z w * z.2 + Y z * w.2 =
    (-X z * v.2.1 2) * py z + C z * v.2.2 2
  act : C z ^ 2 * w.2 = -z.1.1.c * v.2.2 0 + Y z * C z * v.2.2 2 +
    X z * (z.2 * C z - Y z * py z) * v.2.1 2

namespace Bearing

variable {z w : Rolls K} {v : TS K} (h : Bearing z w v)
include h

theorem dy (hz : z ∈ belt) : v.2.1 2 = dX z w / C z :=
  ((div_eq_iff (good hz).C_pos.ne').mpr (h.y.symm.trans (mul_comm ..))).symm

theorem dpy (hz : z ∈ belt) : v.2.2 2 =
    (dY z w * z.2 + Y z * w.2 + X z * v.2.1 2 * py z) / C z := by
  rw [eq_div_iff (good hz).C_pos.ne']
  karith [h.lat]

theorem dφ (hz : z ∈ belt) :
    v.2.1 0 = (py z * v.2.1 2 / z.2 - (w.1.1.θ - z.1.1.c * w.1.1.ψ)) / z.1.1.c := by
  rw [eq_div_iff (good hz).pos.ne', eq_sub_iff_add_eq,
    eq_div_iff (show z.2 ≠ 0 by karith [hz.2.2.1])]
  karith [h.φ]

theorem contact :
    (track z).2.2 ⬝ᵥ v.2.1 =
      z.2 * (w.1.1.θ - z.1.1.c * w.1.1.ψ + z.1.2.2 * w.1.2.1) := by
  rw [dotProduct, Fin.sum_univ_three]
  change -z.1.1.c * z.2 * v.2.1 0 + (z.2 * z.1.2.2) * v.2.1 1 + py z * v.2.1 2 = _
  rw [h.r]
  karith [h.φ]

end Bearing

/-! Forward estimates. -/

structure Stride (d : K) (z t : Rolls K) : Prop where
  first : z ∈ belt
  next : t ∈ belt
  length : Small d (z-t)

namespace Stride

variable [GenericAPI.SizeTheory] {d : K} {z t : Rolls K} (s : Stride d z t)
include s

theorem nonneg : 0 ≤ d := le_trans (Cart.size_nonneg _) s.length

theorem c : Twin d 0.3 1 z.1.1.c t.1.1.c :=
  ⟨.of_le s.length.fst.fst.fst.abs, (good s.first).abs, (good s.next).abs⟩

theorem angle : Drift d 1 z.1.1.θ t.1.1.θ :=
  .of_le s.length.fst.fst.snd.snd.fst.fst.abs

theorem act : Twin d 10 1 z.2 t.2 := by
  have aux {i : K} (hi : i ∈ Icc 0.1 10) : |i| ≤ 10 :=
    abs_le.mpr ⟨le_trans (by karith) hi.1, hi.2⟩
  exact ⟨.of_le s.length.snd.abs, aux s.first.2.2, aux s.next.2.2⟩

theorem rad : Twin d 1 1 z.1.2.2 t.1.2.2 :=
  ⟨.of_le s.length.fst.snd.snd.abs,
    (Small.snd s.first.2.1).abs, (Small.snd s.next.2.1).abs⟩

theorem span : Twin d 1 1 (A z) (A t) := by
  have h := good s.first
  have g := good s.next
  exact ⟨(((Twin.single s.nonneg).sub s.c.sq).toDrift.root h.A_sq g.A_sq
    (by karith) h.A_lo g.A_lo).mono (by karith), h.A_hi, g.A_hi⟩

theorem x : Twin d 1 2 (X z) (X t) :=
  (s.span.mul s.angle.sin).mono (by karith) (by karith)

theorem y : Twin d 1 2 (Y z) (Y t) :=
  (s.span.mul s.angle.cos).mono (by karith) (by karith)

theorem inv_cos : Twin d 15 13000 (C z)⁻¹ (C t)⁻¹ := by
  have h := good s.first
  have g := good s.next
  have r := ((Twin.single s.nonneg).sub s.x.sq).toDrift.root h.C_sq g.C_sq
    (by karith) h.C_lo g.C_lo
  exact (r.inv (by karith) h.C_lo g.C_lo).mono (by karith) (by karith)

theorem lat : Twin d 150 2e5 (py z) (py t) := by
  rw [(good s.first).py_eq, (good s.next).py_eq, div_eq_mul_inv, div_eq_mul_inv]
  exact ((s.act.mul s.y).mul s.inv_cos).mono (by karith) (by karith)

theorem inv_den : Twin d 15 2000 (den z)⁻¹ (den t)⁻¹ :=
  ((((Twin.single s.nonneg).add s.c).sub s.x.sq).toDrift.inv (by karith)
    (good s.first).den_lo (good s.next).den_lo).mono (by karith) (by karith)

theorem forward : Small (1e10*d) (track z - track t) := by
  have atn {b L x y : K} (h : Twin d b L x y) : Drift d L x.arctan y.arctan :=
    ⟨s.nonneg, (K.abs_arctan_sub_arctan_le x y).trans h.diff⟩
  have fin {L x y : K} (h : Drift d L x y) (l : L ≤ 1e10) : |x-y| ≤ 1e10*d :=
    (h.mono l).diff
  have f := s.length.fst.fst.snd.snd
  apply Small.ts
  · exact fin (.of_le f.snd.abs) (by karith)
  · change |(track z).2.1 0 - (track t).2.1 0| ≤ _
    rw [(good s.first).longitude, (good s.next).longitude, div_eq_mul_inv, div_eq_mul_inv]
    exact fin (((Drift.of_le f.fst.snd.abs).sub s.angle).add
      (atn ((s.x.mul s.y).mul s.inv_den))) (by karith)
  · exact fin ((Drift.refl s.nonneg 3).add (.of_le s.length.fst.snd.fst.abs)) (by karith)
  · change |(track z).2.1 2 - (track t).2.1 2| ≤ _
    rw [latitude, latitude, div_eq_mul_inv, div_eq_mul_inv]
    exact fin (atn (s.x.mul s.inv_cos)) (by karith)
  · exact fin (s.c.neg.mul s.act).toDrift (by karith)
  · exact fin (s.act.mul s.rad).toDrift (by karith)
  · exact fin s.lat.toDrift (by karith)

variable {w : Rolls K} (hw : Small 1 w)
include hw

theorem da : Twin d 1 3 (dA z w) (dA t w) := by
  rw [dA, dA, div_eq_mul_inv, div_eq_mul_inv]
  have i := s.span.toDrift.inv (by karith) (good s.first).A_lo (good s.next).A_lo
  exact ((s.c.mul (.refl s.nonneg hw.fst.fst.fst.abs)).neg.mul i).mono (by karith) (by karith)

theorem theta : Twin d 1 0 w.1.1.θ w.1.1.θ :=
  .refl s.nonneg hw.fst.fst.snd.snd.fst.fst.abs

theorem dx : Twin d 2 6 (dX z w) (dX t w) :=
  ((((s.da hw).mul s.angle.sin).add (s.y.mul (s.theta hw))).mono (by karith) (by karith))

theorem dy : Twin d 2 6 (dY z w) (dY t w) :=
  (((s.da hw).mul s.angle.cos).sub (s.x.mul (s.theta hw))).mono (by karith) (by karith)

variable {a b : TS K} (ha : Bearing z w a) (hb : Bearing t w b)
include ha hb

theorem dy_coord : Twin d 30 3e4 (a.2.1 2) (b.2.1 2) := by
  rw [ha.dy s.first, hb.dy s.next, div_eq_mul_inv, div_eq_mul_inv]
  exact ((s.dx hw).mul s.inv_cos).mono (by karith) (by karith)

theorem dpy : Twin d 1e5 1e9 (a.2.2 2) (b.2.2 2) := by
  rw [ha.dpy s.first, hb.dpy s.next, div_eq_mul_inv, div_eq_mul_inv]
  have u := ((s.dy hw).mul s.act).add (s.y.mul (.refl s.nonneg hw.snd.abs))
  have v := (s.x.mul (s.dy_coord hw ha hb)).mul s.lat
  exact ((u.add v).mul s.inv_cos).mono (by karith) (by karith)

theorem dφ : Twin d 1e6 1e10 (a.2.1 0) (b.2.1 0) := by
  rw [ha.dφ s.first, hb.dφ s.next]
  simp only [div_eq_mul_inv]
  have i := s.act.toDrift.inv (by karith) s.first.2.2.1 s.next.2.2.1
  have c := s.c.toDrift.inv (by karith) s.first.1.1 s.next.1.1
  have h := (s.lat.mul (s.dy_coord hw ha hb)).mul i
  have g := (s.theta hw).sub (s.c.mul (.refl s.nonneg hw.fst.fst.snd.snd.fst.snd.abs))
  exact ((h.sub g).mul c).mono (by karith) (by karith)

theorem jac :
    Small 1e10 a ∧ Small (1e20*d) (a-b) := by
  have ht : Twin d 1e10 1e20 a.1 b.1 := by
    rw [ha.t, hb.t]
    exact (Twin.refl s.nonneg hw.fst.fst.snd.snd.snd.abs).mono (by karith) (by karith)
  have hr : Twin d 1e10 1e20 (a.2.1 1) (b.2.1 1) := by
    rw [ha.r, hb.r]
    exact (Twin.refl s.nonneg hw.fst.snd.fst.abs).mono (by karith) (by karith)
  have di := Twin.refl s.nonneg hw.snd.abs
  have hpp : Twin d 1e10 1e20 (a.2.2 0) (b.2.2 0) := by
    rw [ha.pφ,hb.pφ]
    have m := (Twin.refl s.nonneg hw.fst.fst.fst.abs).neg.mul s.act
    exact (m.add (s.c.neg.mul di)).mono (by karith) (by karith)
  have hpr : Twin d 1e10 1e20 (a.2.2 1) (b.2.2 1) := by
    rw [ha.pr,hb.pr]
    have m := s.act.mul (.refl s.nonneg hw.fst.snd.snd.abs)
    exact ((di.mul s.rad).add m).mono (by karith) (by karith)
  have hφ := (s.dφ hw ha hb).mono (c := 1e10) (M := 1e20) (by karith) (by karith)
  have hy := (s.dy_coord hw ha hb).mono (c := 1e10) (M := 1e20) (by karith) (by karith)
  have hpy := (s.dpy hw ha hb).mono (c := 1e10) (M := 1e20) (by karith) (by karith)
  exact ⟨.ts ht.one hφ.one hr.one hy.one hpp.one hpr.one hpy.one,
    .ts ht.diff hφ.diff hr.diff hy.diff hpp.diff hpr.diff hpy.diff⟩

end Stride

/-! Backward bound: solve for the cylinder variation given the
variation in polar coordinates. -/

theorem Good.C_hi {z : Rolls K} (h : Good z) : |C z| ≤ 1 := by
  rw [abs_of_pos h.C_pos]
  exact le_of_sq_le_sq (by karith [h.C_sq,sq_nonneg (X z)]) zero_le_one

theorem Good.skew {z : Rolls K} (h : Good z) (w : Rolls K) :
    (1-z.1.1.c^2) * w.1.1.θ = Y z * dX z w - X z * dY z w := by
  have e : Y z * K.sin z.1.1.θ = X z * K.cos z.1.1.θ := by rw [Y,X]; karith
  rw [dX,dY]
  karith [e * dA z w, h.disk * w.1.1.θ]

end Track

section
variable {x y a b : K}

theorem bound_add (hx : |x| ≤ a) (hy : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le ..).trans (add_le_add hx hy)

theorem bound_neg (hx : |x| ≤ a) : |-x| ≤ a :=
  (abs_neg x).trans_le hx

theorem bound_sub (hx : |x| ≤ a) (hy : |y| ≤ b) : |x-y| ≤ a+b := by
  rw [sub_eq_add_neg]
  exact bound_add hx (bound_neg hy)

/-- Pass to a bound on `x` from an equation for `c*x`. -/
theorem bound_solve {c L : K} (h : c*x = y) (l : L ≤ c) (hy : |y| ≤ b)
    (pos : 0 < L) (fin : b ≤ L * a) : |x| ≤ a := by
  rw [← h, abs_mul, abs_of_pos (pos.trans_le l)] at hy
  exact le_of_mul_le_mul_left (le_trans (mul_le_mul_of_nonneg_right l (abs_nonneg _))
    (hy.trans fin)) pos

end

namespace Track

theorem Bearing.back [GenericAPI.SizeTheory] {z w : Rolls K} {v : TS K}
    (h : Bearing z w v) (hz : z ∈ belt) (hv : Small 1 v) (hw : w.1.1.v = 0) :
    Small 1e20 w := by
  have s : Stride (size (z-z)) z z := ⟨hz,hz,.self _⟩
  have g := good hz
  have p := hv.snd.fst
  have q := hv.snd.snd
  have vy := (p.app 2).abs
  have vv := (q.app 2).abs
  have vp := (q.app 0).abs
  have cy := g.C_hi
  have x := s.x.one
  have y := s.y.one
  have k := s.lat.one
  have j := s.act.one
  have c := s.c.one
  have l := hz.2.2.1
  have jpos : (0:K) < 0.1 := by karith
  have csq : 0.07^2 ≤ C z ^ 2 :=
    pow_le_pow_left₀ (by karith) g.C_lo _
  have di : |w.2| ≤ 1e5 :=
    bound_solve h.act csq
      (bound_add (bound_add (bound_mul (bound_neg c) vp) (bound_mul (bound_mul y cy) vv))
        (bound_mul (bound_mul x (bound_sub (bound_mul j cy) (bound_mul y k))) vy))
      (by karith) (by karith)
  have eq : z.2 * dY z w = (-X z * v.2.1 2) * py z + C z * v.2.2 2 - Y z * w.2 :=
    (mul_comm ..).trans (eq_sub_of_add_eq h.lat)
  have dy : |dY z w| ≤ 1e7 :=
    bound_solve eq l
      (bound_sub (bound_add (bound_mul (bound_mul (bound_neg x) vy) k) (bound_mul cy vv))
        (bound_mul y di)) jpos (by karith)
  have dx := bound_mul cy vy
  rw [h.y] at dx
  have dt : |w.1.1.θ| ≤ 1e8 :=
    bound_solve (g.skew w) g.sq_gap (bound_sub (bound_mul y dx) (bound_mul x dy))
      (by karith) (by karith)
  have contact : |w.1.1.θ - z.1.1.c * w.1.1.ψ| ≤ 2000 :=
    bound_solve h.φ.symm l
      (bound_add (bound_mul (bound_mul (bound_neg c) j) (p.app 0).abs) (bound_mul k vy))
      jpos (by karith)
  have fin : (1:K) ≤ 1e20 := by karith
  have dv : |w.1.1.v| ≤ 1e20 := by rw [hw, abs_zero]; exact zero_le_one.trans fin
  have tm := hv.fst.abs
  have r := (p.app 1).abs
  rw [h.t] at tm
  rw [h.r] at r
  refine .pair (.pair (.pair (.k ?_) (.pair (.k dv)
    (.pair (.pair (.k (dt.trans (by karith))) (.k ?_)) (.k (tm.trans fin)))))
    (.pair (.k (r.trans fin)) (.k ?_))) (.k (di.trans (by karith)))
  · exact bound_solve (by karith [h.pφ]) l
      (bound_sub (bound_neg vp) (bound_mul c di)) jpos (by karith)
  · exact bound_solve (sub_sub_cancel _ _).symm hz.1.1
      (bound_sub dt contact) (by karith) (by karith)
  · exact bound_solve (by karith [h.pr]) l
      (bound_sub (q.app 1).abs (bound_mul di s.rad.one)) jpos (by karith)

/-! Deck and fibers. -/

open Harbor

theorem deck_iff (x y : K) :
    IntK ((x-y)/(2*K.pi)) ↔ x.sin = y.sin ∧ x.cos = y.cos := by
  have h : 2*K.pi ≠ 0 := by karith [K.pi_pos]
  rw [sub_div, ← KC.wave_eq_wave_iff, KC.wave, KC.wave,
    mul_div_cancel₀ _ h, mul_div_cancel₀ _ h]
  constructor
  · intro e
    exact ⟨by rw [← KC.phase_im, ← KC.phase_im, e],
      by rw [← KC.phase_re, ← KC.phase_re, e]⟩
  · rintro ⟨s,c⟩
    rw [KC.phase, KC.phase, c, s]

theorem dial_send (t l x y p r q a φ : K) :
    Lens.send (TS.dial t l x y p r q) a φ = TS.dial (t+a) (l+φ) x y p r q := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) i
  · exact add_right_comm ..
  · exact add_zero _
  · exact add_zero _

theorem deck (x y : Label K) (n : NK) (i : K) (ec : y.c = x.c)
    (e : IntK ((y.θ-x.θ)/(2*K.pi))) :
    track ((y,n),i) = Lens.send (track ((x,n),i)) (y.t-x.t) (y.ψ-x.ψ-(y.θ-x.θ)) := by
  obtain ⟨s,c⟩ := (deck_iff ..).mp e
  dsimp only [track]
  rw [dial_send, ec, s, c, add_sub_cancel, show x.ψ-x.θ + _ = y.ψ-y.θ by karith]

/-- Angular coordinates along the track. -/
structure Round (z : Rolls K) : Prop where
  good : Good z
  pos : 0 < z.2
  crown : (track z).Crown
  act : (track z).I = z.2
  c : (track z).c = z.1.1.c
  L : (track z).L = z.1.1.ψ - z.1.1.θ
  u : (track z).u = X z
  v : (track z).v = Y z
  cy : K.cos ((track z).2.1 2) = C z

namespace Round

variable {z w : Rolls K} (h : Round z)
include h

theorem py_eq :
    (track z).2.2 2 = z.2 * Y z / K.cos ((track z).2.1 2) := by
  rw [h.cy]
  exact h.good.py_eq

theorem radial :
    ((track z).2.1 1 - 3, (track z).2.2 1 / (track z).I) = z.1.2 := by
  rw [h.act]
  exact Prod.ext (add_sub_cancel_left ..) (mul_div_cancel_left₀ _ h.pos.ne')

theorem fibers (g : Round w) (e : track z = track w) :
    z.2 = w.2 ∧ z.1.2 = w.1.2 ∧ z.1.1.c = w.1.1.c ∧ z.1.1.t = w.1.1.t ∧
    z.1.1.ψ - w.1.1.ψ = z.1.1.θ - w.1.1.θ ∧ IntK ((z.1.1.θ - w.1.1.θ)/(2*K.pi)) := by
  have c : z.1.1.c = w.1.1.c := by rw [← h.c,e,g.c]
  have l := h.L
  rw [e, g.L] at l
  refine ⟨by rw [← h.act,e,g.act], by rw [← h.radial,e,g.radial],
    c, congrArg Prod.fst e, by karith [l], (deck_iff ..).mpr ?_⟩
  have a : A w = A z := congrArg span c.symm
  have u := h.u
  have v := h.v
  rw [e,g.u,X,X,a] at u
  rw [e,g.v,Y,Y,a] at v
  exact ⟨mul_left_cancel₀ h.good.A_pos.ne' u.symm, mul_left_cancel₀ h.good.A_pos.ne' v.symm⟩

theorem aim_center : aim z.1.1.θ (track z) = A z := by
  rw [aim, h.v, h.u, Y, X]
  karith [K.sin_sq_add_cos_sq z.1.1.θ * A z]

end Round

theorem back (δ : K) : MapsTo (retrace δ) (patch δ) belt :=
  fun _ h => ⟨h.1.1,h.1.2.2⟩

/-- Cover by the four patches: projection along one of the two axes has
size at least `0.4`. -/
theorem quarter {z : TS K} (hz : z ∈ seen) (h : 0.9 ≤ z.u^2 + z.v^2) :
    ∃ i : Fin 4, z ∈ patch ((i.val:K) * (K.pi/2)) := by
  by_contra no
  have b (i : ℕ) (hi : i < 4) :
      z.v * K.cos (i * (K.pi/2)) + z.u * K.sin (i * (K.pi/2)) ≤ 0.4 :=
    le_of_not_gt fun g => no ⟨⟨i,hi⟩,hz,g⟩
  have vp := b 0 (by decide)
  rw [Nat.cast_zero, zero_mul, K.cos_zero, K.sin_zero, mul_one, mul_zero, add_zero] at vp
  have up := b 1 (by decide)
  rw [Nat.cast_one, one_mul, K.cos_pi_div_two, K.sin_pi_div_two,
    mul_zero, mul_one, zero_add] at up
  have vm := b 2 (by decide)
  rw [Nat.cast_ofNat, show 2*(K.pi/2) = K.pi by karith, K.cos_pi, K.sin_pi,
    mul_zero, add_zero, mul_neg_one] at vm
  have um := b 3 (by decide)
  rw [Nat.cast_ofNat, show 3*(K.pi/2) = K.pi+K.pi/2 by karith, K.cos_add, K.sin_add,
    K.cos_pi, K.sin_pi, K.cos_pi_div_two, K.sin_pi_div_two] at um
  karith [h, up * um, vp * vm]

/-! Wider domain and elementary price estimates. -/

theorem le_low {x : K} (h : 0.001 ≤ x) : Low 0 x := by
  have a : (K.real (1/1000)) ≤ x := by
    rw [map_div₀, map_one, map_ofNat]
    karith [h]
  have b : (0:ℝ) < 1/1000 := by karith
  apply (ExactPrice.real b.ne').low.of_abs_le
  have hb : (0:K) < K.real (1/1000) := (map_zero _).symm.trans_lt (K.real_strictMono b)
  exact (abs_of_pos hb).trans_le (a.trans (le_abs_self x))

theorem high_lt {x : K} (h : High 0 x) : |x| < 0.001 :=
  (h.abs_lt (le_low le_rfl)).trans_eq (abs_of_pos (by karith))

theorem exact_price {x : K} (h : 0.001 ≤ x) (g : x ≤ 20) : ExactPrice 0 x :=
  ⟨(Price.ofNat 20).of_le (by karith [h]) g, le_low h⟩

theorem Good.exact {z : Rolls K} (h : Good z) : ExactPrice 0 z.1.1.c :=
  exact_price (by karith [h.1]) (by karith [h.2])

theorem Good.sphere {z : Rolls K} (h : Good z) : TS.Disk (X z) (Y z) where
  pos := by rw [h.disk]; exact pow_pos h.pos _
  low := by
    rw [h.disk]
    have a : 0.07 ^ 2 ≤ z.1.1.c ^ 2 := pow_le_pow_left₀ (by karith) h.1 _
    exact le_low (le_trans (by karith) a)

theorem Good.round {z : Rolls K} (h : Good z) (pos : 0 < z.2) (p : ExactPrice 0 z.2) :
    Round z := by
  have west : -z.1.1.c * z.2 < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr h.pos) pos
  have u : ExactPrice 0 (-z.1.1.c * z.2) :=
    (add_zero (0:ℝ)) ▸ h.exact.neg.mul p
  have g : (track z).Aimed (z.1.1.ψ - z.1.1.θ) (X z) (Y z) :=
    h.sphere.dial west u ..
  have c := g.c.trans h.cap
  refine ⟨h,pos,g.crown,?_,c,g.L,g.u,g.v,h.sphere.cos⟩
  apply mul_left_cancel₀ h.pos.ne'
  exact (congrArg (· * (track z).I) c.symm).trans
    (g.crown.c_mul.trans (show -(-z.1.1.c * z.2) = _ by karith))

theorem round_near {z t : Rolls K} (h : z ∈ belt) (u : t ∈ disc 0 z) : Round t := by
  change High 0 (t-z) at u
  have c : |t.1.1.c - z.1.1.c| < 0.001 := high_lt u.fst.fst.fst
  have i : |t.2 - z.2| < 0.001 := high_lt u.snd
  have g : Good t := ⟨by karith [abs_lt.mp c,h.1.1], by karith [abs_lt.mp c,h.1.2]⟩
  have l : 0.001 ≤ t.2 := by karith [abs_lt.mp i,h.2.2.1]
  exact g.round (by karith [l]) (exact_price l (by karith [abs_lt.mp i,h.2.2.2]))

theorem round_of {z : Rolls K} (h : z ∈ belt) : Round z := round_near h mem_disc_self

theorem image : MapsTo track belt seen := by
  intro z hz
  have r := round_of hz
  have lat := r.crown.y_le
  rw [r.c] at lat
  exact ⟨by rw [r.c]; exact hz.1, by karith [lat,hz.1.1,TS.pi_bounds.2],
    by rw [r.radial]; exact hz.2.1, by rw [r.act]; exact hz.2.2⟩

theorem crown {z : TS K} (h : z ∈ seen) : z.Crown := by
  have c : 0.001 ≤ z.c := by karith [h.1.1]
  have e := exact_price c (by karith [h.1.2])
  have i : 0.001 ≤ z.I := by karith [h.2.2.2.1]
  have f := exact_price i (by karith [h.2.2.2.2])
  have eq : z.2.2 0 = -(z.c * z.I) :=
    (neg_neg _).symm.trans (congrArg Neg.neg (div_mul_cancel₀ _ f.low.ne_zero).symm)
  refine ⟨by karith [h.2.1, TS.pi_bounds.1], ?_, ?_, e.low⟩
  · rw [eq]
    exact neg_lt_zero.mpr (mul_pos (by karith [c]) (by karith [i]))
  · rw [eq]
    exact (add_zero (0:ℝ)) ▸ (e.mul f).neg

theorem cover {z : TS K} (h : z ∈ seen) :
    ∃ i : Fin 4, z ∈ patch ((i.val:K) * (K.pi/2)) := by
  have c : z.c ^ 2 ≤ 0.26 ^ 2 := pow_le_pow_left₀ (crown h).c_pos.le h.1.2 _
  exact quarter h (by karith [(crown h).circle,c])

/-! Retracing the angles. -/

def cross (δ : K) (z : TS K) := z.u * K.cos δ - z.v * K.sin δ

def recover (δ : K) (z : TS K) := δ + K.arctan (cross δ z / aim δ z)

private theorem restore {u v s : K} (pos : 0 < v) (nn : 0 ≤ s) (h : u^2 + v^2 = s^2) :
    s * K.sin (K.arctan (u/v)) = u ∧ s * K.cos (K.arctan (u/v)) = v := by
  have e : v ^ 2 * (1 + (u / v)^2) = s^2 := by
    rw [mul_add, mul_one, ← mul_pow, mul_div_cancel₀ _ pos.ne', add_comm, h]
  have cos : s * K.cos (K.arctan (u/v)) = v := by
    rw [K.cos_arctan, mul_one_div]
    have q := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (u/v))
    have p := K.sqrt_pos.mpr q
    rw [div_eq_iff p.ne', ← sq_eq_sq₀ nn (mul_pos pos p).le, mul_pow, K.sq_sqrt q.le, e]
  refine ⟨?_,cos⟩
  rw [K.sin_arctan', mul_left_comm, cos, div_mul_cancel₀ _ pos.ne']

theorem retraced {z : TS K} (h : z.Crown) {δ : K} (p : 0 < aim δ z) :
    track (retrace δ z) = z := by
  have ss : span z.c ^ 2 = z.u ^ 2 + z.v ^ 2 := by
    rw [span, show 1-z.c^2 = _ from (eq_sub_of_add_eq h.circle).symm]
    exact K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have e : cross δ z ^ 2 + aim δ z ^ 2 = span z.c ^ 2 := by
    rw [cross, aim, ss]
    karith [K.sin_sq_add_cos_sq δ * (z.u^2 + z.v^2)]
  obtain ⟨u,v⟩ := restore p (show 0 ≤ span z.c from K.sqrt_nonneg _) e
  have s : span z.c * K.sin (recover δ z) = z.u := by
    rw [recover, K.sin_add, mul_add, mul_left_comm, v, mul_left_comm (span z.c), u, aim, cross]
    karith [K.sin_sq_add_cos_sq δ * z.u]
  have c : span z.c * K.cos (recover δ z) = z.v := by
    rw [recover, K.cos_add, mul_sub, mul_left_comm, v, mul_left_comm (span z.c), u, aim, cross]
    karith [K.sin_sq_add_cos_sq δ * z.v]
  change TS.dial z.1 (z.L + recover δ z - recover δ z)
    (span z.c * K.sin (recover δ z)) (span z.c * K.cos (recover δ z))
    (-z.c * z.I) (3 + (z.2.1 1 - 3)) (z.I * (z.2.2 1/z.I)) = z
  rw [s,c, add_sub_cancel_right, neg_mul, h.c_mul, neg_neg, add_sub_cancel,
    mul_div_cancel₀ _ h.I_pos.ne', h.dial_eq]

theorem center {z : Rolls K} (h : z ∈ belt) (v : z.1.1.v = 0) :
    track z ∈ patch z.1.1.θ ∧ retrace z.1.1.θ (track z) = z := by
  have g := round_of h
  refine ⟨⟨image h, by rw [g.aim_center]; karith [g.good.A_lo]⟩,
    Prod.ext (Prod.ext ?_ g.radial) g.act⟩
  have e : cross z.1.1.θ (track z) = 0 := by
    rw [cross, g.u, g.v, X, Y]
    karith
  change ((track z).c, (0:K), (recover z.1.1.θ (track z),
    (track z).L + recover z.1.1.θ (track z)), (track z).1) = _
  rw [recover, e, zero_div, K.arctan_zero, add_zero, g.c, g.L, sub_add_cancel, ← v]
  rfl

/-! Real model. -/

theorem models : ModelsOn track trackR belt := by
  intro z hz x hx
  have g := good hz
  have c := hx.fst.fst.fst
  have ang := hx.fst.fst.snd.snd
  have fast := ang.fst.fst
  have a := (Reads.one.sub (c.pow 2)).sqrt
  have u := a.mul fast.sin
  have v := a.mul fast.cos
  have y := (Reads.one.sub (u.pow 2)).sqrt
  have d := (Reads.one.add c).sub (u.pow 2)
  have r := hx.fst.snd
  refine ⟨ang.snd, TS.three ?_ ?_ ?_, TS.three ?_ ?_ ?_⟩
  · rw [g.longitude]
    have n : den z ≠ 0 := by karith [g.den_lo]
    exact (ang.fst.snd.sub fast).add (((u.mul v).div d n).arctan)
  · exact (Reads.ofNat 3).add r.fst
  · exact (u.div y g.C_pos.ne').arctan
  · exact c.neg.mul hx.snd
  · exact hx.snd.mul r.snd
  · change Reads (py z) _
    rw [g.py_eq]
    exact (hx.snd.mul v).div y g.C_pos.ne'

end Track

/-! Arcs and discs. -/

open G.Tor

section
variable {A R : Type} [AddCommGroup A] [Prices A] [Arcs A]
variable {B S : Type} [Sub B] [Prices B] [Arcs B]
variable {p q : ℝ} {x : A} {f : A → B}

private theorem path_disc [PriceGroup A] {g : K → A}
    (a : Arc g) (d : MapsTo g delta (disc p x)) :
    (Mesh.disc p (disc p x)).pad.Path g :=
  ⟨⟨a,fun _ ht => disc_subset
    (mem_disc.mp (d zero_mem_delta)).sub_symm (d ht)⟩, d⟩

theorem light_hol [Reps A R] [Reps B S] [PriceGroup A]
    (h : Light (Mesh.disc p (disc p x)).pad q f) : Hol f (disc p x) :=
  fun _ a d => h.arc (path_disc a d)

theorem arc_disc [Module K A] [Cart A] {y : A} (h : y ∈ disc p x) :
    ∃ g : K → A, Arc g ∧ MapsTo g delta (disc p x) ∧ g 0 = x ∧ ∃ t ∈ delta, g t = y := by
  obtain ⟨r,l,k⟩ := mem_disc.mp h
  refine ⟨_, .line x (mon (p-r) • (y-x)),
    mapsTo_line_disc x (((Price.mon _).smul k).mono (sub_add_cancel _ _).ge),
    by rw [zero_smul, add_zero], mon (r-p), (Price.mon _).high (sub_pos.mpr l), ?_⟩
  rw [smul_smul, ← mon_add, sub_add_sub_cancel, sub_self, mon_zero, one_smul, add_sub_cancel]

theorem light_maps [Module K A] [Cart A] [Reps A R] [Reps B S]
    (h : Light (Mesh.disc p (disc p x)).pad q f) : MapsTo f (disc p x) (disc q (f x)) := by
  intro y hy
  obtain ⟨g,a,d,e,t,ht,rfl⟩ := arc_disc hy
  have k := h.change (path_disc a d) ht
  rw [e] at k
  exact k

end

namespace Track

theorem track_light [ArcTheory] [ElemTheory]
    {A R : Type} [Reps A R] {P : Pad A} {p : ℝ} {Z : A → Rolls K}
    (pos : 0 ≤ p) (z : Light P p Z) (g : ∀ x ∈ P.s, Good (Z x))
    (hp : ∀ x ∈ P.s, Price 0 (Z x).2 ∧ Price 0 (Z x).1.2.2) :
    Light P p (fun x => track (Z x)) := by
  have label := z.fst.fst
  have c := label.fst.star (fun x h => (g x h).exact.price)
  have t := label.snd.snd
  have θ := t.fst.fst
  have a := (Star.one.sub (c.pow 2)).sqrt pos
    (fun x h => le_low (le_trans (by karith) (g x h).sq_gap))
  have beam : Beam P p (fun x => X (Z x)) (fun x => Y (Z x)) :=
    ⟨fun h => (g _ h).sphere, pos, a.mul (θ.sin pos), a.mul (θ.cos pos)⟩
  have n := z.fst.snd
  have i := z.snd.star (fun x h => (hp x h).1)
  exact beam.dial t.snd (t.fst.snd.sub θ) (c.neg.mul i) ((Light.const 3).add n.fst)
    (i.mul (n.snd.star (fun x h => (hp x h).2))).toLight

theorem price_near {x y : K} (d : High 0 (y-x)) (h : Price 0 x) : Price 0 y :=
  (sub_add_cancel y x) ▸ d.price.add h

theorem light_disc [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]
    {z : Rolls K} (h : z ∈ belt) :
    Light (Mesh.disc 0 (disc 0 z)).pad 0 track := by
  refine track_light le_rfl Light.id (fun _ g => (round_near h g).good) ?_
  intro t g
  have a := round_near h g
  have n : Price 0 z.1.2.2 :=
    Price.one.of_abs_le ((Small.snd h.2.1).abs.trans (le_abs_self _))
  exact ⟨a.act ▸ a.crown.I_exact.price,
    price_near (mem_disc.mp g).fst.snd.snd n⟩

variable [ArcTheory] [ElemTheory]

section

variable {A R : Type} [Reps A R] {P : Pad A} {p : ℝ} {Z : A → TS K}

theorem aim_star (s : G.Tor.Sky P p Z) (δ : K) :
    G.Tor.Star P p (fun x => aim δ (Z x)) :=
  (s.v.mul ((Light.const δ).cos s.nn)).add (s.u.mul ((Light.const δ).sin s.nn))

theorem retrace_light (z : Light P p Z) (s : G.Tor.Sky P p Z)
    (mom : ∀ x ∈ P.s, Price 0 ((Z x).2.2 1))
    (δ : K) (m : ∀ x ∈ P.s, Low 0 (aim δ (Z x))) :
    Light P p (fun x => retrace δ (Z x)) := by
  have d : Light P p (fun _ => δ) := Light.const δ
  have r := ((s.u.mul (d.cos s.nn)).sub (s.v.mul (d.sin s.nn))).div (aim_star s δ) s.nn m
  have θ := d.add (r.arctan s.nn).toLight
  have label := s.c.toLight.pair ((Light.const (0:K)).pair
    ((θ.pair ((z.L s).add θ)).pair z.fst))
  have i := s.I
  have back := ((z.snd.snd.apply 1).star mom).div i s.nn fun _ h => (s.crown h).I_exact.low
  exact (label.pair (((z.snd.fst.apply 1).sub (.const 3)).pair back.toLight)).pair i.toLight

end

theorem aim_lifts (δ : K) : LiftsOn (aim δ) seen :=
  (aim_star ((Light.id (r:=0) (S:=seen)).sky le_rfl (fun _ h => crown h)) δ).lift

theorem aim_lo {δ : K} {z : TS K} (h : z ∈ patch δ)
    {y : TS K} (g : y ∈ disc 0 z) : 0.39 ≤ aim δ y := by
  have s := (Light.id (r:=0) (S:=disc 0 z)).sky le_rfl (fun _ d => (crown h.1).near d)
  have e : High 0 (aim δ y - aim δ z) :=
    light_maps (aim_star s δ).toLight g
  karith [abs_lt.mp (high_lt e), h.2]

theorem right {δ : K} {z : TS K} (h : z ∈ patch δ) : ∀ y ∈ disc 0 z, track (retrace δ y) = y :=
  fun _ g => retraced ((crown h.1).near g) (lt_of_lt_of_le (by karith) (aim_lo h g))

variable [GenericAPI.SizeTheory]

omit [ArcTheory] [ElemTheory] in
theorem mom_price {z : TS K} (h : z ∈ seen) : Price 0 (z.2.2 1) := by
  have a : Price 0 (z.2.2 1 / z.I) :=
    Price.one.of_abs_le ((Small.snd h.2.2.1).abs.trans (le_abs_self _))
  have b := a.mul (crown h).I_exact.price
  rwa [div_mul_cancel₀ _ (crown h).I_pos.ne', add_zero] at b

theorem back_lifts (δ : K) : LiftsOn (retrace δ) (patch δ) := by
  have z := Light.id (r:=0) (S:=patch δ)
  exact (retrace_light z (z.sky le_rfl (fun _ h => crown h.1))
    (fun _ h => mom_price h.1) δ
    (fun _ h => le_low (le_trans (by karith) h.2.le))).lift

theorem back_light {δ : K} {z : TS K} (h : z ∈ patch δ) {r : ℝ} (pos : 0 ≤ r) :
    Light (Mesh.disc r (disc r z)).pad r (retrace δ) := by
  have Z := Light.id (r:=r) (S:=disc r z)
  have sub : disc r z ⊆ disc 0 z := fun _ b => (mem_disc.mp b).mono pos
  exact retrace_light Z (Z.sky pos (fun _ b => (crown h.1).near (sub b)))
    (fun _ b => price_near ((mem_disc.mp (sub b)).snd.snd.apply 1) (mom_price h.1)) δ
    fun _ b => le_low (le_trans (by karith) (aim_lo h (sub b)))

theorem hol {z : Rolls K} (h : z ∈ belt) : Hol track (disc 0 z) :=
  light_hol (light_disc h)

theorem holAt {z : Rolls K} (h : z ∈ belt) : HolAt track z := ⟨_,hol h⟩

theorem back_hol {δ : K} {z : TS K} (h : z ∈ patch δ) : Hol (retrace δ) (disc 0 z) :=
  light_hol (back_light h le_rfl)

/-! Differentiating. -/

omit [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory] in
private theorem product {z w : Rolls K} {f g : Rolls K → K} {a b : K}
    (h : HasDifZ f z w a) (k : HasDifZ g z w b) :
    HasDifZ (fun x => f x * g x) z w (a * g z + f z * b) :=
  h.mul k

omit [GenericAPI.SizeTheory] [ArcTheory] in
theorem Good.slopes {z : Rolls K} (h : Good z) (w : Rolls K) :
    HasDifZ X z w (dX z w) ∧ HasDifZ Y z w (dY z w) := by
  have label := (HasDifZ.id (x:=z) (v:=w)).fst.fst
  have a : HasDifZ A z w (dA z w) := by
    refine (((HasDifZ.const 1).sub (slope_sq label.fst)).sqrt h.gap_pos).congr_value ?_
    change (0 - 2 * z.1.1.c * w.1.1.c) / (2 * A z) = _
    rw [dA, div_eq_div_iff (mul_ne_zero (by karith) h.A_pos.ne') h.A_pos.ne']
    karith
  have θ : HasDifZ (fun x => x.1.1.θ) z w w.1.1.θ := label.snd.snd.fst.fst
  refine ⟨(product a θ.sin).congr_value ?_, (product a θ.cos).congr_value ?_⟩
  · rw [dX,Y]
    karith
  · rw [dY,X]
    karith

theorem bearing {z : Rolls K} (h : z ∈ belt) (w : Rolls K) :
    Bearing z w (difZ track z w) := by
  have r := round_of h
  have c := r.crown
  have k := (holAt h).hasDifZ w
  have input := HasDifZ.id (x:=z) (v:=w)
  have label := input.fst.fst
  have ang := label.snd.snd.fst
  have radial := input.fst.snd
  have ev : ∀ᶠ x in nhdsZ z, Round x :=
    Filter.mem_of_superset (disc_mem_nhdsZ 0) (fun _ => round_near h)

  -- Rates of the polar coordinates computed on both sides.
  obtain ⟨dx,dy⟩ := r.good.slopes w
  have du := same_slope (k.comp c.holAt_u) dx (ev.mono fun _ g => g.u)
  have dv := same_slope (k.comp c.holAt_v) dy (ev.mono fun _ g => g.v)
  have di := same_slope (k.comp c.holAt_I) input.snd (ev.mono fun _ g => g.act)
  have dl : difZ TS.L (track z) (difZ track z w) = w.1.1.ψ - w.1.1.θ :=
    same_slope (k.comp c.holAt_L) (ang.snd.sub ang.fst) (ev.mono fun _ g => g.L)

  constructor
  · exact k.fst.uniq label.snd.snd.snd
  · exact ((k.snd.fst.apply 1).uniq ((HasDifZ.const 3).add radial.fst)).trans (zero_add _)
  · exact (k.snd.snd.apply 0).uniq (product label.fst.neg input.snd)
  · exact (k.snd.snd.apply 1).uniq (product input.snd radial.snd)
  · rwa [TS.Crown.du, r.cy] at du
  · have contact := c.contact (difZ track z w)
    rw [du,dv,dl,r.u,r.v,r.act,r.c, add_sub_assoc, ← r.good.skew] at contact
    apply mul_left_cancel₀ (add_pos zero_lt_one r.good.pos).ne'
    exact contact.trans (by karith)
  · have lat := c.d_v_mul (difZ track z w)
    rw [dv,di,r.act,r.u,r.v,r.cy] at lat
    exact lat
  · have act := c.dI (difZ track z w)
    rw [di,r.c,r.u,r.v,r.act,r.cy] at act
    exact act

theorem back_bound {δ : K} {z h : TS K} (hz : z ∈ patch δ) (hv : Small 1 h) :
    Small 1e20 (difZ (retrace δ) z h) := by
  have g := back δ hz
  have hol' : HolAt (retrace δ) z := ⟨_, back_hol hz⟩
  have d := hol'.hasDifZ h
  have eq := ((d.comp (holAt g)).congr (g := fun x => x)
    (Filter.mem_of_superset (disc_mem_nhdsZ 0) (fun x => right hz x))).uniq HasDifZ.id
  exact (bearing g _).back g (eq.symm ▸ hv)
    (d.fst.fst.snd.fst.uniq (.const (0:K)))

theorem laws : Laws where
  models := models
  lifts := ⟨_,models⟩
  hol _ := hol
  image := image
  I _ h := (round_of h).act
  c _ h := (round_of h).c
  L _ h := (round_of h).L
  sin _ h := (round_of h).u
  py _ h := (round_of h).py_eq
  deck := deck
  fibers _ _ h g := (round_of h).fibers (round_of g)
  contact _ _ h := (bearing h _).contact
  bound _ _ h g :=
    (Stride.jac ⟨h,h,.self _⟩ g (bearing h _) (bearing h _)).1
  lip _ _ h g := Stride.forward ⟨h,g,.self _⟩
  jac _ _ _ h g k :=
    (Stride.jac ⟨h,g,.self _⟩ k (bearing h _) (bearing g _)).2
  aim_lifts := aim_lifts
  cover _ := cover
  back := back
  right _ _ := right
  center _ := center
  back_disc _ _ h _ p := light_maps (back_light h p)
  back_lifts := back_lifts
  back_hol _ _ := back_hol
  back_bound _ _ _ := back_bound

end Track

omit [Zoom] in
theorem makeTrackTheory [ArcTheory] [ElemTheory] [GenericTheory] :
    TrackTheory where
  laws := Track.laws

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.makeTrackTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Net
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KBnd
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# The three-peel split in a private disk

* Aperture geometry and propagation of support.
* Range and regularity of fields in the solver (`Climate`).
* Peel and settlement, giving `Setup.split`: the split of a symmetric
  tensor density, given the right kind of transport primitives.
* Regularity checks for the peel masks.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Split

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

/-!
## Aperture geometry for the C-sector split

Cf. ADS: peel the central piece, then inner wedges, then
outer wedges. Here we check the propagation of the masks and of the
divergence-restoring tails within the available apertures.

Compared with the discussion there, we can dispense with the separate
auxiliary ruling construction for outer wedges. Of the two relevant
pencils choose the one skewed the **less** in absolute heading in a local
angle coordinate. Along that pencil, the transverse displacement in
the other pencil's coordinates stays on the safe side.

All coordinates are meridional in disk units.
-/

section

open ZoomCalc Net

variable [Zoom]

abbrev Vec := Fin 2 → K

def r2 (u : Vec) := u 0^2 + u 1^2
def r (u : Vec) := K.sqrt (r2 u)
abbrev Porch (u : Vec) : Prop := r u < 1.06

def X' (a : Axis K) (u : Vec) := a.x * u 0 + a.y * u 1
def Y' (a : Axis K) (u : Vec) := -a.y * u 0 + a.x * u 1
abbrev X (p : Pen) := X' (axisOf p).k
abbrev Y (p : Pen) := Y' (axisOf p).k

def dot (p q : Pen) := X p (axisOf q).k.e
def cross (p q : Pen) := Y p (axisOf q).k.e

section
variable (p q : Pen) (u : Vec)

theorem r_nonneg : 0 ≤ r u := K.sqrt_nonneg ..
theorem r_sq : r u^2 = r2 u := K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem norm' (b : Axis K) : X' b u ^ 2 + Y' b u ^ 2 = r2 u := by
  unfold r2 X' Y'
  karith [b.norm * (u 0 ^ 2 + u 1 ^ 2)]

theorem norm : X p u ^ 2 + Y p u ^ 2 = r u ^ 2 := by rw [r_sq]; exact norm' ..

theorem abs_X : |X p u| ≤ r u :=
  abs_le_of_sq_le_sq (by rw [← norm p u]; exact le_add_of_nonneg_right (sq_nonneg _))
    (r_nonneg u)

theorem abs_Y : |Y p u| ≤ r u :=
  abs_le_of_sq_le_sq (by rw [← norm p u]; exact le_add_of_nonneg_left (sq_nonneg _))
    (r_nonneg u)

theorem dot_eq :
    dot p q = (axisOf p).k.x * (axisOf q).k.x + (axisOf p).k.y * (axisOf q).k.y := rfl
theorem cross_eq :
    cross p q = -(axisOf p).k.y * (axisOf q).k.x + (axisOf p).k.x * (axisOf q).k.y := rfl

theorem cross_swap : cross p q = -cross q p := by
  rw [cross_eq, cross_eq]
  karith

theorem norm_turn : dot p q ^ 2 + cross p q ^ 2 = 1 :=
  (norm' (axisOf q).k.e (axisOf p).k).trans (axisOf q).k.norm

theorem abs_dot : |dot p q| ≤ 1 :=
  abs_le_of_sq_le_sq (by rw [one_pow, ← norm_turn p q]; exact le_add_of_nonneg_right (sq_nonneg _))
    zero_le_one

theorem Y_move :
    Y q u = dot p q * Y p u - cross p q * X p u := by
  rw [cross_eq, dot_eq]
  unfold Y Y' X X'
  karith [(axisOf p).k.norm * (-(axisOf q).k.y * u 0 + (axisOf q).k.x * u 1)]

private theorem turn_norm :
    (X p u - X q u)^2 + (Y p u - Y q u)^2 = 2 * (1-dot p q) * r u^2 := by
  rw [r_sq, dot_eq]
  unfold Y Y' X X' r2
  karith [(axisOf p).k.norm * (u 0 ^ 2 + u 1 ^ 2), (axisOf q).k.norm * (u 0 ^ 2 + u 1 ^ 2)]

theorem turn_small (hr : 0 < r u)
    (hx : |X p u - X q u| ≤ 0.002 * r u)
    (hy : |Y p u - Y q u| ≤ 0.002 * r u) :
    0.99 ≤ dot p q ∧ |cross p q| ≤ 0.003 := by
  have hx2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have hy2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
  have hd : 1 - dot p q ≤ 4e-6 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    karith [turn_norm p q u, hx2, hy2]
  refine ⟨by karith [hd], abs_le_of_sq_le_sq ?_ (by karith)⟩
  karith [norm_turn p q, hd, sq_nonneg (1-dot p q)]

end

/-! ### Travel and inversion zones -/

variable {l : K} {p q : Pen} {u v : Vec}

/-- Possible motion toward an end (first input to second). -/
structure Travel (l : K) (p : Pen) (u v : Vec) : Prop where
  radius : 0.99 * r u - 0.001 * l ≤ r v
  transverse : |Y p v - Y p u| ≤ 0.01 * |Y p u| + 0.001 * l
  sign : 0.01 * l ≤ X p u → 0 ≤ X p v

/-- Restoring-source zone. -/
def Aim (l : K) (p : Pen) (u : Vec) : Prop :=
  bif innerOf p then |Y p u| ≤ 0.25 * l
  else 2.55 * l ≤ -Y p u ∧ -Y p u ≤ 0.55

/-- Slightly wider, still well within the unit-shine footprint. -/
def Ready (l : K) (p : Pen) (u : Vec) : Prop :=
  bif innerOf p then |Y p u| ≤ 0.3 * l
  else 2.5 * l ≤ -Y p u ∧ -Y p u ≤ 0.57

structure Size (l : K) : Prop where
  pos : 0 < l
  small : l ≤ 0.001

private theorem abs1 {x y : K} : |x| ≤ |y| + |x-y| := by
  simpa only [sub_zero, add_comm] using abs_sub_le x y 0

theorem Travel.abs (h : Travel l p u v) : |Y p v| ≤ 1.01*|Y p u| + 0.001*l := by
  apply abs1 (y := Y p u) |>.trans
  karith [h.transverse]

theorem Travel.neg (h : Travel l p u v) (hy : Y p u ≤ 0) :
    0.99 * -Y p u - 0.001*l ≤ -Y p v := by
  karith [h.transverse, le_abs_self (Y p v-Y p u), abs_of_nonpos hy]

theorem Travel.ready (h : Travel l p u v) (s : Size l) : Aim l p u → Ready l p v := by
  unfold Aim Ready
  cases innerOf p <;> simp only [Bool.cond_false, Bool.cond_true] <;> intro a
  · have hy : Y p u ≤ 0 := by karith [s.pos, a]
    constructor
    · karith [h.neg hy, a, s.pos]
    · karith [h.abs, neg_le_abs (Y p v), abs_of_nonpos hy, a, s.small]
  · karith [h.abs, a, s.pos]

theorem Travel.refl (s : Size l) (p u) : Travel l p u u where
  radius := by karith [s.pos, r_nonneg u]
  transverse := by rw [sub_self, abs_zero]; karith [s.pos, abs_nonneg (Y p u)]
  sign h := by karith [s.pos, h]

theorem Aim.ready (h : Aim l p u) (s : Size l) : Ready l p u :=
  (Travel.refl s p u).ready s h

/-! ### Each peel

We use an angular partition of unity and form divergence-restoring
pairs from partition gradients. At an angular overlap, the restoring
tail has to stay aimed at *both* pencils, through the end of that
peel. An end cutoff lets us do the inner peel just a short distance,
order $l$; for the gradients of that cutoff we restore once more,
now with single pencils. That tail can range far along the pencil
but does not return close enough to interfere with the contraction
of the remaining region.

`Area` is where the input can still be active. `Rest` is what we can
leave to the next peel (the remainder's allowed support).
`Face` is through the cutoff end of the peel (with margin for an extra
cutoff); `Edge` is where the end cutoff can start falling.
`Shade` is the wedge where the partition is relevant.
-/

inductive Peel | center | inner | outer
deriving DecidableEq, Inhabited

namespace Peel

def Area (P : Peel) (l : K) (u : Vec) : Prop :=
  match P with
  | .center => True
  | .inner => 0.15 * l ≤ r u
  | .outer => 6 * l ≤ r u

def Rest (P : Peel) (l : K) (u : Vec) : Prop :=
  match P with
  | .center => inner.Area l u
  | .inner => outer.Area l u
  | .outer => False

def Face (P : Peel) (l : K) (u : Vec) : Prop :=
  match P with
  | .center => r u ≤ 0.23 * l
  | .inner => r u ≤ 7 * l
  | .outer => True

def Edge (P : Peel) (l : K) (u : Vec) : Prop :=
  match P with
  | .center => 0.18 * l ≤ r u
  | .inner => 6.4 * l ≤ r u
  | .outer => False

abbrev Tags : Peel → Type
  | .center => Unit
  | _ => Patch

instance instFintypeTags (P : Peel) : Fintype P.Tags := by
  cases P <;> unfold Tags <;> infer_instance

def pen : (P : Peel) → P.Tags → Pen
  | .center, _ => none
  | .inner, a => some (a, false)
  | .outer, a => some (a, true)

def Wedge (c d : K) (p : Pen) (u : Vec) : Prop :=
  |X p u - c*r u| ≤ 0.001 * r u ∧ |Y p u - d*r u| ≤ 0.001 * r u

def Shade (P : Peel) (i : P.Tags) (u : Vec) : Prop :=
  match P with
  | .center => True
  | .inner => Wedge 1 0 (inner.pen i) u
  | .outer => Wedge (15/17) (-8/17) (outer.pen i) u

structure Target (P : Peel) (l : K) (i : P.Tags) (u : Vec) : Prop where
  porch : Porch u
  area : P.Area l u
  face : P.Face l u
  shade : P.Shade i u

variable {P : Peel} {i j : P.Tags}

theorem Edge.push (h : P.Edge l u) (s : Size l) (m : Travel l p u v) : P.Rest l v := by
  cases P
  · simp only [Edge, Rest, Area] at *
    karith [s.pos, h, m.radius]
  · simp only [Edge, Rest, Area] at *
    karith [s.pos, h, m.radius]
  · exact h

theorem Edge.rest (h : P.Edge l u) (s : Size l) : P.Rest l u :=
  h.push s (Travel.refl s none _)

private theorem angle {c d : K} (h : Wedge c d p u) (g : Wedge c d q u) (hr : 0 < r u) :
    0.99 ≤ dot p q ∧ |cross p q| ≤ 0.003 :=
  turn_small p q u hr
    ((abs_sub_le ..).trans ((add_le_add h.1 ((abs_sub_comm ..).trans_le g.1)).trans (by karith)))
    ((abs_sub_le ..).trans ((add_le_add h.2 ((abs_sub_comm ..).trans_le g.2)).trans (by karith)))

private theorem sway (hc : |cross p q| ≤ 0.003) :
    |Y q v| ≤ |Y p v| + 0.003 * r v := by
  rw [Y_move p q]
  apply (abs_sub ..).trans
  rw [abs_mul, abs_mul]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (abs_dot ..) (abs_nonneg _)).trans_eq (one_mul _))
    (mul_le_mul hc (abs_X ..) (abs_nonneg _) (by karith))

private theorem inner_move
    (s : Size l) (h : Wedge 1 0 p u) (g : Wedge 1 0 q u)
    (a : 0.15 * l ≤ r u) (ru : r u ≤ 7*l)
    (m : Travel l p u v) (rv : r v ≤ 7*l) :
    |Y q v| ≤ 0.25 * l := by
  obtain ⟨_, hc⟩ := angle h g (by karith [s.pos, a])
  have hh := h.2
  rw [zero_mul, sub_zero] at hh
  karith [sway (v := v) hc, m.abs, hh, s.pos, ru, rv]

private theorem outer_move (s : Size l)
    (h : Wedge (15/17) (-8/17) p u) (g : Wedge (15/17) (-8/17) q u)
    (a : 6*l ≤ r u) (ru : r u < 1.06)
    (m : Travel l p u v) (rv : r v < 1.06) (o : 0 ≤ cross p q) :
    2.55*l ≤ -Y q v ∧ -Y q v ≤ 0.55 := by
  obtain ⟨hd, hc⟩ := angle h g (by karith [s.pos, a])
  have hy := abs_le.mp h.2
  have hu : Y p u ≤ 0 := by karith [hy, a, s.pos]
  constructor
  · rw [Y_move p q]
    have hy' : Y p v ≤ 0 := by karith [m.neg hu, hy, a, s.pos]
    have hx : 0 ≤ X p v := m.sign (by karith [abs_le.mp h.1, a, s.pos])
    karith [m.neg hu, hy, a, s.pos, hy' * hd, hx * o]
  · apply ((neg_le_abs _).trans (sway hc)).trans
    karith [m.abs, hy, ru, rv, abs_of_nonpos hu, s.small]

private theorem forward (s : Size l) (h : P.Target l i u) (g : P.Target l j u)
    (o : 0 ≤ cross (P.pen i) (P.pen j))
    (m : Travel l (P.pen i) u v) (porch : Porch v) (face : P.Face l v) :
    Aim l (P.pen j) v := by
  cases P
  · change r v ≤ _ at face
    exact (abs_Y _ v).trans (face.trans (by karith [s.pos]))
  · exact inner_move s h.shade g.shade h.area h.face m face
  · exact outer_move s h.shade g.shade h.area h.porch m porch o

private theorem cross_self (p : Pen) : 0 ≤ cross p p := by karith [cross_swap p p]

theorem Target.aim (h : P.Target l i u) (s : Size l) : Aim l (P.pen i) u :=
  forward s h h (cross_self _) (Travel.refl s ..) h.porch h.face

/-- Pencil used for a transfer at the overlap of patches i and j.
No need to make this choice symmetric: do ordered-pair transfers. -/
def pilot (P : Peel) (i j : P.Tags) : Pen :=
  if 0 ≤ cross (P.pen i) (P.pen j) then P.pen i else P.pen j

theorem aim_pilot (s : Size l) (h : P.Target l i u) (g : P.Target l j u) :
    Aim l (P.pilot i j) u := by
  unfold pilot; split
  · exact h.aim s
  · exact g.aim s

theorem pair (s : Size l) (h : P.Target l i u) (g : P.Target l j u)
    (m : Travel l (P.pilot i j) u v) (porch : Porch v) (face : P.Face l v) :
    Aim l (P.pen i) v ∧ Aim l (P.pen j) v := by
  unfold pilot at m
  split at m
  · next o =>
      exact ⟨forward s h h (cross_self _) m porch face, forward s h g o m porch face⟩
  · next o =>
      rw [cross_swap, not_le, neg_lt_zero] at o
      exact ⟨forward s g h o.le m porch face, forward s g g (cross_self _) m porch face⟩

end Peel

/-! ### Masks

Here are all the cutoffs used at a peel. For the angular partition we
use raw cutoffs with a convenient property in the ring core: on
dividing the spatial data by $l$ the ramp arguments are fixed
polynomials with standard coefficients. At larger distances the
transition can be thin as a function of heading but we have ample
room at our widths there.
-/

open ZoomCalc.K (smoothTransition)

namespace Mask

abbrev axis (i : Patch) := (center i).k
abbrev x (i : Patch) := X' (axis i)
abbrev y (i : Patch) := Y' (axis i)

def front (l : K) (i : Patch) (u : Vec) := 1 + 20 * x i u / l
def side (l : K) (i : Patch) (u : Vec) :=
  1 + 1e10 * (0.00045^2 * r2 u - (y i u)^2) / l^2

def raw (l : K) (i : Patch) (u : Vec) : K :=
  smoothTransition (front l i u) * smoothTransition (side l i u)

def total (l : K) (u : Vec) := ∑ i : Patch, raw l i u

def share (l : K) (i : Patch) (u : Vec) := raw l i u / total l u

theorem raw_nonneg (l i u) : 0 ≤ raw l i u :=
  mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _)

/-- Test for a needed wedge. -/
def Needed (l : K) (i : Patch) (u : Vec) :=
  0 ≤ front l i u ∧ 0 ≤ side l i u

variable {i : Patch}

theorem share_zero (h : ¬Needed l i u) : share l i u = 0 := by
  unfold share raw
  obtain h | h := not_and_or.mp h
  · rw [K.smoothTransition.zero_of_nonpos (not_le.mp h).le, zero_mul, zero_div]
  · rw [K.smoothTransition.zero_of_nonpos (not_le.mp h).le, mul_zero, zero_div]

private theorem direction (u : Vec) :
    ∃ a : Axis K, u 0 = r u * a.x ∧ u 1 = r u * a.y := by
  have h := r_sq u
  unfold r2 at h
  by_cases z : r u = 0
  · rw [z] at h ⊢
    obtain ⟨e, f⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
      (h.symm.trans (by karith))
    exact ⟨.east, by rw [sq_eq_zero_iff.mp e, zero_mul],
      by rw [sq_eq_zero_iff.mp f, zero_mul]⟩
  refine ⟨⟨_, _, ?_⟩, (mul_div_cancel₀ _ z).symm, (mul_div_cancel₀ _ z).symm⟩
  rw [div_pow, div_pow, ← add_div, ← h, div_self (pow_ne_zero _ z)]

private theorem mul_small {x y : K} (hx : |x| ≤ 1) (hy : |y| < 1e-4) :
    |x*y| ≤ 1e-4 := by
  rw [abs_mul]
  karith [hy, hx * (abs_nonneg y)]

private theorem exists_raw (s : Size l) (u : Vec) : ∃ i, raw l i u = 1 := by
  obtain ⟨a, ax, ay⟩ := direction u
  obtain ⟨i, hx, hy⟩ := netK a
  have X0 : 0 ≤ X' (axis i) a.e := by
    change 0 ≤ _ * a.x + _ * a.y
    karith [a.norm, abs_le.mp (mul_small a.abs_x hx), abs_le.mp (mul_small a.abs_y hy)]
  have Y0 : |Y' (axis i) a.e| ≤ 0.00045 := by
    change |_ * a.x + _ * a.y| ≤ _
    rw [abs_le]
    constructor <;> karith [abs_le.mp (mul_small a.abs_y hx), abs_le.mp (mul_small a.abs_x hy)]
  have ex : x i u = X' (axis i) a.e * r u := by
    unfold x X'
    rw [ax, ay]
    change _ = (_ * a.x + _ * a.y) * r u
    karith
  have ey : y i u = Y' (axis i) a.e * r u := by
    unfold y Y'
    rw [ax, ay]
    change _ = (_ * a.x + _ * a.y) * r u
    karith
  have hy' : (y i u)^2 ≤ 0.00045^2 * r2 u := by
    rw [ey, mul_pow, ← r_sq]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (Y0.trans (le_abs_self _))) (sq_nonneg _)
  have hf : 1 ≤ front l i u :=
    le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (by karith) (ex ▸ mul_nonneg X0 (r_nonneg _))) s.pos.le)
  have hd : 1 ≤ side l i u :=
    le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (by karith) (sub_nonneg.mpr hy')) (sq_nonneg _))
  exact ⟨i, by rw [raw, K.smoothTransition.one_of_one_le hf,
    K.smoothTransition.one_of_one_le hd, one_mul]⟩

private theorem raw_le (l i u) : raw l i u ≤ total l u :=
  Finset.single_le_sum (f := fun j => raw l j u) (fun _ _ => raw_nonneg ..) (Finset.mem_univ i)

theorem total_ge (s : Size l) (u : Vec) : 1 ≤ total l u := by
  obtain ⟨i, e⟩ := exists_raw s u
  exact e ▸ raw_le l i u

theorem share_mem (s : Size l) (i u) : share l i u ∈ Set.Icc 0 1 :=
  have h := zero_lt_one.trans_le (total_ge s u)
  ⟨div_nonneg (raw_nonneg ..) h.le, (div_le_one h).mpr (raw_le ..)⟩

theorem sum_share (s : Size l) (u) : ∑ i, share l i u = 1 := by
  unfold share
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact div_self (zero_lt_one.trans_le (total_ge s u)).ne'

private theorem tight (h : Needed l i u) (s : Size l) (ru : 0.15*l ≤ r u) :
    |x i u - r u| ≤ 0.0001 * r u ∧ |y i u| ≤ 0.0005 * r u := by
  obtain ⟨h, g⟩ := h
  unfold front at h; unfold side at g
  rw [← sub_le_iff_le_add', le_div_iff₀ s.pos] at h
  rw [← sub_le_iff_le_add', le_div_iff₀ (sq_pos_of_pos s.pos), ← r_sq] at g
  have rpos : 0 < r u := by karith [s.pos, ru]
  have sq := pow_le_pow_left₀ (mul_nonneg (by karith) s.pos.le) ru 2
  have yb : (y i u)^2 ≤ (0.0005 * r u)^2 := by karith [sq, g, sq_nonneg (r u)]
  refine ⟨?_, abs_le_of_sq_le_sq yb (by karith [rpos])⟩
  have xl : 0 < x i u + 0.9999*r u := by karith [s.pos, ru, h]
  have n := (norm' u (axis i)).trans (r_sq u).symm
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ xl
    karith [n, yb, sq_nonneg (r u)]
  · have ax : |x i u| ≤ r u := abs_le_of_sq_le_sq
      (by rw [← n]; exact le_add_of_nonneg_right (sq_nonneg _)) rpos.le
    karith [abs_le.mp ax, rpos]

theorem inner_shade (s : Size l) (h : Needed l i u) (ru : Peel.inner.Area l u) :
    Peel.inner.Shade i u := by
  obtain ⟨hx, hy⟩ := tight h s ru
  change |x i u - 1*r u| ≤ _ ∧ |y i u - 0*r u| ≤ _
  rw [one_mul, zero_mul, sub_zero]
  constructor
  · karith [hx, r_nonneg u]
  · karith [hy, r_nonneg u]

theorem outer_shade (s : Size l) (h : Needed l i u) (ru : Peel.outer.Area l u) :
    Peel.outer.Shade i u := by
  change 6*l ≤ _ at ru
  obtain ⟨hx, hy⟩ := tight h s (by karith [ru, s.pos])
  have ex : ((center i).mul skew).k.x = (axis i).x * (15/17) - (axis i).y * (8/17) := by
    simp only [axis, Axis.mul, Axis.k, skew, map_sub, map_mul, map_div₀, map_ofNat]
  have ey : ((center i).mul skew).k.y = (axis i).x * (8/17) + (axis i).y * (15/17) := by
    simp only [axis, Axis.mul, Axis.k, skew, map_add, map_mul, map_div₀, map_ofNat]
  unfold x X' at hx
  unfold y Y' at hy
  constructor
  · change |X' ((center i).mul skew).k u - _| ≤ _
    rw [X', ex, ey, abs_le]
    constructor <;> karith [r_nonneg u, abs_le.mp hx, abs_le.mp hy]
  · change |Y' ((center i).mul skew).k u - _| ≤ _
    rw [Y', ex, ey, abs_le]
    constructor <;> karith [r_nonneg u, abs_le.mp hx, abs_le.mp hy]

end Mask

namespace Peel

/-- Parameter for ending cutoff: one unit to turn off;
one extra unit for an enlarged copy. -/
def dial (P : Peel) (l : K) (u : Vec) : K :=
  match P with
  | .center => 10 - 200*r2 u / l^2
  | .inner => 47 - r2 u / l^2
  | .outer => 4

def cap (P : Peel) (l : K) (u : Vec) := smoothTransition (P.dial l u - 1)
def extra (P : Peel) (l : K) (u : Vec) := smoothTransition (P.dial l u)

theorem cap_mem (P : Peel) (l u) : P.cap l u ∈ Set.Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

variable {P : Peel}

theorem dial_face (s : Size l) (h : 0 ≤ P.dial l u) : P.Face l u := by
  cases P
  case outer => trivial
  all_goals
    unfold dial at h
    dsimp at h
    rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos s.pos), ← r_sq] at h
    simp only [Face]
    apply le_of_sq_le_sq _ (by karith [s.pos])
    karith [h, sq_nonneg l]

theorem dial_edge (s : Size l) (h : P.dial l u ≤ 2) : P.Edge l u := by
  cases P
  case outer =>
    change 4 ≤ (2:K) at h
    exfalso
    karith [h]
  all_goals
    simp only [dial] at h
    rw [sub_le_comm, le_div_iff₀ (sq_pos_of_pos s.pos), ← r_sq] at h
    simp only [Edge]
    apply le_of_sq_le_sq _ (r_nonneg u)
    karith [h, sq_nonneg l]

def mark : (P : Peel) → K → P.Tags → Vec → K
  | .center => fun _ _ _ => 1
  | .inner => Mask.share
  | .outer => Mask.share

theorem mark_mem (P : Peel) (s : Size l) (i u) : P.mark l i u ∈ Set.Icc 0 1 := by
  cases P
  · exact ⟨zero_le_one, le_rfl⟩
  · exact Mask.share_mem s ..
  · exact Mask.share_mem s ..

theorem sum_mark (P : Peel) (s : Size l) (u) : ∑ i, P.mark l i u = 1 := by
  cases P
  · change ∑ _ : Unit, (1 : K) = 1
    simp
  · exact Mask.sum_share s _
  · exact Mask.sum_share s _

end Peel

/-! ### Near-flat traces

A convenience criterion yielding the travel estimate along a chord.
-/

structure Trace (l : K) (p : Pen) (u : Vec) (x y : K) : Prop where
  dx : |X p u - x| ≤ 0.00001 * l
  dy : |Y p u - y| ≤ 0.003 * |y| + 0.00001 * l

namespace Trace

variable {x y : K}

theorem across (h : Trace l p u x y) :
    |y| ≤ 1.004 * |Y p u| + 0.00002 * l := by
  -- if l negative? dx
  have := abs1 (x := y) (y := Y p u)
  rw [abs_sub_comm y] at this
  karith [this, h.dy, abs_nonneg (Y p u), h.dx, abs_nonneg (X p u-x)]

private theorem tilt {x'} (h : Trace l p u x y) (g : Trace l p v x' y)
    (s : Size l) :
    |Y p v - Y p u| ≤ 0.007 * |Y p u| + 0.0001 * l :=
  (abs_sub_le _ y _).trans (by
    rw [abs_sub_comm y]
    karith [g.dy, h.dy, h.across, abs_nonneg (Y p u), s.pos])

private theorem radius_est (s : Size l)
    (hx : |X p u| ≤ |X p v| + 0.0001*l)
    (hy : |Y p u| ≤ 1.007*|Y p v| + 0.0001*l) :
    0.99 * r u - 0.001 * l ≤ r v := by
  have xx : |X p u| ≤ 1.007*|X p v| + 0.0001*l :=
    hx.trans (by karith [abs_nonneg (X p v)])
  have rt : r u ≤ 1.007*r v + 0.0002*l := by
    apply le_of_sq_le_sq _ (by karith [s.pos, r_nonneg v])
    have x2 := sq_le_sq.mpr (xx.trans (le_abs_self _))
    have y2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
    karith [x2, y2, norm p u, norm p v,
      sq_abs (X p v), sq_abs (Y p v),
      abs_X p v * s.pos, abs_Y p v * s.pos, sq_nonneg l]
  karith [rt, r_nonneg v, s.pos]

theorem travel (s : Size l) {t : K} (ht : t ∈ Set.Icc 0 1)
    (g : Trace l p v x y) (h : Trace l p u (t*x) y) : Travel l p u v where
  transverse := (tilt h g s).trans (by karith [s.pos, abs_nonneg (Y p u)])
  sign hx := by
    have hlt : 0 < t*x := by karith [s.pos, hx, abs_le.mp h.dx]
    have hx' : 0 ≤ x := (pos_of_mul_pos_right hlt ht.1).le
    karith [s.pos, hx, abs_le.mp g.dx, abs_le.mp h.dx, ht.2 * hx']
  radius := by
    refine radius_est (p := p) s ?_ ?_
    · have a := abs1 (x := X p u) (y := t*x)
      have b := abs1 (x := x) (y := X p v)
      rw [abs_mul, abs_of_nonneg ht.1] at a
      rw [abs_sub_comm] at b
      karith [a, b, h.dx, g.dx, s.pos, ht.2 * (abs_nonneg x)]
    · karith [abs1 (x := Y p u) (y := Y p v), tilt g h s]

end Trace

end

/-!
## Bookkeeping for the disk split

We want to use nearly the same divergence splitter for two different
constructions, with different regularity requirements and different
extra parameters. For the latter, simply always allow three extra
parameters. For regularity, specify a ring (`Climate`): for ordinary
use just joint width; but we can impose a restricted spectrum of
extra-parameter dependence.

We can also require periodicity of the splitter under a family of
symmetries. These can relate different values of the parameters.

This part is basic calculus and algebra with these requirements.
-/

section

open ZoomCalc Filter Rotate
open scoped Matrix

variable [Zoom]

abbrev Param := Fin 3 → K
abbrev Here := Param × K4
abbrev Fn := Here → K
abbrev Flux := Here → K4
abbrev Mat := Here → RM
abbrev Γs := Here → Fin 4 → Fin 4 → Fin 4 → K

def grad (f : Fn) : Flux := fun z i =>
  difZ (fun y => f (z.1, y)) z.2 (Pi.single i 1)

def divergence (Γ : Γs) (S : Mat) : Flux := fun z i =>
  ∑ j, (grad (fun y => S y i j) z j + ∑ k, Γ z i j k * S z j k)

/-- The climate for a split: required joint width and possibly
additional regularity, plus symmetry requirements. -/
structure Climate where
  w : ℝ
  nonneg : 0 ≤ w
  clear : Fn → Prop
  const (a) : clear (fun _ => a)
  add {f g} : clear f → clear g → clear (f + g)
  mul {f g} : clear f → clear g → clear (f * g)
  diff {f} : clear f → ∀ i, clear (fun z => grad f z i)
  uniform {f} : clear f → UniformZ w f
  jump : Param → Param → Iso → Prop

structure Paid (c : Climate) (p : ℝ) (f : Fn) : Prop where
  clear : c.clear f
  price (z) : Price p (f z)

structure Scalar (c : Climate) (p : ℝ) (f : Fn) : Prop extends Paid c p f where
  jump {v v' i} : c.jump v v' i → ∀ x, f (v', i.pos x) = f (v, x)

structure Vector (c : Climate) (p : ℝ) (V : Flux) : Prop where
  entry (i) : Paid c p (fun z => V z i)
  jump {v v' i} : c.jump v v' i → ∀ x, V (v', i.pos x) = i.m *ᵥ V (v, x)

structure Tensor (c : Climate) (p : ℝ) (S : Mat) : Prop where
  entry (i j) : Paid c p (fun z => S z i j)
  jump {v v' i} : c.jump v v' i → ∀ x, S (v', i.pos x) = i.m * S (v, x) * i.mᵀ
  symm (z) : (S z).IsSymm

variable {c : Climate} {p q : ℝ} {f g : Fn} {S T : Mat} {V W : Flux}
  {ι : Type}

namespace Paid

theorem zero : Paid c p 0 := ⟨c.const _, fun _ => .zero⟩
theorem one : Paid c 0 1 := ⟨c.const _, fun _ => .one⟩

theorem mono (h : Paid c p f) (hle : q ≤ p) : Paid c q f :=
  ⟨h.clear, fun z => (h.price z).mono hle⟩

theorem add (h : Paid c p f) (k : Paid c p g) : Paid c p (f + g) :=
  ⟨c.add h.clear k.clear, fun z => (h.price z).add (k.price z)⟩

theorem neg (h : Paid c p f) : Paid c p (-f) := by
  refine ⟨?_, fun z => (h.price z).neg⟩
  simpa only [neg_one_mul] using (c.mul (f := (-1 : Fn)) (c.const (-1)) h.clear)

theorem mul (h : Paid c p f) (k : Paid c q g) : Paid c (p+q) (fun z => f z * g z) :=
  ⟨c.mul h.clear k.clear, fun z => (h.price z).mul (k.price z)⟩

theorem sum [Fintype ι] {f : ι → Fn} (h : ∀ i, Paid c p (f i)) :
    Paid c p (fun z => ∑ i, f i z) := by
  suffices Paid c p (∑ i, f i) by simpa only [← Finset.sum_apply]
  exact Finset.sum_induction f _ (fun _ _ => add) zero (fun i _ => h i)

theorem slice (h : Paid c p f) (z : Here) :
    Hol (fun y => f (z.1, y)) (disc c.w z.2) := by
  refine ((c.uniform h.clear).hol z).comp (.pair (.const z.1) .id) (fun y hy => ?_)
  exact High.pair (show High c.w (z.1 - z.1) by rw [sub_self]; exact .zero) hy

theorem atSlice (h : Paid c p f) (z : Here) :
    HolAt (fun y => f (z.1, y)) z.2 :=
  ⟨_, h.slice z⟩

variable [ArcTheory]

theorem hasGrad (h : Paid c p f) (z : Here) (i) :
    HasDifZ (fun y => f (z.1, y)) z.2 (Pi.single i 1) (grad f z i) :=
  (h.atSlice z).hasDifZ _

theorem diff (h : Paid c p f) (i) : Paid c (p-c.w) (fun z => grad f z i) := by
  refine ⟨c.diff h.clear _, fun z => ?_⟩
  rw [← add_zero p]
  refine (h.slice z).price_difZ_disc (fun _ _ => h.price _) mem_disc_self ?_
  refine price_pi_iff.mpr (fun j => ?_)
  rw [Pi.single_apply]; split
  · exact .one
  · exact .zero

theorem grad_mul (h : Paid c p f) (k : Paid c q g) (z i) :
    grad (fun z => f z * g z) z i = grad f z i * g z + f z * grad g z i :=
  ((h.hasGrad z i).mul (k.hasGrad z i)).difZ

theorem grad_add (h : Paid c p f) (k : Paid c q g) (z i) :
    grad (fun z => f z + g z) z i = grad f z i + grad g z i :=
  ((h.hasGrad z i).add (k.hasGrad z i)).difZ

theorem grad_neg (h : Paid c p f) (z i) :
    grad (fun z => -f z) z i = -grad f z i :=
  (h.hasGrad z i).neg.difZ

theorem grad_sum [Fintype ι] {f : ι → Fn} (h : ∀ i, Paid c p (f i)) (z) :
    grad (fun z => ∑ i, f i z) z = ∑ i, grad (f i) z := by
  funext j
  unfold grad
  rw [Finset.sum_apply]
  exact (HasDifZ.sum (f := fun x i => f i (z.1, x)) (fun i _ => (h i).hasGrad z j)).difZ

theorem hasDir {f} (h : Paid c p f) (z : Here) (y : K4) :
    HasDifZ (fun x => f (z.1, x)) z.2 y (grad f z ⬝ᵥ y) := by
  have ys : ∑ k, y k • (Pi.single k 1 : K4) = y := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hu := h.atSlice z
  rw [dotProduct_comm, dotProduct]
  unfold grad
  simp only [← smul_eq_mul (α := K)]
  simp_rw [← hu.difZ_dir_smul, ← hu.difZ_dir_sum, ys]
  exact hu.hasDifZ _

end Paid

theorem grad_const (a z) : grad (fun _ => a) z = 0 := by
  funext i; exact difZ_const ..

namespace Scalar

theorem zero : Scalar c p 0 := ⟨.zero, fun _ _ => rfl⟩
theorem one : Scalar c 0 1 := ⟨.one, fun _ _ => rfl⟩

theorem add (h : Scalar c p f) (k : Scalar c p g) : Scalar c p (f+g) :=
  ⟨h.toPaid.add k.toPaid, fun e x => congrArg₂ (· + ·) (h.jump e x) (k.jump e x)⟩

theorem neg (h : Scalar c p f) : Scalar c p (-f) :=
  ⟨h.toPaid.neg, fun e x => congrArg Neg.neg (h.jump e x)⟩

theorem sub (h : Scalar c p f) (k : Scalar c p g) : Scalar c p (f-g) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem mul (h : Scalar c p f) (k : Scalar c q g) :
    Scalar c (p+q) (fun z => f z * g z) :=
  ⟨h.toPaid.mul k.toPaid, fun e x => congrArg₂ (· * ·) (h.jump e x) (k.jump e x)⟩

theorem gradient [ArcTheory] (h : Scalar c p f) : Vector c (p-c.w) (grad f) where
  entry := h.diff
  jump {v v' i} e x := by
    funext j
    let y := i.mᵀ *ᵥ Pi.single j 1
    have yc (k) : i.m j k = y k := by
      simp only [y, Matrix.mulVec_single_one]; rfl
    have m : i.m *ᵥ y = Pi.single j 1 := by
      rw [Matrix.mulVec_mulVec, i.orth', Matrix.one_mulVec]
    change _ = ∑ k, i.m j k * difZ (fun y => f (v, y)) x (Pi.single k 1)
    simp_rw [yc]
    change _ = y ⬝ᵥ grad f (v, x)
    rw [dotProduct_comm, ← (h.hasDir _ _).difZ]
    refine difZ_congr_line (.of_forall fun t => ?_)
    have et : i.pos (x + t • y) = i.pos x + t • Pi.single j 1 := by
      rw [Iso.pos, Matrix.mulVec_add, Matrix.mulVec_smul, m, add_right_comm]; rfl
    rw [← et, h.jump e]
end Scalar

namespace Vector

theorem mono (h : Vector c p V) (hle : q ≤ p) : Vector c q V :=
  ⟨fun i => (h.entry i).mono hle, h.jump⟩

theorem smul (h : Scalar c p f) (k : Vector c q V) :
    Vector c (p+q) (fun z => f z • V z) where
  entry i := h.toPaid.mul (k.entry i)
  jump e x := by rw [h.jump e, k.jump e, Matrix.mulVec_smul]

end Vector
namespace Tensor

theorem zero : Tensor c p 0 where
  entry _ _ := .zero
  jump _ _ := by simp
  symm _ := Matrix.isSymm_zero

theorem add (h : Tensor c p S) (k : Tensor c p T) : Tensor c p (S+T) where
  entry i j := (h.entry i j).add (k.entry i j)
  jump e x := by simp only [Pi.add_apply, h.jump e, k.jump e, mul_add, add_mul]
  symm z := (h.symm z).add (k.symm z)

theorem neg (h : Tensor c p S) : Tensor c p (-S) where
  entry i j := (h.entry i j).neg
  jump e x := by simp only [Pi.neg_apply, h.jump e, mul_neg, neg_mul]
  symm z := (h.symm z).neg

theorem sub (h : Tensor c p S) (k : Tensor c p T) : Tensor c p (S-T) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem mono (h : Tensor c p S) (hle : q ≤ p) : Tensor c q S :=
  ⟨fun i j => (h.entry i j).mono hle, h.jump, h.symm⟩

theorem sum [Fintype ι] {S : ι → Mat} (h : ∀ i, Tensor c p (S i)) :
    Tensor c p (∑ i, S i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

theorem mul (h : Scalar c p f) (k : Tensor c q S) :
    Tensor c (p+q) (fun z => f z • S z) where
  entry i j := h.toPaid.mul (k.entry i j)
  jump e x := by rw [h.jump e, k.jump e, mul_smul_comm, smul_mul_assoc]
  symm z := (k.symm z).smul _

theorem smul (h : Scalar c 0 f) (k : Tensor c p S) :
    Tensor c p (fun z => f z • S z) :=
  (mul h k).mono (by rw [zero_add])

theorem act (h : Tensor c p S) (k : Vector c q V) :
    Vector c (p+q) (fun z => S z *ᵥ V z) where
  entry i := .sum (fun j => (h.entry i j).mul (k.entry j))
  jump {v v' i} e x := by
    rw [h.jump e, k.jump e, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      mul_assoc, i.orth, mul_one]

variable [ArcTheory]

theorem div_add (h : Tensor c p S) (k : Tensor c q T) (Γ z) :
    divergence Γ (S+T) z = divergence Γ S z + divergence Γ T z := by
  funext i
  simp only [divergence, Pi.add_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  simp_rw [(h.entry i _).grad_add (k.entry i _)]
  rw [Finset.sum_add_distrib]
  exact add_add_add_comm ..

theorem div_neg (h : Tensor c p S) (Γ z) :
    divergence Γ (-S) z = -divergence Γ S z := by
  funext i
  simp only [divergence, Pi.neg_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
  simp_rw [(h.entry i _).grad_neg]
  simp only [← neg_add, Finset.sum_neg_distrib]

theorem div_sub (h : Tensor c p S) (k : Tensor c q T) (Γ z) :
    divergence Γ (S-T) z = divergence Γ S z - divergence Γ T z := by
  rw [sub_eq_add_neg, h.div_add k.neg, k.div_neg, sub_eq_add_neg]

theorem div_sum [Fintype ι] {S : ι → Mat} (h : ∀ i, Tensor c p (S i)) (Γ z) :
    divergence Γ (∑ i, S i) z = ∑ i, divergence Γ (S i) z := by
  funext i
  simp only [divergence, Finset.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  simp_rw [Paid.grad_sum (fun k => (h k).entry i _), Finset.sum_apply]
  conv_lhs => enter [2, j]; rw [Finset.sum_comm (f := fun k m => Γ z i j k * S m z j k),
    ← Finset.sum_add_distrib]
  exact Finset.sum_comm

theorem div_smul (h : Scalar c q f) (k : Tensor c p S) (Γ z) :
    divergence Γ (fun z => f z • S z) z =
    f z • divergence Γ S z + S z *ᵥ grad f z := by
  funext i
  simp only [divergence, Pi.add_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.grad_mul (k.entry i j), mul_add, Finset.mul_sum]
  rw [mul_comm (grad _ _ _), add_assoc, add_comm]
  congr 2
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
end Tensor

/-- Active at a point if nonzero as a *spacetime* germ, at the exact
spectator value. -/
def Active {A : Type} [Zero A] (f : Here → A) (z : Here) : Prop :=
  ¬ ∀ᶠ y in nhdsZ z.2, f (z.1, y) = 0

namespace Active
variable {A B : Type} {z : Here}

theorem of_ne [Zero A] {f : Here → A} (h : f z ≠ 0) : Active f z :=
  fun g => h (mem_of_mem_nhdsZ (x := z.2) (S := {y | f (z.1, y) = 0}) g)

theorem of_zero [Zero A] [Zero B] {f : Here → A} {g : Here → B}
    (h : Active f z) (k : ∀ y, g y = 0 → f y = 0) : Active g z :=
  fun q => h (q.mono fun _ => k _)

theorem add [AddZeroClass A] {f g : Here → A} (h : Active (f+g) z) :
    Active f z ∨ Active g z :=
  or_iff_not_imp_left.mpr fun a b =>
    h ((Eventually.and (not_not.mp a) b).mono fun _ ⟨c, d⟩ => by
      rw [Pi.add_apply, c, d, add_zero])

theorem sub [AddGroup A] {f g : Here → A} (h : Active (f-g) z) :
    Active f z ∨ Active g z := by
  rw [sub_eq_add_neg] at h
  exact h.add.imp_right fun k => k.of_zero (fun _ e => by rw [Pi.neg_apply, e, neg_zero])

theorem sum [Fintype ι] [AddCommMonoid A] {f : ι → Here → A}
    (h : Active (∑ i, f i) z) : ∃ i, Active (f i) z := by
  by_contra! e
  exact h ((eventually_all.mpr (fun i => not_not.mp (e i))).mono fun y g => by
    rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ => g i)

theorem smul [AddCommGroup A] [Module K A] {u : Here → A}
    (h : Active (fun y => f y • u y) z) : Active f z ∧ Active u z :=
  ⟨h.of_zero (fun _ e => by rw [e, zero_smul]),
   h.of_zero (fun _ e => by rw [e, smul_zero])⟩

theorem mulVec (h : Active (fun y => S y *ᵥ V y) z) : Active S z ∧ Active V z :=
  ⟨h.of_zero (fun _ e => by rw [e, Matrix.zero_mulVec]),
   h.of_zero (fun _ e => by rw [e, Matrix.mulVec_zero])⟩

theorem grad_not_const (h : Active (grad f) z) (a : K) :
    ¬ ∀ᶠ y in nhdsZ z.2, f (z.1, y) = a := by
  intro e
  apply h
  refine (eventually_eventually_nhdsZ e).mono fun y d => ?_
  funext i
  unfold grad
  rw [difZ_congr (g := fun _ => a) d, difZ_const]; rfl

theorem of_grad (h : Active (grad f) z) : Active f z :=
  h.grad_not_const 0

end Active

end

/-!
## Splitting a disk symmetric tensor density

For the private exterior. Corresponds to ADS `tprivate`, split
argument. The K-level splitter, here formulated for any
differential `Climate`, is used twice: for ordinary era coverage
on the disk and for elliptic rescue at disk formation.

Here we take as given a supply of divergence restorers for sources
supported (through our zone of interest) in an admissible strip,
one per pen, and track the support, prices, and validity of the
result. See `Setup.restore`.

* Peel from the middle outwards: center, inner, outer.
* At each peel, partition into wedges, producing divergence errors.
  Split the errors into ordered-pair transfers. Settle the transfers
  through a footprint where they will be useful; there we can maintain
  *both* wedges' aperture requirements on the tails we produce.
* End the peel with an end cutoff, settling once more for the cutoff
  error. These tails may be very long, but are eligible and do not
  interfere with shrinking the unsettled area.
* We obtain the tensor split along with its scalar counterpart
  (partition of unity), satisfying a divergence law: the divergence
  of the pieces at a point in the demand zone is just the divergent
  input times the partition.
* We can truncate at the very end to have genuine support control.
-/

section

open ZoomCalc Filter Rotate
open scoped Matrix

variable [Zoom]

open Net

structure Map where
  l : K
  mer : Here → Vec
  /-- True disk coordinates in the porch. -/
  spot : Here → Prop
  /-- Where we need divergence control. -/
  check : Here → Prop
  Γ : Γs

namespace Map
variable (m : Map) (P : Peel)
def cap : Fn := fun z => P.cap m.l (m.mer z)
def extra : Fn := fun z => P.extra m.l (m.mer z)
def mark (i : P.Tags) : Fn := fun z => P.mark m.l i (m.mer z)
end Map

/-- Settlement for an admissible source. -/
structure Restores (c : Climate) (m : Map) (a : Pen) (p : ℝ) (V : Flux) (S : Mat) : Prop where
  tensor : Tensor c (p - 10*c.w) S
  div {z} : m.check z → divergence m.Γ S z = V z
  tail {z} : m.spot z → Active S z →
    ∃ y, m.spot y ∧ Active V y ∧ Travel m.l a (m.mer y) (m.mer z)

/-- Mask conditions (automatic with suitable regularity for `mer`). -/
structure Film (c : Climate) (m : Map) : Prop where
  size : Size m.l
  porch {z} : m.spot z → Porch (m.mer z)
  cap (P) : Scalar c 0 (m.cap P)
  extra (P) : Scalar c 0 (m.extra P)
  mark (P i) : Scalar c 0 (m.mark P i)
  shade {P : Peel} {i z} : P.Area m.l (m.mer z) → Active (m.mark P i) z →
    P.Shade i (m.mer z)
  face {P z} : Active (m.extra P) z → P.Face m.l (m.mer z)
  cap_face {P z} : Active (m.cap P) z → P.Face m.l (m.mer z)
  edge {P z} : Active (1 - m.cap P) z → P.Edge m.l (m.mer z)

structure Setup (c : Climate) (m : Map) : Prop extends Film c m where
  restore {V : Flux} {p} (a) : Vector c p V →
    (∀ ⦃z⦄, m.spot z → Active V z → Aim m.l a (m.mer z)) →
    ∃ S, Restores c m a p V S

namespace Setup

/-- A portion (scalar mask, tensor). -/
abbrev Portion := Fn × Mat

/-- A portion paid to `p`, with the correct divergence w.r.t. `D`, eligible through `U`. -/
structure Good (c : Climate) (m : Map) (D : Flux) (p : ℝ)
    (U : Vec → Prop) (r : Portion) : Prop where
  scalar : Scalar c 0 r.1
  tensor : Tensor c p r.2
  nn (z) : 0 ≤ r.1 z
  div {z} : m.check z → divergence m.Γ r.2 z = r.1 z • D z
  mask {z} : m.spot z → r.1 z ≠ 0 → U (m.mer z)
  support {z} : m.spot z → Active r.2 z → U (m.mer z)

variable {c : Climate} {m : Map} {P : Peel} {D : Flux} {p q : ℝ} {U : Vec → Prop}
  {s t : Portion} {z : Here}

theorem Good.zero : Good c m D p U 0 where
  scalar := .zero
  tensor := .zero
  nn _ := le_rfl
  div {z} _ := by
    change divergence _ 0 _ = (0 : K) • _
    funext i
    unfold divergence
    simp only [Pi.zero_apply, Matrix.zero_apply, grad_const, mul_zero, Finset.sum_const_zero,
      add_zero, zero_smul]
  mask _ n := (n rfl).elim
  support _ h := (h (.of_forall (fun _ => rfl))).elim

theorem Good.mono (h : Good c m D p U s) (hle : q ≤ p) : Good c m D q U s :=
  { h with tensor := h.tensor.mono hle }

theorem Good.add [ArcTheory] (h : Good c m D p U s) (k : Good c m D p U t) :
    Good c m D p U (s+t) where
  scalar := h.scalar.add k.scalar
  tensor := h.tensor.add k.tensor
  nn z := add_nonneg (h.nn z) (k.nn z)
  div hz := by
    rw [Prod.snd_add, Prod.fst_add, h.tensor.div_add k.tensor, h.div hz, k.div hz,
      Pi.add_apply, add_smul]
  mask {z} hz hn := by
    by_cases e : s.1 z = 0
    · exact k.mask hz fun f => hn (by rw [Prod.fst_add, Pi.add_apply, e, f, add_zero])
    · exact h.mask hz e
  support hz a := a.add.elim (h.support hz) (k.support hz)

theorem Good.sum [ArcTheory] {ι : Type} [Fintype ι] {f : ι → Portion}
    (h : ∀ i, Good c m D p U (f i)) : Good c m D p U (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

/-! ### Peeling: settle pairwise transfers through the face -/

/-- Ordered-pair transfer (source). -/
def transfer (m : Map) (P : Peel) (S : Mat) (i j : P.Tags) : Flux :=
  fun z => m.extra P z • m.mark P j z • (S z *ᵥ grad (m.mark P i) z)

variable (h : Setup c m)

include h in
theorem grad_sum [ArcTheory] (P z) : ∑ i, grad (m.mark P i) z = 0 := by
  rw [← Paid.grad_sum (fun i => (h.mark P i).toPaid),
    show (fun z => ∑ i, m.mark P i z) = (fun _ => 1) from funext fun z => P.sum_mark h.size _,
    grad_const]

include h in
theorem row (S : Mat) (i : P.Tags) (z) :
    ∑ j, transfer m P S i j z = m.extra P z • (S z *ᵥ grad (m.mark P i) z) := by
  have e : ∑ j, m.mark P j z = 1 := P.sum_mark h.size _
  simp only [transfer, ← Finset.smul_sum, ← Finset.sum_smul, e, one_smul]

include h in
theorem col [ArcTheory] (S : Mat) (j : P.Tags) (z) :
    ∑ i, transfer m P S i j z = 0 := by
  simp only [transfer, ← Finset.smul_sum, ← Matrix.mulVec_sum, h.grad_sum, Matrix.mulVec_zero,
    smul_zero]

theorem extra_one (hp : m.cap P z ≠ 0) : m.extra P z = 1 := by
  apply K.smoothTransition.one_of_one_le
  exact le_of_not_gt fun w => hp (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr w.le))

section
variable (g : Good c m D p (P.Area m.l) s)
include h g

theorem target {i j : P.Tags} (hz : m.spot z) (a : Active (transfer m P s.2 i j) z) :
    P.Target m.l i (m.mer z) ∧ P.Target m.l j (m.mer z) := by
  obtain ⟨ae, a⟩ := a.smul
  obtain ⟨aj, a⟩ := a.smul
  obtain ⟨a, ai⟩ := a.mulVec
  have r := g.support hz a
  exact ⟨⟨h.porch hz, r, h.face ae, h.shade r ai.of_grad⟩,
    ⟨h.porch hz, r, h.face ae, h.shade r aj⟩⟩

theorem settle [ArcTheory] (i j : P.Tags) :
    ∃ S, Restores c m (P.pilot i j) (p-c.w) (transfer m P s.2 i j) S := by
  apply h.restore
  · exact (Vector.smul (h.extra P) (Vector.smul (h.mark P j)
      (g.tensor.act (h.mark P i).gradient))).mono (by simp [sub_eq_add_neg])
  · intro z hz a
    obtain ⟨ti, tj⟩ := h.target g hz a
    exact Peel.aim_pilot h.size ti tj

theorem peel_pre [ArcTheory] :
    ∃ pre : P.Tags → Mat,
      (∑ i, pre i = s.2) ∧
      (∀ i, Tensor c (p-c.w-10*c.w) (pre i)) ∧
      (∀ i z, m.check z → m.cap P z ≠ 0 →
        divergence m.Γ (pre i) z = m.mark P i z • s.1 z • D z) ∧
      (∀ i z, m.spot z → P.Face m.l (m.mer z) → Active (pre i) z →
        Aim m.l (P.pen i) (m.mer z)) := by
  choose A a using h.settle g
  have ta i j := (a i j).tensor
  have ts := g.tensor.mono (show p-c.w-10*c.w ≤ p by linarith only [c.nonneg])
  have tb i := Tensor.smul (h.mark P i) ts
  have tr i := Tensor.sum (ta i)
  have tc i := Tensor.sum (fun j => ta j i)
  refine ⟨fun i => ((fun z => m.mark P i z • s.2 z) - ∑ j, A i j) + ∑ j, A j i, ?_,
    fun i => ((tb i).sub (tr i)).add (tc i), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm (f := A),
      sub_add_cancel]
    funext z
    rw [Finset.sum_apply, ← Finset.sum_smul,
      show ∑ i, m.mark P i z = 1 from P.sum_mark h.size _, one_smul]
  · intro i z hz hc
    rw [((tb i).sub (tr i)).div_add (tc i), (tb i).div_sub (tr i),
      Tensor.div_smul (h.mark P i) g.tensor, g.div hz, Tensor.div_sum (ta i),
      Tensor.div_sum (fun j => ta j i)]
    simp_rw [(a _ _).div hz]
    rw [h.col, h.row, extra_one hc, one_smul, add_sub_cancel_right, add_zero]
  · intro i z hz face active
    have pair (i j : P.Tags) (act : Active (A i j) z) :
        Aim m.l (P.pen i) (m.mer z) ∧ Aim m.l (P.pen j) (m.mer z) := by
      obtain ⟨y, hy, ay, gone⟩ := (a i j).tail hz act
      obtain ⟨ti, tj⟩ := h.target g hy ay
      exact Peel.pair h.size ti tj gone (h.porch hz) face
    rcases active.add with ar|ac
    · rcases ar.sub with ab|ar
      · obtain ⟨ai, ab⟩ := ab.smul
        have r := g.support hz ab
        exact Peel.Target.aim ⟨h.porch hz, r, face, h.shade r ai⟩ h.size
      · obtain ⟨j, act⟩ := ar.sum
        exact (pair i j act).1
    · obtain ⟨j, act⟩ := ac.sum
      exact (pair j i act).2

end

/-! ### Ending cutoff -/

variable [ArcTheory]

include h in
theorem peel_cut (g : Good c m D p (P.Area m.l) s) (i : P.Tags) {B : Mat}
    (ten : Tensor c (p-c.w-10*c.w) B)
    (div : ∀ z, m.check z → m.cap P z ≠ 0 →
      divergence m.Γ B z = m.mark P i z • s.1 z • D z)
    (aim : ∀ z, m.spot z → P.Face m.l (m.mer z) → Active B z →
      Aim m.l (P.pen i) (m.mer z)) :
    ∃ f : Portion,
      Good c m D (p-22*c.w) (Ready m.l (P.pen i)) f ∧
      (∀ z, f.1 z = m.cap P z * (m.mark P i z * s.1 z)) ∧
      ∀ z, m.spot z → Active ((fun y => m.cap P y • B y) - f.2) z →
        P.Rest m.l (m.mer z) := by
  have C := h.cap P
  let V : Flux := fun z => B z *ᵥ grad (m.cap P) z
  have point {z} (hz : m.spot z) (a : Active V z) :
      Aim m.l (P.pen i) (m.mer z) := by
    obtain ⟨ab, ad⟩ := a.mulVec
    exact aim z hz (h.cap_face ad.of_grad) ab
  obtain ⟨A, t⟩ := h.restore (P.pen i) (ten.act C.gradient) (fun _ hz a => point hz a)
  have b := Tensor.smul C ten
  refine ⟨⟨fun z => m.cap P z * (m.mark P i z * s.1 z),
    (fun z => m.cap P z • B z) - A⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl, ?_⟩ <;> dsimp only
  · simpa only [zero_add] using C.mul ((h.mark P i).mul g.scalar)
  · exact (b.mono (by linarith only [c.nonneg])).sub (t.tensor.mono (by linarith only))
  · exact fun z => mul_nonneg (P.cap_mem ..).1
      (mul_nonneg (P.mark_mem h.size _ _).1 (g.nn z))
  · intro z hz
    rw [b.div_sub t.tensor, Tensor.div_smul C ten, t.div hz, add_sub_cancel_right,
      mul_smul, mul_smul]
    by_cases e : m.cap P z = 0
    · simp only [e, zero_smul]
    rw [div z hz e]
  · intro z hz a
    obtain ⟨ac, a⟩ := mul_ne_zero_iff.mp a
    obtain ⟨ai, a⟩ := mul_ne_zero_iff.mp a
    have r := g.mask hz a
    exact (Peel.Target.aim ⟨h.porch hz, r, h.cap_face (.of_ne ac), h.shade r (.of_ne ai)⟩
      h.size).ready h.size
  · intro z hz a
    rcases a.sub with a | a
    · obtain ⟨ac, ab⟩ := a.smul
      exact (aim z hz (h.cap_face ac) ab).ready h.size
    · obtain ⟨y, hy, ay, moved⟩ := t.tail hz a
      exact moved.ready h.size (point hy ay)
  · intro z hz a
    rw [sub_sub_cancel] at a
    obtain ⟨y, _, ay, moved⟩ := t.tail hz a
    obtain ⟨_, ad⟩ := ay.mulVec
    refine Peel.Edge.push (h.edge ?_) h.size moved
    exact fun e => ad.grad_not_const 1 (e.mono fun _ d => (sub_eq_zero.mp d).symm)

include h in
theorem peel_batch (g : Good c m D p (P.Area m.l) s) :
    ∃ f : P.Tags → Portion,
      (∀ i, Good c m D (p-22*c.w) (Ready m.l (P.pen i)) (f i)) ∧
      Good c m D (p-22*c.w) (P.Rest m.l) (s - ∑ i, f i) := by
  obtain ⟨B, sum, t, d, a⟩ := h.peel_pre g
  choose f hf fst tails using fun i => h.peel_cut g i (t i) (d i) (a i)
  have mask (z) :
      (s - ∑ i, f i).1 z = (1 - m.cap P z) * s.1 z := by
    rw [Prod.fst_sub, Prod.fst_sum, Pi.sub_apply, Finset.sum_apply]
    simp_rw [fst]
    rw [← Finset.mul_sum, ← Finset.sum_mul,
      show ∑ i, m.mark P i z = 1 from P.sum_mark h.size _, sub_mul, one_mul]
  have total : Good c m D (p-22*c.w) (fun _ => True) (∑ i, f i) :=
    .sum (fun i => { hf i with mask := fun _ _ => trivial, support := fun _ _ => trivial })
  refine ⟨f, hf, ⟨g.scalar.sub total.scalar,
    (g.tensor.mono (by linarith only [c.nonneg])).sub total.tensor, ?_, ?_, ?_, ?_⟩⟩
  · intro z
    rw [mask]
    exact mul_nonneg (sub_nonneg.mpr (P.cap_mem ..).2) (g.nn _)
  · intro z hz
    rw [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, g.tensor.div_sub total.tensor, g.div hz,
      total.div hz, sub_smul]
  · intro z _ n
    rw [mask] at n
    exact (h.edge (.of_ne (mul_ne_zero_iff.mp n).1)).rest h.size
  · intro z hz n
    have eq : (s - ∑ i, f i).2 =
        (fun y => (1 - m.cap P) y • s.2 y) +
        ∑ i, ((fun y => m.cap P y • B i y) - (f i).2) := by
      rw [Prod.snd_sub, Prod.snd_sum, ← sum, Finset.sum_sub_distrib]
      funext y
      simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply, Finset.sum_apply,
        ← Finset.smul_sum, sub_smul, one_smul]
      abel
    rw [eq] at n
    rcases n.add with n|n
    · exact (h.edge n.smul.1).rest h.size
    · obtain ⟨i, n⟩ := n.sum
      exact tails i z hz n

/-! ### Running all three peels

Put outputs in any requested bins, according to an assignment on pens.
-/

variable {I : Type} [Fintype I] (bin : Pen → I)

omit [ArcTheory] [Fintype I] in
def eligible (m : Map) (bin : Pen → I) (i : I) (u : Vec) : Prop :=
  ∃ a, bin a = i ∧ Ready m.l a u

include h in
theorem batch (P : Peel) (g : Good c m D p (P.Area m.l) s) :
    ∃ out : I → Portion,
      (∀ i, Good c m D (p-22*c.w) (eligible m bin i) (out i)) ∧
      Good c m D (p-22*c.w) (P.Rest m.l) (s - ∑ i, out i) := by
  classical
  obtain ⟨f, gf, left⟩ := h.peel_batch g
  refine ⟨fun i => ∑ j, if bin (P.pen j) = i then f j else 0, ?_, ?_⟩
  · intro i
    refine Good.sum (fun j => ?_)
    split
    · next e =>
        exact { gf j with
          mask := fun hz n => ⟨_, e, (gf j).mask hz n⟩
          support := fun hz n => ⟨_, e, (gf j).support hz n⟩ }
    · exact .zero
  · rw [Finset.sum_comm]
    simpa

include h in
theorem batch_all {S} (g : Tensor c p S) :
    ∃ out : I → Portion,
      (∀ i, Good c m (divergence m.Γ S) (p-66*c.w) (eligible m bin i) (out i)) ∧
      ∀ z, m.spot z → (∑ i, (out i).1 z = 1) ∧ ∑ i, (out i).2 z = S z := by
  let init : Portion := (1, S)
  have initial : Good c m (divergence m.Γ S) p (Peel.center.Area m.l) init :=
    ⟨.one, g, fun _ => zero_le_one, fun _ => (one_smul K _).symm,
      fun _ _ => trivial, fun _ _ => trivial⟩
  obtain ⟨a, ga, g⟩ := h.batch bin .center initial
  obtain ⟨b, gb, g⟩ := h.batch bin .inner g
  obtain ⟨d, gd, g⟩ := h.batch bin .outer g
  let out := a+b+d
  refine ⟨out, fun i =>
    ((ga i).mono (by linarith only [c.nonneg])).add ((gb i).mono (by linarith only [c.nonneg]))
    |>.add ((gd i).mono (by linarith only)),
    ?_⟩
  intro z hz
  rw [sub_sub init, sub_sub init, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at g
  have m0 : (init - ∑ i, out i).1 z = 0 := by
    by_contra n; exact g.mask hz n
  have s0 : (init - ∑ i, out i).2 z = 0 := by
    by_contra n; exact g.support hz (.of_ne n)
  rw [Prod.fst_sub, Prod.fst_sum, Pi.sub_apply, Finset.sum_apply] at m0
  rw [Prod.snd_sub, Prod.snd_sum, Pi.sub_apply, Finset.sum_apply] at s0
  exact ⟨(sub_eq_zero.mp m0).symm, (sub_eq_zero.mp s0).symm⟩

end Setup

structure Seal (c : Climate) (m : Map) (χ : Fn) : Prop where
  scalar : Scalar c 0 χ
  range (z) : χ z ∈ Set.Icc 0 1
  zone {z} : χ z ≠ 0 → m.spot z ∧ m.check z

variable {I : Type} [Fintype I]

/-- The requested split after truncation by `χ`. -/
structure Result (c : Climate) (m : Map) (bin : Pen → I)
    (χ : Fn) (p : ℝ) (S : Mat) (f : I → Fn) (T : I → Mat) : Prop where
  scalar (i) : Scalar c 0 (f i)
  tensor (i) : Tensor c (p - 66*c.w) (T i)
  range (i z) : f i z ∈ Set.Icc 0 1
  sum_mask (z) : ∑ i, f i z = χ z
  sum_tensor (z) : ∑ i, T i z = χ z • S z
  support (i z) : f i z ≠ 0 ∨ T i z ≠ 0 →
    χ z ≠ 0 ∧ ∃ a, bin a = i ∧ Ready m.l a (m.mer z)
  div (i z) : grad χ z = 0 →
    divergence m.Γ (T i) z = f i z • divergence m.Γ S z

theorem Setup.split [ArcTheory] {c m} (h : Setup c m) (bin : Pen → I)
    {χ p S} (cut : Seal c m χ) (s : Tensor c p S) :
    ∃ f T, Result c m bin χ p S f T := by
  obtain ⟨out, o, total⟩ := h.batch_all bin s
  let f i z := χ z * (out i).1 z
  have nn i z : 0 ≤ f i z :=
    mul_nonneg (cut.range z).1 ((o i).nn z)
  have sum z : ∑ i, f i z = χ z := by
    unfold f
    rw [← Finset.mul_sum]
    by_cases e : χ z = 0
    · rw [e, zero_mul]
    · rw [(total z (cut.zone e).1).1, mul_one]
  refine ⟨f, fun i z => χ z • (out i).2 z, ?_, fun i => Tensor.smul cut.scalar (o i).tensor,
    ?_, sum, ?_, ?_, ?_⟩
  · intro i; simpa only [add_zero] using cut.scalar.mul (o i).scalar
  · intro i z
    refine ⟨nn i z, le_trans ?_ (cut.range z).2⟩
    rw [← sum z]
    exact Finset.single_le_sum (fun j _ => nn j z) (Finset.mem_univ i)
  · intro z
    rw [← Finset.smul_sum]
    by_cases e : χ z = 0
    · simp only [e, zero_smul]
    · rw [(total z (cut.zone e).1).2]
  · rintro i z (n|n)
    · obtain ⟨a, b⟩ := mul_ne_zero_iff.mp n
      exact ⟨a, (o i).mask (cut.zone a).1 b⟩
    · obtain ⟨a, b⟩ := smul_ne_zero_iff.mp n
      exact ⟨a, (o i).support (cut.zone a).1 (.of_ne b)⟩
  · intro i z hz
    unfold f
    rw [Tensor.div_smul cut.scalar (o i).tensor, hz, Matrix.mulVec_zero, add_zero, mul_smul]
    by_cases e : χ z = 0
    · simp only [e, zero_smul]
    · rw [(o i).div (cut.zone e).2]

end

/-!
## Disk split: sharp regularity of the masks

The mask transitions use polynomial arguments in the meridian
displacement measured in core units. We check a single sharp
test for these functions:

* On arcs within price −p in these units, and varying by high price
  p (p nonnegative), they give arcs.

In particular we can take p=0 in the core. With the required
regularity of the meridian displacement, this will account for
isotropic costs in the entire actuator and also sharp costs through
the private core. Here we assume a postprocessing rule to isolate
this check (`Grain`) and derive the `Film` conditions.
-/

open ZoomCalc Filter Rotate
open scoped Matrix

variable [Zoom]

open Net

/-- Arc test with center of cost at most p at core scale. -/
structure Grain (l : K) (p : ℝ) (u : K → Vec) : Prop where
  nonneg : 0 ≤ p
  arc : Arc u
  price (i) : Price (-p) (u 0 i / l)
  shift (i) : ∀ t ∈ delta, High p ((u t i - u 0 i) / l)

structure Sharp (l : K) (f : Vec → K) : Prop where
  lifts : Lifts f
  arc {p u} : Grain l p u → Arc (fun t => f (u t))

structure Stock (c : Climate) (m : Map) : Prop where
  size : Size m.l
  porch {z} : m.spot z → Porch (m.mer z)
  jump {v v' i} : c.jump v v' i → ∀ x, m.mer (v', i.pos x) = m.mer (v, x)
  post {f} : Sharp m.l f → c.clear (fun z => f (m.mer z))

variable {l : K} {f g : Vec → K}

/-- Sharp with shift price controlled on the test arcs. -/
structure Shifted (l : K) (rise : ℝ → ℝ) (f : Vec → K) : Prop extends Sharp l f where
  price {p u} : Grain l p u → ∀ t ∈ delta, Price (rise p) (f (u t) - f (u 0))

structure Mid (l : K) (f : Vec → K) : Prop extends Shifted l id f where
  center {p u} : Grain l p u → Price (-p) (f (u 0))

theorem coord_mid (i) : Mid l (fun v => v i / l) where
  lifts := by simp_rw [div_eq_mul_inv]; exact (LiftsOn.id.apply i).mul (.const _)
  arc h := by simp_rw [div_eq_mul_inv]; exact (h.arc.apply i).mul (.const _)
  price h t ht := by rw [← sub_div]; exact (h.shift i t ht).price
  center h := h.price i

theorem Sharp.mul (h : Sharp l f) (k : Sharp l g) :
    Sharp l (fun v => f v * g v) :=
  ⟨h.lifts.mul k.lifts, fun d => (h.arc d).mul (k.arc d)⟩

namespace Shifted
variable {r : ℝ → ℝ} {a : K}

theorem const (a : K) : Shifted l r (fun _ => a) where
  lifts := .const _
  arc _ := .const _
  price _ _ _ := by rw [sub_self]; exact .zero

theorem add (h : Shifted l r f) (k : Shifted l r g) :
    Shifted l r (fun v => f v + g v) where
  lifts := h.lifts.add k.lifts
  arc d := (h.arc d).add (k.arc d)
  price {p u} d t ht := by
    convert (h.price d t ht).add (k.price d t ht) using 1; abel

theorem sub (h : Shifted l r f) (k : Shifted l r g) :
    Shifted l r (fun v => f v - g v) where
  lifts := h.lifts.sub k.lifts
  arc d := (h.arc d).sub (k.arc d)
  price {p u} d t ht := by
    convert (h.price d t ht).sub (k.price d t ht) using 1; abel

theorem scale (pa : Price 0 a) (h : Shifted l r f) :
    Shifted l r (fun v => a * f v) where
  toSharp := Sharp.mul (const (r:=r) a).toSharp h.toSharp
  price d t ht := by rw [← mul_sub]; simpa only [zero_add] using pa.mul (h.price d t ht)

theorem smooth [ArcTheory] [ElemTheory] (h : Shifted l (fun _ => 0) f) :
    Sharp l (fun v => K.smoothTransition (f v)) :=
  ⟨h.lifts.smoothTransition, fun d => (h.arc d).smoothTransition (h.price d)⟩

end Shifted

namespace Mid

theorem add (h : Mid l f) (k : Mid l g) : Mid l (fun v => f v + g v) :=
  ⟨h.toShifted.add k.toShifted, fun d => (h.center d).add (k.center d)⟩

theorem scale {a : K} (pa : Price 0 a) (h : Mid l f) : Mid l (fun v => a * f v) :=
  ⟨h.toShifted.scale pa, fun d => by simpa only [zero_add] using pa.mul (h.center d)⟩

theorem low (h : Mid l f) : Shifted l (fun _ => 0) f :=
  ⟨h.toSharp, fun d t ht => (h.price d t ht).mono d.nonneg⟩

theorem sq (h : Mid l f) : Shifted l (fun _ => 0) (fun v => (f v)^2) where
  toSharp := by simp_rw [pow_two]; exact h.toSharp.mul h.toSharp
  price {p u} d t ht := by
    rw [sq_sub_sq]
    have px : Price (-p) (f (u t)) := by
      rw [← sub_add_cancel (f (u t)) (f (u 0))]
      exact ((h.low.price d t ht).mono (neg_nonpos.mpr d.nonneg)).add (h.center d)
    simpa only [id_eq, neg_add_cancel] using (px.add (h.center d)).mul (h.price d t ht)

end Mid

namespace Mask

theorem x_mid (i) : Mid l (fun v => x i v / l) := by
  simp only [x, X', add_div, mul_div_assoc]
  exact Mid.add (.scale (Price.real _) (coord_mid _)) (.scale (Price.real _) (coord_mid _))

theorem y_mid (i) : Mid l (fun v => y i v / l) := by
  simp only [y, Y', add_div, mul_div_assoc]
  exact Mid.add (.scale (Price.real _).neg (coord_mid _)) (.scale (Price.real _) (coord_mid _))

theorem radial : Shifted l (fun _ => 0) (fun v => r2 v / l^2) := by
  simp only [r2, add_div, ← div_pow]
  exact (coord_mid _).sq.add (coord_mid _).sq

theorem front_shifted (i) : Shifted l (fun _ => 0) (front l i) := by
  unfold front
  simp only [mul_div_assoc]
  exact .add (.const _) ((x_mid i).low.scale (.ofNat _))

theorem side_shifted (i) : Shifted l (fun _ => 0) (side l i) := by
  have small : Price 0 (0.00045^2 : K) :=
    Price.one.of_le (sq_nonneg _) (by norm_num)
  have big : Price 0 (1e10 : K) := by norm_num; exact .ofNat _
  unfold side
  simp only [mul_div_assoc, sub_div, ← div_pow]
  exact .add (.const _) (.scale big ((radial.scale small).sub (y_mid i).sq))

theorem raw_price (l i v) : Price 0 (raw l i v) :=
  Price.one.of_le (raw_nonneg ..)
    ((mul_le_of_le_one_left (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)).trans
      (K.smoothTransition.le_one _))

variable [ArcTheory] [ElemTheory]

theorem raw_sharp (i) : Sharp l (raw l i) :=
  (front_shifted i).smooth.mul (side_shifted i).smooth

theorem total_sharp : Sharp l (total l) where
  lifts := LiftsOn.sum (fun i _ => (raw_sharp i).lifts)
  arc {_ u} d := Arc.sum (f := fun t i => raw l i (u t)) (fun i _ => (raw_sharp i).arc d)

theorem share_sharp (s : Size l) (i) : Sharp l (share l i) where
  lifts := (raw_sharp i).lifts.div total_sharp.lifts
    (fun v _ => (zero_lt_one.trans_le (total_ge s v)).ne')
  arc {_ u} d := by
    simp only [share, div_eq_mul_inv]
    refine ((raw_sharp i).arc d).mul ((total_sharp.arc d).inv
      (fun t _ => Price.sum (fun j _ => raw_price ..)) ?_)
    apply (ExactPrice.one (A := K)).low.of_abs_le
    rw [abs_one]
    exact (total_ge s _).trans (le_abs_self _)

end Mask

namespace Peel

theorem dial_shifted (P : Peel) : Shifted l (fun _ => 0) (P.dial l) := by
  change Shifted _ _ (fun v => P.dial l v)
  cases P <;> simp only [dial, mul_div_assoc]
  · exact (Shifted.const _).sub (Mask.radial.scale (.ofNat _))
  · exact (Shifted.const _).sub Mask.radial
  · exact .const _

end Peel

namespace Stock
variable {c : Climate} {m : Map} (s : Stock c m)
include s

theorem scalar (h : Sharp m.l f) (small : ∀ v, f v ∈ Set.Icc 0 1) :
    Scalar c 0 (fun z => f (m.mer z)) where
  clear := s.post h
  price _ := Price.one.of_le (small _).1 (small _).2
  jump e x := congrArg f (s.jump e x)

variable [ArcTheory] {z : Here}

private theorem near (h : Sharp m.l f) {a : K} (p : 0 < a) :
    ∀ᶠ y in nhdsZ z.2, |f (m.mer (z.1, y)) - f (m.mer z)| < a := by
  have t : HolAt (fun y => f (m.mer (z.1, y))) z.2 :=
    HolAt.comp (f := fun y => (z.1, y))
      (show HolAt (fun z => f (m.mer z)) z from ⟨_, (c.uniform (s.post h)).hol z⟩)
      ⟨0, .pair (.const _) .id⟩
  obtain ⟨r, low⟩ := exists_low p.ne'
  obtain ⟨q, k⟩ := t.contAtZ r
  refine mem_nhdsZ.mpr ⟨q, fun y hy => lt_of_not_ge fun g => ?_⟩
  exact low.of_abs_le ((abs_of_pos p).le.trans g) (k hy)

private theorem side (h : Sharp m.l f) {a : K} (p : f (m.mer z) < a) :
    ∀ᶠ y in nhdsZ z.2, f (m.mer (z.1, y)) < a :=
  (s.near h (sub_pos.mpr p)).mono fun _ k =>
    (sub_lt_sub_iff_right _).mp (lt_of_abs_lt k)

theorem needed {i}
    (a : Active (fun y => Mask.share m.l i (m.mer y)) z) :
    Mask.Needed m.l i (m.mer z) :=
  ⟨le_of_not_gt fun g => a ((s.side (Mask.front_shifted i).toSharp g).mono fun _ k =>
      Mask.share_zero (fun t => k.not_ge t.1)),
   le_of_not_gt fun g => a ((s.side (Mask.side_shifted i).toSharp g).mono fun _ k =>
      Mask.share_zero (fun t => k.not_ge t.2))⟩

theorem film [ElemTheory] : Film c m where
  size := s.size
  porch := s.porch
  cap P := s.scalar ((P.dial_shifted.sub (.const _)).smooth) (P.cap_mem _)
  extra P := s.scalar P.dial_shifted.smooth
    (fun _ => ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩)
  mark P i := s.scalar (by
    cases P
    · exact (Shifted.const (r := id) 1).toSharp
    · exact Mask.share_sharp s.size i
    · exact Mask.share_sharp s.size i) (P.mark_mem s.size i)
  shade {P i z} r a := by
    cases P
    · trivial
    · exact Mask.inner_shade s.size (s.needed a) r
    · exact Mask.outer_shade s.size (s.needed a) r
  face {P z} a :=
    Peel.dial_face s.size (le_of_not_gt fun g => a ((s.side P.dial_shifted.toSharp g).mono
      fun _ k => K.smoothTransition.zero_of_nonpos k.le))
  cap_face {P z} a :=
    Peel.dial_face s.size (le_of_not_gt fun g => a ((s.side P.dial_shifted.toSharp g).mono
      fun _ k => K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (k.le.trans zero_le_one))))
  edge {P z} a := by
    refine Peel.dial_edge s.size (le_of_not_gt fun g => a ?_)
    refine (s.near (z := z) P.dial_shifted.toSharp (sub_pos.mpr g)).mono fun y k => ?_
    rw [abs_sub_comm] at k
    exact sub_eq_zero.mpr (K.smoothTransition.one_of_one_le (by karith [lt_of_abs_lt k])).symm

end Stock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Split

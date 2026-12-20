module

public import OAI.NumberTheory.BSD.C03.Slope.Tilt
import OAI.NumberTheory.BSD.C03.ExtD.Layers
import OAI.NumberTheory.BSD.Prob.Law.Tail
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
namespace OAI.NumberTheory.BSD.Rect.TiltedUpper
open C03.ExtD.Reverse HeckeWeil.AR

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]

/-- Laws of the three layers when isolating [a,x]. -/
private def layers (D : Degree L) (a x : L) : Layers :=
  ⟨D.lawOn a, D.lawBetween a x, D.lawBetween x ⊤⟩

/-- Combined with a strike shift by −m, gives the scores m, 0, −2m. -/
private def pen (m : ℝ) (a x : L) : Penalty L :=
  Penalty.one m a + Penalty.one (2*m) x

private theorem pen_cost {m : ℝ} (hm : 0 ≤ m) (a x u : L) :
    (pen m a x).cost u = m * gap u a + 2*m * gap u x := by
  rw [pen, Penalty.add_cost, Penalty.one_cost, Penalty.one_cost, max_eq_left hm,
      max_eq_left (mul_nonneg (by norm_num) hm)]

variable {D : Degree L} {E : Degree M} {F : Degree P} {R : Rect L M P}
         {a x : L} {b y : M}

/-- Estimate the tilted law by a sum of shifts of layer laws. -/
private theorem split_law (d : D.Closed) (ha : D.reg a) (hx : D.reg x) (ax : a ≤ x)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    ((D.penalize (pen m a x)).law.shift m).call t ≤ ((layers D a x).mix m).call t := by
  rw [Law.call_shift, (d.penalize _).call_law]
  simp only [layers, Layers.mix, Law.call_add, Law.call_shift]
  rw [d.call_lawOn ha, d.call_lawBetween ha ax hx, d.call_lawBetween hx le_top D.reg_top]
  apply Degree.call_le
  intro u hu
  change D.reg u at hu
  rw [D.d_penalize hu, pen_cost hm, gap_eq, gap_eq]
  refine le_trans ?_ (add_le_add (add_le_add
    (D.le_callOn (D.reg_inf hu ha) inf_le_right _)
    (D.le_callBetween (D.reg_sup (D.reg_inf hu hx) ha) le_sup_right
      (sup_le inf_le_right ax) _))
    (D.le_callBetween (D.reg_sup hu hx) le_sup_right le_top _))
  rw [← gap_eq_sup, ← gap_eq_sup, gap_eq, gap_eq, inf_assoc, inf_eq_right.mpr ax]
  have h := D.supermod (D.reg_inf hu hx) ha
  rw [inf_assoc, inf_eq_right.mpr ax] at h
  cash only [D.supermod hu hx, h]

/-- Score on left cylinders, evaluated at any cut z in the cell. -/
private theorem pen_left {z : P}
    (lo : R.corner a x b y ≤ z) (hi : z ≤ R.box x y) {m : ℝ} (hm : 0 ≤ m) :
    ((pen m a x).push R.left).cost z = m * (len z - len a * len y) := by
  have meet : z ⊓ R.left a = R.box a y := by
    refine le_antisymm ?_ (le_inf (le_sup_left.trans lo) (R.box_le_left ..))
    rw [box_eq_inf]
    exact le_inf inf_le_right (inf_le_left.trans (hi.trans (R.box_le_right ..)))
  have bound := hi.trans (R.box_le_left ..)
  have e : (pen m a x).push R.left = pen m (R.left a) (R.left x) := by simp [pen]
  rw [e, pen_cost hm, gap_of_le bound, mul_zero, add_zero, gap_eq, meet, R.len_box]

private def expect (D : Degree L) (E : Degree M) (a x : L) (b y : M) :=
  (D.d a * len y + len a * E.d y) +
    (D.d x * len b + len x * E.d b) -
      (D.d a * len b + len a * E.d b)

/-- Core bound in the cell, without cylinder lower bounds. -/
private theorem estimate (u : R.TiltedUpper D E F) (d : D.Closed) (e : E.Closed)
    (ax : a ≤ x) (by' : b ≤ y) (ha : D.reg a) (hx : D.reg x) (hb : E.reg b) (hy : E.reg y)
    {z : P} (hz : F.reg z) (lo : R.corner a x b y ≤ z) (hi : z ≤ R.box x y) (t : ℝ) :
    F.d z - t * len z ≤ expect D E a x b y - t * len (R.corner a x b y) +
      (D.lawBetween a x * E.lawBetween b y).call t := by
  let A := layers D a x
  let B := layers E b y
  have rate : A.rate B = len a * len y + len x * len b := by
    simp only [A, B, layers, Layers.rate, d.mass_lawOn ha, e.mass_lawOn hb,
      d.mass_lawBetween ha ax hx, e.mass_lawBetween hb by' hy]
    ring
  have mass : (A.corner B).mass = len (R.corner a x b y) := by
    simp only [R.len_corner ax by', A, B, layers, Layers.corner, Law.mass_add, Law.mass_mul,
      d.mass_lawOn ha, e.mass_lawOn hb, d.mass_lawBetween ha ax hx,
      e.mass_lawBetween hb by' hy]
    ring
  have mean : (A.corner B).mean = expect D E a x b y := by
    simp only [expect, A, B, layers, Layers.corner, Law.mean_add, Law.mean_mul,
      d.mass_lawOn ha, e.mass_lawOn hb, d.mass_lawBetween ha ax hx,
      e.mass_lawBetween hb by' hy, d.mean_lawOn ha, e.mean_lawOn hb,
      d.mean_lawBetween ha ax hx, e.mean_lawBetween hb by' hy]
    ring
  rw [← mass, ← mean]
  apply A.bound B t
  intro m hm
  rw [rate]
  refine le_trans ?_ (Law.call_mul_le
    (split_law d ha hx ax hm) (split_law e hb hy by' hm) t)
  have shift (P Q : Law) : P.shift m * Q.shift m = (P * Q).shift (m + m) := by
    rw [Law.shift, Law.shift, Law.shift, Law.dirac_add, mul_mul_mul_comm]
  rw [shift, Law.call_shift]
  refine le_trans ?_ (u _ _ _)
  refine le_trans ?_ ((F.penalize _).le_call (x := z) hz _)
  have pr : ((pen m b y).push R.right).cost z = m * (len z - len b * len x) :=
    pen_left (R := R.swap) ((R.swap_corner b y a x).le.trans lo) hi hm
  rw [F.d_penalize hz, Rect.penalty, Penalty.add_cost, pen_left lo hi hm, pr]
  exact le_of_eq (by ring)

private theorem corner_bound (u : R.TiltedUpper D E F) (d : D.Closed) (e : E.Closed)
    (ax : a ≤ x) (by' : b ≤ y) (ha : D.reg a) (hx : D.reg x) (hb : E.reg b) (hy : E.reg y)
    (hz : F.reg (R.corner a x b y)) :
    F.d (R.corner a x b y) ≤ expect D E a x b y := by
  apply sub_nonpos.mp
  refine ge_of_tendsto (D.lawBetween a x * E.lawBetween b y).call_tendsto (.of_forall ?_)
  intro t
  cash only [estimate u d e ax by' ha hx hb hy hz le_rfl (R.corner_le_box ax by') t]

/-- With the lower bounds, force exactness on both the box and the cross. -/
private theorem exact_pair (u : R.TiltedUpper D E F) (d : D.Closed) (e : E.Closed)
    (l : R.CylLower D E F) (hx : D.reg x) (hy : E.reg y) :
    F.reg (R.box x y) ∧
    F.d (R.box x y) = D.d x * len y + len x * E.d y ∧
    F.d (R.cross x y) = F.d (R.left x) + F.d (R.right y) - F.d (R.box x y) := by
  obtain ⟨hl, dl⟩ := l.left hx
  obtain ⟨hr, dr⟩ := l.right hy
  have box : F.reg (R.box x y) := by rw [R.box_eq_inf]; exact F.reg_inf hl hr
  have upper : F.d (R.box x y) ≤ D.d x * len y + len x * E.d y := by
    have h := corner_bound u d e le_rfl le_rfl hx hx hy hy
    rw [corner, sup_idem, expect, add_sub_cancel_right] at h
    exact h box
  have h := corner_bound u d e le_top le_top hx D.reg_top hy E.reg_top
  rw [corner_top_top, expect] at h
  have low := F.supermod hl hr
  rw [← R.box_eq_inf, ← R.cross_eq_sup] at low
  refine ⟨box, ?_⟩
  unfold total at dl dr
  specialize h (by rw [R.cross_eq_sup]; exact F.reg_sup hl hr)
  constructor <;> cash only [low, upper, dl, dr, h]

/-- Reverse grid criterion: the exact grid law follows from tilted upper
bounds and the cylinder lower bound. -/
public theorem grid (u : R.TiltedUpper D E F) (d : D.Closed) (e : E.Closed)
    (l : R.CylLower D E F) : R.Grid D E F where
  reg_box hx hy := (exact_pair u d e l hx hy).1
  d_box hx hy := (exact_pair u d e l hx hy).2.1
  d_cross hx hy := (exact_pair u d e l hx hy).2.2

/-- Furthermore, upper bounds hold on all cells. -/
public theorem cellUpper (u : R.TiltedUpper D E F) (d : D.Closed) (e : E.Closed)
    (l : R.CylLower D E F) : R.CellUpper D E F := by
  intro a x b y ax by' ha hx hb hy t
  have g := u.grid d e l
  have eq : F.d (R.corner a x b y) = expect D E a x b y := by
    rw [g.d_corner ax by' ha hx hb hy, g.d_box ha hy, g.d_box hx hb, g.d_box ha hb]
    rfl
  apply F.callBetween_le (g.reg_corner ha hx hb hy) (R.corner_le_box ax by')
  intro z hz lo hi
  rw [eq]
  cash only [estimate u d e ax by' ha hx hb hy hz lo hi t]

end OAI.NumberTheory.BSD.Rect.TiltedUpper

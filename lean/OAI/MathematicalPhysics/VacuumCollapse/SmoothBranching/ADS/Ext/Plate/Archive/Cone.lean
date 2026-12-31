module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Calibration

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Perturbing on the photon cone

We'll transfer the first integral in the low region by the
mixed transformation. We can't rely only on prices to put
the transformed point in the domain of conservation: in late stages,
even the room for the transformation (a high power of d) may have
price zero. Here are explicit estimates in the symbol field.

After the basic Lipschitz estimates, `Tune` records scales to apply
them, and `Tune.test` gives the needed transport into the wider cone,
nonvanishing of angular momentum, and control of it at the edges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc Ultra

namespace Cone
open Hall

variable [Zoom]

theorem length_sub (x y : Fin 3 → K) {e : K}
    (h : ∀ i, |x i - y i| ≤ e) : |length x - length y| ≤ 2*e := by
  rw [len, len]
  refine (abs_krad_sub_krad_le _ _).trans ?_
  have nn := (abs_nonneg _).trans (h 0)
  rw [← sq_le_sq₀ (krad_nonneg _) (mul_nonneg zero_le_two nn), krad_sq]
  have l (i) : (x-y) i * (x-y) i ≤ e^2 := by
    rw [← sq, sq_le_sq]
    exact (h i).trans (le_abs_self e)
  calc
    _ ≤ ∑ _ : Fin 3, e^2 := Finset.sum_le_sum fun i _ => l i
    _ ≤ _ := by
      simp
      karith [sq_nonneg e]

theorem component (x : Fin 3 → K) (i) : |x i| ≤ length x := by
  rw [len]
  exact abs_le_krad x i

theorem size_le_length [GenericAPI.SizeTheory] (x : Fin 3 → K) : Cart.size x ≤ length x :=
  Cart.size_le_iff.mpr ⟨(abs_nonneg _).trans (component x 0), fun ⟨i, _⟩ => component x i⟩

theorem component_size [GenericAPI.SizeTheory] {n} (x : Fin n → K) (i) : |x i| ≤ Cart.size x := by
  have a := Cart.abs_coord_le_size x (Sigma.mk i ())
  exact a

def den (z : Pt K) := Hall.radius z.1 * length z.2

structure Shell (z : Pt K) : Prop where
  x_lo : 2 ≤ Hall.radius z.1
  x_hi : Hall.radius z.1 ≤ 4
  p_lo : 1/2 ≤ length z.2
  p_hi : length z.2 ≤ 2

structure Pair (z u : Pt K) (e : K) : Prop where
  x (i) : |spatialPart z.1 i - spatialPart u.1 i| ≤ e
  p (i) : |z.2 i - u.2 i| ≤ e

variable {z u : Pt K} {e : K}

namespace Shell
variable (h : Shell z)
include h

theorem x (i) : |spatialPart z.1 i| ≤ 4 := (component _ i).trans h.x_hi

theorem p (i) : |z.2 i| ≤ 2 := (component _ i).trans h.p_hi

theorem term (i j) : |spatialPart z.1 i * z.2 j| ≤ 8 := by
  rw [abs_mul]
  exact (mul_le_mul (h.x i) (h.p j) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem lower : 1 ≤ den z := by
  unfold den
  exact le_trans (by norm_num) (mul_le_mul h.x_lo h.p_lo
    (by norm_num) ((by norm_num : (0:K) ≤ 2).trans h.x_lo))

theorem slit_mem : z ∈ slit := by
  have p : 0 < length z.2 := (by norm_num : (0:K)<1/2).trans_le h.p_lo
  rw [len] at p
  exact krad_pos_iff.mp p

theorem dot : |spatialPart z.1 ⬝ᵥ z.2| ≤ 24 := by
  calc
    _ ≤ ∑ i, |spatialPart z.1 i * z.2 i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, (8 : K) := Finset.sum_le_sum fun i _ => h.term i i
    _ ≤ _ := by norm_num

theorem phi : |Plate.pPhi z| ≤ 24 :=
  ((abs_sub _ _).trans (add_le_add (h.term 0 1) (h.term 1 0))).trans (by norm_num)

end Shell

theorem small_product {x y x' y' δ : K} (hx : |x| ≤ 4) (hy : |y'| ≤ 2)
    (a : |x - x'| ≤ δ) (b : |y - y'| ≤ δ) :
    |x*y - x'*y'| ≤ 6*δ := by
  have p : |x * (y-y')| ≤ 4*δ := by
    rw [abs_mul]; exact mul_le_mul hx b (abs_nonneg _) (by norm_num)
  have q : |y' * (x-x')| ≤ 2*δ := by
    rw [abs_mul]; exact mul_le_mul hy a (abs_nonneg _) (by norm_num)
  rw [show x*y - x'*y' = x*(y-y') + y'*(x-x') by ring, show 6*δ = 4*δ+2*δ by ring]
  exact (abs_add_le _ _).trans (add_le_add p q)

namespace Pair
variable (h : Pair z u e)
include h

theorem nn : 0 ≤ e := (abs_nonneg _).trans (h.x 0)

theorem rx : |Hall.radius z.1 - Hall.radius u.1| ≤ 2*e := length_sub _ _ h.x

theorem rp : |length z.2 - length u.2| ≤ 2*e := length_sub _ _ h.p

variable (m : Shell z) (n : Shell u)
include m n

theorem term (i j) :
    |spatialPart z.1 i * z.2 j - spatialPart u.1 i * u.2 j| ≤ 6*e :=
  small_product (m.x i) (n.p j) (h.x i) (h.p j)

theorem den_sub : |den z - den u| ≤ 12*e := by
  rw [show 12*e = 6*(2*e) by ring]
  exact small_product
    ((abs_of_pos ((by norm_num : (0:K)<2).trans_le m.x_lo)).trans_le m.x_hi)
    ((abs_of_pos ((by norm_num : (0:K)<1/2).trans_le n.p_lo)).trans_le n.p_hi) h.rx h.rp

theorem dot : |spatialPart z.1 ⬝ᵥ z.2 - spatialPart u.1 ⬝ᵥ u.2| ≤ 18*e := by
  rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => h.term m n i i)).trans ?_)
  simp
  exact le_of_eq (by ring)

theorem phi : |Plate.pPhi z - Plate.pPhi u| ≤ 12*e := by
  unfold Plate.pPhi Hall.pPhi
  rw [ sub_sub_sub_comm,
    show 12*e = 6*e+6*e by ring]
  exact (abs_sub _ _).trans (add_le_add (h.term m n 0 1) (h.term m n 1 0))

theorem quotient {a b : K} (d : |a-b| ≤ 18*e) (q : |b| ≤ 24) :
    |a / den z - b / den u| ≤ 306*e := by
  have divr (x : K) (w : Pt K) (s : Shell w) : |x / den w| ≤ |x| := by
    rw [abs_div]
    exact div_le_self (abs_nonneg _) (s.lower.trans (le_abs_self _))
  have eq : a / den z - b / den u =
      (a - b - (b / den u)*(den z - den u)) / den z := by
    have mz := (zero_lt_one.trans_le m.lower).ne'
    have nu := (zero_lt_one.trans_le n.lower).ne'
    field_simp
    ring
  rw [eq, show 306*e = 18*e + 24*(12*e) by ring]
  refine (divr _ _ m).trans ((abs_sub _ _).trans (add_le_add d ?_))
  rw [abs_mul]
  exact mul_le_mul ((divr _ _ n).trans q) (h.den_sub m n) (abs_nonneg _) (by norm_num)

theorem incl : |inclination z.1 z.2 - inclination u.1 u.2| ≤ 306*e := by
  exact h.quotient m n (by
    rw [neg_sub_neg, abs_sub_comm]
    exact (h.phi m n).trans (by karith [h.nn])) (by rw [abs_neg]; exact n.phi)

theorem ray : |radial z.1 z.2 - radial u.1 u.2| ≤ 306*e :=
  h.quotient m n (h.dot m n) n.dot

omit m n in
theorem range {a : Hall K} (s : 0 < a.s) : |a.R z.1 - a.R u.1| ≤ 2*e/a.s := by
  rw [R, R, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos s]
  exact div_le_div_of_nonneg_right h.rx s.le

theorem signal_sub {a : Hall K} (s : 0 < a.s) (w : a.s ≤ 1) :
    |a.signal z.1 z.2 - a.signal u.1 u.2| ≤ 308*e/a.s := by
  have ci : 306*e ≤ 306*e/a.s :=
    le_div_self (mul_nonneg (by norm_num) h.nn) s w
  have co : 306*e/a.s ≤ 308*e/a.s :=
    div_le_div_of_nonneg_right (by karith [h.nn]) s.le
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_
      ((abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)))))
  · rw [← sub_div, abs_div, abs_of_pos s]
    exact (div_le_div_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub _ _).trans (h.ray m n)) s.le).trans co
  · refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_comm, show 308*e = 2*e + 306*e by ring, add_div]
    exact (abs_sub _ _).trans (add_le_add (h.range s) ((h.incl m n).trans ci))

  · refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact (h.range s).trans
      (div_le_div_of_nonneg_right (by karith [h.nn]) s.le)
  · rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (((h.incl m n).trans ci).trans co)

end Pair

/-- Away from R=0, on this cone the inclination (so also pPhi)
is bounded away from zero. -/
theorem distance {a : Hall K} (hz : Shell z) (r : 9/10^5 ≤ a.R z.1)
    (b : a.signal z.1 z.2 ≤ 1/10^5) : 1/10^5 ≤ |Plate.pPhi z| := by
  have q : 1/10^5 ≤ |inclination z.1 z.2| := by
    rcases min_le_iff.mp (max_le_iff.mp b).2 with i|i
    · karith [r, (abs_le.mp i).2, le_abs_self (inclination z.1 z.2)]
    · karith [(max_le_iff.mp i).2]
  unfold inclination at q
  rw [abs_div, abs_neg] at q
  exact q.trans (div_le_self (abs_nonneg _) (hz.lower.trans (le_abs_self _)))

end Cone

/-! ## Applying to a plate nudge -/

open Archive.Cone
variable [Request] [Design] [Block] [Zoom]

structure Tune (a : Hall K) : Prop where
  s_pos : 0 < a.s
  s_le : a.s ≤ 1
  d_pos : 0 < a.d
  eta : a.aperture ≤ 1/10^9
  signal : 10000 * tight a ≤ a.aperture * a.s
  ratio : a.d ^ s 400 ≤ a.d ^ s 350 * (1/10^5)
  torque : 48 * tight a ≤ a.d ^ s 500

namespace Tune

variable {a : Hall K} {z u : Pt K} (t : Tune a)
include t

theorem tight_pos : 0 < tight a := by
  unfold tight; split <;> exact pow_pos t.d_pos _

theorem tight_bound : tight a ≤ 1/10^9 := by
  have b := mul_le_mul_of_nonneg_right t.eta t.s_pos.le
  karith [t.signal, b, t.s_le]

theorem spatial (h : Pool a z) :
    3 ≤ Hall.radius z.1 ∧ Hall.radius z.1 ≤ 3.5 := by
  obtain ⟨l, r, _⟩ := h
  rw [Hall.R, le_div_iff₀ t.s_pos] at l
  rw [Hall.R, div_le_iff₀ t.s_pos] at r
  constructor
  · karith [l, t.s_pos]
  · karith [r, t.s_le]

theorem shell (h : Pool a z) : Shell z :=
  ⟨(show (2:K) ≤ 3 by norm_num).trans (t.spatial h).1,
   (t.spatial h).2.trans (by norm_num),
   le_trans (by norm_num) h.2.2.1, h.2.2.2.1.trans (by norm_num)⟩

theorem nearby (h : Pool a z) (p : Pair u z (4*tight a)) : Shell u := by
  have x := t.spatial h
  rcases abs_le.mp p.rx with ⟨l, r⟩
  rcases abs_le.mp p.rp with ⟨b, c⟩
  have s := t.tight_bound
  obtain ⟨_, _, i, j, _⟩ := h
  exact ⟨by karith [l, s, x.1], by karith [r, s, x.2],
    by karith [b, s, i], by karith [c, s, j]⟩

theorem pair [GenericAPI.SizeTheory] (h : Pool a z)
    (n : Nudge (2*tight a) z u) : Pair u z (4*tight a) where
  x i := (component_size _ i.succ).trans
    (n.move.trans (by karith [t.tight_pos]))
  p i := by
    refine (component_size _ i).trans (n.momentum.trans ?_)
    have hz := (size_le_length _).trans (t.shell h).p_hi
    have hz' := mul_le_mul_of_nonneg_left hz t.tight_pos.le
    karith [hz']

structure Pass (a : Hall K) (z u : Pt K) : Prop where
  cone : a.Cone (a.aperture/2) u.1 u.2
  low : a.R u.1 ≤ 103/1000
  distance : a.d ^ s 400 ≤ a.d ^ s 350 * |pPhi u|
  phi : |pPhi u - pPhi z| ≤ a.d ^ s 500
  edges : a.R z.1 ≤ 5/10000 ∨ 98/1000 ≤ a.R z.1 → ¬ Reef a u.1

theorem test [GenericAPI.SizeTheory] (h : Pool a z)
    (n : Nudge (2*tight a) z u) : Pass a z u := by
  have p := t.pair h n
  have f := t.shell h
  have g := t.nearby h p
  obtain ⟨l, r, _, _, s⟩ := h
  have e : 308*(4*tight a)/a.s ≤ a.aperture / 6 :=
    (div_le_iff₀ t.s_pos).mpr (by karith [t.signal, t.tight_pos])
  have b : a.signal u.1 u.2 ≤ a.aperture / 2 := by
    have d := p.signal_sub g f t.s_pos t.s_le
    karith [(abs_le.mp d).2, e, s.2]

  have d : |a.R u.1 - a.R z.1| ≤ 1/10^9 := by
    refine (p.range t.s_pos).trans (le_trans ?_ (e.trans (by karith [t.eta])))
    exact div_le_div_of_nonneg_right (by karith [t.tight_pos]) t.s_pos.le
  obtain ⟨i, j⟩ := abs_le.mp d
  refine ⟨⟨g.slit_mem, b⟩, by karith [j, r], ?_, ?_, ?_⟩
  · exact t.ratio.trans (mul_le_mul_of_nonneg_left
      (distance (a := a) g (by karith [l, i]) (by karith [b, t.eta]))
      (pow_nonneg t.d_pos.le _))
  · exact (p.phi g f).trans (by karith [t.torque])
  · rintro (q|q) ⟨v, w⟩
    · karith [q, v, j]
    · karith [q, w, i]

end Tune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Parts


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

/-- Either unshifted, or working relative to height y. Even shifting
by zero marks a different choice of estimate and gauge. -/
inductive Loft where
  | ground
  | air (y : ℝ)

namespace Loft

def M : Loft → ℝ
  | ground => 0
  | air y => 1 + Real.log (2 + |y|)

def y : Loft → ℝ
  | ground => 0
  | air t => t

def iy (p : Loft) : ℂ := Complex.I * p.y

@[simp] lemma M_ground : M ground = 0 := rfl

@[simp] lemma y_ground : y ground = 0 := rfl

@[simp] lemma iy_ground : iy ground = 0 := by simp [iy]

lemma nonneg (p : Loft) : 0 ≤ p.M := by
  cases p with
  | ground => exact le_rfl
  | air t =>
    exact add_nonneg zero_le_one (Real.log_nonneg (by linarith [abs_nonneg t]))

lemma latitude (p : Loft) : |p.y| ≤ Real.exp p.M := by
  cases p with
  | ground => simp
  | air t =>
    have hu : 0 < 2 + |t| := by positivity
    calc
      _ ≤ 2 + |t| := by rw [y]; linarith
      _ ≤ Real.exp (air t).M :=
        (Real.log_le_iff_le_exp hu).1 (by rw [M]; linarith)

end Loft

def leaning (K M x y : ℝ) : ℝ :=
  -max ((x - y/2) / K - M) 0

/-- Sample for a pivot estimate. -/
structure Sit (I : Type*) where
  i : I
  p : Loft
  z : ℂ

def Sit.size {I : Type*} (T N : I → ℝ) (w : Sit I) : ℝ :=
  T w.i + N w.i + ell w.p.M + ell ‖w.z‖

open Real

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable [Linear ℂ C] [CostLinear ℂ C] {I : Type*} {r : C → ℝ≥0∞} {T N : I → ℝ}
  {X : I → EntCat C} {W : ∀ i, X i ⟶ X i}

private theorem tilt {T B : ℝ} (h : 0 < B) (l : ℕ) (c : ℝ) :
    -tag T B 0 l + c * l ≤ B * exp c := by
  apply exp_le_exp.mp
  have hw : headwind T 0 = 0 := by simp [headwind]
  rw [exp_add, tag, hw, neg_zero, zero_add, exp_neg, exp_log (by positivity),
    inv_div, mul_comm c, exp_nat_mul, div_mul_eq_mul_div, ← mul_pow]
  exact pow_div_factorial_le_exp _ (by positivity) _

theorem Fares.timely {S K : I → ℝ} (h : Fares r T S K W) (i : I) :
    Punctual (0.08 * T i) (K i) (W i) := by
  let l := Label.single (0.08 * T i) (K i) (zero_lt_one.trans_le (h.one_le i))
  refine ⟨l,le_rfl,le_rfl,.const _ _,.const _ _,.const _ _,?_⟩
  intro c
  let Y (_ : Unit) := (X i).seq.toShape
  let A := Entry Y Y × ℕ
  let q (p : A) : Sample X X := ⟨⟨i,0,p.2⟩,p.1.x,p.1.y⟩
  have hh := h.prices.pay.reindex q
  simp only [q, Mat.center_zero_one] at hh
  refine ((hh.mono ?_).of_le_add (.const _ (tare T i * exp c + slopeHeight 0)) ?_)
  · refine Poly.trans ?_
      ((Entry.poly_param (S := Y) (T := Y) (.const (fun _ => 0) (|S i| + ell (slopeHeight 0)))).comp
        Prod.fst)
    exact (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _)
  · intro p
    have hdy : 0 ≤ (p.1.dy : ℝ) := by exact_mod_cast h.nonneg i p.1.y
    have hc : ceiling (T i) (K i) (slopeHeight 0) p.1.dx p.1.dy ≤
        l.phi p.1.dx p.1.dy + slopeHeight 0 := by
      rw [Label.phi, l.s_of_nonneg hdy]
      exact min_le_left ..
    refine le_trans (add_le_add le_rfl hc) ?_
    have pos : 0 < tare T i := by unfold tare; linarith [h.large i]
    linarith [tilt (T := T i) pos p.2 c]

private lemma long_enough {T : ℝ} (h : 20 ≤ T) : log 2 ≤ 0.08 * T := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem Coach.timely (h : Coach r T N W) (i : I) :
    Punctual (Real.log 2) (h.K i) (W i) :=
  (h.fares.timely i).weaken (long_enough (h.fares.large i)) le_rfl

lemma Loft.slope (p : Loft) (z : ℂ) :
    slopeHeight (p.iy + z) ≤ p.M + slopeHeight 0 + ell ‖z‖ := by
  refine (slopeHeight_add_le _ _).trans (add_le_add ?_ le_rfl)
  cases p with
  | ground => simp
  | air y =>
    refine le_trans ?_ (le_add_of_nonneg_right (slopeHeight_pos _).le)
    simp [slopeHeight, iy, Loft.y, M]

private lemma ceiling_le {T K h x y M a : ℝ} (hl : 20 ≤ T) (hk : 0 < K)
    (hy : 0 ≤ y) (ha : 0 ≤ a) (hm : h ≤ M + a) :
    ceiling T K h x y ≤ leaning K M x y + a := by
  have d : (x - y/2)/K ≤ max (x - exp (-(0.08*T))*y) 0 / K := by
    refine div_le_div_of_nonneg_right (le_trans (sub_le_sub_left ?_ x) (le_max_left ..)) hk.le
    have he := exp_le_exp.mpr (neg_le_neg (long_enough hl))
    rw [exp_neg (log 2), exp_log (by norm_num)] at he
    exact (mul_le_mul_of_nonneg_right he hy).trans_eq (by ring)
  rw [ceiling, leaning]
  rcases max_choice ((x - y/2) / K - M) 0 with g | g <;> rw [g]
  · exact (min_le_left ..).trans (by linarith)
  · exact (min_le_right ..).trans (by linarith)

theorem Coach.weight (h : Coach r T N W) :
    let S (w : Sit I) := (X w.i).seq.toShape
    Weight (Entry.param (Sit.size T N))
      (fun e : Entry S S =>
        headwind (T e.i.i) e.i.z + leaning (h.K e.i.i) e.i.p.M e.dx e.dy)
      (fun e => (W e.i.i).mat.eval (e.i.p.iy + e.i.z) e.y e.x) := by
  intro S
  let v (s : Sit I) : OrderForm I := ⟨s.i,s.p.iy + s.z,0⟩
  have ht (s : Sit I) : 0 ≤ T s.i + N s.i :=
    add_nonneg (zero_le_one.trans (h.horizon _)) (h.degree _)
  have p : Poly (Sit.size T N) (fun s => slopeHeight 0 + ell ‖s.z‖) := by
    refine (Poly.const _ _).add ((Poly.refl _).of_le' fun s => ?_)
    rw [abs_of_nonneg (ell_nonneg _)]
    exact le_add_of_nonneg_left (add_nonneg (ht s) (ell_nonneg _))
  have q : Poly (Sit.size T N) (fun s => (v s).size (fun i => T i + N i)) := by
    have m : Moderate (Sit.size T N) (fun s => s.p.M) := by
      refine (Poly.refl _).of_le' fun s => ?_
      rw [abs_of_nonneg (ell_nonneg _)]
      exact (le_add_of_nonneg_left (ht s)).trans (le_add_of_nonneg_right (ell_nonneg _))
    refine (Poly.abs ((Poly.refl _).of_le' fun s => ?_)).add
      ((m.add p.moderate).of_le' fun s => ?_).ell
    · rw [abs_of_nonneg (ht s)]
      exact (le_add_of_nonneg_right (ell_nonneg _)).trans (le_add_of_nonneg_right (ell_nonneg _))
    · rw [abs_of_pos (slopeHeight_pos _)]
      exact (s.p.slope _).trans_eq (add_assoc ..)
  have hh := h.fares.prices.pay.reindex (Entry.map v)
  simp only [Entry.map,v,Mat.coeff_zero,Mat.center_head,tag_zero,neg_neg] at hh
  refine (hh.mono (Entry.poly_param (S := S) (T := S) q)).of_le_add
    ((Entry.poly _).trans (p.comp Entry.i)) (fun e => ?_)
  rw [add_assoc]
  refine add_le_add (by simp [headwind, Loft.iy]) ?_
  exact ceiling_le (h.fares.large _) (zero_lt_one.trans_le (h.one_le _))
    (by exact_mod_cast h.nonneg _ e.y)
    (add_nonneg (slopeHeight_pos _).le (ell_nonneg _))
    ((e.i.p.slope _).trans_eq (add_assoc ..))

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer

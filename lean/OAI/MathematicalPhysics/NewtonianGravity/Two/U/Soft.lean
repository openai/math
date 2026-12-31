module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.UBasic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Soft

open scoped ContDiff

/-- Space of states; over ℝ this is definitionally `PC 2`. -/
abbrev State (R : Type*) := (Fin 2 → R) × (Fin 2 → R)

section Algebra

variable {R : Type*}

def pair (x y : R) : Fin 2 → R := ![x, y]

@[simp] lemma pair0 (x y : R) : pair x y 0 = x := rfl
@[simp] lemma pair1 (x y : R) : pair x y 1 = y := rfl

lemma pair_eta (x : Fin 2 → R) : pair (x 0) (x 1) = x :=
  funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

def four (x y z w : R) : Fin 4 → R := ![x, y, z, w]

@[simp] lemma four0 (x y z w : R) : four x y z w 0 = x := rfl
@[simp] lemma four1 (x y z w : R) : four x y z w 1 = y := rfl
@[simp] lemma four2 (x y z w : R) : four x y z w 2 = z := rfl
@[simp] lemma four3 (x y z w : R) : four x y z w 3 = w := rfl

lemma all_four {P : Fin 4 → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (h₃ : P 3) : ∀ i, P i :=
  Fin.forall_fin_succ.2 ⟨h₀, Fin.forall_fin_succ.2 ⟨h₁, Fin.forall_fin_two.2 ⟨h₂, h₃⟩⟩⟩

lemma four_eta (x : Fin 4 → R) : four (x 0) (x 1) (x 2) (x 3) = x :=
  funext (all_four rfl rfl rfl rfl)

variable [CommRing R] (m b : R)

/-- ∂₁ (mb xy + (x+y)(x-y)²). -/
def F (x y : R) : R := m * b * y + 4 * (x * x) - (x + y) * (x + y)

/-- Stationarity equation for `(a,u,v,w,new)`, solved for `new`. -/
def step (a u v w : R) : R :=
  -a - F m b v u - (m * v + F m b v w)

/-- The one-step soft map in arrival coordinates. -/
def T : State R ≃ State R where
  toFun z := (pair (z.1 1) (z.2 0 - (m * z.1 0 + F m b (z.1 0) (z.1 1))),
    pair (z.2 1 - F m b (z.1 1) (z.1 0)) (-z.1 0))
  invFun z := (pair (-z.2 1) (z.1 0),
    pair (z.1 1 + (m * (-z.2 1) + F m b (-z.2 1) (z.1 0))) (z.2 0 + F m b (z.1 0) (-z.2 1)))
  left_inv z := by simp only [pair0, pair1, neg_neg, sub_add_cancel, pair_eta]
  right_inv z := by simp only [pair0, pair1, neg_neg, add_sub_cancel_right, pair_eta]

lemma T_apply (z : State R) :
    T m b z = (pair (z.1 1) (z.2 0 - (m * z.1 0 + F m b (z.1 0) (z.1 1))),
      pair (z.2 1 - F m b (z.1 1) (z.1 0)) (-z.1 0)) := rfl

lemma T_symm_apply (z : State R) :
    (T m b).symm z = (pair (-z.2 1) (z.1 0),
      pair (z.1 1 + (m * (-z.2 1) + F m b (-z.2 1) (z.1 0)))
        (z.2 0 + F m b (z.1 0) (-z.2 1))) := rfl

/-- Reversal about site 0. -/
def rev : State R ≃ State R where
  toFun z := (pair (z.1 0) (-z.2 1), pair (m * z.1 0 - z.2 0) (-z.1 1))
  invFun z := (pair (z.1 0) (-z.2 1), pair (m * z.1 0 - z.2 0) (-z.1 1))
  left_inv z := by simp only [pair0, pair1, neg_neg, sub_sub_cancel, pair_eta]
  right_inv z := by simp only [pair0, pair1, neg_neg, sub_sub_cancel, pair_eta]

lemma rev_apply (z : State R) :
    rev m z = (pair (z.1 0) (-z.2 1), pair (m * z.1 0 - z.2 0) (-z.1 1)) := rfl

lemma rev_symm : (rev m).symm = rev m := rfl

lemma rev_rev (z : State R) : rev m (rev m z) = z := (rev m).left_inv z

lemma rev_T (z : State R) :
    rev m (T m b z) = (T m b).symm (rev m z) := by
  simp only [T_apply, rev_apply, T_symm_apply, pair0, pair1, neg_neg]
  rw [sub_sub_eq_add_sub, sub_eq_add_neg, add_comm _ (-z.2 1), neg_sub, add_sub_right_comm]

lemma rev_T_symm (z : State R) :
    rev m ((T m b).symm z) = T m b (rev m z) := by
  apply (rev m).injective
  rw [rev_rev, rev_T, rev_rev]

lemma pair_zero : pair (0 : R) 0 = 0 := pair_eta 0

lemma T_zero : T m b 0 = 0 := by
  simp only [T_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, F,
    add_zero, sub_zero, neg_zero, pair_zero]
  rfl

lemma rev_zero : rev m 0 = 0 := by
  simp only [rev_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, sub_zero,
    neg_zero, pair_zero]
  rfl

/-- Four consecutive positions. -/
def obs : State R ≃ (Fin 4 → R) where
  toFun z :=
    let x₂ := (T m b z).1 1
    four (z.1 0) (z.1 1) x₂ ((T m b z).2 0 - (m * z.1 1 + F m b (z.1 1) x₂))
  invFun x := (pair (x 0) (x 1),
    pair (x 2 + (m * x 0 + F m b (x 0) (x 1)))
      (x 3 + (m * x 1 + F m b (x 1) (x 2)) + F m b (x 1) (x 0)))
  left_inv z := by
    simp only [four0, four1, four2, four3, T_apply, pair0, pair1, sub_add_cancel, pair_eta]
  right_inv x := by
    simp only [T_apply, pair0, pair1, add_sub_cancel_right, four_eta]

lemma obs_apply (z : State R) :
    obs m b z =
      four (z.1 0) (z.1 1) ((T m b z).1 1) ((T m b (T m b z)).1 1) := rfl

lemma obs_symm_apply (x : Fin 4 → R) :
    (obs m b).symm x = (pair (x 0) (x 1),
      pair (x 2 + (m * x 0 + F m b (x 0) (x 1)))
        (x 3 + (m * x 1 + F m b (x 1) (x 2)) + F m b (x 1) (x 0))) := rfl

lemma obs_iterate (z : State R) :
    ∀ i : Fin 4, obs m b z i = ((T m b)^[i.val] z).1 0 :=
  all_four rfl rfl rfl rfl

lemma obs_T (z : State R) :
    obs m b (T m b z) =
      let x := obs m b z
      four (x 1) (x 2) (x 3) (step m b (x 0) (x 1) (x 2) (x 3)) := rfl

end Algebra

/-! ## The parameter and arc tests -/

structure Params (m b : ℝ) : Prop where
  abs_m : |m - 8| < 0.001
  abs_b : |b + 0.547667| < 0.001

/-- The cone test on the position jet from Lemma U. -/
structure Cone (y y' : Fin 4 → ℝ) : Prop where
  large : 10 ^ 5 < y 3
  pos : 0 < y' 3
  value (i : Fin 4) (hi : i ≠ 3) : 100 * |y i| < y 3
  velocity (i : Fin 4) (hi : i ≠ 3) : 100 * |y' i| < y' 3

/-- The test is stated at 0; the strict inequalities immediately extend to a neighbourhood. -/
structure Arc (m b : ℝ) (γ : ℝ → PC 2) : Prop where
  smooth : ContDiffAt ℝ 1 γ 0
  cone : Cone (obs m b (γ 0)) (deriv (fun t => obs m b (γ t)) 0)

/-! ## Analyticity -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y m b : E → ℝ}
  {z : E → PC 2}

variable {k : ℕ∞ω}

lemma contDiff_pair (hx : ContDiff ℝ k x) (hy : ContDiff ℝ k y) :
    ContDiff ℝ k (fun t => pair (x t) (y t)) :=
  contDiff_pi.2 (Fin.forall_fin_two.2 ⟨hx, hy⟩)

lemma contDiff_F (hm : ContDiff ℝ k m) (hb : ContDiff ℝ k b)
    (hx : ContDiff ℝ k x) (hy : ContDiff ℝ k y) :
    ContDiff ℝ k (fun t => F (m t) (b t) (x t) (y t)) :=
  (((hm.mul hb).mul hy).add (contDiff_const.mul (hx.mul hx))).sub
    ((hx.add hy).mul (hx.add hy))

lemma contDiff_T (hm : ContDiff ℝ k m) (hb : ContDiff ℝ k b) (hz : ContDiff ℝ k z) :
    ContDiff ℝ k (fun t => T (m t) (b t) (z t)) :=
  let a := contDiff_pi.1 hz.fst
  let c := contDiff_pi.1 hz.snd
  let g := (c 0).sub ((hm.mul (a 0)).add (contDiff_F hm hb (a 0) (a 1)))
  (contDiff_pair (a 1) g).prodMk
    (contDiff_pair ((c 1).sub (contDiff_F hm hb (a 1) (a 0))) (a 0).neg)

lemma contDiff_rev (hm : ContDiff ℝ k m) (hz : ContDiff ℝ k z) :
    ContDiff ℝ k (fun t => rev (m t) (z t)) :=
  let a := contDiff_pi.1 hz.fst
  let c := contDiff_pi.1 hz.snd
  (contDiff_pair (a 0) (c 1).neg).prodMk
    (contDiff_pair ((hm.mul (a 0)).sub (c 0)) (a 1).neg)

lemma contDiff_T_symm (hm : ContDiff ℝ k m) (hb : ContDiff ℝ k b) (hz : ContDiff ℝ k z) :
    ContDiff ℝ k (fun t => (T (m t) (b t)).symm (z t)) := by
  simpa only [rev_T, rev_rev] using contDiff_rev hm (contDiff_T hm hb (contDiff_rev hm hz))

lemma contDiff_obs (hm : ContDiff ℝ k m) (hb : ContDiff ℝ k b) (hz : ContDiff ℝ k z) :
    ContDiff ℝ k (fun t => obs (m t) (b t) (z t)) :=
  let a := contDiff_pi.1 hz.fst
  let h := contDiff_T hm hb hz
  contDiff_pi.2 (all_four (a 0) (a 1) (contDiff_pi.1 h.fst 1)
    (contDiff_pi.1 (contDiff_T hm hb h).fst 1))

lemma contDiff_obs_symm (hm : ContDiff ℝ k m) (hb : ContDiff ℝ k b)
    {x : E → Fin 4 → ℝ} (hx : ContDiff ℝ k x) :
    ContDiff ℝ k (fun t => (obs (m t) (b t)).symm (x t)) :=
  let a := contDiff_pi.1 hx
  let g := (a 2).add ((hm.mul (a 0)).add (contDiff_F hm hb (a 0) (a 1)))
  let h := (a 3).add ((hm.mul (a 1)).add (contDiff_F hm hb (a 1) (a 2)))
  (contDiff_pair (a 0) (a 1)).prodMk (contDiff_pair g (h.add (contDiff_F hm hb (a 1) (a 0))))

end

/-! ## Symplecticity -/

lemma hasDerivAt_pair {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => pair (x s) (y s)) (pair x' y') t :=
  hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨hx, hy⟩)

private lemma line (x a : ℝ) : HasDerivAt (fun t => x + t * a) a 0 :=
  let h := (((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add x)
  (congrArg (fun b => HasDerivAt (fun t => x + t * a) b 0) (one_mul a)).mp h

variable (m b : ℝ)

def dF (x y u v : ℝ) : ℝ :=
  (6 * x - 2 * y) * u + (m * b - 2 * (x + y)) * v

private lemma line_F (x y u v : ℝ) :
    HasDerivAt (fun t => F m b (x + t * u) (y + t * v)) (dF m b x y u v) 0 := by
  have a := line x u
  have b' := line y v
  have c := a.add b'
  have h := ((b'.const_mul (m * b)).add ((a.mul a).const_mul 4)).sub (c.mul c)
  simp only [Pi.add_apply, zero_mul, add_zero] at h
  have : dF m b x y u v = m * b * v + 4 * (u * x + x * u) -
      ((u + v) * (x + y) + (x + y) * (u + v)) := by unfold dF; ring
  exact this.symm ▸ h

lemma analytic_T : ContDiff ℝ ω (T m b) :=
  contDiff_T contDiff_const contDiff_const contDiff_id

lemma analytic_rev : ContDiff ℝ ω (rev m) :=
  contDiff_rev contDiff_const contDiff_id

lemma analytic_obs : ContDiff ℝ ω (obs m b) :=
  contDiff_obs contDiff_const contDiff_const contDiff_id

lemma fderiv_T (z v : PC 2) :
    fderiv ℝ (T m b) z v =
      (pair (v.1 1) (v.2 0 - (m * v.1 0 + dF m b (z.1 0) (z.1 1) (v.1 0) (v.1 1))),
       pair (v.2 1 - dF m b (z.1 1) (z.1 0) (v.1 1) (v.1 0)) (-v.1 0)) :=
  let h := ((analytic_T m b).differentiable (by simp) z).hasFDerivAt.hasLineDerivAt v
  let a i := line (z.1 i) (v.1 i)
  let p i := line (z.2 i) (v.2 i)
  let c i j := line_F m b (z.1 i) (z.1 j) (v.1 i) (v.1 j)
  h.unique ((hasDerivAt_pair (a 1) ((p 0).sub (((a 0).const_mul m).add (c 0 1)))).prodMk
    (hasDerivAt_pair ((p 1).sub (c 1 0)) (a 0).neg))

lemma fderiv_rev (z v : PC 2) :
    fderiv ℝ (rev m) z v = rev m v :=
  let h := ((analytic_rev m).differentiable (by simp) z).hasFDerivAt.hasLineDerivAt v
  let a i := line (z.1 i) (v.1 i)
  let p i := line (z.2 i) (v.2 i)
  h.unique ((hasDerivAt_pair (a 0) (p 1).neg).prodMk
    (hasDerivAt_pair (((a 0).const_mul m).sub (p 0)) (a 1).neg))

lemma std_two (z w : PC 2) :
    std 2 z w = z.1 0 * w.2 0 + z.1 1 * w.2 1 - (w.1 0 * z.2 0 + w.1 1 * z.2 1) := by
  rw [std_apply, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]

private lemma canon_step (m a b c x y p q X Y P Q : ℝ) :
    y * (Q - (b * Y + c * X)) + (p - (m * x + (a * x + c * y))) * -X -
      (Y * (q - (b * y + c * x)) + (P - (m * X + (a * X + c * Y))) * -x)
      = x * P + y * Q - (X * p + Y * q) := by
  ring

lemma isChart_T : IsChart (std 2) (std 2) (T m b) 1 where
  ne := one_ne_zero
  analytic := analytic_T m b
  preserves z v w := by
    change _ = 1 * std 2 v w
    rw [one_mul, std_two, std_two, fderiv_T, fderiv_T]
    simp only [pair0, pair1, dF, add_comm (z.1 1) (z.1 0)]
    exact canon_step ..

private lemma anti (m x y p q X Y P Q : ℝ) :
    x * (m * X - P) + -q * -Y - (X * (m * x - p) + -Q * -y) =
      -(x * P + y * Q - (X * p + Y * q)) := by
  ring

lemma isChart_rev : IsChart (std 2) (std 2) (rev m) (-1) where
  ne := neg_ne_zero.mpr one_ne_zero
  analytic := analytic_rev m
  preserves z v w := by
    change _ = -1 * std 2 v w
    rw [neg_one_mul, std_two, std_two, fderiv_rev, fderiv_rev]
    exact anti m (v.1 0) (v.1 1) (v.2 0) (v.2 1) (w.1 0) (w.1 1) (w.2 0) (w.2 1)

/-! ## Openness -/

open Filter Topology

variable {m b} {α : Type*} {l : Filter α}

lemma Params.eventually (h : Params m b) {M B : α → ℝ}
    (hM : Tendsto M l (𝓝 m)) (hB : Tendsto B l (𝓝 b)) :
    ∀ᶠ t in l, Params (M t) (B t) :=
  let a := (hM.sub_const 8).abs.eventually_lt_const h.abs_m
  let b := (hB.add_const 0.547667).abs.eventually_lt_const h.abs_b
  (a.and b).mono fun _ i => ⟨i.1, i.2⟩

lemma Cone.eventually {y y' : Fin 4 → ℝ} (h : Cone y y')
    {x x' : α → Fin 4 → ℝ} (hx : Tendsto x l (𝓝 y)) (hx' : Tendsto x' l (𝓝 y')) :
    ∀ᶠ t in l, Cone (x t) (x' t) := by
  have aux {z : Fin 4 → ℝ} {f : α → Fin 4 → ℝ}
      (hf : Tendsto f l (𝓝 z)) (h : ∀ i ≠ 3, 100 * |z i| < z 3) :
      ∀ᶠ t in l, ∀ i ≠ 3, 100 * |f t i| < f t 3 :=
    let a := tendsto_pi_nhds.mp hf
    eventually_all.mpr fun i => eventually_all.mpr fun hi =>
      ((a i).abs.const_mul 100).eventually_lt (a 3) (h i hi)
  filter_upwards [(tendsto_pi_nhds.mp hx 3).eventually_const_lt h.large,
    (tendsto_pi_nhds.mp hx' 3).eventually_const_lt h.pos,
    aux hx h.value, aux hx' h.velocity] with t a b c d using ⟨a, b, c, d⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Soft

module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Merlin.Secant

/-!
# Through the wall chart

We complete the geometric estimates local to one wedge, except those
involving the roof.

* First, determinant and physical chart estimates.
* Then angles through the chart: against large axial momenta (scanner,
  mixed interactions), near a crossing by the polar pencil, etc.

Then we align the two actual wedges and study contacts and switches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Merlin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.Cloud.RFast KArith
section
open scoped ZoomCalc.KRing

open Ultra ZoomCalc
open ZoomCalc.Cloud ZoomCalc.Cart
open Wall Wall.Course
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast

/-! ## Physical chart formulas -/

section
open scoped ZoomCalc.ZMove
variable [Zoom] [ArcTheory]
variable {p d : K} {w : Copy} {c : Course K} {z : Param K}

theorem FitChart.tangent [GenericTheory] (f : FitChart p d w c) (hp : Padding p) (hz : z ∈ sheet p)
    (h : Param K) :
    (c z).2.1 ⬝ᵥ (difZ c z h).2.1 = 0 := by
  have dh := ((f.hol (band_of_sheet hp.pos hz)).hasDifZ h).snd.fst
  have dd : HasDifZ (fun y => (c y).2.1 ⬝ᵥ (c y).2.1) z h
      ((difZ c z h).2.1 ⬝ᵥ (c z).2.1 + (c z).2.1 ⬝ᵥ (difZ c z h).2.1) := by
    rw [dotProduct,dotProduct,← Finset.sum_add_distrib]
    exact HasDifZ.sum (fun i _ => (dh.apply i).mul (dh.apply i))
  have ball : size (z-z) < p^10 := by simpa only [sub_self, size_zero] using pow_pos hp.pos 10
  have dh' := dd.congr ((Opens.inside ball).mono (fun _ hy =>
    f.norm (ball_band hp.small hz hy.le)))
  have e := dh'.difZ.symm.trans (HasDifZ.const 1).difZ
  rw [dotProduct_comm] at e
  karith [e]

omit [ArcTheory] in
theorem FitChart.holPlace (f : FitChart p d w c) (hz : z ∈ band p)
    (s : K) (b : Bool) : HolAt (c.place s b) z := by
  obtain ⟨r,h⟩ := f.hol hz
  refine ⟨r,?_⟩
  intro a da ha
  have i := h da ha
  apply flipArc
  unfold cart
  zmove [i]

theorem FitChart.place (f : FitChart p d w c) (hz : z ∈ band p)
    (s : K) (b : Bool) (h : Param K) :
    difZ (c.place s b) z h = flip b (packVar s (c z) (difZ c z h)) := by
  have v := (f.hol hz).hasDifZ h
  have e := (HasDifZ.const 3).add ((HasDifZ.const s).mul v.snd.snd)
  simp only [zero_mul, zero_add] at e
  have l := difCons v.fst (e.smul v.snd.fst)
  apply HasDifZ.difZ
  cases b
  · exact l
  · apply hasDifZ_pi_iff.mpr
    intro i
    fin_cases i
    · exact (l.apply 0).neg
    · exact l.apply 1
    · exact (l.apply 2).neg
    · exact (l.apply 3).neg

omit [ArcTheory] in
theorem surj_of_det (f : Param K →ₗ[K] Pt K) (h : (jacobian f).det ≠ 0) :
    Function.Surjective f := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  intro v
  obtain ⟨l,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu v
  refine ⟨∑ i, l i • axis i, ?_⟩
  ext
  simp [jacobian, Matrix.mulVec, dotProduct, mul_comm]

end

section
variable [Zoom]

theorem shift_nearest (x y : Param K) :
    ∃ z, decked x z ∧ |y.1 0 - z.1 0| ≤ K.pi := by
  obtain ⟨k,n,h⟩ := IntK.exists_nearest ((y.1 0 - x.1 0) / (2*K.pi))
  refine ⟨_,⟨k,n,rfl⟩,?_⟩
  simp only [shift, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change |y.1 0 - (x.1 0 + k*(2*K.pi)*1)| ≤ K.pi
  have t : 0 < 2*K.pi := mul_pos (by karith) K.pi_pos
  convert mul_le_mul_of_nonneg_right h t.le using 1
  · rw [← abs_of_pos t, ← abs_mul, abs_of_pos t]
    congr 1
    kring [t.ne']
  · karith

theorem flip_twice (b : Bool) (x : Pt K) : flip b (flip b x) = x := by
  cases b
  · rfl
  · ext i
    fin_cases i <;> simp [flip]

theorem cart_unique {s : K} (hs : 0 < s) {x y : State K}
    (hx : x.2.1 ⬝ᵥ x.2.1 = 1) (hy : y.2.1 ⬝ᵥ y.2.1 = 1)
    (lx : 0 ≤ x.2.2) (ly : 0 ≤ y.2.2)
    (h : cart s x = cart s y) : x = y := by
  apply Prod.ext (congrFun h 0)
  have g : (3+s*x.2.2) • x.2.1 = (3+s*y.2.2) • y.2.1 :=
    funext fun i => by simpa [cart] using congrFun h i.succ
  have q := congrArg (fun v => v ⬝ᵥ v) g
  simp only [smul_dotProduct, dotProduct_smul, hx, hy, smul_eq_mul,mul_one] at q
  have px : 0 < 3+s*x.2.2 := by karith [hs*lx]
  have py : 0 < 3+s*y.2.2 := by karith [hs*ly]
  have e : x.2.2 = y.2.2 := by kring [hs.ne', (add_pos px py).ne', q]
  rw [e] at g
  exact Prod.ext (smul_right_injective _ py.ne' g) e
end

section
variable [Overcast]
variable {p d : HK} {w : Wing} {c : Sheet} {z : HP}
variable [ElemTheory] [IntegrationTheory] [GenericTheory] [ArcTheory]

theorem Weave.inj (h : Weave p d w c) :
    Fell (∀ (s : K), 0 < s → ∀ b x y, x ∈ sheet p → y ∈ sheet p →
      c.place s b y = c.place s b x → decked x y) := by
  drip s ps b x y hx hy eq
  have u := h.visit hx
  have v := h.visit hy
  filter_upwards [ps, u.range, v.range, u.band, v.band, eq, h.lips, h.fit]
    with i a r t x₁ y₁ j l f
  apply_fun flip b at j
  simp only [Course.place, flip_twice] at j
  have k := cart_unique a (f.norm y₁) (f.norm x₁)
    (by karith [t.1]) (by karith [r.1]) j
  obtain ⟨_,_,_,g⟩ := f
  obtain ⟨z,d,e⟩ := shift_nearest x y
  have zb : z ∈ band p := by
    obtain ⟨_,_,rfl⟩ := d
    simpa [band, shift, axis] using x₁
  have b := l z zb _ y₁ e
  rw [g.periodic x₁ d,k,sub_self,size_zero,zero_div] at b
  have : y = z := sub_eq_zero.mp (size_eq_zero.mp (b.antisymm (size_nonneg _)))
  simpa only [this]

end

/-! ## Elementary angular estimates -/

private theorem root27 [Zoom] : 5 ≤ K.sqrt 27 ∧ K.sqrt 27 ≤ 5.2 := by
  have u := K.sqrt_nonneg (27:K)
  have e := K.sq_sqrt (show (0:K) ≤ 27 by karith)
  constructor
  · by_contra! g
    karith [g,g*u,e]
  · by_contra! g
    karith [g,g*g,e]

private theorem date_transfer [Zoom] {x t y : K}
    (h : |x+K.sqrt 27 * t-y| ≤ 1e-6) :
    -(1e-6) ≤ x / K.sqrt 27 + t - y / K.sqrt 27 ∧
    x / K.sqrt 27 + t - y / K.sqrt 27 ≤ 1e-6 := by
  have p : 0 < K.sqrt 27 := by karith [root27.1]
  rw [show x/K.sqrt 27 + t - y/K.sqrt 27 = (x+K.sqrt 27*t-y)/K.sqrt 27 by kring [p.ne']]
  rw [le_div_iff₀ p,div_le_iff₀ p]
  exact ⟨by karith [root27.1,(abs_le.mp h).1],by karith [root27.1,(abs_le.mp h).2]⟩

section
variable [Zoom]

theorem spin_norm (x : Vec K) :
    spin x ⬝ᵥ spin x = x ⬝ᵥ x - (x 2)^2 := by
  simp [spin,dotProduct,Fin.sum_univ_three]; karith

theorem norm_nn (x : Vec K) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem cauchy {x : Vec K} (hx : x ⬝ᵥ x ≤ 1) (y : Vec K) :
    (x ⬝ᵥ y)^2 ≤ y ⬝ᵥ y := by
  have t : (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x)*(y ⬝ᵥ y) := by
    simpa only [dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  exact t.trans (mul_le_of_le_one_left (norm_nn y) hx)

theorem dot_two {x y : Vec K} (hx : x ⬝ᵥ x ≤ 1) (hy : y ⬝ᵥ y ≤ 4) :
    |x ⬝ᵥ y| ≤ 2 := by
  have m : |x ⬝ᵥ y|^2 ≤ 4 := by rw [sq_abs]; exact (cauchy hx y).trans hy
  by_contra! h
  karith [m,h,h*h]

theorem unit_size [GenericTheory] {x : Vec K} (hx : x ⬝ᵥ x ≤ 1) :
    size x ≤ 2 := by
  have c (z : K) (hz : z^2 ≤ 1) : |z| ≤ 2 := by
    by_contra! g
    rw [← sq_abs] at hz
    karith [hz,g,g*g]
  apply Cost.coords.mpr
  refine ⟨by karith,?_⟩
  intro i
  exact c _ ((show (x i)^2 ≤ x ⬝ᵥ x from by
    rw [pow_two]
    exact Finset.single_le_sum (f := fun j => x j * x j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)).trans hx)

private theorem trench_dot [GenericTheory] {y : Vec K} (hy : size y ≤ 1.1) :
    y ⬝ᵥ y ≤ 4 := by
  have h (i) : y i ^2 ≤ 1.21 := by
    obtain ⟨u,v⟩ := abs_le.mp ((Cost.coords.mp hy).2 i)
    karith [u*v]
  simp only [dotProduct, Fin.sum_univ_three]
  karith [h 0,h 1,h 2]

/-- Loss in dot product when testing a meridional velocity. -/
private theorem test_dot {n v k : Vec K} (u : n ⬝ᵥ n = 1) (ev : v ⬝ᵥ v = 1)
    (small : |spin n ⬝ᵥ v| ≤ 0.001)
    (b : k ⬝ᵥ k ≤ 1.00001) (a : 0.01 ≤ |spin n ⬝ᵥ k|) :
    -2 ≤ v ⬝ᵥ k ∧ v ⬝ᵥ k ≤ 0.99997 := by
  have j : 0.009 ≤ |spin n ⬝ᵥ k - spin n ⬝ᵥ v| := by
    karith [a,small,abs_sub_abs_le_abs_sub (spin n ⬝ᵥ k) (spin n ⬝ᵥ v)]
  have h := cauchy (x := spin n) (by rw [spin_norm, u]; karith [sq_nonneg (n 2)]) (k-v)
  rw [dotProduct_sub, sub_dotProduct,dotProduct_sub,dotProduct_sub,ev,dotProduct_comm k v,
    ← sq_abs] at h
  exact ⟨(abs_le.mp (dot_two (y := k) ev.le (by karith [b]))).1,
    by karith [b,h,j,j*j]⟩

end

/-! ## Error accounting

Convenient to have paired estimates, through determinants.
-/

section
variable [Overcast]

abbrev Tie (e r x y : HK) :=
  x ≲ᶜ r ∧ y ≲ᶜ r ∧ x-y ≲ᶜ e*r

namespace Tie
variable {e r q x y a b : HK}

theorem of_right (h : y ≲ᶜ r) (k : x-y ≲ᶜ e*r) (u : e ≲ᶜ 1) :
    Tie e r x y := by rfast [h,k,u]

theorem refl (h : x ≲ᶜ r) : Tie e r x x := by rfast [h]

theorem mono (h : Tie e r x y) (g : r ≲ᶜ q) : Tie e q x y := by rfast [h,g]

theorem add (h : Tie e r x y) (g : Tie e r a b) : Tie e r (x+a) (y+b) := by
  refine ⟨by rfast [h.1,g.1], by rfast [h.2.1,g.2.1], ?_⟩
  have l : Fell (x+a-(y+b) = x-y+(a-b)) := .of_forall (by intro; karith)
  rfast [l,h.2.2,g.2.2]

theorem neg (h : Tie e r x y) : Tie e r (-x) (-y) := by
  simp only [Tie, neg_sub_neg]
  rfast [h]

theorem mul (h : Tie e r x y) (g : Tie e q a b) : Tie e (r*q) (x*a) (y*b) := by
  refine ⟨by rfast [h.1,g.1], by rfast [h.2.1,g.2.1], ?_⟩
  have l : Fell (x*a-y*b = (x-y)*a + y*(a-b)) := .of_forall (by intro; karith)
  rfast [l,h.2,g.1,g.2.2]

theorem mul_one (h : Tie e 1 x y) (g : Tie e q a b) : Tie e q (x*a) (y*b) :=
  (h.mul g).mono (by rfast [])

variable {I : Type}

theorem sum {x y : [Drop] → I → K} (h : ∀ i, Tie e r (x i) (y i)) (s : Finset I) :
    Tie e r (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfast []
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem prod {x y : [Drop] → I → K} (h : ∀ i, Tie e r (x i) (y i)) (s : Finset I) :
    Tie e (r^s.card) (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.card_empty, pow_zero]; rfast []
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,pow_succ']
    exact (h i).mul ih

variable [Fintype I]

theorem dot {x y a b : [Drop] → I → K}
    (h : ∀ i, Tie e 1 (x i) (y i)) (g : ∀ i, Tie e q (a i) (b i)) :
    Tie e q (x ⬝ᵥ a) (y ⬝ᵥ b) :=
  sum (fun i => (h i).mul_one (g i)) _

theorem det [DecidableEq I] {x y : [Drop] → Matrix I I K}
    (h : ∀ i j, Tie e r (x i j) (y i j)) :
    Tie e (r ^ Fintype.card I) x.det y.det := by
  simp only [Matrix.det_apply']
  apply sum
  intro σ
  apply mul_one
  · rcases Int.units_eq_one_or σ.sign with q | q
    · simp only [q, Units.val_one, Int.cast_one]; rfast []
    · simp only [q, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; rfast []
  · exact prod (fun _ => h _ _) _

theorem four {x y a b c d z w : HK} (h : Tie e r x y) (g : Tie e r a b)
    (v : Tie e r c d) (u : Tie e r z w) (i : Fin 4) :
    Tie e r (![x,a,c,z] i) (![y,b,d,w] i) := by
  fin_cases i
  · exact h
  · exact g
  · exact v
  · exact u

theorem three {x y a b c d : HV} (h : ∀ i, Tie e r (x i) (y i))
    (g : ∀ i, Tie e r (a i) (b i)) (w : ∀ i, Tie e r (c i) (d i)) :
    Tie e (r ^ Fintype.card (Fin 3)) (Matrix.of ![x,a,c]).det (Matrix.of ![y,b,d]).det := by
  apply det
  intro i j
  fin_cases i
  · exact h j
  · exact g j
  · exact w j

end Tie

theorem entry [GenericTheory] {r : HK} {x : HV} (h : size x ≲ᶜ r) (i : Fin 3) :
    x i ≲ᶜ r := by
  obtain ⟨u,v,w⟩ := Cost.vec_iff.mp h
  fin_cases i
  · exact u
  · exact v
  · exact w

end

section
variable [Zoom]
open Matrix

private theorem flip_jac (b : Bool) (f : Param K → Pt K) :
    |(jacobian (fun k => flip b (f k))).det| = |(jacobian f).det| := by
  cases b
  · rfl
  have e : jacobian (fun k => flip true (f k)) =
      diagonal ![-1,1,-1,-1] * jacobian f := by
    ext i j
    rw [diagonal_mul]
    fin_cases i <;> simp [jacobian,flip]
  rw [e, det_mul, det_diagonal]
  simp [Fin.prod_univ_four]
end

/-! ## Determinant -/

variable [Overcast]
variable {p d : HK} {w : Wing} {c : Sheet} {z : HP}
local notation "N" => unit w (Prod.fst z 0) (Prod.fst z 1) (Prod.snd z)
local notation "V" => unitDot w (Prod.fst z 0) (Prod.fst z 1) (Prod.snd z)
local notation "S" => south (Prod.fst z 0) (Prod.fst z 1)
local notation "x'" => orbit p w z
local notation "J" => meridianDet p w (Prod.fst z 1) (Prod.snd z)
local notation "ε" => p^500*d

section
variable [GenericTheory]

theorem Visit.angleTie (v : Visit p d w c z) (i : Fin 3) :
    Tie ε 1 ((c z).2.1 i) (N i) :=
  Tie.of_right (entry (unit_bd w z) i)
    ((entry v.direction i).trans (by rfast [])) (by rfast [v.scale])

variable [ElemTheory] [IntegrationTheory]

theorem Visit.radTie (v : Visit p d w c z) : Tie ε 1 (c z).2.2 x'.2.2 :=
  Tie.of_right (v.strip.radial_bd w)
    (v.radial_err.trans (by rfast [])) (by rfast [v.scale])

omit [ElemTheory] [IntegrationTheory] in
private theorem Visit.frame (v : Visit p d w c z) :
    (Matrix.of ![S,V,(c z).2.1]).det ≐ᶜ 1 := by
  have t : Tie ε (1 ^ Fintype.card (Fin 3)) (Matrix.of ![S,V,(c z).2.1]).det
      (Matrix.of ![S,V,N]).det := Tie.three
    (fun j => Tie.refl (entry (south_bd z) j))
    (fun j => Tie.refl (entry (unitDot_bd w z) j))
    v.angleTie
  simp only [circle_det,one_pow] at t
  rfast [t.2.2, sign_same w,v.scale]

variable [ArcTheory]

private theorem Visit.slants {s : HK} (v : Visit p d w c z) (hs : s ≲ᶜ 1)
    (l : HP) (hl : size l ≲ᶜ 1) (i : Fin 4) :
    Tie ε (1/p.sqrt) (slant s S V (c z) (difZ c z l) i)
      (slant s S V x' (orbitVar p w z l) i) := by
  let a : HS := difZ c z l
  let b : HS := orbitVar p w z l
  let r : HK := 1/p.sqrt
  have bb : size b ≲ᶜ r := (v.strip.var_size w l).trans (by unfold r; rfast [hl])
  have ab : size (a-b) ≲ᶜ ε*r := (v.var l).trans (by unfold r; rfast [hl,v.scale])
  obtain ⟨bt,bn,bu⟩ := Cost.state_iff.mp bb
  obtain ⟨at',an,au⟩ := Cost.state_diff.mp ab
  have ee : ε ≲ᶜ 1 := by rfast [v.scale]
  have tr := Tie.of_right bu au ee
  have ts : Tie ε 1 s s := Tie.refl hs
  have t (j : Fin 3) :
      Tie ε r
        (((s*a.2.2) • (c z).2.1 + (3+s*(c z).2.2) • a.2.1) j)
        (((s*b.2.2) • x'.2.1 + (3+s*x'.2.2) • b.2.1) j) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply Tie.add
    · exact ((ts.mul_one tr).mul (v.angleTie j)).mono (by rfast [])
    · exact ((Tie.refl (by rfast [])).add (ts.mul_one v.radTie)).mul_one
        (Tie.of_right (entry bn j) (entry an j) ee)
  unfold slant
  apply Tie.four
  · exact Tie.of_right bt at' ee
  · exact Tie.dot (fun j => Tie.refl (entry (south_bd z) j)) t
  · exact Tie.dot (fun j => Tie.refl (entry (unitDot_bd w z) j)) t
  · exact tr

private theorem Visit.slant_jac {s : HK} (v : Visit p d w c z) (hs : Fell (0<s ∧ s≤1)) :
    (jacobian (fun k => slant s S V (c z) (difZ c z k))).det ≐ᶜ J := by
  have t : Tie ε ((1/p.sqrt) ^ Fintype.card (Fin 4))
      (jacobian (fun k => slant s S V (c z) (difZ c z k))).det
      (jacobian (fun k => slant s S V x' (orbitVar p w z k))).det := by
    apply Tie.det
    intro i j
    exact v.slants (by rfast [hs]) _ (by
      fin_cases j <;> simp [axis, Cost.par] <;> rfast []) i
  have r : 3+s*radial p w (z.1 1) z.2 ≐ᶜ 1 := by
    rfast [v.strip.range w, hs]
  have e := t.2.2
  simp only [orbit_slant_det, Fintype.card_fin] at e
  rfast [e,r,v.strip.det w,v.scale,sign_same w]

structure Through [Zoom] (c : Course K) (z : Param K) (p : K) : Prop where
  tangent (h) : (c z).2.1 ⬝ᵥ (difZ c z h).2.1 = 0
  place (s b h) : difZ (c.place s b) z h = flip b (packVar s (c z) (difZ c z h))
  surj {s} (b) : 0 < s → s ≤ 1 → Function.Surjective (difZ (c.place s b) z)
  jac {s} (b) : 0 < s → s ≤ 1 →
    |(jacobian (difZ (c.place s b) z)).det| ∈ Set.Icc (s*p^2) (s/p^2)

theorem Weave.through (h : Weave p d w c) (hz : Fell (z ∈ sheet p)) :
    Fell (Through c z p) := by
  have v := h.visit hz
  have pad := h.scale.1.pad
  have j : Fell (∀ (s : K), 0 < s ∧ s ≤ 1 →
      |(jacobian (fun k => packVar s (c z) (difZ c z k))).det| ∈ Set.Icc (s*p^2) (s/p^2)) := by
    drip s hs
    have e := (((v.unit_norm.and h.fit).and pad).and hz).mono
      (fun l => slant_det s S V _ (difZ c z) l.1.1.1 (l.1.1.2.tangent l.1.2 l.2))
    simp only [Set.mem_Icc]
    rfast [hs,e,v.frame,v.slant_jac hs,v.strip.det w,v.strip.t,v.scale]
  filter_upwards [v.band,hz,pad,h.fit,j] with i g k pad f j
  have j' {s} (b) (hs : 0<s) (ls : s≤1) :
      |(jacobian (difZ (c.place s b) z)).det| ∈ Set.Icc (s*p^2) (s/p^2) := by
    rw [funext (f.place g s b),flip_jac]
    exact j _ ⟨hs,ls⟩
  refine ⟨f.tangent pad k, f.place g, ?_, j'⟩
  intro s b hs ls
  exact surj_of_det (f.holPlace g s b).difZLinear
    (abs_pos.mp ((mul_pos hs (pow_pos pad.pos 2)).trans_le (j' b hs ls).1))

theorem Weave.sound (h : Weave p d w c) :
    Fell (∀ s, 0 < s → s ≤ 1 → c.Sound p s) := by
  have g : Fell (∀ z ∈ sheet p, Through c z p) := by
    drip z hz
    exact h.through hz
  filter_upwards [h.inj,g] with i j t
  exact fun s hs ls =>
    ⟨fun b => j s hs b _ _, fun b z hz => (t z hz).jac b hs ls⟩
end

/-! ## Angular comparison -/

section

variable [GenericTheory]

omit [GenericTheory] in
theorem spinTie {r : HK} {x y : HV} (h : ∀ i, Tie d r (x i) (y i)) (i : Fin 3) :
    Tie d r (spin x i) (spin y i) := by
  fin_cases i
  · exact (h 1).neg
  · exact h 0
  · exact Tie.refl (x := 0) (by rfast [])

variable [IntegrationTheory] [ElemTheory] [ArcTheory]

theorem Visit.wing (v : Visit p d w c z) :
    Fell (Flight p d w (z.1 1) (c z) (c.speed z)) := by
  obtain ⟨t,n,_⟩ := Cost.state_diff.mp v.velocity
  change (c.speed z).1 - K.sqrt 27 ≲ᶜ ε at t
  have mt (i) : Tie ε 1 ((c.speed z).2.1 i) (V i) := by
    apply Tie.of_right (entry (unitDot_bd w z) i)
    · simpa only [mul_one] using! entry n i
    · rfast [v.scale]
  have e : axial (c z) (c.speed z) + w.sign * (z.1 1).sin ≲ᶜ ε := by
    have t := (Tie.dot mt (spinTie v.angleTie)).2.2
    simp only [unitDot_spin,sub_neg_eq_add,mul_one] at t
    unfold axial
    -- Commute dot product
    simpa only [dotProduct_comm] using! t
  have good : Fell
      (size (c.speed z - orbitDot p w z) ≤ 1 ∧ |(c.speed z).1-K.sqrt 27| ≤ d ∧
       |axial (c z) (c.speed z) + w.sign * (z.1 1).sin| ≤ d) := by
    rfast [v.scale,v.velocity,e,t]
  have linear : Fell (|axial (c z) (c.speed z) + w.sign * (z.1 1)| ≤ p^2) := by
    have id : Fell (axial (c z) (c.speed z) + w.sign * (z.1 1) =
        (axial (c z) (c.speed z) + w.sign * (z.1 1).sin) -
          w.sign * ((z.1 1).sin - z.1 1)) := .of_forall (by intro; karith)
    rfast [id,e,sign_same w,v.strip.mo.sin_close,v.strip.aperture,v.scale]
  filter_upwards [good, linear, v.strip.radial_range w] with i g l r
  refine ⟨?_,g.2.1,g.2.2,l⟩
  have b : size (orbitDot p w z) ≤ 9 := by
    rw [Cost.state,max_le_iff,max_le_iff]
    have u : V ⬝ᵥ V = 1 := unitDot_unitDot ..
    refine ⟨?_, (unit_size u.le).trans (by karith), r.1.trans (by karith)⟩
    change |K.sqrt 27| ≤ 9
    rw [abs_of_nonneg (K.sqrt_nonneg _)]
    by_contra! h
    karith [h,h*h,K.sq_sqrt (show (0:K) ≤ 27 by karith)]
  have e := size_add_le (c.speed z - orbitDot p w z) (orbitDot p w z)
  rw [sub_add_cancel] at e
  karith [e,g.1,b]

omit [GenericTheory] [ArcTheory] in
theorem Strip.drop_mag {a t : HK} (s : Strip p a t) :
    Faces (dropZ a t) (p^2 + t^2) := by
  have e : Fell (dropZ a t = (1-a.cos)+a.cos*(1-t.cos)) :=
    .of_forall (by intro; unfold dropZ; karith)
  rfast [s.mo.one_cos,s.t.one_cos,s.mo.cos,s.aperture,e]

omit [ArcTheory] in
theorem Visit.spin (v : Visit p d w c z) :
    size (Wall.spin (c z).2.1) ≐ᶜ p + |z.2| := by
  have e : Fell (Wall.spin (c z).2.1 ⬝ᵥ Wall.spin (c z).2.1 =
      (1-(c z).2.1 2)*(1+(c z).2.1 2)) := by
    filter_upwards [v.unit_norm] with i h
    rw [spin_norm,h]
    karith
  have b := entry (Cost.unit v.unit_norm) 2
  rfast [e,b,v.north,v.strip.drop_mag,v.drop,v.scale,Cost.self (Wall.spin (c z).2.1)]

omit [IntegrationTheory] [ElemTheory] [ArcTheory] in
theorem Visit.leading_pitch (v : Visit p d w c z) :
    V ⬝ᵥ Wall.spin (c z).2.1 + w.sign * (z.1 1).sin ≲ᶜ ε := by
  have e := (Tie.dot (e := ε) (q := 1) (fun i => Tie.refl (entry (unitDot_bd w z) i))
    (spinTie v.angleTie)).2.2
  simpa only [unitDot_spin,sub_neg_eq_add,mul_one] using! e

end

section

/-- Approximate transfer at a point, almost throughout reduced to
leading quantities. -/
structure Arrow (p d : HK) (w : Wing) (z h : HP) (k : HS) : Prop where
  strip : Strip p (z.1 1) z.2
  scale : Scale p d
  err : size (orbitVar p w z h - k) ≲ᶜ d

variable {h : HP} {k : HS}
variable [GenericTheory]

theorem Weave.arrow [IntegrationTheory] [ElemTheory] [ArcTheory]
    (v : Weave p d w c) (hz : Fell (z ∈ sheet p))
    (bd : size k ≲ᶜ 1) (err : size (difZ c z h - k) ≲ᶜ d) :
    Arrow p d w z h k := by
  have b := Cost.approx (err.trans (by rfast [v.scale])) bd
  have f : Fell (size h ≤ size (difZ c z h) / p^6) :=
    (v.expands.and hz).mono fun l => l.1 z l.2 h
  refine ⟨(v.visit hz).strip, v.scale, Cost.tri ?_ err⟩
  apply (Cost.sym ((v.visit hz).var h)).trans
  rfast [b,f,v.scale, Cost.nonneg h]

namespace Arrow

theorem date (q : Arrow p d w z h k) :
    h.1 2 + K.sqrt 27 * h.2 - k.1 ≲ᶜ d :=
  (Cost.state_diff.mp q.err).1

private theorem dot_err (q : Arrow p d w z h k) (u : HV) (b : size u ≲ᶜ 1) :
    u ⬝ᵥ (orbitVar p w z h).2.1 - u ⬝ᵥ k.2.1 ≲ᶜ d := by
  simp only [← dotProduct_sub]
  exact (Cost.dot ..).trans (by rfast [b,(Cost.state_diff.mp q.err).2.1])

theorem dot (q : Arrow p d w z h k) :
    h.2 - w.sign * (z.1 1).sin * h.1 0 - V ⬝ᵥ k.2.1 ≲ᶜ d := by
  simpa only [variation_dot] using q.dot_err _ (unitDot_bd w z)

theorem parallel (q : Arrow p d w z h k) (n : size k.2.1 ≲ᶜ 1) :
    h.1 0 * (w.sign * z.2.sin * (z.1 1).cos) + z.2.cos * h.1 1 ≲ᶜ 1 := by
  have s := q.dot_err _ (south_bd z)
  simp only [orbitVar,dotProduct_add,dotProduct_smul,south_south,south_unitDot,south_spin,
    smul_eq_mul,mul_one,mul_zero,add_zero] at s
  have s : h.1 0 * (w.sign * z.2.sin * (z.1 1).cos) + z.2.cos * h.1 1 -
      S ⬝ᵥ k.2.1 ≲ᶜ d := s
  have d0 : S ⬝ᵥ k.2.1 ≲ᶜ 1 := (Cost.dot ..).trans (by rfast [south_bd z,n])
  rfast [s,d0,q.scale]

variable [IntegrationTheory] [ElemTheory]

theorem cramer (q : Arrow p d w z h k) :
    (J * h.1 1 - (radialDot p w (z.1 1) z.2 * (-k.2.1 2) -
      (z.1 1).cos * z.2.sin * k.2.2) ≲ᶜ d) ∧
    (J * h.2 - (-slope p w (z.1 1) z.2 * (-k.2.1 2) +
      (z.1 1).sin*z.2.cos*k.2.2) ≲ᶜ d/p.sqrt) := by
  obtain ⟨_,n,r⟩ := Cost.state_diff.mp q.err
  have e : -(orbitVar p w z h).2.1 2 - -k.2.1 2 ≲ᶜ d := by
    simp only [neg_sub_neg]
    rfast [(Cost.vec_diff.mp n).2.2]
  exact (q.strip.tangent w).cramer q.strip.width q.strip.t q.strip.t
    (.of_forall (variation_map ..)) e r

/-- Away from the turn, bounded velocities incur only bounded
longitude variation. -/
theorem longitude (q : Arrow p d w z h k) (b : size k ≲ᶜ 1) (far : z.2 ≐ᶜ 1) :
    h.1 0 ≲ᶜ 1 := by
  obtain ⟨_,n,r⟩ := Cost.state_iff.mp b
  have a : h.1 1 ≲ᶜ p.sqrt := by
    rfast [q.cramer.1,q.strip.det w,q.strip.dot_bd w,entry n 2,r,q.strip.mo.cos,
      q.strip.t.sin,q.scale,far]
  rfast [q.parallel n,a,q.strip.t.cos,q.strip.mo.cos,q.strip.t.sin,q.scale,sign_same w,far]

end Arrow

/-! ### Test against substantial axial pitch -/

variable [ElemTheory] [IntegrationTheory] [ArcTheory]

private theorem Weave.test {l : HK}
    (v : Weave p d w c) (hz : Fell (z ∈ sheet p))
    (m : Fell (Test (c z) k)) (from_chart : Fell (difZ c z h = k))
    (hl : Fell (|l| ≤ p)) :
    Fell (h.1 2 / K.sqrt 27 + l*h.1 0 ∈ Set.Icc 1e-5 10) := by
  have u := v.visit hz
  have t0 := m.mono (fun j => j.time)
  have b0 := m.mono (fun j => j.norm)
  have an : size k.2.1 ≲ᶜ 1 := by rfast [b0,Cost.self k.2.1]
  have r := m.mono (fun j => j.radial)
  have b : size k ≲ᶜ 1 := Cost.state_iff.mpr ⟨by rfast [t0],an,by rfast [r]⟩
  have q : Arrow p d w z h k := by
    apply v.arrow hz b
    have g : Fell (size (difZ c z h - k) = 0) :=
      from_chart.mono fun e => by rw [e,sub_self,size_zero]
    rfast [g]
  have pt : Fell (0.01 ≤ |spin (c z).2.1 ⬝ᵥ k.2.1|) := m.mono (fun j => j.pitch)
  have far : z.2 ≐ᶜ 1 := by
    rfast [pt,Cost.dot (spin (c z).2.1) k.2.1,u.spin,an,v.scale,u.strip.t.bd]
  have lon := q.longitude b far
  have date : Fell (|h.1 2 + K.sqrt 27 * h.2 - k.1| ≤ 1e-6) := by
    rfast [q.date,v.scale]
  have tiny : Fell (|l*h.1 0| ≤ 1e-6) := by rfast [lon,v.scale,hl]
  have rt : Fell (|w.sign * (z.1 1).sin * h.1 0| ≤ 1e-6) := by
    rfast [lon,v.scale,sign_same w,u.strip.opening]
  have dot : Fell (|h.2 - w.sign * (z.1 1).sin * h.1 0 - V ⬝ᵥ k.2.1| ≤ 1e-6) := by
    rfast [q.dot,v.scale]
  have small : Fell (|V ⬝ᵥ spin (c z).2.1| ≤ 0.001) := by
    rfast [u.leading_pitch,v.scale,sign_same w,u.strip.opening]
  filter_upwards [date,tiny,rt,dot,t0,b0,pt,small,u.unit_norm]
    with i dt g j k t n a m e
  have date := date_transfer dt
  rw [t, div_self (by karith [root27.1])] at date
  rw [dotProduct_comm] at m
  obtain ⟨low,high⟩ := test_dot e (unitDot_unitDot ..) m n a
  exact ⟨by karith [high,date.1,(abs_le.mp g).1,(abs_le.mp j).2,(abs_le.mp k).2],
    by karith [low,date.2,(abs_le.mp g).2,(abs_le.mp j).1,(abs_le.mp k).1]⟩

theorem Weave.scan (v : Weave p d w c) (hz : Fell (z ∈ sheet p)) :
    Fell (∀ h l, Test (c z) (difZ c z h) → |l| ≤ p →
      h.1 2 / K.sqrt 27 + l*h.1 0 ∈ Set.Icc 1e-5 10) := by
  drip h l m k
  exact v.test hz m (.of_forall rfl) k

end

/-! ## The polar trench -/

section

open Wall.Ops (sh ch)

variable {a t : HK}

theorem ep_eq (p : HK) : Fell (ep p = p.sqrt*p) := .of_forall rfl

variable [IntegrationTheory] [ElemTheory]

/-- Expansion at the turn. -/
theorem Strip.at_turn (w : Wing) (s : Strip p a t) :
    radial p w a t - 0.116 - 0.0001*t ≲ᶜ p^10 + p.sqrt*|t| + t^2 := by
  have e : Fell (radial p w a t - 0.116 - 0.0001*t =
      (tip p w - 0.116) + (tip p w - center w a)*(ch t - 1) +
        ((vel p a - 0.0001)*t + vel p a*(sh t - t))) := by
    apply Fell.of_forall; intro; unfold radial; karith
  rfast [e,s.t.sh_close,s.t.ch_one,s.t.bd,s.vel_close,s.width,
    tip_close (p := p) w,s.center_mag w]

theorem Strip.dot_at (w : Wing) (s : Strip p a t) :
    radialDot p w a t - 0.0001 ≲ᶜ p.sqrt + |t| := by
  have e : Fell (radialDot p w a t - 0.0001 =
      (vel p a - 0.0001)+(tip p w-center w a)*sh t+vel p a*(ch t - 1)) := by
    apply Fell.of_forall; intro; unfold radialDot; karith
  rfast [e,s.t.sinh,s.t.ch_one,s.t.bd,s.vel_close,s.width,s.width.tip_mag w,s.center_mag w]
end

section
variable {x : HS}

structure Arctic (p : HK) (x : HS) : Prop where
  width : Width p
  unit : Fell (x.2.1 ⬝ᵥ x.2.1 = 1)
  north : Fell (0 ≤ x.2.1 2)
  polar : ratio p x ≲ᶜ 1

theorem ratio_nonneg (hp : Width p) (x : HS) : Fell (0 ≤ ratio p x) :=
  hp.1.mono fun h => div_nonneg (K.sqrt_nonneg _) h.le

theorem Arctic.relation (h : Arctic p x) :
    Fell ((p*ratio p x)^2 = 1-(x.2.1 2)^2) := by
  filter_upwards [h.width.1,h.unit] with i g n
  have e := norm_nn (spin x.2.1)
  rw [spin_norm,n] at e
  unfold ratio
  rw [mul_div_cancel₀ _ g.ne', K.sq_sqrt e]

theorem Arctic.height (h : Arctic p x) :
    1-x.2.1 2 ≲ᶜ p^2 := by
  have e : Fell ((1-x.2.1 2)*(1+x.2.1 2) = 1-(x.2.1 2)^2) :=
    .of_forall (by intro; karith)
  rfast [e,h.relation,h.polar,h.north]

variable [IntegrationTheory] [ElemTheory]

/-- Reading the aperture (at very small travel time). -/
theorem Arctic.aperture {a t : HK} (h : Arctic p x)
    (na : Fell (0 ≤ a)) (ha : Moment a) (ht : t ≺ᶜ p)
    (contact : x.2.1 2 - a.cos*t.cos ≺ᶜ p^2) :
    a/p - ratio p x ≺ᶜ 1 := by
  have mt : Moment t := moment (by rfast [ht,h.width])
  have e : x.2.1 2 - a.cos ≺ᶜ p^2 := by
    have m : Fell (x.2.1 2 - a.cos =
        (x.2.1 2 - a.cos*t.cos) - a.cos*(1-t.cos)) := .of_forall (by intro; karith)
    rfast [m,contact,mt.one_cos,ht,ha.cos]
  have d : Fell ((a.sin - p*ratio p x)*(a.sin + p*ratio p x) =
      (x.2.1 2 - a.cos)*(x.2.1 2 + a.cos)) :=
    h.relation.mono (fun b => by karith [K.sin_sq_add_cos_sq a,b])
  have g : a.sin - p*ratio p x ≺ᶜ p := by
    rfast [d,e,ha.sin,na,ratio_nonneg h.width x,h.width,h.polar,ha.cos]
  have l : Fell (p*(a/p - ratio p x) =
      (a.sin-p*ratio p x) - (a.sin-a)) :=
    h.width.1.mono (fun b => by rw [mul_sub,mul_div_cancel₀ _ b.ne']; karith)
  rfast [l,g,ha.sin_close,h.width,h.polar,ha.sin]

end

section

variable [GenericTheory] [ElemTheory] [IntegrationTheory]

theorem Visit.arctic (v : Visit p d w c z) (h : ratio p (c z) ≲ᶜ 1) :
    Arctic p (c z) :=
  ⟨v.scale.1,v.unit_norm,v.north.mono (fun g => by karith [g]),h⟩

theorem Visit.polar (v : Visit p d w c z) (h : ratio p (c z) ≲ᶜ 1) :
    z.2 ≲ᶜ p := by rfast [(v.arctic h).height,v.drop,v.strip.drop_mag,v.scale]

theorem Visit.at_turn (v : Visit p d w c z) :
    (c z).2.2 - 0.116 - 0.0001*z.2 ≲ᶜ p^10 + p.sqrt*|z.2| + z.2^2 := by
  have e : Fell ((c z).2.2 - 0.116 - 0.0001*z.2 =
      ((c z).2.2 - radial p w (z.1 1) z.2) +
      (radial p w (z.1 1) z.2 - 0.116 - 0.0001*z.2)) :=
    .of_forall (by intro; karith)
  rfast [e,v.strip.at_turn w,v.radial_err,v.scale]

theorem Visit.trench (v : Visit p d w c z) (h : ratio p (c z) ≲ᶜ 1)
    (r : (c z).2.2 - 0.116 ≲ᶜ ep p) :
    z.2 ≲ᶜ ep p := by rfast [v.polar h, v.at_turn,r,v.scale,ep_eq p]

theorem Visit.aperture (v : Visit p d w c z) (h : ratio p (c z) ≲ᶜ 1)
    (t : z.2 ≲ᶜ ep p) :
    z.1 1/p - ratio p (c z) ≺ᶜ 1 :=
  (v.arctic h).aperture (by rfast [v.strip.aperture,v.scale]) v.strip.mo
    (t := z.2) (by rfast [t,ep_eq p,v.scale]) (by rfast [v.vertical,v.scale])

theorem Visit.turning [ArcTheory] (v : Visit p d w c z) (t : z.2 ≲ᶜ ep p) :
    Fell (|(c z).2.2 - 0.116 - 0.0001 * z.2| ≤ 1e-8 * ep p ∧
      (c.speed z).2.2 ∈ Set.Icc 0.000099 0.000101) := by
  have e : Fell (|(c z).2.2 - 0.116 - 0.0001*z.2| ≤ 1e-8 * ep p) := by
    rfast [t,ep_eq p,v.scale,v.at_turn]
  have b : (c.speed z).2.2 - radialDot p w (z.1 1) z.2 ≲ᶜ p^500*d :=
    (Cost.state_diff.mp v.velocity).2.2
  have c : Fell (|(c.speed z).2.2 - radialDot p w (z.1 1) z.2| ≤ 1e-7) := by
    rfast [b,v.scale]
  have l : Fell (|radialDot p w (z.1 1) z.2 - 0.0001| ≤ 1e-7) := by
    rfast [t,ep_eq p,v.scale,v.strip.dot_at w]
  filter_upwards [e,c,l] with i e c l
  obtain ⟨c₁,c₂⟩ := abs_le.mp c
  obtain ⟨l₁,l₂⟩ := abs_le.mp l
  exact ⟨e, by karith [c₁,l₁], by karith [c₂,l₂]⟩

theorem Visit.turn [ArcTheory] (v : Visit p d w c z) :
    Fell (|z.2| ≤ 1e6 * ep p →
      |(c z).2.2 - 0.116 - 0.0001 * z.2| ≤ 1e-8 * ep p ∧
      (c.speed z).2.2 ∈ Set.Icc 0.000099 0.000101) := by
  drip t
  exact v.turning (by rfast [t])

theorem Visit.alignment [ArcTheory] (v : Visit p d w c z) :
    Fell (ratio p (c z) ≤ 0.8 → |(c z).2.2 - 0.116| ≤ 2*ep p →
      Alignment p z (c z) (c.speed z)) := by
  drip h r
  have h : ratio p (c z) ≲ᶜ 1 := by rfast [h,ratio_nonneg v.scale.1 (c z)]
  have t := v.trench h (by rfast [r])
  have a : Fell (|z.1 1/p - ratio p (c z)| ≤ 1e-6) := by rfast [v.aperture h t]
  filter_upwards [r,a,v.turning t] with i r a b
  obtain ⟨r₁,r₂⟩ := abs_le.mp r
  obtain ⟨e₁,e₂⟩ := abs_le.mp b.1
  exact ⟨a, abs_le.mpr ⟨by karith [r₁,r₂,e₂],by karith [r₁,r₂,e₁]⟩, b.1,b.2⟩

variable {h : HP} {k : HS}

/-- Near the turn, longitude variation can cost `p⁻¹`, but travel
time variation is small as long as radial variation is small. -/
theorem Arrow.fast (q : Arrow p d w z h k)
    (n : size k.2.1 ≲ᶜ 1) (r : k.2.2 ≲ᶜ 1) (t : z.2 ≲ᶜ ep p) :
    0.0001*h.2 - k.2.2 ≺ᶜ 1 := by
  have sl : slope p w (z.1 1) z.2 ≲ᶜ p := by
    rfast [q.strip.slope_mag w,q.scale,t,ep_eq p]
  have tm : h.2 ≲ᶜ 1 := by
    rfast [q.cramer.2,sl,q.strip.det w,q.scale,q.strip.opening,
      q.strip.t.cos,entry n 2,r]
  have d0 : V ⬝ᵥ k.2.1 ≲ᶜ 1 := (Cost.dot ..).trans (by rfast [unitDot_bd w z,n])
  have lon : h.1 0 ≲ᶜ 1/p := by
    rfast [tm,q.dot,d0,q.strip.opening,q.scale,sign_same w]
  have a : h.1 1 ≲ᶜ 1 := by
    rfast [lon,q.parallel n,q.strip.t.sin,t,q.scale,q.strip.mo.cos,q.strip.t.cos,
      sign_same w,ep_eq p]
  have e : Fell (0.0001*h.2 - k.2.2 = ((orbitVar p w z h).2.2 - k.2.2)
      - slope p w (z.1 1) z.2 * h.1 1
      - (radialDot p w (z.1 1) z.2 - 0.0001)*h.2) :=
    .of_forall (by intro; dsimp only [orbitVar]; karith)
  rfast [e, (Cost.state_diff.mp q.err).2.2, sl,a,q.strip.dot_at w,tm,q.scale,t,ep_eq p]

private theorem glance_aux [ArcTheory] (v : Weave p d w c) (hz : Fell (z ∈ sheet p))
    (u : Fell (0.12 ≤ ratio p (c z) ∧ ratio p (c z) ≤ 0.8))
    (x : Fell (|(c z).2.2 - 0.116| ≤ 2*ep p))
    {l : HK} (b : Fell (|l| ≤ 0.012*p))
    (dt : Fell (3 ≤ k.1 ∧ k.1 ≤ 7))
    (n : Fell (size k.2.1 ≤ 1.1)) (r : Fell (|k.2.2| ≤ 1e-10))
    (eq : size (difZ c z h - k) ≲ᶜ d) :
    Fell (h.1 2 / K.sqrt 27 + l*h.1 0 ∈ Set.Icc 0.3 2) := by
  have bn : size k.2.1 ≲ᶜ 1 := by rfast [n,Cost.nonneg k.2.1]
  have br : k.2.2 ≲ᶜ 1 := by rfast [r]
  have q := v.arrow hz (Cost.state_iff.mpr ⟨by rfast [dt],bn,br⟩) eq
  have bu : ratio p (c z) ≲ᶜ 1 := by rfast [u]
  have t := (v.visit hz).trench bu (by rfast [x])
  have tt : Fell (|0.0001*h.2 - k.2.2| ≤ 1e-8) := by rfast [q.fast bn br t]
  have day : Fell (|h.1 2 + K.sqrt 27*h.2 - k.1| ≤ 1e-6) := by rfast [q.date,v.scale]
  have angle : Fell (|(z.1 1).sin - z.1 1| ≤ 0.001*p) := by
    rfast [q.strip.mo.sin_close,q.strip.aperture,v.scale]
  have pos : Fell (|z.1 1/p - ratio p (c z)| ≤ 0.001) := by
    rfast [(v.visit hz).aperture bu t]
  have dot : Fell (|h.2 - w.sign * (z.1 1).sin * h.1 0 - V ⬝ᵥ k.2.1| ≤ 1e-6) := by
    rfast [q.dot,v.scale]
  filter_upwards [tt,day,angle,pos,dot,b,v.scale.1.1,u,dt,n,r]
    with i tt day angle pos dot b p0 u dt n r
  have tm : -0.001 ≤ h.2 ∧ h.2 ≤ 0.001 := by
    obtain ⟨r₁,r₂⟩ := abs_le.mp r
    obtain ⟨t₁,t₂⟩ := abs_le.mp tt
    exact ⟨by karith [r₁,t₁], by karith [r₂,t₂]⟩
  have small : |l| ≤ 0.11 * |w.sign * (z.1 1).sin| := by
    have a : 0.119 ≤ z.1 1/p := by karith [u.1,(abs_le.mp pos).1]
    rw [le_div_iff₀ p0] at a
    have s (w : Copy) : |(w.sign:K)| = 1 := by cases w <;> simp [Copy.sign]
    rw [abs_mul,s,one_mul]
    karith [a,p0,b,(abs_le.mp angle).1,le_abs_self (z.1 1).sin]
  have jl : |l*h.1 0| ≤ 0.23 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right small (abs_nonneg _)).trans ?_
    rw [mul_assoc, ← abs_mul]
    have d0 : |V ⬝ᵥ k.2.1| ≤ 2 :=
      dot_two (unitDot_unitDot ..).le (trench_dot n)
    have e : |w.sign * (z.1 1).sin * h.1 0| ≤ 2.01 :=
      abs_le.mpr ⟨by karith [tm.1,(abs_le.mp dot).2,(abs_le.mp d0).2],
        by karith [tm.2,(abs_le.mp dot).1,(abs_le.mp d0).1]⟩
    karith [e]
  have a : 0 < K.sqrt 27 := by karith [root27.1]
  have m : 0.57 ≤ k.1/K.sqrt 27 ∧ k.1/K.sqrt 27 ≤ 1.4 := by
    rw [le_div_iff₀ a,div_le_iff₀ a]
    exact ⟨by karith [dt.1,root27.2], by karith [dt.2,root27.1]⟩
  have e := date_transfer day
  exact ⟨by karith [e.1,tm.2,m.1,(abs_le.mp jl).1],
    by karith [e.2,tm.1,m.2,(abs_le.mp jl).2]⟩

theorem Weave.glance [ArcTheory] (v : Weave p d w c) (hz : Fell (z ∈ sheet p)) :
    Fell (∀ h k, ratio p (c z) ∈ Set.Icc 0.12 0.8 → |(c z).2.2 - 0.116| ≤ 2*ep p →
      |k| ≤ 0.012*p → (difZ c z h).1 ∈ Set.Icc 3 7 →
      size (difZ c z h).2.1 ≤ 1.1 → |(difZ c z h).2.2| ≤ 1e-10 →
      h.1 2 / K.sqrt 27 + k*h.1 0 ∈ Set.Icc 0.3 2) := by
  drip h l u x b t n r
  apply glance_aux v hz u x b t n r
  simp only [sub_self, size_zero]
  rfast []

end

end

/-!
# Comparison between wall wedges

The meridian secant estimate will allow us to compare all the way out
to large travel time. At the other extreme, there's the subtle competition
between faces at exceedingly small travel time. The sign estimates work
quite uniformly.
-/

open Ultra ZoomCalc
open ZoomCalc.Cloud ZoomCalc.Cart
open Wall Wall.Course
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast

open Wall.Ops (sh ch)

variable [Overcast]

/-! ## Comparing meridians

First a little signed arithmetic. The plus wedge radially undershoots
the minus by order $p^{10} + pt^2$; if they meet, the minus parameters
will have had to compensate.

In particular the travel time discrepancy is relatively small at all
scales except the very smallest (the discrepancy there has order
$p^{10}$). One can read off the travel time scale just from the
assumption that the residual apertures coincide while the wedges meet.
It comes out positive and of order $p^9$.
-/

/-- Transfer from a pair of points on a pair of walls, with errors drowned by their separation.
`d` = difference in impact (`a`) labels. -/
structure SeeSaw (p t u d : HK) : Prop where
  balance : p * p.sqrt + u^2 ≐ᶜ p * p.sqrt + t^2
  time : t-u ≲ᶜ p^2*p.sqrt
  impact : d ≲ᶜ p*p.sqrt
  /-- If aperture depths coincide. -/
  cross :
    d ≃ₛ p^18 →
    t ≃ₛ p^9 ∧ u ≃ₛ p^9 ∧ t-u ≃ₛ p^10
  shallow (h : t ≲ᶜ p^9*p.sqrt) : d ≺ᶜ p^18
  low (h : p^9*p.sqrt ≺ᶜ t) (l : Fell (t < 0)) : Fell (d < 0)
  high (h : t ≃ₛ p*p.sqrt) : Fell (0 < d) ∧ p^18 ≺ᶜ d

private theorem transfer
    {p t u d a b j e : HK}
    (hp : Fell (0 < p))
    (sp : p ≺ᶜ 1)
    (ht : t ≲ᶜ 1)
    (ha : a ≃ₛ p)
    (hb : b ≃ₛ t+u)
    (hj : j ≃ₛ p+(|t+u| * (|t| + |u|))/p.sqrt)
    (he : e ≃ₛ p^10+p*t^2)
    (dt : j*(t-u) - a*e ≺ᶜ p^50)
    (dd : j*d - b*e ≺ᶜ p^50) :
    SeeSaw p t u d := by
  have jp : Fell (0 < j) ∧ p ≲ᶜ j := by rfast [hp, hj]
  have ep : Fell (0 < e) ∧ p^10 ≲ᶜ e := by rfast [hp, he]
  have tx : j*(t-u) ≃ₛ p*e := by rfast [hp, sp, ha, ep, dt]
  have ud : t-u ≲ᶜ e := by rfast [jp, tx]
  let q : HK := p*p.sqrt + t^2
  have qp : Fell (0 < q) ∧ q ≲ᶜ 1 := by unfold q; rfast [hp, sp, ht]
  have eq : e ≲ᶜ p*q := by unfold q; rfast [hp, sp, he]
  have uq : t-u ≺ᶜ q := by rfast [sp, ud, eq, qp]

  have balance : p*p.sqrt + u^2 ≐ᶜ q := by
    unfold q at qp uq ⊢
    rfast [qp, hp, uq]
  have jj : j ≐ᶜ q/p.sqrt := by
    unfold q at qp uq ⊢
    rfast [qp, hp, uq, hj]
  have time : t-u ≲ᶜ p^2*p.sqrt := by rfast [jp, hp, tx, eq, jj]
  have bb : b ≲ᶜ 1 := by rfast [qp, uq, ht, hb]
  have jd : j*d ≲ᶜ e := by rfast [bb, dd, ep.2, sp]
  have impact : d ≲ᶜ p*p.sqrt := by rfast [jd,jp,hp,eq,jj]
  have shallow (h : t ≲ᶜ p^9*p.sqrt) : d ≺ᶜ p^18 := by
    have e₁ : e ≐ᶜ p^10 := by rfast [h,hp,sp,he]
    have b₁ : b ≲ᶜ p^9*p.sqrt := by rfast [ud,h,hb,e₁,hp,sp]
    have jd₁ : j*d ≺ᶜ p^19 := by rfast [b₁,e₁,hp,sp,dd]
    rfast [jd₁,jp]
  have deep (h : p^9*p.sqrt ≺ᶜ t) :
      u ≃ₛ t ∧ j*d ≃ₛ t*e := by
    have e₁ : e ≺ᶜ t := by rfast [hp,sp,h,ht,he]
    have close : u ≃ₛ t := by rfast [ud,e₁]
    have b₁ : b ≃ₛ t := by rfast [close,hb]
    refine ⟨close,?_⟩
    rfast [dd,b₁,h,hp,ep,sp]

  have jk : j ≲ᶜ 1/p.sqrt := by rfast [qp,jj]
  refine ⟨balance, time, impact, ?_, shallow, ?_, ?_⟩
  · intro cross
    obtain ⟨close, jd₂⟩ := deep fun h => (shallow h) cross.1.2
    have rough : t ≲ᶜ p^7*p.sqrt := by rfast [jd₂,cross,ep,hp,jk]
    have e₂ : e ≐ᶜ p^10 := by rfast [rough,hp,sp,he]
    have j₂ : j ≐ᶜ p := by
      unfold q at jj
      rfast [rough,hp,sp,jj]
    have out : t ≃ₛ p^9 := by rfast [e₂,j₂,jd₂,cross,ep.1,jp.1,hp]
    exact ⟨out, by rfast [close,out], by rfast [tx,j₂,e₂,hp,ep.1,jp.1]⟩
  · intro h l
    rfast [(deep h).2,l,jp.1,ep.1]
  · intro h
    have k : p^9*p.sqrt ≺ᶜ t := by rfast [hp,sp,h]
    rfast [(deep k).2,h,jk,jp.1,ep,hp,sp]

variable {p d : HK}
open Wall.Copy (plus minus)

namespace Diff
variable {x y z r : HK}

theorem eqn (e : ∀ [Drop], x = y) (h : y ≲ᶜ r) : x ≲ᶜ r :=
  (by rfast [Fell.of_forall e] : x ≲ᶜ y).trans h

theorem sym (h : x-y ≲ᶜ r) : y-x ≲ᶜ r := by rfast [h]

theorem tri (h : x-y ≲ᶜ r) (k : y-z ≲ᶜ r) : x-z ≲ᶜ r :=
  eqn (y := (x-y)+(y-z)) (by intro; karith) (by rfast [h,k])

end Diff

section
variable [IntegrationTheory] [ElemTheory]
variable {a b t u : HK}

theorem Strip.offset (s : Strip p a t) :
    radial p minus a t - radial p plus a t ≃ₛ p^10 + p*t^2 := by
  have eq : Fell (radial p minus a t - radial p plus a t =
      p^10 * ch t + 2*a.sin*(ch t - 1)) := by
    apply Fell.of_forall
    intro
    simp [radial, tip, center, Copy.sign]
    karith
  rfast [eq,s.opening,s.width,s.t.cosh,s.t.ch_one]

/-- Compensating an offset. -/
theorem seesaw (s : Strip p a t) (q : Strip p b u) (h : Scale p d)
    (n : dropZ b u - dropZ a t ≲ᶜ d)
    (r : radial p minus b u - radial p plus a t ≲ᶜ d) :
    SeeSaw p t u (b-a) := by
  obtain ⟨m,sec,f⟩ := secant minus s q
  let E : HK := radial p minus a t - radial p plus a t
  obtain ⟨x,y⟩ := f.cramer s.width s.t q.t sec (g := 0) (k := -E) (e := d)
    (by simpa) (Diff.eqn (by intro; unfold E; karith) r)
  simp only [mul_zero, mul_neg, zero_sub, neg_neg, zero_add] at x y
  apply transfer (e := E) h.1.1 h.1.2 s.t.bd f.a f.b f.det s.offset
  · have e : Fell (m.det * (t-u) - m.A*E = -(m.det*(u-t) - -(m.A*E))) := by
      apply Fell.of_forall; intro; karith
    rfast [y,e,h]
  · rfast [x,h]

end

/-! ## Comparison of meridian velocities -/

def zDot [Zoom] (a t : K) := a.cos * t.sin

section
variable [ElemTheory] [IntegrationTheory]
variable {a b t u : HK}

private theorem vertical_change (s : Strip p a t) (q : Strip p b u) :
    zDot a t - zDot b u - b.cos*(t.sin-u.sin) ≲ᶜ p*t*(b-a) := by
  refine Diff.eqn (y := (a.cos-b.cos)*t.sin) (by intro; unfold zDot; karith) ?_
  rfast [q.mo.cos_diff s.mo,s.aperture,q.aperture,s.t.sin]

private theorem radial_change {r : HK} (s : Strip p a t) (q : Strip p b u)
    (h : p*t ≲ᶜ r) (j : t-u ≲ᶜ r) (k : (b-a)/p.sqrt ≲ᶜ r) :
    radialDot p plus a t - radialDot p minus b u ≲ᶜ r := by
  let x : HK := tip p plus - center plus a
  let y : HK := tip p minus - center minus b
  have tip_diff : tip p plus - tip p minus ≲ᶜ p^10 :=
    Diff.tri (tip_close plus) (Diff.sym (tip_close minus))
  have delta : x - y ≲ᶜ p :=
    Diff.eqn (y := (tip p plus-tip p minus) - (center plus a-center minus b))
      (by intro; unfold x y; karith) (by
        rfast [s.width,tip_diff,s.center_mag plus,q.center_mag minus])
  have mag : y ≲ᶜ 1 := by
    unfold y; rfast [q.width,q.width.tip_mag minus,q.center_mag minus]
  have speed : vel p a - vel p b ≲ᶜ r :=
    Diff.eqn (by intro; unfold vel; karith) k
  refine Diff.eqn
    (y := (x-y)*sh t + y*(sh t-sh u) + (vel p a-vel p b)*ch t + vel p b*(ch t-ch u))
    (by intro; unfold x y radialDot; karith) ?_
  have chg : ch t-ch u ≲ᶜ r := by rfast [q.t.ch_diff s.t,q.t.bd,s.t.bd,j]
  rfast [delta,s.t.sinh,h,mag,q.t.sh_diff s.t,j,speed,s.t.cosh,q.vel_mag,chg]

/-- For the uniform angle test we don't need signs. -/
theorem velocity_change (s : Strip p a t) (q : Strip p b u) (v : SeeSaw p t u (b-a)) :
    zDot a t - zDot b u ≲ᶜ p^2*p.sqrt ∧
    radialDot p plus a t - radialDot p minus b u ≲ᶜ p := by
  constructor
  · rfast [vertical_change s q,q.mo.cos,q.t.sin_diff s.t,v.time,v.impact,s.t.bd]
  · exact radial_change s q (by rfast [s.t.bd]) (by rfast [s.width,v.time])
      (by rfast [v.impact])

/-- At a crossing the vertical velocity change is signed. -/
theorem velocity_cross (s : Strip p a t) (q : Strip p b u)
    (v : SeeSaw p t u (b-a)) (g : b-a ≃ₛ p^18) :
    zDot a t - zDot b u ≃ₛ p^10 ∧
    radialDot p plus a t - radialDot p minus b u ≲ᶜ p^10 := by
  obtain ⟨t₁,-,diff⟩ := v.cross g
  constructor
  · rfast [vertical_change s q,q.mo.cos,q.t.sin_diff s.t,diff,s.width,t₁,g]
  · exact radial_change s q (by rfast [t₁]) diff.1.1 (by rfast [s.width,g])

end

/-! ## Transferring velocity from one wedge to the other -/

section
variable [Zoom]

/-- Angular velocity of the leading ray. -/
def dir (w : Copy) (z : Param K) := unitDot w (z.1 0) (z.1 1) z.2

/-- Deficit in the angular dot product. -/
def loss (w v : Copy) (z y : Param K) := 1 - dir w z ⬝ᵥ dir v y

end

/-- The incoming velocity measurements: loss in dot product and
changes in vertical and radial velocities. The transfer `h` given these
measurements is constrained by a date identity, an angle identity, and
Cramer formulas. -/
structure Step (p d : HK) (w : Wing) (z h : HP) (ℓ g k : HK) : Prop where
  scale : Scale p d
  strip : Strip p (z.1 1) z.2
  date : h.1 2 + K.sqrt 27 * (h.2-1) ≲ᶜ d
  angle : h.2-1 + ℓ - (z.1 1).sin * (w.sign * h.1 0) ≲ᶜ d
  aperture : meridianDet p w (z.1 1) z.2 * h.1 1 -
    (radialDot p w (z.1 1) z.2 * g - (z.1 1).cos * z.2.sin * k) ≲ᶜ d
  time : meridianDet p w (z.1 1) z.2 * (h.2-1) -
    (-slope p w (z.1 1) z.2 * g + (z.1 1).sin * z.2.cos * k) ≲ᶜ d/p.sqrt

section
variable {w v : Wing} {z y h : HP} {ℓ g k : HK}
local notation "a" => Prod.fst z 1
local notation "t" => Prod.snd z
local notation "b" => Prod.fst y 1
local notation "u" => Prod.snd y
local notation "J" => meridianDet p w a t

variable [ElemTheory] [IntegrationTheory]

theorem Arrow.step [GenericTheory] (q : Arrow p d w z h (orbitDot p v y)) :
    Step p d w z h (loss w v z y) (zDot b u - zDot a t)
      (radialDot p v b u - radialDot p w a t) := by
  obtain ⟨c₁,c₂⟩ := q.cramer
  simp only [orbitDot, unitDot_last, neg_neg] at c₁ c₂
  refine ⟨q.scale,q.strip,Diff.eqn ?_ q.date,Diff.eqn ?_ q.dot,Diff.eqn ?_ c₁,Diff.eqn ?_ c₂⟩
  · intro; simp only [orbitDot]; karith
  · intro; simp only [loss,dir,orbitDot]; karith
  · intro; unfold zDot; karith
  · intro; unfold zDot meridianDet; karith

/-- Travel time transfer is close to 1 well within the natural
angular separation scale (squared). The large slope in radius is
matched by the vertical velocity gain. -/
theorem Step.clock (s : Step p d w z h ℓ g k)
    (g₀ : g ≲ᶜ p^2*p.sqrt) (k₀ : k ≲ᶜ p) :
    h.2 - 1 ≺ᶜ p^2/(p*p.sqrt+t^2) := by
  have num : J * (h.2-1) ≲ᶜ p^2 := by
    rfast [s.time,s.scale,g₀,k₀,s.strip.slope_mag w,s.strip.t.bd,
      s.strip.opening,s.strip.t.cos]
  rfast [num,s.scale.1,s.strip.det w]

theorem Step.tile (s : Step p d w z h ℓ g k)
    (g₀ : g ≲ᶜ p^2*p.sqrt) (k₀ : k ≲ᶜ p)
    (sep : Fell (0 < ℓ) ∧ p^2/(p*p.sqrt+t^2) ≲ᶜ ℓ)
    {f : HK} (hf : Fell (0.005*p ≤ f)) :
    Fell (p^10 ≤ h.1 2/K.sqrt 27 + f*(w.sign*h.1 0)) := by
  have o : h.2-1 ≺ᶜ ℓ := by rfast [sep,s.clock g₀ k₀]
  have sep₂ : p^2 ≲ᶜ ℓ := by rfast [sep,s.strip.t.bd,s.scale]
  have date' : h.1 2 ≺ᶜ ℓ := by rfast [s.date,o,s.scale,sep₂]
  have pitch : p * (w.sign*h.1 0) ≃ₛ ℓ := by
    rfast [s.angle,o,s.scale,sep₂,s.strip.opening]
  rfast [s.scale,date',pitch,sep₂,sep.1,hf]

theorem Step.enter (s : Step p d w z h ℓ g k)
    (small : t ≲ᶜ p^9) (g₀ : g ≐ᶜ p^10) (k₀ : k ≲ᶜ p^10) :
    p * h.1 1 ≃ₛ g := by
  have dot' := s.strip.dot_mag w (by rfast [s.scale,small])
  have num : J * h.1 1 ≃ₛ g := by
    rfast [s.aperture,s.scale,dot',s.strip.mo.cos,s.strip.t.sin,small,g₀,k₀]
  rfast [num,s.strip.det w,s.scale,small]

end

section
variable {w v : Wing} {c e : Sheet} {z y h : HP}
variable [ElemTheory] [IntegrationTheory] [GenericTheory] [ArcTheory]

theorem Weave.step (s : Weave p d w c) (hz : Fell (z ∈ sheet p))
    (r : Visit p d v e y)
    (h₀ : Fell (size (difZ c z h - e.speed y) ≤ d)) :
    Step p d w z h (loss w v z y) (zDot (y.1 1) y.2 - zDot (z.1 1) z.2)
      (radialDot p v (y.1 1) y.2 - radialDot p w (z.1 1) z.2) :=
  (s.arrow hz (r.strip.dot_size v)
    (Cost.tri (by rfast [h₀,Cost.nonneg (difZ c z h-e.speed y)])
      (r.velocity.trans (by rfast [r.scale])))).step

end

/-! ## Comparing actual charts -/

structure Meet (p d : HK) (c e : Sheet) (z y : HP) : Prop where
  plusChart : Weave p d plus c
  minusChart : Weave p d minus e
  hz : Fell (z ∈ sheet p)
  hy : Fell (y ∈ sheet p)
  close : Fell (size ((c z).2 - (e y).2) ≤ d)

namespace Meet
variable {c e : Sheet} {z y : HP}
local notation "a" => Prod.fst z 1
local notation "t" => Prod.snd z
local notation "b" => Prod.fst y 1
local notation "u" => Prod.snd y
local notation "V" => dir plus z
local notation "W" => dir minus y
local notation "S" => spin (Prod.fst (Prod.snd (c z)))
local notation "T" => spin (Prod.fst (Prod.snd (e y)))

theorem lhs (m : Meet p d c e z y) : Visit p d plus c z := m.plusChart.visit m.hz

theorem rhs (m : Meet p d c e z y) : Visit p d minus e y := m.minusChart.visit m.hy

theorem scale (m : Meet p d c e z y) : Scale p d := m.lhs.scale

variable [GenericTheory]

theorem angular (m : Meet p d c e z y) : size ((c z).2.1 - (e y).2.1) ≲ᶜ d := by
  have l : Fell (size ((c z).2.1 - (e y).2.1) ≤ d) :=
    m.close.mono fun h => by
      rw [Cost.pair] at h
      exact le_trans (le_max_left _ _) h
  rfast [l,Cost.nonneg ((c z).2.1-(e y).2.1)]

variable [ElemTheory] [IntegrationTheory]

theorem balance (m : Meet p d c e z y) : SeeSaw p t u (b-a) := by
  have eps : p^500*d ≲ᶜ d := by rfast [m.scale]
  apply seesaw m.lhs.strip m.rhs.strip m.scale
  · have k : (1-(e y).2.1 2) - (1-(c z).2.1 2) ≲ᶜ d :=
      Diff.eqn (by intro; karith) (Cost.vec_diff.mp m.angular).2.2
    exact Diff.tri (m.rhs.drop.trans eps)
      (Diff.tri k (Diff.sym (m.lhs.drop.trans eps)))
  · have k : (e y).2.2 - (c z).2.2 ≲ᶜ d := by
      have l : Fell (|(c z).2.2 - (e y).2.2| ≤ d) :=
        m.close.mono fun h => by
          rw [Cost.pair, size_k] at h
          exact (le_max_right _ _).trans h
      rfast [l]
    exact Diff.tri (Diff.sym (m.rhs.radial_err.trans eps))
      (Diff.tri k (m.lhs.radial_err.trans eps))

/-- Leading velocities separated by the axial pitch test. -/
theorem opposite (m : Meet p d c e z y) : p ≲ᶜ size (V-W) * (p+|t|) := by
  have ds : size (S-T) ≲ᶜ d := by
    refine Cost.congr ?_ ((Cost.spin_bd _).trans m.angular)
    apply Fell.of_forall
    intro
    funext i
    fin_cases i <;> simp [spin]
    karith
  have wn : size W ≲ᶜ 1 := unitDot_bd minus y
  have err : W ⬝ᵥ S - W ⬝ᵥ T ≲ᶜ d := by
    simp_rw [← dotProduct_sub]
    exact (Cost.dot _ _).trans (by rfast [wn,ds])
  have vp : V ⬝ᵥ S + 1*K.sin a ≲ᶜ p^500*d := m.lhs.leading_pitch
  have wp : W ⬝ᵥ T + (-1)*K.sin b ≲ᶜ p^500*d := m.rhs.leading_pitch
  have sep : p ≲ᶜ (V-W) ⬝ᵥ S := by
    simp_rw [sub_dotProduct]
    rfast [vp,wp,m.scale,err,m.lhs.strip.opening,m.rhs.strip.opening]
  rfast [Cost.dot (V-W) S,sep,m.lhs.spin]

theorem separation (m : Meet p d c e z y) :
    Fell (0 < loss plus minus z y) ∧ p^2/(p*p.sqrt+t^2) ≲ᶜ loss plus minus z y := by
  have eq : Fell (2*loss plus minus z y = (V-W) ⬝ᵥ (V-W)) := by
    apply Fell.of_forall
    intro
    unfold loss
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm W V]
    unfold dir
    rw [unitDot_unitDot,unitDot_unitDot]
    karith
  rfast [eq,Cost.self (V-W),m.opposite,m.scale]

theorem separation' (m : Meet p d c e z y) :
    Fell (0 < loss minus plus y z) ∧ p^2/(p*p.sqrt+u^2) ≲ᶜ loss minus plus y z := by
  have eq : Fell (loss minus plus y z = loss plus minus z y) :=
    .of_forall (by intro; unfold loss; rw [dotProduct_comm])
  rfast [m.separation,m.balance.balance,eq]

theorem angle [ArcTheory] (m : Meet p d c e z y) :
    Fell (p^3 ≤ size ((c.speed z).2.1 - (e.speed y).2.1)) := by
  let x : HV := (c.speed z).2.1
  let j : HV := (e.speed y).2.1
  let r : HK := d + size (x-j)
  have err : p^500*d ≲ᶜ r := by unfold r; rfast [m.scale,Cost.nonneg (x-j)]
  have ex : size (x-V) ≲ᶜ r := (Cost.state_diff.mp m.lhs.velocity).2.1.trans err
  have ej : size (j-W) ≲ᶜ r := (Cost.state_diff.mp m.rhs.velocity).2.1.trans err
  have l : size (x-j) ≲ᶜ r := by unfold r; rfast [m.scale,Cost.nonneg (x-j)]
  have bd := Cost.tri (Cost.sym ex) (Cost.tri l ej)
  change Fell (p^3 ≤ size (x-j))
  unfold r at bd
  rfast [bd,m.opposite,m.scale,m.lhs.strip.t.bd,Cost.nonneg (x-j)]

omit [GenericTheory] [ElemTheory] [IntegrationTheory] in
theorem gap_eq (p : HK) (z y : HP) :
    Fell (gap p plus z - gap p minus y = p^18 - (y.1 1-z.1 1)) := by
  apply Fell.of_forall
  intro
  simp [gap,low]
  karith

theorem waist (m : Meet p d c e z y) :
    Fell (ratio p (c z) ≤ 0.8 → |(c z).2.2 - 0.116| ≤ 2*ep p →
      Switch p z y (c z).2.2) := by
  drip h k
  have tiny := m.lhs.trench (by rfast [h,ratio_nonneg m.scale.1 (c z)]) (by rfast [k])
  have l : Fell ((c z).2.2 - 0.116 ≤ p^9*p.sqrt →
      p^20 ≤ gap p plus z - gap p minus y) := by
    drip depth
    by_cases mild : t ≲ᶜ p^9*p.sqrt
    · rfast [m.balance.shallow mild,gap_eq p z y,m.scale]
    · have neg : Fell (t < 0) := by
        rfast [mild,tiny,m.scale,ep_eq p,m.lhs.at_turn,depth]
      rfast [m.balance.low mild neg,gap_eq p z y,m.scale]
  have r : Fell (0.1*ep p ≤ (c z).2.2 - 0.116 →
      p^20 ≤ gap p minus y - gap p plus z) := by
    drip depth
    have high : t ≃ₛ p*p.sqrt := by
      rfast [depth,tiny,m.scale,ep_eq p,m.lhs.at_turn]
    rfast [m.balance.high high,gap_eq p z y,m.scale]
  exact (l.and r).mono fun ⟨L,R⟩ =>
    ⟨fun h => by karith [L (by karith [h])], fun h => by karith [R (by karith [h])]⟩

variable [ArcTheory]

theorem cross (m : Meet p d c e z y) :
    Fell (|gap p plus z - gap p minus y| ≤ d → Cross p d c e z y) := by
  drip close
  have catch' : b-a ≃ₛ p^18 := by rfast [close,gap_eq p z y,m.scale]
  obtain ⟨i,j,-⟩ := m.balance.cross catch'
  obtain ⟨g,k⟩ := velocity_cross m.lhs.strip m.rhs.strip m.balance catch'
  have enter : Fell (∀ h, size (difZ e y h - c.speed z) ≤ d → p^20 ≤ h.1 1) := by
    drip h err
    have move := (m.minusChart.step m.hy m.lhs err).enter j.1.1 g.1 k
    rfast [move,g,m.scale]
  have leave : Fell (∀ h, size (difZ c z h - e.speed y) ≤ d → h.1 1 ≤ -(p^20)) := by
    drip h err
    have move := (m.plusChart.step m.hz m.rhs err).enter i.1.1 (by rfast [g]) (Diff.sym k)
    rfast [move,g,m.scale]
  have l : Fell (0 < t ∧ t ≤ p^8) := by rfast [m.scale,i]
  have r : Fell (0 < u ∧ u ≤ p^8) := by rfast [m.scale,j]
  filter_upwards [l,r,enter,leave] with _ x y E L
  exact ⟨x,y,E _,L _⟩

theorem touch (m : Meet p d c e z y) : Fell (Touch p d c e z y) := by
  obtain ⟨g,k⟩ := velocity_change m.lhs.strip m.rhs.strip m.balance
  have l : Fell (∀ h f, size (difZ c z h - e.speed y) ≤ d → 0.005*p ≤ f →
      p^10 ≤ h.1 2/K.sqrt 27 + f*h.1 0) := by
    drip h f err hf
    simpa [Copy.sign] using
      (m.plusChart.step m.hz m.rhs err).tile (Diff.sym g) (Diff.sym k) m.separation hf
  have r : Fell (∀ h f, size (difZ e y h - c.speed z) ≤ d → 0.005*p ≤ f →
      p^10 ≤ h.1 2/K.sqrt 27 - f*h.1 0) := by
    drip h f err hf
    simpa [Copy.sign,sub_eq_add_neg] using
      (m.minusChart.step m.hy m.lhs err).tile g k m.separation' hf
  have o : Fell (|a-b| ≤ 0.01*p) := by rfast [m.balance.impact,m.scale]
  filter_upwards [o,m.angle,l,r,m.cross,m.waist] with _ x A P M X D
  exact ⟨x,A,M _ _,P _ _,X,D⟩

end Meet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Merlin

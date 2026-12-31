module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud.ExteriorBaseCloudFare

/-!
# The wall chirp limit

We apply the torque test in a limiting form. The normals to the curtain
have the following Jacobi picture:

* The colatitude column behaves like the angular clock `cos t`.
* A second column has trustable initial *value*, despite strong twist.
  Using leaf geometry (rather than the full chart Jacobi frame), we prescribe its
  **length rate** as well. Wronskian symmetry and the limiting screen
  equation then lock it onto a radial `sinh (t+1.25)` clock.
* Together these give nonconjugacy and definite chirp rate, on the whole
  interval used by a wall.

The two clocks have specified orientation in *guide* affine time,
regardless of the sign of normalized time (which may flip under reversal).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Matrix

namespace ZoomCalc.Cloud

theorem CMLim.det {ι : Type} [Fintype ι] [DecidableEq ι]
    [Overcast] {x : [Drop] → Matrix ι ι K} {y : Matrix ι ι ℝ} (h : x ➝ᶜᵐ y) :
    x.det ➝ᶜ y.det := by
  simp only [Matrix.det_apply']
  exact .sum fun _ _ => (CLim.int _).mul (.prod fun _ _ => h _ _)

end ZoomCalc.Cloud

namespace Ext.Relay.Wall.Launcher
open scoped ZoomCalc.Cloud.RGrow ZoomCalc.KGrow
open Ultra ZoomCalc ZoomCalc.Cloud Geod
open ZoomCalc.Cart (size)

/-! ## Oscillator interpolation -/

def osc (x v : Vec2 ℝ) (t : ℝ) : Vec2 ℝ :=
  ![x 0 * Real.cosh t + v 0 * Real.sinh t, x 1 * Real.cos t + v 1 * Real.sin t]

def kick {A : Type} [Neg A] (x : Vec2 A) : Vec2 A :=
  ![x 0, -x 1]

theorem dif_osc [Zoom] [ElemTheory] {t : K} (ht : ExpOK t) (ht' : ExpOK (-t))
    (x v : Vec2 K) :
    HasDifZ (Round.osc x v) t 1 (Round.osc v (kick x) t) := by
  have e := hasDifZ_exp ht 1
  have i : HasDifZ (fun u => u) t 1 1 := .id
  have f := i.neg.exp ht'
  have c : HasDifZ Round.cosh t 1 (Round.sinh t) :=
    ((e.add f).div (.const 2) (by norm_num)).congr_value (by unfold Round.sinh; ring)
  have s : HasDifZ Round.sinh t 1 (Round.cosh t) :=
    ((e.sub f).div (.const 2) (by norm_num)).congr_value (by unfold Round.cosh; ring)
  apply hasDifZ_pi_iff.mpr
  intro j
  fin_cases j
  · refine (((HasDifZ.const (x 0)).mul c).add ((HasDifZ.const (v 0)).mul s)).congr_value ?_
    change _ = v 0 * Round.cosh t + x 0 * Round.sinh t
    ring
  · refine (((HasDifZ.const (x 1)).mul (hasDifZ_cos t 1)).add
      ((HasDifZ.const (v 1)).mul (hasDifZ_sin t 1))).congr_value ?_
    change _ = v 1 * K.cos t + (-x 1) * K.sin t
    ring

section Osc

variable [Overcast]

variable {x v : [Drop] → Vec2 K} {t a : HK} {X V : Vec2 ℝ} {T : ℝ}

theorem lim_osc (hx : x ➝ᶜᵛ X) (hv : v ➝ᶜᵛ V) (ht : t ➝ᶜ T) :
    Round.osc x v t ➝ᶜᵛ osc X V T := by
  have hc : Round.cosh t ➝ᶜ Real.cosh T := by
    unfold Round.cosh
    rw [Real.cosh_eq]
    rlim [ht]
    norm_num
  have hs : Round.sinh t ➝ᶜ Real.sinh T := by
    unfold Round.sinh
    rw [Real.sinh_eq]
    rlim [ht]
    norm_num
  intro i
  fin_cases i
  · exact ((hx 0).mul hc).add ((hv 0).mul hs)
  · exact ((hx 1).mul ht.cos).add ((hv 1).mul ht.sin)

variable [GenericAPI.SizeTheory]
variable {y : [Drop] → K → Vec2 K} {e : HK}

theorem lim_position_scaled
    (hx : a • y 0 ➝ᶜᵛ X) (hv : a • difZ y 0 1 ➝ᶜᵛ V) (ht : t ➝ᶜ T)
    (he : e ≺ᶜ 1) (hy : Fell (Round.follows t e y)) :
    a • y t ➝ᶜᵛ osc X V T := by
  refine (lim_osc hx hv ht).error ?_
  let d : HK := size (a • y t - Round.osc (a • y 0) (a • difZ y 0 1) t)
  have k : Fell (0 ≤ d ∧ d ≤ e * max (size (a • y 0)) (size (a • difZ y 0 1))) :=
    hy.mono fun h => by
      refine ⟨Cart.size_nonneg _,?_⟩
      have linear (u v : Vec2 K) :
          Round.osc (a • u) (a • v) t = a • Round.osc u v t := by
        funext i
        fin_cases i <;> simp [Round.osc] <;> ring
      dsimp only [d]
      rw [linear, ←smul_sub, Cart.size_smul, Cart.size_smul, Cart.size_smul,
        ←mul_max_of_nonneg _ _ (abs_nonneg _), mul_left_comm]
      exact mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)
  rgrow [k,hx.bound,hv.bound,he]

theorem lim_position
    (hx : y 0 ➝ᶜᵛ X) (hv : difZ y 0 1 ➝ᶜᵛ V) (ht : t ➝ᶜ T)
    (he : e ≺ᶜ 1) (hy : Fell (Round.follows t e y)) :
    y t ➝ᶜᵛ osc X V T := by
  simpa only [one_smul] using lim_position_scaled (a:=1) (y:=y) (X:=X) (V:=V)
    (by simpa using hx) (by simpa using hv) ht he hy

theorem lim_rate [ArcTheory] [ElemTheory]
    (hx : y 0 ➝ᶜᵛ X) (hv : difZ y 0 1 ➝ᶜᵛ V) (ht : t ➝ᶜ T)
    (he : e ≺ᶜ 1) (hy : Fell (Round.follows t e y)) (hh : Fell (HolAt y t)) :
    difZ y t 1 ➝ᶜᵛ osc V (kick X) T := by
  have hk : kick (y 0) ➝ᶜᵛ kick X := by
    intro i
    fin_cases i
    · exact hx 0
    · exact (hx 1).neg
  refine (lim_osc hv hk ht).error ?_
  let d : HK := size (difZ y t 1 - Round.osc (difZ y 0 1) (kick (y 0)) t)
  have k : Fell (0 ≤ d ∧ d ≤ e * max (size (y 0)) (size (difZ y 0 1))) :=
    ((hy.and hh).and (ht.expOK.and ht.neg.expOK)).mono fun ⟨⟨h,g⟩,i,j⟩ => by
      refine ⟨Cart.size_nonneg _,?_⟩
      dsimp only [d]
      rw [←((g.hasDifZ 1).sub (dif_osc i j _ _)).difZ]
      exact h.2
  rgrow [k,hx.bound,hv.bound,he]

private theorem boost {b : HK} (h : b ≺ᶜ size x) :
    ∃ (a : HK) (X : Vec2 ℝ), a*b ≺ᶜ 1 ∧ a • x ➝ᶜᵛ X ∧ X ≠ 0 := by
  let a : HK := (size x)⁻¹
  have k : size (a • x) ≐ᶜ 1 := by
    have g : Fell (size (a • x) = |a| * size x) := .of_forall (Cart.size_smul ..)
    simp only [a] at *
    rgrow [g,h]
  obtain ⟨X,g⟩ := CVLim.exists_lim k.1
  exact ⟨a,X, by unfold a; rgrow [h],g,fun e => CVLim.lim_zero.mp (g.change e) k.2⟩

private theorem rescale_zero {b : HK} (h : a*b ≺ᶜ 1) (k : size x ≲ᶜ b) : a • x ➝ᶜᵛ 0 := by
  have g : Fell (size (a • x) = |a| * size x) := .of_forall (Cart.size_smul ..)
  exact CVLim.lim_zero.mpr (by rgrow [g,h,k])

/-- Recover the initial rate bound from one sample. -/
theorem bound_rate {b : HK} (he : e ≺ᶜ 1) (hy : Fell (Round.follows 1 e y))
    (hx : size (y 0) ≲ᶜ b) (hz : size (y 1) ≲ᶜ b) :
    size (difZ y 0 1) ≲ᶜ b := by
  by_contra hb
  obtain ⟨a,V,ha,hV,hne⟩ := boost hb
  have k := (lim_position_scaled (rescale_zero ha hx) hV .one he hy).uniq (rescale_zero ha hz)
  have p : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have q : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  apply hne
  funext i
  have := congrFun k i
  fin_cases i <;> simpa [osc,p.ne',q.ne'] using this

theorem bound_of_gram {b : HK} {A : [Drop] → Mat2 K} (hA : A ➝ᶜᵐ 1)
    (h : x ⬝ᵥ (A *ᵥ x) ≲ᶜ b^2) :
    size x ≲ᶜ b := by
  by_contra hb
  obtain ⟨a,V,ha,hV,hne⟩ := boost hb
  have p : Fell ((a • x) ⬝ᵥ (A *ᵥ a • x) = a^2 * (x ⬝ᵥ (A *ᵥ x))) :=
    .of_forall (by intro; rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]; simp [sq,mul_assoc])
  have k := (hV.dotProduct (hA.mulVec hV)).uniq (lim_zero.mpr (by rgrow [h,ha,p]))
  rw [Matrix.one_mulVec] at k
  exact hne (dotProduct_self_eq_zero.mp k)

end Osc

/-! ## One torque reading -/

section
variable [Zoom]

/-- Normalized reading at one screen time. We collect exact torque identities
before taking limits. -/
structure Beat (o : Screen) (l e t : K) : Prop where
  time : o.time = fun s => s/l
  weight : o.weight = fun _ => 1/9
  factor : o.factor = 1/9/l
  facts : o.Facts t
  initial : o.Initial
  symmetric : ((o.leaf t)ᵀ * o.momenta t).IsSymm
  gram : mix (o.leaf t) (o.A t) = (1/9:K) • o.G (t/l)
  central : mix (o.central t) (o.A t) = (1/9:K) • o.C (t/l)
  dif : (o.leaf t)ᵀ * o.momenta t = (1/18/l) • difZ o.G (t/l) 1
  nearA : size (o.A t - 1) ≤ e
  nearA' : size (difZ o.A t 1) ≤ e
  nearD : size (o.D t) ≤ e
  u : Round.follows t e o.xu
  v : Round.follows t e o.xv
  n : Round.follows t e o.xn
  init (D : K) : 1 ≤ D →
    size (o.xu 0) ≤ D → size (difZ o.xu 0 1) ≤ D → size (o.xv 0) ≤ D →
    |1/l * difZ o.G 0 1 1 1| ≤ D →
    |(o.leaf 0).det| * size (difZ o.xv 0 1) ≤ 1000 * D^3

variable {o : Screen} {l e t : K}

theorem beat [ShaftAPI] [ScreenAPI] [ArcTheory]
    {h : ℝ} {w : Scale} {s : K} {g : Background K} {z : Phase K}
    (ready : o.Ready h w (o.time t)) (angle : Round.Angle s g o z t e)
    (time : o.time = fun u => u/l)
    (weight : o.weight = fun _ => 1/9) (factor : o.factor = 1/9/l) :
    Beat o l e t := by
  have p := angle.carries.1 t Set.right_mem_uIcc
  have f := p.facts ready
  have d := p.torque ready
  refine ⟨time,weight,factor,f,ready.initial,d.symmetric,?_,?_,?_,angle.metric,angle.rate,
    angle.cross,angle.u,angle.v,angle.n,by simpa only [time] using angle.init⟩
  · rw [f.leaf_gram,time,weight]
  · rw [f.central_gram,time,weight]
  · have a := ready.frame.hol_gram
    have i : HasDifZ (fun u => u) t 1 1 := .id
    have j : HasDifZ o.time t 1 ((1/l) • (1:K)) := by
      rw [time]; simp only [div_eq_mul_inv]
      exact (i.mul (.const _)).congr_value (by simp)
    have k : HasDifZ o.weightedGram t 1
        ((1/9/l) • difZ o.G (o.time t) 1) := by
      unfold Screen.weightedGram
      rw [weight]
      exact ((HasDifZ.const (1/9 : K)).smul (a.hasDifZ_comp j)).congr_value
        (by rw [a.difZ_dir_smul, zero_smul, zero_add,smul_smul]; simp [div_eq_mul_inv])
    have m := d.dif.symm.trans k.difZ
    rw [time] at m
    apply smul_right_injective _ (by norm_num : (2:K) ≠ 0)
    dsimp only
    rw [m, smul_smul, show 2 * (1/18/l) = 1/9/l by ring]

namespace Beat
variable (h : Beat o l e t)
include h

theorem c_entry (i j : Fin 2) :
    ![o.xu t,o.xn t] i ⬝ᵥ (o.A t *ᵥ ![o.xu t,o.xn t] j) = o.C (t/l) i j / 9 := by
  have k := h.central
  unfold mix at k
  rw [mul_assoc] at k
  have m := congrArg (fun x => x i j) k
  have col (a : Fin 2) : (fun b => o.central t b a) = ![o.xu t,o.xn t] a := by
    funext b; fin_cases a <;> fin_cases b <;> rfl
  rw [←col, ←col]
  exact m.trans (show 1/9 * o.C (t/l) i j = _ by ring)

theorem uu : o.xu t ⬝ᵥ (o.A t *ᵥ o.xu t) = o.C (t/l) 0 0 / 9 :=
  h.c_entry 0 0

theorem nn : o.xn t ⬝ᵥ (o.A t *ᵥ o.xn t) = o.C (t/l) 1 1 / 9 :=
  h.c_entry 1 1

omit h in
theorem nv (h : Beat o l e 0) : o.xv 0 = o.xn 0 :=
  h.facts.at_launch (by rw [h.time]; exact zero_div _)

end Beat

end

def leadRate : ℝ := Real.cosh 1.25 / Real.sinh 1.25

section Cloud

variable [Overcast]

abbrev Table := [Drop] → Screen

structure Sample (o : Table) (l t : HK) : Prop where
  beat : ∃ e : HK, e ≺ᶜ 1 ∧ Fell (Beat o l e t)

/-- Samples at zero and both unit times. -/
structure Trial (o : Table) (l : HK) (L R : ℝ) : Prop where
  zero : Sample o l 0
  plus : Sample o l 1
  minus : Sample o l (-1)
  start : o.C 0 0 0 / 9 ➝ᶜ 1
  front : o.C (1/l) 0 0 / 9 ➝ᶜ Real.cos 1 ^ 2
  back : o.C ((-1)/l) 0 0 / 9 ➝ᶜ Real.cos 1 ^ 2
  orthog : o.C 0 0 1 / 9 ➝ᶜ 0
  radial : o.C 0 1 1 / 9 ➝ᶜ R
  pos : 0 < R
  clock : l ➝ᶜ L
  ne : L ≠ 0
  rate : difZ o.G 0 1 1 1 ➝ᶜ 18 * (|L| * leadRate * R)

variable {o : Table} {l t : HK} {L R : ℝ}
variable [GenericAPI.SizeTheory]

namespace Sample

variable (s : Sample o l t)
include s

theorem A : o.A t ➝ᶜᵐ 1 := by
  obtain ⟨e,he,h⟩ := s.beat
  have k : Fell (0 ≤ size (o.A t - 1) ∧ size (o.A t - 1) ≤ e) :=
    h.mono fun p => ⟨Cart.size_nonneg _,p.nearA⟩
  exact CMLim.one.error (by rgrow [k,he])

theorem A' : difZ o.A t 1 ➝ᶜᵐ 0 := by
  obtain ⟨e,he,h⟩ := s.beat
  have k : Fell (0 ≤ size (difZ o.A t 1) ∧ size (difZ o.A t 1) ≤ e) :=
    h.mono fun p => ⟨Cart.size_nonneg _,p.nearA'⟩
  exact CMLim.lim_zero.mpr (by rgrow [k,he])

theorem D : o.D t ➝ᶜᵐ 0 := by
  obtain ⟨e,he,h⟩ := s.beat
  have k : Fell (0 ≤ size (o.D t) ∧ size (o.D t) ≤ e) :=
    h.mono fun p => ⟨Cart.size_nonneg _,p.nearD⟩
  exact CMLim.lim_zero.mpr (by rgrow [k,he])

variable {x : [Drop] → K → Vec2 K} {X V : Vec2 ℝ}

theorem y (hx : x t ➝ᶜᵛ X) (hv : difZ x t 1 ➝ᶜᵛ V) :
    o.y x t ➝ᶜᵛ V :=
  ((s.A.mulVec hv).add (s.D.mulVec hx)).change (by simp)

theorem cov (hx : x t ➝ᶜᵛ X) (hv : difZ x t 1 ➝ᶜᵛ V) :
    o.cov x t ➝ᶜᵛ V :=
  let half : 2⁻¹ ➝ᶜ 2⁻¹ := by rlim []; norm_num
  let k := (((s.A'.sub s.D).sub s.D.transpose).mulVec hx).const_mul half
  ((s.y hx hv).add k).change (by simp)

variable {c : ℝ}

omit [GenericAPI.SizeTheory] in
theorem xu_sq (h : o.C (t/l) 0 0 / 9 ➝ᶜ c) :
    o.xu t ⬝ᵥ (o.A t *ᵥ o.xu t) ➝ᶜ c :=
  let ⟨_,_,k⟩ := s.beat
  h.congr (k.mono fun p => p.uu.symm)

theorem xu_bound (h : o.C (t/l) 0 0 / 9 ➝ᶜ c) :
    size (o.xu t) ≲ᶜ 1 :=
  bound_of_gram s.A (by simpa only [one_pow] using (s.xu_sq h).bound)

theorem xu_len (h : o.C (t/l) 0 0 / 9 ➝ᶜ c) (hx : o.xu t ➝ᶜᵛ X) :
    X ⬝ᵥ X = c := by
  simpa using (hx.dotProduct (s.A.mulVec hx)).uniq (s.xu_sq h)

end Sample

/-! ## Initial limits -/

omit [Overcast] [GenericAPI.SizeTheory] in
private theorem angular {X V : Vec2 ℝ}
    (h : X ⬝ᵥ X = 1)
    (hp : osc X V 1 ⬝ᵥ osc X V 1 = Real.cos 1 ^ 2)
    (hm : osc X V (-1) ⬝ᵥ osc X V (-1) = Real.cos 1 ^ 2) :
    X 0 = 0 ∧ V = 0 := by
  have e : Real.cosh 1 ^ 2 - Real.cos 1 ^ 2 = Real.sin 1 ^ 2 + Real.sinh 1 ^ 2 := by
    linear_combination Real.cosh_sq_sub_sinh_sq 1 - Real.sin_sq_add_cos_sq 1
  simp [osc, dotProduct, Fin.sum_univ_two] at hp hm h
  have g : X 0 ^ 2 * (Real.cosh 1 ^ 2 - Real.cos 1 ^ 2)
      + (V 0 ^ 2 * Real.sinh 1 ^ 2 + V 1 ^ 2 * Real.sin 1 ^ 2) = 0 := by
    linear_combination hp / 2 + hm / 2 - Real.cos 1 ^ 2 * h
  have p : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have q : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  rw [e, add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at g
  have nz : 0 < Real.sin 1 ^ 2 + Real.sinh 1 ^ 2 := by positivity
  simp [p.ne',q.ne',nz.ne'] at g
  refine ⟨g.1,?_⟩
  funext i
  fin_cases i
  · exact g.2.1
  · exact g.2.2

namespace Trial
variable (s : Trial o l L R)
include s

theorem initial_u :
    ∃ a : ℝ, o.xu 0 ➝ᶜᵛ ![0,a] ∧ a^2 = 1 ∧ difZ o.xu 0 1 ➝ᶜᵛ 0 := by
  obtain ⟨e,he,p⟩ := s.plus.beat
  obtain ⟨d,hd,m⟩ := s.minus.beat
  have p' : Fell (Round.follows 1 e o.xu) := p.mono fun p => p.u
  have m' : Fell (Round.follows (-1) d o.xu) := m.mono fun m => m.u
  have k : o.C (0/l) 0 0 / 9 ➝ᶜ 1 := by simpa using s.start
  have b := s.zero.xu_bound k
  obtain ⟨X,hX⟩ := CVLim.exists_lim b
  obtain ⟨V,hV⟩ := CVLim.exists_lim (bound_rate he p' b (s.plus.xu_bound s.front))
  have launch := s.zero.xu_len k hX
  have pos := s.plus.xu_len s.front (lim_position hX hV .one he p')
  have neg := s.minus.xu_len s.back (lim_position hX hV CLim.one.neg hd m')
  obtain ⟨hx,hv⟩ := angular launch pos neg
  refine ⟨X 1,hX.change ?_,?_,hV.change hv⟩
  · funext i; fin_cases i
    · exact hx
    · rfl
  · simpa [dotProduct,Fin.sum_univ_two,hx,sq] using launch

theorem initial_v :
    ∃ b : ℝ, o.xv 0 ➝ᶜᵛ ![b,0] ∧ b^2 = R := by
  obtain ⟨_,_,p⟩ := s.zero.beat
  obtain ⟨a,hx,ha,_⟩ := s.initial_u
  have radial : o.xn 0 ⬝ᵥ (o.A 0 *ᵥ o.xn 0) ➝ᶜ R :=
    s.radial.congr (p.mono fun p => by simpa using p.nn.symm)
  have orthog : o.xu 0 ⬝ᵥ (o.A 0 *ᵥ o.xn 0) ➝ᶜ 0 :=
    s.orthog.congr (p.mono fun p => by simpa using (p.c_entry 0 1).symm)
  have k : size (o.xn 0) ≲ᶜ 1 := bound_of_gram s.zero.A (by simpa using radial.bound)
  obtain ⟨Y,hY⟩ := CVLim.exists_lim k
  have t := s.zero.A.mulVec hY
  have m := (hx.dotProduct t).uniq orthog
  have nz : a ≠ 0 := by rintro rfl; norm_num at ha
  rw [Matrix.one_mulVec] at m
  simp [dotProduct,Fin.sum_univ_two,nz] at m
  refine ⟨Y 0,(hY.change ?_).congr (p.mono fun p => p.nv.symm),?_⟩
  · funext i; fin_cases i
    · rfl
    · exact m
  · have n := (hY.dotProduct t).uniq radial
    rw [Matrix.one_mulVec] at n
    simpa [dotProduct,Fin.sum_univ_two,m,sq] using n

end Trial

omit [GenericAPI.SizeTheory] in
theorem lim_cols {x y : [Drop] → Vec2 K} {X Y : Vec2 ℝ}
    (hx : x ➝ᶜᵛ X) (hy : y ➝ᶜᵛ Y) :
    cols x y ➝ᶜᵐ cols X Y := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact hx 0
  · exact hy 0
  · exact hx 1
  · exact hy 1

namespace Trial
variable (s : Trial o l L R)
include s

theorem bound_v : size (difZ o.xv 0 1) ≲ᶜ 1 := by
  obtain ⟨_,_,p⟩ := s.zero.beat
  obtain ⟨a,hx,ha,hv⟩ := s.initial_u
  obtain ⟨b,hy,hb⟩ := s.initial_v
  have m : (o.leaf 0).det ➝ᶜ -(b*a) :=
    (lim_cols hx hy).det.change (by simp [cols,Matrix.det_fin_two])
  have nz : -(b*a) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (by nlinarith only [hb,s.pos]) (by nlinarith only [ha]))
  have low : 1 ≲ᶜ (o.leaf 0).det := by rgrow [m,nz]
  let g : HK := 1/l * difZ o.G 0 1 1 1
  have top : g ≲ᶜ 1 := ((CLim.one.div s.clock s.ne).mul s.rate).bound
  let D : HK := max (max 1 (size (o.xu 0)))
    (max (size (difZ o.xu 0 1)) (max (size (o.xv 0)) |g|))
  have k : D ≲ᶜ 1 := by unfold D; rgrow [hx.bound,hv.bound,hy.bound,top]
  have j : Fell (0 ≤ size (difZ o.xv 0 1) ∧
      |(o.leaf 0).det| * size (difZ o.xv 0 1) ≤ 1000 * D^3) :=
    p.mono fun p => by
      refine ⟨Cart.size_nonneg _,p.init D ?_ ?_ ?_ ?_ ?_⟩
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  rgrow [k,j,low]

theorem rate_v {b : ℝ} (hy : o.xv 0 ➝ᶜᵛ ![b,0]) (hb : b^2 = R) :
    difZ o.xv 0 1 ➝ᶜᵛ ![(|L|/L)*leadRate*b,0] := by
  obtain ⟨V,hV⟩ := CVLim.exists_lim s.bound_v
  obtain ⟨_,_,p⟩ := s.zero.beat
  obtain ⟨a,hx,ha,hv⟩ := s.initial_u
  have A : o.leaf 0 ➝ᶜᵐ _ := lim_cols hx hy
  have B : o.momenta 0 ➝ᶜᵐ cols 0 V := lim_cols (s.zero.cov hx hv) (s.zero.cov hy hV)
  have P := A.transpose.mul B
  have m := (P 0 1).eq (P 1 0) (p.mono fun p => p.symmetric.apply 1 0)
  have k : (1/18/l) * difZ o.G 0 1 1 1 ➝ᶜ b*((|L|/L)*leadRate*b) := by
    rlim [s.clock,s.rate]
    · norm_num
    · exact s.ne
    · rw [←hb]; ring
  have n := (P 1 1).eq k (p.mono fun p => by
    have z := p.dif
    rw [zero_div] at z
    exact congrArg (fun m => m 1 1) z)
  have na : a ≠ 0 := by nlinarith only [ha]
  have nb : b ≠ 0 := by nlinarith only [hb,s.pos]
  simp [cols,Matrix.mul_apply,Fin.sum_univ_two,na] at m
  simp [cols,Matrix.mul_apply,Fin.sum_univ_two,nb] at n
  apply hV.change
  funext i; fin_cases i
  · exact n
  · exact m

end Trial

/-! ### Twist bound

Here the *central* second column can have a very large initial
derivative. To still estimate kappa on the expected scale we use
a reading at time 1 and oscillator interpolation again.
-/

theorem Trial.bound_kappa (s : Trial o l L R) {b : HK} (hb : 1 ≲ᶜ b)
    (h : o.C (1/l) 1 1 ≲ᶜ b^2) :
    o.kappa ≲ᶜ b := by
  obtain ⟨_,_,p⟩ := s.zero.beat
  obtain ⟨_,he,q⟩ := s.plus.beat
  obtain ⟨z,hv,hz⟩ := s.initial_v
  have at_zero : o.xn 0 ➝ᶜᵛ ![z,0] :=
    hv.congr (p.mono fun p => p.nv)
  have at_one : size (o.xn 1) ≲ᶜ b := by
    have k : Fell (o.xn 1 ⬝ᵥ (o.A 1 *ᵥ o.xn 1) = o.C (1/l) 1 1 / 9) :=
      q.mono fun q => q.nn
    exact bound_of_gram s.plus.A (by rgrow [h,k])
  have dv := bound_rate he (q.mono fun q => q.n) (by rgrow [at_zero.bound,hb]) at_one
  by_contra f
  let a : HK := o.kappa⁻¹
  have ha : a ➝ᶜ 0 := by unfold a; rgrow [hb,f]
  have j : Fell (a * o.kappa = 1) := by unfold a; rgrow [hb,f]
  have zero : a • difZ o.xn 0 1 ➝ᶜᵛ 0 :=
    rescale_zero (by unfold a; rgrow [f]) dv
  have yn : a • o.y o.xn 0 ➝ᶜᵛ 0 := by
    simp only [Screen.y,smul_add,←Matrix.mulVec_smul]
    exact ((s.zero.A.mulVec zero).add (s.zero.D.mulVec (at_zero.const_mul ha))).change (by simp)
  have yv := s.zero.y hv (s.rate_v hv hz)
  have i : a * (o.xn 0 ⬝ᵥ o.y o.xv 0) - o.xv 0 ⬝ᵥ (a • o.y o.xn 0) ➝ᶜ 0 :=
    ((ha.mul (at_zero.dotProduct yv)).sub (hv.dotProduct yn)).change (by simp)
  have d : -(1/9/l) ➝ᶜ -(1/9/L) := by
    rlim [s.clock]
    · norm_num
    · exact s.ne
  have m : 0 = -(1/9/L) := i.eq d ((p.and j).mono fun ⟨p,j⟩ => by
    have w := p.facts.wr_nv
    unfold bracket Screen.state at w
    rw [p.factor] at w
    rw [dotProduct_smul,smul_eq_mul,←mul_sub,w,mul_neg,mul_left_comm,j,mul_one])
  simpa [s.ne] using m.symm

end Cloud

/-! ## The real clocks -/

namespace Clocks
open Real

def radial (t : ℝ) := sinh (t+1.25) / sinh 1.25
def speed (t : ℝ) := cosh (t+1.25) / sinh 1.25

/-- Positive orientation according to guide time. -/
def orient (L t : ℝ) := (|L|/L)*t

/-- Gram matrix at oriented screen time. -/
def pair (R t : ℝ) : Mat2 ℝ :=
  !![9 * cos t ^ 2, 0; 0, 9 * R * radial t ^ 2]

/-- Its rate per unit *guide* time. -/
def rate (L R t : ℝ) : Mat2 ℝ :=
  !![-18 * |L| * cos t * sin t, 0; 0, 18 * |L| * R * radial t * speed t]

private theorem launch : 0 < sinh 1.25 :=
  sinh_pos_iff.mpr (by norm_num)

theorem radial_add (t : ℝ) : radial t = cosh t + leadRate * sinh t := by
  rw [radial,leadRate,sinh_add,add_div]
  field_simp [launch.ne']
  ring

theorem speed_add (t : ℝ) : speed t = leadRate * cosh t + sinh t := by
  rw [speed,leadRate,cosh_add,add_div]
  field_simp [launch.ne']

variable {L : ℝ}

private theorem sign_pm (h : L ≠ 0) : |L|/L = 1 ∨ |L|/L = -1 := by
  rcases lt_or_gt_of_ne h with i | i
  · right; rw [abs_of_neg i, neg_div, div_self h]
  · left; rw [abs_of_pos i, div_self h]

theorem orient_abs (h : L ≠ 0) (t : ℝ) : |orient L t| = |t| := by
  rcases sign_pm h with i|i <;> simp [orient,i]

theorem osc_u (h : L ≠ 0) (a t : ℝ) :
    osc ![0,a] 0 t = ![0, a * cos (orient L t)] := by
  rcases sign_pm h with i|i <;> simp [osc, orient, i]

theorem kick_u (h : L ≠ 0) (a t : ℝ) :
    osc 0 (kick ![0,a]) t = ![0, (|L|/L) * (-a * sin (orient L t))] := by
  rcases sign_pm h with i|i <;> simp [osc, kick, orient, i]

theorem osc_v (h : L ≠ 0) (b t : ℝ) :
    osc ![b,0] ![(|L|/L)*leadRate*b,0] t = ![b * radial (orient L t), 0] := by
  rcases sign_pm h with i|i <;> simp [osc, radial_add, orient, i] <;> ring

theorem kick_v (h : L ≠ 0) (b t : ℝ) :
    osc ![(|L|/L)*leadRate*b,0] (kick ![b,0]) t =
      ![(|L|/L) * b * speed (orient L t),0] := by
  rcases sign_pm h with i|i <;> simp [osc, kick, speed_add, orient, i] <;> ring

def positions (a b t : ℝ) :=
  cols ![0, a*cos t] ![b*radial t,0]

def velocities (a b L t : ℝ) :=
  cols ![0, (|L|/L) * (-a * sin t)] ![(|L|/L) * b * speed t, 0]

private theorem idx (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

theorem gram {a b R t : ℝ} (ha : a^2 = 1) (hb : b^2 = R) :
    (9 : ℝ) • mix (positions a b t) 1 = pair R t := by
  rw [mix,mul_one]
  ext i j
  rcases idx i with rfl|rfl <;> rcases idx j with rfl|rfl <;>
    simp only [positions,cols,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.smul_apply,smul_eq_mul,pair, Matrix.transpose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply,zero_mul,mul_zero,zero_add,add_zero]
  · linear_combination 9*cos t ^ 2 * ha
  · linear_combination 9*radial t ^ 2 * hb

theorem gram_rate {a b R t : ℝ} (h : L ≠ 0) (ha : a^2 = 1) (hb : b^2 = R) :
    (18 * L) • ((positions a b t)ᵀ * velocities a b L t) = rate L R t := by
  have k : L * (|L|/L) = |L| := mul_div_cancel₀ _ h
  ext i j
  rcases idx i with rfl|rfl <;> rcases idx j with rfl|rfl <;>
    simp only [positions,cols,velocities,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.smul_apply,smul_eq_mul,rate, Matrix.transpose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply,zero_mul,mul_zero,zero_add,add_zero]
  · linear_combination -18 * cos t * sin t * (a^2 * k + |L| * ha)
  · linear_combination 18 * radial t * speed t * (b^2 * k + |L| * hb)

/-- Angular clock positive throughout the arc (including
as far back as the chosen radial zero). -/
theorem angular_pos {t : ℝ} (h : |t| ≤ 1.25) : 0 < cos t :=
  cos_pos_of_mem_Ioo (abs_lt.mp (h.trans_lt (by linarith [pi_gt_three])))

theorem radial_pos {t : ℝ} (h : |t| < 1.25) : 0 < radial t :=
  div_pos (sinh_pos_iff.mpr (neg_lt_iff_pos_add.mp (abs_lt.mp h).1)) launch

/-- Definite torque. It helps to look back slightly before the two clocks are used:
the mixed Wronskian is already positive there, and only increases thereafter. -/
theorem torque_pos {t : ℝ} (h : |t| < 1.25) :
    0 < cos t * speed t + sin t * radial t := by
  let f (x : ℝ) := cos x * cosh (x+1.25) + sin x * sinh (x+1.25)
  have d (x : ℝ) : HasDerivAt f (2 * cos x * sinh (x+1.25)) x := by
    have a := (hasDerivAt_id' x).add_const 1.25
    refine (((hasDerivAt_cos x).mul a.cosh).add ((hasDerivAt_sin x).mul a.sinh)).congr_deriv ?_
    ring
  have mono : MonotoneOn f (Set.Icc (-1.25) 1.25) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun x => 2 * cos x * sinh (x+1.25))
      (convex_Icc ..) (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).hasDerivWithinAt) ?_
    intro x hx
    have i := interior_subset hx
    exact mul_nonneg (mul_nonneg (by norm_num) (angular_pos (abs_le.mpr i)).le)
      (sinh_nonneg_iff.mpr (by linarith [i.1]))
  have j : 0 < f (-1.25) := by
    dsimp only [f]
    rw [neg_add_cancel,cosh_zero,sinh_zero,mul_zero,add_zero,mul_one]
    exact angular_pos (by norm_num)
  rw [speed,radial,←mul_div_assoc,←mul_div_assoc,←add_div]
  exact div_pos (j.trans_le (mono ⟨le_rfl, by norm_num⟩ (abs_le.mp h.le) (abs_le.mp h.le).1))
    launch

end Clocks

/-! ## Calibration

For a diagonal Gram matrix we'll read the shear in columns U+V, V,
i.e. the squared length of V as fraction of total squared length.
-/

def splice {A : Type} [Zero A] [One A] : Mat2 A := !![1,0;1,1]

theorem det_splice {A : Type} [Field A] : (splice : Mat2 A).det = 1 := by
  simp [splice, Matrix.det_fin_two]

theorem splice_diag (x y : ℝ) :
    mix splice !![x,0;0,y] = !![x+y,y;y,y] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mix, splice, Matrix.mul_apply,Fin.sum_univ_two]

/-- Conditions in the real limit. Strict inequalities give strict margins. -/
structure Rings (X Y : Mat2 ℝ) : Prop where
  det : 0 < X.det
  diag : 0 < X 0 0
  pair_diag : 0 < (mix splice X) 0 0
  tilt : |Chirp.shear (mix splice X)| < 1
  rate : 0 < Chirp.numerator (mix splice X) (mix splice Y)

theorem Rings.diagonal {x y v w : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : 0 < x*w - y*v) :
    Rings !![x,0;0,y] !![v,0;0,w] where
  det := by simpa [Matrix.det_fin_two] using mul_pos hx hy
  diag := hx
  pair_diag := by rw [splice_diag]; exact add_pos hx hy
  tilt := by
    rw [splice_diag]
    change |y/(x+y)| < 1
    rw [abs_of_pos (by positivity)]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  rate := by
    rw [splice_diag, splice_diag]
    change 0 < (x+y)*w-y*(v+w)
    exact h.trans_eq (by ring)

section Conclusion
open Real Launcher.Clocks

theorem Clocks.rings {L R t : ℝ} (h : L ≠ 0) (hr : 0 < R) (ht : |t| < 1.25) :
    Rings (pair R t) (rate L R t) := by
  have x := angular_pos ht.le
  have y := radial_pos ht
  refine .diagonal (by positivity) (by positivity) ?_
  have z := mul_pos (show 0 < 9*18* |L| *R*cos t*radial t from by positivity)
    (torque_pos ht)
  exact z.trans_eq (by ring)

/-! ## Conclusion for the actual leaf Gram matrix -/

variable [Overcast] {o : Table} {l t : HK} {L R T : ℝ}

section
variable [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]

theorem Trial.read (s : Trial o l L R) (d : Sample o l t) (ht : t ➝ᶜ T) :
    (o.G (t/l) ➝ᶜᵐ Clocks.pair R (orient L T)) ∧
    (difZ o.G (t/l) 1 ➝ᶜᵐ Clocks.rate L R (orient L T)) := by
  obtain ⟨a,hx,ha,hv⟩ := s.initial_u
  obtain ⟨b,hy,hb⟩ := s.initial_v
  have hw := s.rate_v hy hb
  obtain ⟨e,he,p⟩ := d.beat
  have u : Fell (Round.follows t e o.xu) := p.mono fun p => p.u
  have v : Fell (Round.follows t e o.xv) := p.mono fun p => p.v
  have xu := (lim_position hx hv ht he u).change (osc_u s.ne ..)
  have xv := (lim_position hy hw ht he v).change (osc_v s.ne ..)
  have vu := (lim_rate hx hv ht he u (p.mono fun p => p.facts.u.hol_x)).change (kick_u s.ne ..)
  have vv := (lim_rate hy hw ht he v (p.mono fun p => p.facts.v.hol_x)).change (kick_v s.ne ..)
  have X : o.leaf t ➝ᶜᵐ positions a b (orient L T) :=
    lim_cols xu xv
  have Y : o.momenta t ➝ᶜᵐ velocities a b L (orient L T) :=
    lim_cols (d.cov xu vu) (d.cov xv vv)
  constructor
  · have g := ((X.transpose.mul d.A).mul X).const_mul (show 9 ➝ᶜ 9 by rlim [])
    exact (g.change (Clocks.gram ha hb)).congr (p.mono fun p => by
      change (9 : K) • mix (o.leaf t) (o.A t) = _
      rw [p.gram,smul_smul]
      norm_num)
  · have g := (X.transpose.mul Y).const_mul (show 18*l ➝ᶜ 18*L by rlim [s.clock])
    exact (g.change (gram_rate s.ne ha hb)).congr
      ((p.and (s.clock.fell_ne_zero s.ne)).mono fun ⟨p,h⟩ => by
        change (18*l) • ((o.leaf t)ᵀ * o.momenta t) = _
        rw [p.dif, smul_smul, show 18*l*(1/18/l) = 1 by field_simp, one_smul])

end

end Conclusion

/-! ## Quantitative margins -/

section Margin
variable [Zoom]

/-- Standard real margin `p` is enough here. -/
structure Ringing (p : K) (x : Shaft) (s : K) : Prop where
  det : (x.G s).det ∈ Set.Icc p p⁻¹
  diag : x.G s 0 0 ∈ Set.Icc p p⁻¹
  target : x.F splice s 0 0 ∈ Set.Icc p p⁻¹
  tilt : |x.tilt splice 1 s| < 1
  rate : x.rate splice 1 s ∈ Set.Icc p p⁻¹
  g : size (x.G s) ≤ p⁻¹
  dif : size (difZ x.G s 1) ≤ p⁻¹

end Margin

section

variable [Overcast] {p : HK}

private theorem margin {x : HK} {c : ℝ} (hp : Fell (0 < p)) (small : p ≺ᶜ 1)
    (hx : x ➝ᶜ c) (h : 0 < c) :
    Fell (x ∈ Set.Icc p p⁻¹) := by
  change Fell (p ≤ x ∧ x ≤ p⁻¹)
  rgrow [hp,small,hx,h]

private theorem margin_upper {x : HK} (hp : Fell (0 < p)) (small : p ≺ᶜ 1)
    (hx : x ≲ᶜ 1) :
    Fell (x ≤ p⁻¹) := by
  rgrow [hp,small,hx]

variable [GenericAPI.SizeTheory]

private theorem Rings.ringing {x : [Drop] → Shaft} {s : HK} {X Y : Mat2 ℝ}
    (r : Rings X Y)
    (h : x.G s ➝ᶜᵐ X) (k : difZ x.G s 1 ➝ᶜᵐ Y)
    (hp : Fell (0 < p)) (small : p ≺ᶜ 1) :
    Fell (Ringing p x s) := by
  have l : splice ➝ᶜᵐ splice := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact .one
    · exact .zero
    · exact .one
    · exact .one
  have m : x.F splice s ➝ᶜᵐ mix splice X := (l.transpose.mul h).mul l
  have n : mix splice (difZ x.G s 1) ➝ᶜᵐ mix splice Y := (l.transpose.mul k).mul l
  have v : x.rate splice 1 s ➝ᶜ
      1 * Chirp.numerator (mix splice X) (mix splice Y) / mix splice X 0 0 ^ 2 :=
    (CLim.one.mul (((m 0 0).mul (n 0 1)).sub ((m 0 1).mul (n 0 0)))).div
      ((m 0 0).pow _) (pow_ne_zero _ r.pair_diag.ne')
  have g : x.tilt splice 1 s ➝ᶜ Chirp.shear (mix splice X) :=
    (CLim.one.mul ((m 0 1).div (m 0 0) r.pair_diag.ne')).change (one_mul _)
  filter_upwards [
    margin hp small h.det r.det,
    margin hp small (h 0 0) r.diag,
    margin hp small (m 0 0) r.pair_diag,
    g.abs.fell_lt .one r.tilt,
    margin hp small v (div_pos (mul_pos one_pos r.rate) (pow_pos r.pair_diag _)),
    margin_upper hp small h.bound, margin_upper hp small k.bound]
  exact fun _ => Ringing.mk

theorem Trial.ringing [ArcTheory] [ElemTheory] {o : Table} {l t : HK} {L R : ℝ}
    (s : Trial o l L R) (d : Sample o l t)
    (ht : Fell (|t| ≤ 1.2))
    (hp : Fell (0 < p)) (small : p ≺ᶜ 1) :
    Fell (Ringing p o.toShaft (t/l)) := by
  obtain ⟨T,hT⟩ := (show t ≲ᶜ 1 by rgrow [ht]).limit
  have k : |Clocks.orient L T| < 1.25 := by
    rw [Clocks.orient_abs s.ne]
    rlim [hT,ht]
    exact fun h => h.trans_lt (by norm_num)
  obtain ⟨g,m⟩ := s.read d hT
  exact (Clocks.rings s.ne s.pos k).ringing g m hp small

end

/-! ## Cashing out in lens variables -/

open Set DSL Lens
variable [Zoom]

/-- Conditions at every time through the endpoint. Det bound on the chart
is supplied by wall geometry (independently of the chirp). -/
structure Secure (p : K) (x : Shaft) (s : K) : Prop where
  pos : 0 < p
  tiny : p ≤ 1 / 10^8
  price : ExactPrice 0 p
  lo : x.lo = 1
  j : |x.d.j x.ℓ 0| = p
  ready {t} : t ∈ uIcc 0 s → ∃ h w, x.Ready h w t
  metric : -(x.g s).det ∈ Icc p p⁻¹
  jac {t} : t ∈ uIcc 0 s → |(x.jac t).det| ∈ Icc (p^5) (p^5)⁻¹
  rings {t} : t ∈ uIcc 0 s → Ringing p x t

namespace Secure
variable {x : Shaft} {p s : K}

private theorem boxPrice {a b : K} (ha : 0 < a) (wa : ExactPrice 0 a)
    (k : |b| ∈ Icc a a⁻¹) : ExactPrice 0 b :=
  ⟨(show Price 0 a⁻¹ by zprice [wa]).of_abs_le (by simpa [abs_of_pos ha] using k.2),
    wa.low.of_abs_le (by simpa [abs_of_pos ha] using k.1)⟩

variable (h : Secure p x s)
include h

private theorem box {b : K} (k : b ∈ Icc p p⁻¹) : ExactPrice 0 b :=
  boxPrice h.pos h.price (by rw [abs_of_pos (h.pos.trans_le k.1)]; exact k)

theorem jac_price {t} (ht : t ∈ uIcc 0 s) : ExactPrice 0 (x.jac t).det :=
  boxPrice (pow_pos h.pos _) (by zprice [h.price]) (h.jac ht)

theorem j_price : ExactPrice 0 (x.d.j x.ℓ 0) := by zprice [h.j,h.price]

theorem finish : Ringing p x s := h.rings right_mem_uIcc

private theorem diag_price : ExactPrice 0 (x.G s 0 0) :=
  h.box h.finish.diag

private theorem det_price : ExactPrice 0 (x.G s).det :=
  h.box h.finish.det

theorem rate_price : ExactPrice 0 (x.rate splice 1 s) :=
  h.box h.finish.rate

omit h in
private theorem f_det : (x.F splice s).det = (x.G s).det := by
  simp only [Shaft.F,mix,Matrix.det_mul,Matrix.det_transpose,det_splice,mul_one,one_mul]

theorem charge_price : ExactPrice 0 (x.charge splice 1 s) := by
  rw [Shaft.charge,f_det]
  zprice [h.det_price, h.box h.finish.target]

section
variable [GenericAPI.SizeTheory]

private theorem matPrice {M : Mat2 K} (k : size M ≤ p⁻¹) : Price 0 M :=
  Cart.price_size.mp ((show Price 0 p⁻¹ by zprice [h.price]).of_abs_le (by
    rw [abs_of_nonneg (Cart.size_nonneg M)]
    exact k.trans (le_abs_self _)))

theorem gram_price : Price 0 (x.G s) :=
  h.matPrice h.finish.g

theorem gram_rate_price : Price 0 (difZ x.G s 1) :=
  h.matPrice h.finish.dif

theorem gram_inv_price : Price 0 (x.G s)⁻¹ := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.adjugate_fin_two]
  zprice [h.det_price,h.gram_price]

end

variable [ShaftAPI]

private theorem volume_ratio {t} (ht : t ∈ uIcc 0 s) :
    (x.G t).det = (x.C t).det * x.b t ^ 2 := by
  obtain ⟨_,_,r⟩ := h.ready ht
  rw [(r.law (h.jac_price ht).ne_zero).gram,
    Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  have d : (x.change t).det = x.b t := by simp [Shaft.change,Matrix.det_fin_two]
  rw [d]; ring

theorem positive [IntegrationTheory] : 0 < x.b s := by
  by_contra! hn
  obtain ⟨_,_,r⟩ := h.ready right_mem_uIcc
  have lift : LiftsOn x.b (uIcc 0 s) :=
    (r.solves fun _ ht => (h.jac_price ht).ne_zero).lifts.apply 1
  have k : 0 ∈ uIcc (x.b 0) (x.b s) := by
    rw [r.initial.b_zero]
    exact mem_uIcc_of_ge hn zero_le_one
  obtain ⟨t,ht,hz⟩ := intermediate_valueZ lift k
  have d := h.volume_ratio ht
  rw [hz] at d
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at d
  exact (h.pos.trans_le (h.rings ht).det.1).ne' d

variable [LensTheory]

omit [ShaftAPI] in
private theorem central_det : (x.C s).det ∈ Icc (p^13) (p^13)⁻¹ := by
  obtain ⟨_,_,r⟩ := h.ready right_mem_uIcc
  have d := r.volume.det
  rw [h.lo,Matrix.det_one,one_pow,mul_one] at d
  obtain ⟨m,n⟩ := h.metric
  obtain ⟨a,b⟩ := h.jac right_mem_uIcc
  change _ ≤ _ ∧ _ ≤ _
  kgrow [h.j,m,n,a,b,d,h.pos,h.tiny]

variable [IntegrationTheory]

theorem ratio : x.b s ∈ Icc (p^7) (p^7)⁻¹ := by
  obtain ⟨m,n⟩ := h.central_det
  obtain ⟨a,b⟩ := h.finish.det
  change _ ≤ _ ∧ _ ≤ _
  kgrow [m,n,a,b,h.volume_ratio right_mem_uIcc,h.positive,h.pos]

theorem ratio_price : ExactPrice 0 (x.b s) :=
  boxPrice (pow_pos h.pos 7) (by zprice [h.price])
    (by rw [abs_of_pos h.positive]; exact h.ratio)

omit h [ShaftAPI] [IntegrationTheory] [LensTheory] in
private theorem first (x : Shaft) (s : K) : x.C s 0 0 = x.G s 0 0 :=
  have a : x.C s 0 0 = Geod.bil (x.g s) (x.U s).1 (x.U s).1 := rfl
  have b : x.G s 0 0 = Geod.bil (x.g s) (x.U s).1 (x.U s).1 := rfl
  a.trans b.symm

omit [ShaftAPI] [IntegrationTheory] in
theorem square {v : ℝ} (hv : ExactPrice v x.tv) :
    0 < Geod.bil (x.g s)⁻¹ (x.grad s) (x.grad s) ∧
    ExactPrice (2*v) (Geod.bil (x.g s)⁻¹ (x.grad s) (x.grad s)) := by
  obtain ⟨_,_,r⟩ := h.ready right_mem_uIcc
  have k := h.central_det
  have pos := (pow_pos h.pos _).trans_le k.1
  have cheap : ExactPrice 0 (x.C s).det :=
    boxPrice (pow_pos h.pos 13) (by zprice [h.price]) (by rw [abs_of_pos pos]; exact k)
  rw [r.volume.norm (h.jac_price right_mem_uIcc).ne_zero, first]
  exact ⟨div_pos (mul_pos (sq_pos_of_ne_zero hv.ne_zero) (h.pos.trans_le h.finish.diag.1)) pos,
    by zprice [hv,cheap,h.diag_price]⟩

omit h [ShaftAPI] [LensTheory] [IntegrationTheory] in
private theorem dual_pos {M : Mat2 K} (hs : M.IsSymm)
    (hd : 0 < M.det) (ha : 0 < M 0 0) (y : Vec2 K) :
    (y 0)^2 / M 0 0 ≤ y ⬝ᵥ (M⁻¹ *ᵥ y) := by
  suffices e : y ⬝ᵥ (M⁻¹ *ᵥ y) =
      (y 0)^2 / M 0 0 + (M 0 0*y 1 - M 0 1*y 0)^2 / (M 0 0 * M.det) by
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  rw [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.adjugate_fin_two,Matrix.smul_mulVec,dotProduct_smul,
    smul_eq_mul]
  field_simp
  rw [Matrix.det_fin_two,hs.apply 0 1]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

variable [GenericAPI.SizeTheory]

theorem mismatch (hs : (x.G s).IsSymm)
    (hg : ExactPrice 0 (x.twist / x.tv)) (hk : Price 0 (x.kappa / x.tv)) :
    0 < Geod.bil (x.g s) (x.M s) (x.M s) ∧ ExactPrice 0 (Geod.bil (x.g s) (x.M s) (x.M s)) := by
  change ExactPrice 0 (x.gap 0) at hg
  have vg : Price 0 x.gap := by
    change ExactPrice 0 (x.twist / x.tv) at hg
    unfold Shaft.gap
    zprice [hg,hk]
  have d := h.pos.trans_le h.finish.diag.1
  have a := dual_pos hs (h.pos.trans_le h.finish.det.1) d x.gap
  have b := (div_pos (sq_pos_of_ne_zero hg.ne_zero) d).trans_le a
  have k : ExactPrice 0 (x.gap ⬝ᵥ ((x.G s)⁻¹ *ᵥ x.gap)) := by
    have t : ExactPrice 0 ((x.gap 0)^2 / x.G s 0 0) := by zprice [hg,h.diag_price]
    refine ⟨by zprice [vg,h.gram_inv_price],t.low.of_abs_le ?_⟩
    rw [abs_of_pos (div_pos (sq_pos_of_ne_zero hg.ne_zero) d),abs_of_pos b]
    exact a
  obtain ⟨_,_,r⟩ := h.ready right_mem_uIcc
  rw [r.separation (h.jac_price right_mem_uIcc).ne_zero h.positive.ne']
  exact ⟨mul_pos (pow_pos h.positive _) b, by zprice [k,h.ratio_price]⟩

end Secure

/-- Margins as needed by the layer inputs. The rate has a lower bound
that can be standard (used on turns). -/
structure Stamped (p : K) (o : Shot K) (a : Coord K) : Prop where
  center {b : ℝ} {r : Stave.Gear} : 0 ≤ b → 0 ≤ r.η → 0 ≤ r.cost → o.Center b r a
  core : ExactPrice 0 (o.core a).det
  opt : ExactPrice 0 (o.opt 0 a 0)
  ratio : ExactPrice 0 (o.ratio a)
  rate : ExactPrice 0 (o.rate a)
  low : p ≤ o.rate a
  charge : ExactPrice 0 (o.charge a)
  screen : Price 0 (o.screen 0 a)
  inverse : Price 0 (o.screen 0 a)⁻¹
  dif : Price 0 (difZ (o.screen 0) a (0,1))
  separation : ExactPrice 0 (o.separation a)

def maskQ {A : Type} [Field A] : Mat2 A := Chirp.q splice 1

def maskP {A : Type} [Field A] : Mat2 A := Chirp.p splice 1 1

theorem mask_prices : Price 0 (maskQ : Mat2 K) ∧ Price 0 (maskP : Mat2 K) := by
  have d : Price 0 (splice : Mat2 K)⁻¹ := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv',det_splice,Matrix.adjugate_fin_two]
    change Price 0 ((1:K)⁻¹ • !![(1:K),-0;-1,1])
    zprice []
  unfold maskQ maskP Chirp.q Chirp.p mix
  zprice [d]

namespace Secure
variable {x : Shaft} {p s : K} {o : Shot K}

variable [GenericAPI.SizeTheory] [ShaftAPI] [LensTheory] [IntegrationTheory]

theorem stamped {h : ℝ} (u : Secure p x s) (tk : Token h o x.d x.f (x.ℓ,s))
    (q : o.q x.ℓ = maskQ) (k : o.p x.ℓ = maskP) (pt : o.port = p^8)
    (hg : ExactPrice 0 (x.twist / x.tv)) (hk : Price 0 (x.kappa / x.tv)) :
    Stamped p o (x.ℓ,s) := by
  obtain ⟨_,_,ready⟩ := u.ready right_mem_uIcc
  have mk : x.Marked h o s := ⟨tk,ready.basis⟩
  have set : x.Setup splice 1 1 o s :=
    { q := by rw [q,u.lo,one_mul]; rfl
      p := by rw [k,u.lo,one_mul]; rfl
      pos := one_pos
      det := by rw [f_det]; exact u.pos.trans_le u.finish.det.1
      diag := u.pos.trans_le u.finish.target.1 }
  have g : x.gamma s = x.G s := by simp [Shaft.gamma,u.lo,mix]
  have gram := mk.gram
  have screen : o.screen 0 (x.ℓ,s) = x.G s := gram.gamma.trans g
  have form := mk.formulas set
  have facts := tk.facts
  refine
    { center := ?_
      core := by rw [facts.core]; exact u.jac_price right_mem_uIcc
      opt := by rw [facts.opt]; exact u.j_price
      ratio := by rw [facts.ratio (u.jac_price right_mem_uIcc).ne_zero]; exact u.ratio_price
      rate := by rw [form.rate]; exact u.rate_price
      low := by rw [form.rate]; exact u.finish.rate.1
      charge := by rw [form.charge]; exact u.charge_price
      screen := by rw [screen]; exact u.gram_price
      inverse := by rw [screen]; exact u.gram_inv_price
      dif := by
        rw [gram.rate,u.lo]
        simpa only [inv_one,mix,Matrix.transpose_one,one_mul,mul_one] using u.gram_rate_price
      separation := by
        rw [Shot.separation, facts.mismatch, tk.g, (mem_nhdsZ.mp tk.pos).mem]
        change ExactPrice 0 (Geod.bil (x.g s) (x.M s) (x.M s) / 2)
        zprice [(u.mismatch gram.symm hg hk).2] }
  intro b r hb heta cost
  refine mk.center (H:=splice) (Q:=1) (P:=1) ?_
  have gain : ExactPrice 0 (x.gain splice 1 1 s) := by
    unfold Shaft.gain
    zprice [u.rate_price,u.charge_price]
  have m : -min r.η b ≤ 0 := neg_nonpos.mpr (le_min heta hb)
  exact
    { toSetup := set
      core_low := (u.jac_price right_mem_uIcc).low.mono hb
      opt_low := u.j_price.low.mono hb
      ratio_lower := by kgrow [u.ratio.1,pt,u.pos,u.tiny]
      ratio_upper := by kgrow [u.ratio.2,pt,u.pos,u.tiny]
      screen := by rw [g]; exact u.gram_price.mono m
      screen_inv := by rw [g]; exact u.gram_inv_price.mono m
      price_q := by rw [q]; exact mask_prices.1.mono (neg_nonpos.mpr hb)
      price_p := by rw [k]; exact mask_prices.2.mono (neg_nonpos.mpr hb)
      charge_low := u.charge_price.low.mono hb
      tilt := abs_le.mp u.finish.tilt.le
      rate_pos := u.pos.trans_le u.finish.rate.1
      rate_low := u.rate_price.low.mono hb
      gain := gain.price
      gain_low := gain.low.mono cost }

end Secure

end Ext.Relay.Wall.Launcher

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.LauncherCinch

/-!
# The skew wall launch

Here are the actual launch and fringe formulas, and their pointwise
algebra. As in ADS rgeo:

* launch using parameters ϕ, a, T (turn longitude, closest colatitude,
  helical time); T is also a good tile coordinate;
* hold the radial launch velocity, solve for the heading in the angular
  plane, and adjust frequency. Do this directly in the nominated metric.
  This attaches exactly the restricted covector
  `C dϕ + χ dT`, with C constant and with χ varying significantly
  across the aperture;
* tune a strip second derivative to impose expansion on the second
  Jacobi field in a suitable pair. Use also the bias so that oscillators
  for this pair will give ours in the actual launch labels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ops DSL Geod
open scoped Matrix
local notation "bil" => Geod.bil

/-! ## Heading, normalization, twist in tetrad coordinates -/

/-- The axes, in order, are date, radial, transverse, forward.
Here `y` and `z` are the ϕ and a columns at launch in those axes.
`m` is the metric in that frame. -/
structure Crank (A : Type) where
  y : Pt A
  z : Pt A
  /-- Trial radial velocity. -/
  v : A
  m : Mat4 A
  C : A

namespace Crank
section
variable {A : Type} [Field A] [Ops A] (b : Crank A)

def T : Pt A := ![1,0,0,0]

def S : Pt A := ![0,0,1,0]

def F : Pt A := ![0,0,0,1]

def aim : Pt A := ![1,b.v,0,1]

def pivot := bil b.m S b.z

def clear (w : Pt A) : Pt A :=
  w - (bil b.m w b.z / b.pivot) • S

def i := b.clear b.aim
def j := b.clear F

def ii := bil b.m b.i b.i
def ij := bil b.m b.i b.j
def jj := bil b.m b.j b.j

def disc := b.ij^2 - b.ii*b.jj

def top := b.ij + sqrt b.disc

/-- Heading, having retained date 1 and radial v. -/
def N := b.i - (b.ii / b.top) • b.j

def bottom := -bil b.m b.N b.y

def gain := b.C / b.bottom

def L := b.gain • b.N

def χ := -bil b.m b.L T

def push (w : Vec A) : Pt A :=
  w 0 • b.y + w 1 • b.z + w 2 • T

/-- A label vector (dT = 1), for calibrating. -/
def al := -(b.χ/b.C)
def square := bil b.m b.z b.z
def offset := -(bil b.m b.z (b.al • b.y + T) / b.square)
def step : Vec A := ![b.al,b.offset,1]

/-- Launch screen vector for calibration (to be further rescaled). -/
def spoke := b.push b.step

end
end Crank

/-! ## Launch formulas -/

/-- Derivatives used in the formulas. -/
structure Dials (A : Type) where
  start : (A → A) → A → A
  grad : Background A → Pt A → Pt A → Mat4 A
  vector : (Vec A → Pt A) → Vec A → Vec A → Pt A
  freq : (Vec A → A) → Vec A → Vec A → A

def Dials.zoom [Zoom] : Dials K where
  start f x := difZ f x 1
  grad := difZ
  vector := difZ
  freq := difZ

def Dials.raw (τ : ℝ) : Dials ℝ where
  start f x := Render.difZ τ f x 1
  grad := Render.difZ τ
  vector := Render.difZ τ
  freq := Render.difZ τ

structure Mold (A : Type) where
  r : Rig A
  g : Background A
  d : Dials A

/-- Matrix of columns. -/
def tetrad {A} (a b c d : Pt A) : Mat4 A :=
  Matrix.of fun i => ![a i,b i,c i,d i]

namespace Mold
section
variable {A : Type} [Field A] [Ops A] (f : Mold A)

def β : A := if f.r.south then -1 else 1
def C : A := f.r.copy.sign * f.r.p
def skew : A := f.r.copy.sign * f.r.ℓ

/- `x` is (ϕ,a,T). -/

def aperture (x : Vec A) : Vec A :=
  ![x 0, x 1, sqrt 27 * (x 2 - f.skew*x 0)]

def hoisted (x : Vec A) : Param A :=
  (f.aperture x, f.r.start (x 1))

def q (x : Vec A) : Pt A :=
  flip f.r.south (predict f.r.p f.r.s f.r.copy (f.hoisted x))

def radius (x : Vec A) :=
  3 + f.r.s * radial f.r.p f.r.copy (x 1) (f.r.start (x 1))

def axes (x : Vec A) : Mat4 A :=
  let t := f.r.start (x 1)
  let pos := unit f.r.copy (x 0) (x 1) t
  let fw := unitDot f.r.copy (x 0) (x 1) t
  let w := fun u a => flip f.r.south (Matrix.vecCons u a)
  tetrad (w (sqrt 27) 0) (w 0 pos)
    (w 0 (f.radius x • south (x 0) (x 1))) (w 0 (f.radius x • fw))

/-- Velocity of scaled radial coordinate. -/
def v (a : A) := radialDot f.r.p f.r.copy a (f.r.start a)

def h (a : A) := f.d.start f.r.start a

def radialSlope (a : A) :=
  slope f.r.p f.r.copy a (f.r.start a) + f.v a * f.h a

def y (a : A) : Pt A :=
  ![-f.skew, 0, f.r.copy.sign * sin (f.r.start a) * cos a, -(f.r.copy.sign * sin a)]

def z (a : A) : Pt A :=
  ![f.h a, f.r.s * f.radialSlope a, cos (f.r.start a), f.h a]

def crank (x : Vec A) : Crank A where
  y := f.y (x 1)
  z := f.z (x 1)
  v := f.r.s * f.v (x 1)
  m := (f.axes x)ᵀ * f.g (f.q x) * f.axes x
  C := f.C

def forward (x : Vec A) := f.axes x *ᵥ (f.crank x).N

def lead (x : Vec A) := f.axes x *ᵥ (f.crank x).L

def χ (x : Vec A) := (f.crank x).χ

def column (x : Vec A) := f.axes x *ᵥ (f.crank x).spoke

def desired (x : Vec A) :=
  (f.crank x).gain * (ch 1.25 / sh 1.25)

/-- Half rate of central square length for the second vector,
before scaling. Then remove target expansion. -/
def excess (x : Vec A) :=
  let g := f.g (f.q x)
  let g' := f.d.grad f.g (f.q x) (f.lead x)
  let B := f.d.vector f.lead x (f.crank x).step
  let Q := f.column x
  (bil g' Q Q + bil g B Q + bil g Q B) / 2 -
    f.desired x * bil g Q Q

def focus (x : Vec A) :=
  (f.excess x - f.d.freq f.χ x (f.crank x).step) / f.r.k^2

/-! ## Launch labels: scaling, saturation and resulting guide and fringe -/

/-- Third coordinate is spin scale times T. -/
def scale (x : Vec A) : Vec A := ![x 0,x 1,f.r.s*x 2]

def unscale (l : Vec A) : Vec A := ![l 0,l 1,l 2/f.r.s]

def clamp (a : A) : A :=
  0.6*f.r.p +
  (rise (200*(a/f.r.p-0.04))*rise (200*(1.16-a/f.r.p))) * (a-0.6*f.r.p)

def atLabel (l : Vec A) : Vec A :=
  ![l 0, f.clamp (l 1), l 2/f.r.s]

def restricted (x : Vec A) : Vec A := ![f.C,0,f.χ x / f.r.s]

def guide : Guide A where
  g := f.g
  q := f.q ∘ f.atLabel
  lead := f.lead ∘ f.atLabel
  j := f.restricted ∘ f.atLabel

def fringe : Fringe A where
  tile := f.r.tile
  base l := f.C * l 0
  tilt l := f.χ (f.atLabel l) / f.r.k
  focus := f.focus ∘ f.atLabel
  bias l := ![0,(f.crank (f.atLabel l)).offset / f.r.k,0]

end
end Mold

/-! ## Pointwise algebra -/
section
variable [Zoom]

theorem tetrad_apply (a b c d x : Pt K) :
    tetrad a b c d *ᵥ x = x 0 • a + x 1 • b + x 2 • c + x 3 • d := by
  funext i; simp [Matrix.mulVec,tetrad,dotProduct, Fin.sum_univ_four, mul_comm]

section
variable {g : Mat4 K} {x y z : Pt K} {k : K}

theorem bil_symm (h : g.IsSymm) (x y) : bil g x y = bil g y x := by
  rw [Geod.bil, Matrix.dotProduct_mulVec,dotProduct_comm,←Matrix.mulVec_transpose,h]
  rfl

theorem bil_change (g m : Mat4 K) (x y) :
    bil g (m *ᵥ x) (m *ᵥ y) = bil (mᵀ * g * m) x y := by
  symm
  rw [Geod.bil,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  rfl

theorem bil_add : bil g (x+y) z = bil g x z + bil g y z := add_dotProduct ..
theorem bil_sub : bil g (x-y) z = bil g x z - bil g y z := sub_dotProduct ..
theorem bil_smul : bil g (k • x) z = k * bil g x z := smul_dotProduct ..

theorem bil_add' : bil g z (x+y) = bil g z x + bil g z y := by
  rw [Geod.bil,Matrix.mulVec_add]; exact dotProduct_add ..

theorem bil_sub' : bil g z (x-y) = bil g z x - bil g z y := by
  rw [Geod.bil,Matrix.mulVec_sub]; exact dotProduct_sub ..

theorem bil_smul' : bil g z (k • x) = k * bil g z x := by
  rw [Geod.bil,Matrix.mulVec_smul]; exact dotProduct_smul ..

end

namespace Crank
variable (b : Crank K)

theorem N_time : b.N 0 = 1 := by simp [N,i,j,aim,clear,S,F]
theorem N_rad : b.N 1 = b.v := by simp [N,i,j,aim,clear,S,F]

structure Good : Prop where
  symm : b.m.IsSymm
  base : b.pivot ≠ 0
  gap : 0 < b.disc
  top : b.top ≠ 0
  bottom : b.bottom ≠ 0
  charge : b.C ≠ 0
  square : b.square ≠ 0

namespace Good

variable {b} (h : b.Good)
include h

theorem null : bil b.m b.N b.N = 0 := by
  have ht := h.top
  rw [N,bil_sub,bil_smul,bil_sub',bil_sub',bil_smul',bil_smul',bil_symm h.symm b.j b.i,
    ←ii,←ij,←jj]
  have g : b.top^2 - 2*b.ij*b.top + b.ii*b.jj = 0 := by
    have d : (sqrt b.disc)^2 = b.ij^2 - b.ii*b.jj := K.sq_sqrt h.gap.le
    rw [Crank.top]
    linear_combination d
  field_simp
  linear_combination b.ii*g

theorem bz : bil b.m b.N b.z = 0 := by
  have c w : bil b.m (b.clear w) b.z = 0 := by
    rw [Crank.clear,bil_sub,bil_smul,←pivot,div_mul_cancel₀ _ h.base,sub_self]
  rw [N,bil_sub,bil_smul,i,j,c,c,mul_zero,sub_self]

theorem pair (w : Vec K) :
    -bil b.m b.L (b.push w) = b.C * w 0 + b.χ * w 2 := by
  have k : -bil b.m b.L b.y = b.C := by
    rw [L,bil_smul,←mul_neg,←Crank.bottom,gain,div_mul_cancel₀ _ h.bottom]
  have t : bil b.m b.L b.z = 0 := by rw [L,bil_smul,h.bz,mul_zero]
  rw [push,bil_add',bil_add',bil_smul',bil_smul',bil_smul',t,←k,χ]
  ring

theorem step_ker : b.C * b.step 0 + b.χ * b.step 2 = 0 := by
  change b.C * b.al + b.χ * 1 = 0
  rw [al,mul_neg,mul_div_cancel₀ _ h.charge,mul_one,neg_add_cancel]

theorem spoke_zero : bil b.m b.z b.spoke = 0 := by
  change bil b.m b.z (b.al • b.y + b.offset • b.z + (1:K) • T) = 0
  rw [one_smul,add_right_comm,bil_add',bil_smul',offset,neg_mul,
    ←Crank.square,div_mul_cancel₀ _ h.square,add_neg_cancel]

theorem gain_ne : b.gain ≠ 0 := div_ne_zero h.charge h.bottom

end Good
end Crank

/-- Special socket: lead itself null with the required restriction.
Transversality then directly gives the root and the best margins. -/
structure Pure (d : Guide K) (l : Launch K) : Prop where
  regular : (d.g (d.q l)).det ≠ 0
  det : (d.frame l).det ≠ 0
  null : bil (d.g (d.q l)) (d.lead l) (d.lead l) = 0
  pair (v) : -bil (d.g (d.q l)) (difZ d.q l v) (d.lead l) = d.j l ⬝ᵥ v

namespace Pure

variable {d : Guide K} {l : Launch K} (h : Pure d l)
include h
local notation "s" => d.socket l (d.j l)
local notation "L" => d.lead l
local notation "E" => d.frame l
local notation "g" => d.g (d.q l)
local notation "p" => -(g *ᵥ L)

theorem restrict : Eᵀ *ᵥ p = Geod.pack (d.j l) 0 := by
  rw [Matrix.mulVec_neg]
  funext i
  cases i using Fin.lastCases with
  | last =>
      simp only [Pi.neg_apply,Matrix.mulVec,Matrix.transpose_apply,Guide.frame,basis4,Geod.pack,
        Matrix.of_apply, Fin.snoc_last]
      change -bil g L L = 0
      rw [h.null,neg_zero]
  | cast i =>
      simp only [Pi.neg_apply,Matrix.mulVec,Matrix.transpose_apply,Guide.frame,basis4,Geod.pack,
        Matrix.of_apply, Fin.snoc_castSucc]
      change -bil g _ L = _
      rw [h.pair,dotProduct_single,mul_one]

theorem P : (s).P = p := by
  change (E⁻¹)ᵀ *ᵥ Geod.pack (d.j l) _ = _
  rw [←h.restrict,Matrix.mulVec_mulVec,←Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det), Matrix.transpose_one,Matrix.one_mulVec]

theorem v : g⁻¹ *ᵥ p = -L := by
  rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.regular),Matrix.one_mulVec]

theorem c : (s).c = 0 := by
  rw [Socket.c,h.P]
  change p ⬝ᵥ (g⁻¹ *ᵥ p) = 0
  rw [h.v,dotProduct_comm,neg_dotProduct,dotProduct_neg,neg_neg]
  exact h.null

theorem b : (s).b = 1 := by
  have r : Eᵀ *ᵥ (s).n = Geod.pack 0 1 := by
    change Eᵀ *ᵥ ((E⁻¹)ᵀ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec,←Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det),Matrix.transpose_one,Matrix.one_mulVec]
  rw [Socket.b,h.P]
  change -((s).n ⬝ᵥ (g⁻¹ *ᵥ p)) = 1
  rw [h.v,dotProduct_neg,neg_neg,dotProduct_comm]
  have a := congrFun r (Fin.last _)
  simp only [Matrix.mulVec,Matrix.transpose_apply, Guide.frame,basis4,Geod.pack,Matrix.of_apply,
    Fin.snoc_last] at a
  exact a

theorem delta : (s).delta = 1 := by simp [Socket.delta,h.b,h.c]

theorem start : d.start l (d.j l) = (d.q l, p) := by
  rw [Guide.start,Socket.root_def,Socket.rootWith,h.c,h.P,zero_div,zero_smul,add_zero]

theorem margin {w : ℝ} (hw : 0 ≤ w) (hd : Low w (E).det) :
    (s).Margin w := by
  constructor
  · exact hd
  · rw [h.b]; exact zero_lt_one
  · rw [h.b]; exact ExactPrice.one.low.mono hw
  · rw [h.delta]; exact zero_lt_one
  · rw [h.delta]; exact ExactPrice.one.low.mono hw

end Pure

theorem flip_add (s : Bool) (x y : Pt K) :
    flip s (x+y) = flip s x + flip s y := by
  cases s
  · rfl
  funext i; fin_cases i <;> simp [flip,add_comm]

theorem flip_smul (s : Bool) (r : K) (x : Pt K) :
    flip s (r • x) = r • flip s x := by
  cases s
  · rfl
  funext i; fin_cases i <;> simp [flip]

theorem flip_dif {X : Type} [Add X] [SMul K X]
    {u : X → Pt K} {x v du} (s : Bool) (hu : HasDifZ u x v du) :
    HasDifZ (fun y => flip s (u y)) x v (flip s du) := by
  cases s
  · exact hu
  apply hasDifZ_pi_iff.mpr
  intro i
  fin_cases i
  · exact (hu.apply 0).neg
  · exact hu.apply 1
  · exact (hu.apply 2).neg
  · exact (hu.apply 3).neg

namespace Mold
variable (f : Mold K)

theorem axes_apply (x : Vec K) (w : Pt K) :
    f.axes x *ᵥ w =
    let t := f.r.start (x 1)
    let p := w 1 • unit f.r.copy (x 0) (x 1) t + f.radius x •
      (w 2 • south (x 0) (x 1) + w 3 • unitDot f.r.copy (x 0) (x 1) t)
    flip f.r.south (Matrix.vecCons (w 0 * sqrt 27) p) := by
  dsimp only [axes]
  rw [tetrad_apply]
  simp only [←flip_smul, ←flip_add]
  congr 1
  funext i
  cases i using Fin.cases
  · simp
  · simp;ring

theorem push_predict (x w : Vec K) :
    flip f.r.south (predictVar f.r.p f.r.s f.r.copy (f.hoisted x)
      (f.aperture w, w 1 * f.h (x 1))) =
    f.axes x *ᵥ (f.crank x).push w := by
  rw [axes_apply]
  dsimp only [predictVar,packVar,orbit,orbitVar,hoisted]
  rw [spin_unit]
  apply congrArg; congr 1
  · simp [aperture,Crank.push,crank,y,z,Crank.T]; ring
  · simp [aperture,Crank.push,crank,y,z,Crank.T,radius,radialSlope,v]
    funext i; simp;ring

theorem aperture_dif {X : Type} [Add X] [SMul K X]
    {u : X → Vec K} {x v du} (hu : HasDifZ u x v du) :
    HasDifZ (fun y => f.aperture (u y)) x v (f.aperture du) := by
  apply hasDifZ_pi_iff.mpr
  intro i; fin_cases i
  · exact hu.apply 0
  · exact hu.apply 1
  · exact ((HasDifZ.const (sqrt 27 : K)).mul
      ((hu.apply 2).sub ((HasDifZ.const f.skew).mul (hu.apply 0)))).congr_value
        (by simp [aperture])

theorem q_dif [ArcTheory] [ElemTheory] (hd : f.d = Dials.zoom)
    {X : Type} [Add X] [SMul K X]
    {u : X → Vec K} {x v du} (hu : HasDifZ u x v du)
    (ha : HolAt f.r.start (u x 1))
    (g : ExpOK (f.r.start (u x 1))) (l : ExpOK (-f.r.start (u x 1))) :
    HasDifZ (fun y => f.q (u y)) x v (f.axes (u x) *ᵥ (f.crank (u x)).push du) := by
  have b : HasDifZ (fun y => f.hoisted (u y)) x v
      (f.aperture du, du 1 * f.h (u x 1)) :=
    (f.aperture_dif hu).pair <| (ha.hasDifZ_comp (f:=fun y=>u y 1) (hu.apply 1)).congr_value <| by
      simp only [h, hd,Dials.zoom]
      simpa only [smul_eq_mul, mul_one] using ha.difZ_dir_smul (du 1) 1
  rw [←f.push_predict]
  exact flip_dif _ (dif_predict _ _ _ b g l)

theorem unscale_dif {X : Type} [Add X] [SMul K X] {u : X → Vec K} {x v du}
    (hu : HasDifZ u x v du) :
    HasDifZ (fun y => f.unscale (u y)) x v (f.unscale du) := by
  apply hasDifZ_pi_iff.mpr
  intro i; fin_cases i
  · exact hu.apply 0
  · exact hu.apply 1
  · simp only [unscale, div_eq_mul_inv]
    exact ((hu.apply 2).mul (.const _)).congr_value (by simp)

/-- The pointwise launch laws, at l corresponding to *unclamped* x. -/
structure Lit (l x : Vec K) : Prop where
  s_ne : f.r.s ≠ 0
  k_ne : f.r.k ≠ 0
  zoom : f.d = Dials.zoom
  active : f.atLabel =ᶠ[nhdsZ l] f.unscale
  param : f.unscale l = x
  dif (v) : difZ f.guide.q l v = f.axes x *ᵥ (f.crank x).push (f.unscale v)
  good : (f.crank x).Good
  regular : (f.g (f.q x)).det ≠ 0
  det : (f.guide.frame l).det ≠ 0

namespace Lit
variable {f} {l x : Vec K} (i : f.Lit l x)
include i

theorem atLabel : f.atLabel l = x := by
  rw [←i.param]
  obtain ⟨p,h⟩ := i.active
  exact h (mem_disc_self ..)

theorem q : f.guide.q l = f.q x := congrArg f.q i.atLabel

theorem lead : f.guide.lead l = f.lead x := congrArg f.lead i.atLabel

theorem j : f.guide.j l = f.restricted x := congrArg f.restricted i.atLabel

omit i in
theorem bil_axes (u v) : bil (f.g (f.q x)) (f.axes x *ᵥ u) (f.axes x *ᵥ v) =
    bil (f.crank x).m u v :=
  bil_change ..

theorem pure : Pure f.guide l where
  regular := by rw [i.q]; exact i.regular
  det := i.det
  null := by
    rw [i.q,i.lead,Mold.lead]
    change bil (f.g _) _ _ = 0
    rw [bil_axes,Crank.L,bil_smul,bil_smul',i.good.null,mul_zero,mul_zero]
  pair v := by
    rw [i.q,i.dif,i.lead,i.j,Mold.lead]
    change -bil (f.g _) _ _ = _
    rw [bil_axes,bil_symm i.good.symm,i.good.pair]
    simp [restricted,unscale,dotProduct,Fin.sum_univ_three,Mold.χ,crank]
    ring

end Lit

def tangent (x : Vec K) : Vec K := ![(f.crank x).al/f.r.s,(f.crank x).offset/f.r.s,1]

def shaft (l x : Vec K) : Shaft where
  d := f.guide
  f := f.fringe
  ℓ := l
  u := ![0,1,0]
  v := f.tangent x

theorem tile (l v : Vec K) :
    difZ f.fringe.tile l v = f.r.k * (v 2 / f.r.s) := by
  change difZ (fun l => f.r.k * (l 2 / f.r.s)) l v = _
  simp only [div_eq_mul_inv]
  apply HasDifZ.difZ
  exact ((HasDifZ.const f.r.k).mul ((HasDifZ.id (x:=l) (v:=v) |>.apply 2).mul
    (.const (f.r.s)⁻¹))).congr_value (by simp)

theorem slope (l : Vec K) (hk : f.r.k ≠ 0) :
    f.guide.j l = grad3 f.fringe.base l + f.fringe.tilt l • grad3 f.fringe.tile l := by
  have t v : difZ f.fringe.base l v = f.C * v 0 := by
    change difZ (fun l => f.C * l 0) l v = _
    apply HasDifZ.difZ
    exact ((HasDifZ.const f.C).mul (HasDifZ.id (x:=l) (v:=v) |>.apply 0)).congr_value (by simp)
  change f.restricted _ = _ + (f.χ (f.atLabel l) / f.r.k) • _
  funext j
  simp only [grad3,Pi.add_apply,Pi.smul_apply,smul_eq_mul,t,f.tile]
  rw [←mul_assoc,div_mul_cancel₀ _ hk]
  fin_cases j <;> simp [restricted,div_eq_mul_inv]

theorem bias (l : Vec K) :
    f.guide.j l ⬝ᵥ f.fringe.bias l = 0 ∧ difZ f.fringe.tile l (f.fringe.bias l) = 0 := by
  rw [f.tile]
  simp [dotProduct,Fin.sum_univ_three,guide,restricted,fringe]

theorem tv (l x) : (f.shaft l x).tv = f.r.k/f.r.s := by
  change difZ f.fringe.tile _ _ = _
  rw [f.tile]
  change _ * (1 / _) = _
  ring

namespace Lit
variable {f} {l x : Vec K} (i : f.Lit l x)
include i

theorem axes : (f.shaft l x).Axes where
  j_zero_ne := i.good.charge
  ju := by simp [shaft,dotProduct,Fin.sum_univ_three,i.j,restricted]
  jv := by
    dsimp only [shaft]
    rw [i.j]
    simp [restricted,dotProduct,Fin.sum_univ_three,tangent]
    have k := i.good.step_ker
    change f.C * (f.crank x).al + f.χ x * 1 = 0 at k
    rw [←mul_div_assoc,←add_div]
    rw [mul_one] at k
    rw [k,zero_div]
  tile_u := by dsimp only [shaft]; rw [f.tile]; simp
  u_ne := fun h => one_ne_zero (congrFun h 1)
  tv_ne := by rw [f.tv]; exact div_ne_zero i.k_ne i.s_ne

theorem lo : (f.shaft l x).lo = 1 := by
  rw [Shaft.lo,Shaft.leafV,f.tv]
  dsimp only [shaft,tangent,fringe]
  rw [i.atLabel]
  ext j k
  fin_cases j <;> fin_cases k <;> simp [tails]
  field_simp [i.s_ne,i.k_ne]
  simp

omit i in
theorem unscale_v (f : Mold K) (x : Vec K) : f.unscale (f.tangent x) = f.r.s⁻¹ • (f.crank x).step := by
  funext j
  fin_cases j <;> simp [unscale,tangent,Crank.step,div_eq_mul_inv,mul_comm]

theorem column :
    difZ f.guide.q l (f.tangent x) = f.r.s⁻¹ • f.column x := by
  rw [i.dif,unscale_v,Mold.column,←Matrix.mulVec_smul]
  simp [Crank.push,Crank.spoke,smul_add,smul_smul]

variable [ArcTheory]

theorem dlead (h : HolAt f.lead x) :
    difZ f.guide.lead l (f.tangent x) =
      f.r.s⁻¹ • difZ f.lead x (f.crank x).step := by
  have k : HolAt f.lead (f.unscale l) := by rwa [i.param]
  apply HasDifZ.difZ
  refine ((k.hasDifZ_comp (f.unscale_dif .id)).congr ?_).congr_value ?_
  · exact i.active.symm.mono fun y hy => congrArg f.lead hy
  · rw [i.param,unscale_v,h.difZ_dir_smul]

theorem dtilt (h : HolAt f.χ x) (v) :
    difZ f.fringe.tilt l v = difZ f.χ x (f.unscale v) / f.r.k := by
  have k : HolAt f.χ (f.unscale l) := by rwa [i.param]
  apply HasDifZ.difZ
  refine (((k.hasDifZ_comp (f.unscale_dif .id)).mul (.const (f.r.k)⁻¹)).congr ?_).congr_value ?_
  · refine i.active.symm.mono fun y hy => ?_
    change f.χ _ * _ = f.χ _ / _
    rw [hy,div_eq_mul_inv]
  · simp only [i.param,mul_zero,add_zero,div_eq_mul_inv]

theorem kappa (h : HolAt f.χ x) :
    (f.shaft l x).kappa = f.r.s⁻¹ ^ 2 * f.excess x := by
  rw [Shaft.kappa,f.tv]
  dsimp only [shaft]
  rw [i.dtilt h,unscale_v,h.difZ_dir_smul]
  simp only [fringe,i.atLabel,Function.comp_apply,focus]
  rw [show f.d.freq = difZ by rw [i.zoom]; rfl]
  simp only [smul_eq_mul]
  field_simp [i.k_ne,i.s_ne]
  ring

end Lit
end Mold
end

/-! ## Launch rate calculation -/

section
variable [Zoom] [ShootAPI]

theorem hol_ride {h w d a} (r : Guide.Ready h w d a) : HolAt d.ride a := by
  have m := r.ride_fair.holAt.fst.add (.const (d.Z a,0))
  simpa only [Guide.report,sub_add_cancel] using m

omit [ShootAPI] in
theorem at_zero (d : Guide K) (l) : (d.ride (l,0)).1 = d.q l := by
  simp [Guide.ride,Guide.run,Guide.start]

namespace Pure

variable {h : ℝ} {w : Scale} {d : Guide K} {l : Launch K}

theorem speed (p : Pure d l) (r : d.Ready h w (l,0)) :
    (difZ d.ride (l,0) (0,1)).1 = d.lead l := by
  rw [r.ride_time]
  change Geod.vel _ _ = _
  rw [Geod.vel,Guide.ride,Guide.run,sail_zero,p.start]
  exact neg_eq_iff_eq_neg.mpr p.v

variable [ArcTheory]

theorem section_dif (r : d.Ready h w (l,0)) (v) :
    (difZ d.ride (l,0) (v,0)).1 = difZ d.q l v := by
  have k := ((hol_ride r).hasDifZ_comp (f:=fun x=>(x,0)) (HasDifZ.id (v:=v) |>.pair (.const _))).fst
  simp only [at_zero] at k
  exact k.difZ.symm

/-- Variation commuted with launch rate. -/
theorem mixed (r : d.Ready h w (l,0))
    (speed : (fun t => (difZ d.ride (t,0) (0,1)).1) =ᶠ[nhdsZ l] d.lead)
    (v : Launch K) :
    HasDifZ (fun t => (difZ d.ride (l,t) (v,0)).1) 0 1 (difZ d.lead l v) := by
  have a := hol_ride r
  refine ((a.holAt_difZ_const (v,0)).hasDifZ_comp (f:=fun t=>(l,t))
    ((HasDifZ.const l).pair .id)).fst.congr_value ?_
  rw [a.difZ_comm]
  exact (((a.holAt_difZ_const (0,1)).hasDifZ_comp (f:=fun x=>(x,0))
    (HasDifZ.id.pair (.const 0))).fst.congr speed).difZ.symm

end Pure
end

section
variable [Zoom] [ShootAPI] [ArcTheory] {h : ℝ} {w : Scale}

omit [ShootAPI] [ArcTheory] in
theorem g_zero (o : Shaft) : o.g 0 = o.d.g (o.d.q o.ℓ) :=
  congrArg _ (at_zero ..)

theorem u_zero {o : Shaft} (r : o.Ready h w 0) :
    (o.U 0).1 = difZ o.d.q o.ℓ o.u :=
  Pure.section_dif r.guide o.u

theorem n_zero {o : Shaft} (r : o.Ready h w 0) :
    (o.N 0).1 = difZ o.d.q o.ℓ o.v :=
  Pure.section_dif r.guide o.v

theorem c_rate [ShaftAPI] {o : Shaft} (r : o.Ready h w 0)
    (hol : HolAt o.d.g (o.d.q o.ℓ))
    (speed : (fun t => (difZ o.d.ride (t,0) (0,1)).1) =ᶠ[nhdsZ o.ℓ] o.d.lead) :
    difZ o.C 0 1 1 1 =
      let g := o.d.g (o.d.q o.ℓ)
      let g' := difZ o.d.g (o.d.q o.ℓ) (o.d.lead o.ℓ)
      let Q := difZ o.d.q o.ℓ o.v
      let B := difZ o.d.lead o.ℓ o.v
      bil g' Q Q + bil g B Q + bil g Q B := by
  have s : (difZ o.d.ride (o.ℓ,0) (0,1)).1 = o.d.lead o.ℓ := by
    obtain ⟨p,h⟩ := speed; exact h (mem_disc_self ..)
  have dn : HasDifZ (fun t => (o.N t).1) 0 1 _ := Pure.mixed r.guide speed o.v
  have da : HasDifZ (fun t => (o.d.ride (o.ℓ,t)).1) 0 1 (o.d.lead o.ℓ) :=
    ((hol_ride r.guide).hasDifZ_comp (f:=fun t => (o.ℓ,t))
      ((HasDifZ.const _).pair .id)).fst.congr_value s
  rw [←at_zero] at hol
  have dg : HasDifZ o.g 0 1 _ :=
    hol.hasDifZ_comp (f:=fun t => (o.d.ride (o.ℓ,t)).1) da
  rw [at_zero] at dg
  have dc : HasDifZ (fun t => o.C t 1 1) 0 1 _ :=
    dn.dotZ (dg.mulVecZ dn)
  have k := ((r.frame.hol_c.hasDifZ 1).apply 1).apply 1
  rw [←k.difZ,dc.difZ,dotProduct_add,g_zero,n_zero r]
  rw [add_left_comm, ←add_assoc]
  rfl

namespace Mold.Lit
variable {f : Mold K} {l x : Vec K} (i : f.Lit l x)
include i

theorem u (r : (f.shaft l x).Ready h w 0) :
    ((f.shaft l x).U 0).1 = f.axes x *ᵥ (f.crank x).z := by
  rw [u_zero r]
  dsimp only [shaft]
  rw [i.dif]
  simp [unscale,Crank.push]

theorem n (r : (f.shaft l x).Ready h w 0) :
    ((f.shaft l x).N 0).1 = f.r.s⁻¹ • f.column x :=
  (n_zero r).trans i.column

omit [ArcTheory] [ShootAPI] in
theorem g : (f.shaft l x).g 0 = f.g (f.q x) := by
  rw [g_zero]
  dsimp only [shaft]
  rw [i.q]
  rfl

omit i [ShootAPI] [ArcTheory] in
theorem cross_formula (o : Shaft) : o.C 0 0 1 = bil (o.g 0) (o.U 0).1 (o.N 0).1 := rfl

theorem cross (r : (f.shaft l x).Ready h w 0) :
    (f.shaft l x).C 0 0 1 = 0 := by
  rw [cross_formula,i.n r,i.u r,i.g,bil_smul',Mold.column,bil_axes,i.good.spoke_zero,mul_zero]

omit i [ShootAPI] [ArcTheory] in
theorem length_formula (o : Shaft) : o.C 0 1 1 = bil (o.g 0) (o.N 0).1 (o.N 0).1 := rfl

/-- Tuned exactly. -/
theorem tuned [ShaftAPI] (r : (f.shaft l x).Ready h w 0)
    (hol : HolAt f.g (f.q x)) (lhol : HolAt f.lead x) (fhol : HolAt f.χ x)
    (speed : (fun t => (difZ f.guide.ride (t,0) (0,1)).1) =ᶠ[nhdsZ l] f.guide.lead) :
    difZ (f.shaft l x).G 0 1 1 1 =
      2 * f.desired x * (f.shaft l x).C 0 1 1 := by
  rw [← i.q] at hol
  rw [r.initial.rate,c_rate r hol speed,i.kappa fhol,length_formula,i.n r,i.g]
  dsimp only [shaft]
  rw [i.column,i.dlead lhol,i.lead,i.q,show f.guide.g = f.g from rfl]
  simp only [bil_smul,bil_smul',excess]
  rw [show f.d.vector = difZ by rw [i.zoom]; rfl,
      show f.d.grad = difZ by rw [i.zoom]; rfl]
  ring

end Mold.Lit
end

/-! ## A launch determinant formula

With a radial row scaling we can check transversality even in the
thin-spin regime.
-/

namespace Mold
variable [Zoom] (f : Mold K) (x : Vec K)

def zUp : Pt K :=
  ![f.h (x 1), f.radialSlope (x 1), cos (f.r.start (x 1)), f.h (x 1)]

def nUp : Pt K :=
  ![1,f.v (x 1), (f.crank x).N 2, (f.crank x).N 3]

def stilt : Mat4 K :=
  tetrad (f.r.p⁻¹ • f.y (x 1)) (f.zUp x) Crank.T ((f.crank x).gain • f.nUp x)

def legs : Mat4 K :=
  tetrad (f.y (x 1)) (f.z (x 1)) (f.r.s⁻¹ • Crank.T) (f.crank x).L

theorem leg_matrix (hp : f.r.p ≠ 0) :
    f.legs x =
      Matrix.diagonal ![1,f.r.s,1,1] *
      f.stilt x *
      Matrix.diagonal ![f.r.p,1,f.r.s⁻¹,1] := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases j
  · fin_cases i <;> simp [legs,tetrad,stilt,y] <;> field_simp
  · fin_cases i <;> simp [legs,tetrad,stilt,zUp,z]
  · fin_cases i <;> simp [legs,tetrad,stilt,Crank.T]
  · fin_cases i <;> simp [legs,tetrad,stilt,nUp,Crank.L,Crank.N_time,Crank.N_rad]
    change _ * (_ * _) = _
    rw [mul_left_comm]

theorem leg_det (hp : f.r.p ≠ 0) (hs : f.r.s ≠ 0) :
    (f.legs x).det = f.r.p * (f.stilt x).det := by
  rw [leg_matrix f x hp,Matrix.det_mul,Matrix.det_mul]
  simp [Matrix.det_diagonal, Fin.prod_univ_four]
  field_simp

theorem frame_det (hp : f.r.p ≠ 0) (hs : f.r.s ≠ 0)
    (l : Launch K) (e : f.atLabel l = x)
    (dif : ∀ v, difZ f.guide.q l v = f.axes x *ᵥ (f.crank x).push (f.unscale v)) :
    (f.guide.frame l).det = f.r.p * ((f.axes x).det * (f.stilt x).det) := by
  have c : f.guide.frame l = f.axes x * f.legs x := by
    have b (j : Fin 3) : (fun i => f.legs x i j.castSucc)
        = (f.crank x).push (f.unscale (Pi.single j 1)) := by
      fin_cases j <;> simp [legs,tetrad,Crank.push,unscale,crank]
      rfl
    ext i j
    cases j using Fin.lastCases with
    | last =>
        simp only [Guide.frame,basis4,Geod.pack,Matrix.of_apply,Fin.snoc_last]
        rw [show f.guide.lead l = f.lead x from congrArg f.lead e]
        rfl
    | cast j =>
        simp only [Guide.frame,basis4,Geod.pack,Matrix.of_apply,Fin.snoc_castSucc]
        rw [dif,←b j]
        rfl
  rw [c,Matrix.det_mul,f.leg_det x hp hs,mul_left_comm]

end Mold

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher

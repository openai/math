module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Contact.Decode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI

/-!
# Back to the Jacobi field

* Breeze: From momentum to vector field
* Gust: Differentiating momentum
* Veil: The conformal ambiguity
* Hess: Conformal remainder: Hessian bound
* Seam: Monodromy and the contact theorem
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Contact

set_option autoImplicit false

@[expose] public section

noncomputable section

/-!
# Breeze: From momentum to vector field

Explicit gauge and regularity.
-/

section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] [Stencil]
variable {T : Subject} {P : Patch T} {C : Card P} {p : Post P}

namespace Spot
variable (p : Spot T)

abbrev rho := T.s.ρ p.t
abbrev x := p.rho * p.X
abbrev slope := difZ T.s.ρ p.t 1 * p.X

/-- Coefficients of `mom` on the physical covariant momentum. -/
def air : Fin 4 → KC :=
  let f := T.s.f p.t
  let k := T.s.k p.t
  let b := p.rho ^ 2 • p.β
  ![p.η - p.D • p.α + (f * p.x) • b,
    p.γ - (p.rho * p.slope) • p.α +
      ((p.slope ^ 2 - k * p.x ^ 2)/2) • b,
    p.rho • p.α - p.slope • b,
    -b]

end Spot

namespace Subject
variable (T : Subject)

def atWorld (Y : K4) : Spot T :=
  ⟨Y 2 / T.s.ρ (Y 3), Y 3⟩

def wind : Wind := fun Y => (T.atWorld Y).air

abbrev ell := (tag T.s T.k).ell

/-- Twigs with implicit degree (twisted KC, untwisted K). -/
def Reed (f : K4 → KC) := ∃ d, Twig T.s T.ell d f

def Stick (f : K4 → K) := ∃ d, Twig T.s 0 d (fun Y => KC.ofK (f Y))

namespace Stick
variable {T : Subject} {f g : K4 → K}

lemma const (c : K) : T.Stick (fun _ => c) := ⟨0,.const _⟩

lemma add (hf : T.Stick f) (hg : T.Stick g) : T.Stick (fun Y => f Y + g Y) := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  simp only [Stick, KC.ofK_add]
  exact ⟨_, (hf.mono (le_max_left ..)).add (hg.mono (le_max_right ..))⟩

lemma sub (hf : T.Stick f) (hg : T.Stick g) : T.Stick (fun Y => f Y - g Y) := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  simp only [Stick, KC.ofK_sub]
  exact ⟨_, (hf.mono (le_max_left ..)).sub (hg.mono (le_max_right ..))⟩

lemma mul (hf : T.Stick f) (hg : T.Stick g) : T.Stick (fun Y => f Y * g Y) := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  simp only [Stick, KC.ofK_mul]
  exact ⟨_,hf.mul hg⟩

lemma div (hf : T.Stick f) (c : K) : T.Stick (fun Y => f Y / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (.const _)

lemma pow (hf : T.Stick f) (n : ℕ) : T.Stick (fun Y => f Y ^ n) := by
  obtain ⟨_,hf⟩ := hf
  simp only [Stick, KC.ofK_pow]
  exact ⟨_,hf.pow n⟩

lemma smul (hf : T.Stick f) {g} (hg : T.Reed g) : T.Reed (fun Y => f Y • g Y) := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  simp only [KC.smul_def]
  exact ⟨_,hg.mul_left hf⟩

end Stick

namespace Reed
variable {T : Subject} {f g : K4 → KC}

lemma add : T.Reed f → T.Reed g → T.Reed (fun Y => f Y + g Y)
  | ⟨_,hf⟩,⟨_,hg⟩ =>
    ⟨_, (hf.mono (le_max_left ..)).add (hg.mono (le_max_right ..))⟩

lemma neg : T.Reed f → T.Reed (fun Y => -f Y)
  | ⟨_,hf⟩ => ⟨_,hf.neg⟩

lemma sub (hf : T.Reed f) (hg : T.Reed g) : T.Reed (fun Y => f Y - g Y) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma zero : T.Reed (fun _ => 0) := ⟨0,Twig.zero⟩

lemma sum {ι : Type} {s : Finset ι} {f : K4 → ι → KC}
    (h : ∀ i ∈ s, T.Reed (fun Y => f Y i)) :
    T.Reed (fun Y => ∑ i ∈ s, f Y i) := by
  convert! Finset.sum_induction (fun i Y => f Y i) T.Reed (fun _ _ => add) zero h
  rw [Finset.sum_apply]

end Reed

/-- Raw radial section, not multiplying by 1/ρ. -/
def atChart (Y : K4) : Spot T :=
  ⟨Y 2,Y 3⟩

lemma slide {f : Spot T → KC} (h : T.Reed (fun Y => f (T.atChart Y))) :
    T.Reed (fun Y => f (T.atChart Y).nextAt) := by
  obtain ⟨d,g⟩ := h
  let c := section4 0 dot
  have e (Y) : (T.atChart Y).nextAt = T.atChart (Y+c) := by
    simp only [atChart,Spot.nextAt,c,section4,Pi.add_apply,Plane.getFour,add_zero]
  refine ⟨d,⟨?_,?_,fun t => g.low (t+dot)⟩⟩
  · simp only [e]
    refine g.uniform.comp (UniformZ.id.add' (.const _)) (fun Y X hx => ?_)
    simpa only [mem_disc,add_sub_add_right_eq_sub] using hx
  · simp only [e]
    intro Y y v k hk
    beta_reduce
    rw [add_right_comm]
    exact g.flo _ _ _ _ hk

lemma chartX : T.Stick (fun Y => (T.atChart Y).X) := ⟨_, Twig.axial⟩

lemma band {f : K → K} (h : UniformZ (T.s.fy T.s.geom) f) (hw : Plane.Wraps f) :
    T.Stick (fun Y => f (Y 3)) :=
  ⟨_, Twig.loop (h.mono' (plane_rate T.s)) hw⟩

lemma band' {f : K → K} (h : Plane.Reg f (T.s.fy T.s.geom)) :
    T.Stick (fun Y => f (Y 3)) := T.band h.uniform h.wraps

lemma chartRead (y v) : T.Reed (fun Y => (T.atChart Y).read y v) := by
  refine ⟨T.deg, ?_, ?_, fun t => T.perch.x t y v⟩
  · refine T.ray.uniform.comp
      (((UniformZ.id.apply 2).pair (UniformZ.id.apply 3)).pair (.const (y,v))) ?_
    intro Y X hx
    simp only [mem_disc, Prod.mk_sub_mk, sub_self]
    exact (((mem_disc.mp hx).apply 2).pair ((mem_disc.mp hx).apply 3)).pair High.zero
  · intro Y a b k hk
    simpa only [Spot.read, atChart, Pi.add_apply, shift4,Plane.getFour,add_zero,smul_eq_mul,
      ph, mute,Label.q,Label.b, zero_mul] using! T.ray.twist (Y 2) (Y 3) y v k hk

lemma chartTest (y) : T.Reed (fun Y => (T.atChart Y).test y) :=
  (Stick.const _).smul ((T.chartRead y 1).sub (T.chartRead y (-1)))

variable [PlaneTheory]

lemma chartOff (y) : T.Stick (fun Y => (T.atChart Y).off y) :=
  (T.chartX.sub ((T.band' T.pv.calculus.d).mul (.const y))).pow _

lemma chartPage (y I) : T.Reed (fun Y => (T.atChart Y).page y I) := by
  unfold Spot.page
  refine Reed.sum fun i _ => ?_
  split
  · refine (((Stick.const _).sub (T.chartOff y)).pow _).smul ?_
    simp only [LowDegree.cut_apply]
    exact Reed.sum fun _ _ => (Stick.const _).smul (T.chartRead _ _)
  · exact .zero

lemma chartD : T.Stick (fun Y => (T.atChart Y).D) :=
  T.band T.pv.calculus.D_uniform T.pv.calculus.D_periodic

lemma plus : UniformZ (T.s.fy T.s.geom) (fun t => T.s.D (t+dot)) :=
  T.pv.calculus.D_uniform.comp (UniformZ.id.add' (.const _))
    (fun _ _ h => by simpa only [mem_disc,add_sub_add_right_eq_sub] using h)

lemma chartD' : T.Stick (fun Y => (T.atChart Y).nextAt.D) :=
  T.band T.plus fun t i h =>
    by beta_reduce; rw [add_right_comm, T.pv.calculus.D_periodic _ i h]

lemma chartTilt (y) : T.Stick (fun Y => (T.atChart Y).tilt y) :=
  ((((T.chartD.mul (.const y)).pow _).add ((T.band' T.pv.calculus.E).mul (.const _))).sub
    (T.chartOff y)).div 2

variable [ArcTheory] [IntegrationTheory]

lemma chartInv : T.Stick (fun Y => (T.weight (Y 3))⁻¹) :=
  T.band (((T.pv.calculus.D_uniform.pow _).add' (T.plus.pow _)).inv T.weight_unit)
    (fun t i h => congrArg Inv.inv (T.weight_wrap t i h))

lemma chartBeta : T.Reed (fun Y => (T.atChart Y).β) := by
  have z : T.Reed (fun Y => (T.atChart Y).zeta) :=
    (T.chartTest _).sub (T.chartTest _)
  have m : T.Reed (fun Y => (T.atChart Y).mu) :=
    (T.chartPage _ _).sub (T.chartPage _ _)
  exact T.chartInv.smul (((T.chartD.smul z).add (T.chartD'.smul (T.slide z))).add
    ((T.chartD'.pow _).smul (m.sub (T.slide m))))

lemma chartLeaf (y I) : T.Reed (fun Y => (T.atChart Y).leaf y I) :=
  (T.chartPage y I).sub (((Stick.const _).add (T.chartTilt _)).smul T.chartBeta)

variable [TransferTheory] [FilterTheory]

lemma chartAir : ∀ i, T.Reed (fun Y => (T.atChart Y).air i) := by
  have r := T.band' T.pv.ρ_reg
  have x := r.mul T.chartX
  have a := T.chartTest 0
  have b := (r.pow 2).smul T.chartBeta
  have c := T.chartLeaf 0 0
  have h := (T.chartLeaf 1 0).sub c
  have slope := (T.band (T.pv.ρ_reg.uniform.difZ_dir 1) T.pv.ρ_reg.wraps.dif).mul T.chartX
  apply Plane.byFour
  · exact (h.sub (T.chartD.smul a)).add (((T.band' T.pv.calculus.f).mul x).smul b)
  · exact (c.sub ((r.mul slope).smul a)).add ((((slope.pow 2).sub
      ((T.band' T.pv.calculus.k).mul (x.pow 2))).div 2).smul b)
  · exact (r.smul a).sub (slope.smul b)
  · exact b.neg

theorem breeze : ∃ d, Twig T.s T.ell d T.wind := by
  choose d hd using T.chartAir
  refine ⟨Finset.univ.sup d, .pi fun i => ?_⟩
  have hx : Twig T.s 0 1 (fun Y => KC.ofK ((T.atWorld Y).X)) := by
    simp only [atWorld, div_eq_mul_inv, KC.ofK_mul, KC.ofK_inv]
    exact Twig.axial.mul (Stem.reg_inv T.pv.ρ_reg T.pv.bounds.ρ_unit).twig
  exact ((hd i).switch hx).mono (Finset.le_sup (Finset.mem_univ _))

end Subject

end

/-!
# Gust: Differentiating momentum

Direct Hamiltonian and Lie identities in the plane metric.
-/

section

open ZoomCalc

variable [Zoom]

/-- Contraction with vector square. -/
def onVec (v : K4) (A : Matrix (Fin 4) (Fin 4) KC) :=
  ∑ i, ∑ j, (v i * v j) • A i j

lemma lie_id (v : K4) (g : Matrix (Fin 4) (Fin 4) KC)
    (gs : ∀ i j, g i j = g j i)
    (dg : Fin 4 → Matrix (Fin 4) (Fin 4) KC)
    (Z : Fin 4 → KC) (dZ : Fin 4 → Fin 4 → KC) :
    onVec v (EE.lieCov Z dZ g dg) = ∑ a,
      (onVec v (dg a) * Z a +
        2 * (∑ j, v j • g a j) * (∑ i, v i • dZ i a)) := by
  simp only [onVec, EE.lieCov, Matrix.of_apply, Finset.smul_sum]
  rw [show ∀ (F : Fin 4 → Fin 4 → Fin 4 → KC),
      ∑ i, ∑ j, ∑ a, F i j a = ∑ a, ∑ i, ∑ j, F i j a from by
    intro F
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [smul_add, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  · simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [KC.smul_def, KC.smul_def]
      ring
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [mul_assoc]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [KC.smul_def, KC.ofK_mul, gs j a]
  ring

lemma contract_dif [ArcTheory] (G : MF) (x v : K4) (a : Fin 4)
    (hg : ∀ i j, HolAt (fun y => G y i j) x) :
    onVec v (EE.Spot.dm G x a) =
      difZ (fun y => onVec v (G y)) x (Pi.single a 1) := by
  refine Eq.symm (HasDifZ.difZ (.sum fun i _ => .sum fun j _ => ?_))
  simpa using! (HasDifZ.const (v i * v j)).smul ((hg i j).hasDifZ (Pi.single a 1))

lemma dvec [ArcTheory] {Z : Wind} {x : K4} (hz : HolAt Z x) (v : K4) (a) :
    difZ (fun y => Z y a) x v = ∑ i, v i • EE.Spot.dv Z x i a := by
  conv_lhs =>
    rw [show v = ∑ i, v i • Pi.single i (1 : K) by
      ext i; simp [Finset.sum_apply,Pi.single_apply]]
  simp only [(hz.apply a).difZ_dir_sum, (hz.apply a).difZ_dir_smul]
  rfl

lemma cast_derivative {f : K4 → K} {x v a} (h : HasDifZ f x v a) :
    HasDifZ (fun y => KC.ofK (f y)) x v (a : KC) := by
  simpa [KC.smul_def] using h.smul (HasDifZ.const (1:KC))

namespace Subject
variable [Request] [Design] [Forecast] [Stencil] (T : Subject)

abbrev A := T.s.A
abbrev B := T.s.B
abbrev C := T.s.C

/-- Metric on an angle-normalized tangent, first three components
b,l,u. -/
def energy (v : K4) (Y : K4) :=
  T.A (Y 3) ^ 2 * v 0 ^ 2 + 2 * T.B (Y 3) * Y 2 * v 0 +
    T.C (Y 3) * Y 2 ^ 2 + 2 * v 1 + v 2 ^ 2

def force (x t : K) (b : K) :=
  T.B t * b + T.C t * x

def strain (x t : K) (b : K) :=
  difZ T.A t 1 * T.A t * b ^ 2 + difZ T.B t 1 * x * b +
    difZ T.C t 1 * x ^ 2 / 2

def slope (x t b : K) : Fin 4 → K :=
  ![0,0,T.force x t b, T.strain x t b]

lemma energy_on (v : K4) (hv : v 3 = 1) (Y) :
    onVec v (T.s.rest.gc Y) = T.energy v Y := by
  change ∑ i, ∑ j, (v i * v j) • KC.ofK (T.s.metric Y i j) = _
  simp only [KC.smul_def, ← KC.ofK_mul, ← KC.ofK_sum]
  congr 1
  simp only [Fin.sum_univ_four,hv,Plane.metric,Matrix.of_apply,Plane.getFour,energy,A,B,C]
  ring

omit [Request] [Design] [Forecast] [Stencil] in
lemma derive {f : K4 → K} {x v a b} (h : HasDifZ f x v a) (e : a = b) :
    HasDifZ f x v b := e ▸ h

lemma energy_der [ArcTheory] (v Y dY : K4) :
    HasDifZ (T.energy v) Y dY
      (2 * (dY 2 * T.force (Y 2) (Y 3) (v 0) + dY 3 * T.strain (Y 2) (Y 3) (v 0))) := by
  have deriv {g : K → K} (h : Plane.Reg g (T.s.fy T.s.geom)) :
      HasDifZ (fun Y => g (Y 3)) Y dY (dY 3 * difZ g (Y 3) 1) := by
    rw [← smul_eq_mul, ← (h.holAt _).difZ_dir_smul, smul_eq_mul, mul_one]
    exact (HasDifZ.id.apply _).comp (h.holAt _)
  have dx := (HasDifZ.id (x := Y) (v := dY)).apply 2
  refine derive ((((((deriv T.pv.A_reg).pow 2).mul (.const (v 0 ^ 2))).add
    ((((HasDifZ.const 2).mul (deriv T.pv.B_reg)).mul dx).mul (.const (v 0)))).add
    ((deriv T.pv.C_reg).mul (dx.pow 2))).add (.const (2 * v 1)) |>.add (.const (v 2 ^ 2))) ?_
  unfold force strain A B C
  push_cast
  ring

lemma stress [ArcTheory] [PlaneTheory] (v : K4) (hv : v 3 = 1) (Y : K4) (i) :
    onVec v (EE.Spot.dm T.s.rest.gc Y i) =
      2 * T.slope (Y 2) (Y 3) (v 0) i := by
  rw [contract_dif]
  · simp only [T.energy_on v hv]
    rw [(cast_derivative (T.energy_der v Y _)).difZ, KC.ofK_mul, KC.ofK_ofNat]
    revert i
    apply Plane.byFour <;> simp [slope,Plane.getFour]
  intro i j
  exact (T.shop.twig_gc.entry i j).uniform.holAt Y

/-! ## Chart directions

Chart vector Z: components 0,2,3 are V,X,t (1 unused),
y a global parameter.
-/

variable (y : K) (Z : K4)

omit [Request] [Design] [Forecast] [Stencil] in
def phase (y : K) (Z : K4) : PathPoint :=
  ((Z 2,Z 3),y,Z 0)

def dz : K4 := let v := sail T.s.toPlane (phase y Z); ![v.V,0,v.X,1]

def x := T.s.ρ (Z 3) * Z 2

def u := difZ T.s.ρ (Z 3) 1 * Z 2 + (Z 0 + T.s.D (Z 3) * y)/T.s.ρ (Z 3)

def b := (y - T.B (Z 3) * T.x Z) / T.A (Z 3)^2

def last :=
  -((T.u y Z)^2 + ((y - T.B (Z 3) * T.x Z)/T.A (Z 3))^2 - T.C (Z 3) * (T.x Z)^2)/2

def tangent := mast T.s.toPlane (phase y Z)

def world := section4 (T.x Z) (Z 3)

def covector : Fin 4 → K :=
  ![y,1,T.u y Z,T.last y Z]

lemma lift_tan :
    T.tangent y Z = ![T.b y Z,
      -(T.u y Z ^ 2 + y ^ 2 / T.A (Z 3)^2 - T.s.k (Z 3)*(T.x Z)^2)/2,
      T.u y Z, 1] := rfl

lemma lowering :
    ∀ i, (∑ j, T.tangent y Z j • T.s.rest.gc (T.world Z) i j) = T.covector y Z i := by
  intro i
  change (∑ j, T.tangent y Z j • KC.ofK (T.s.metric (T.world Z) i j)) = _
  simp only [KC.smul_def, ← KC.ofK_mul, ← KC.ofK_sum]
  congr 1
  have := (T.pv.A_pos (Z 3)).ne'
  revert i
  apply Plane.byFour <;>
    simp only [Fin.sum_univ_four, lift_tan, b, Plane.metric, Matrix.of_apply,
      world, section4, Plane.getFour, covector, mul_zero, add_zero, mul_one, zero_add] <;>
    simp only [last,A,B,C,Plane.k] <;> field_simp <;> ring

def impulse :=
  (T.atChart Z).mom y (Z 0)

lemma unfold_last :
    T.last y Z = -(T.u y Z ^ 2 + y ^ 2 / T.A (Z 3)^2 + T.s.k (Z 3) * (T.x Z)^2)/2 +
      T.s.f (Z 3) * T.x Z * y := by
  unfold last A B C Plane.f Plane.k
  ring

lemma impulse_basis :
    T.impulse y Z = ∑ i, T.covector y Z i • (T.atChart Z).air i := by
  let p := T.atChart Z
  have v : Z 0 = p.rho * (T.u y Z - p.slope) - p.D * y := by
    change Z 0 = T.s.ρ (Z 3) * (T.u y Z - difZ T.s.ρ (Z 3) 1 * Z 2) - T.s.D (Z 3) * y
    rw [u, add_sub_cancel_left, mul_div_cancel₀ _ (T.pv.ρ_pos _).ne', add_sub_cancel_right]
  have l : T.last y Z =
      -(T.u y Z ^ 2 + y ^ 2 / (T.s.A p.t)^2 + T.s.k p.t * p.x^2)/2 +
        T.s.f p.t * p.x * y := T.unfold_last y Z
  have e : p.E = (p.rho / T.s.A p.t)^2 := rfl
  change p.mom y (Z 0) = ∑ i, T.covector y Z i • p.air i
  simp only [Spot.mom, Spot.ham, Spot.vel, Fin.sum_univ_four,covector,Spot.air,
    Plane.getFour,v,l,e]
  module

lemma dz_vec : T.dz y Z =
    ![-(Z 2 - T.s.d (Z 3) * y)/T.s.ρ (Z 3)^2,0,
      (Z 0 + T.s.D (Z 3) * y)/T.s.ρ (Z 3)^2,1] := rfl

lemma component (i) : HasDifZ (fun Z => Z i) Z (T.dz y Z) (T.dz y Z i) :=
  HasDifZ.id.apply i

lemma dt : HasDifZ (fun Z => Z 3) Z (T.dz y Z) 1 :=
  T.component y Z 3

lemma u_eqn [ArcTheory] [PlaneTheory] [TransferTheory] [FilterTheory] :
    HasDifZ (T.u y) Z (T.dz y Z) (-T.s.k (Z 3) * T.x Z + T.s.f (Z 3) * y) := by
  have t := T.dt y Z
  have rho := t.comp (T.pv.ρ_reg.holAt _)
  have slope := t.comp ((T.pv.ρ_reg.uniform.difZ_dir 1).holAt _)
  have hn := (T.pv.ρ_pos (Z 3)).ne'
  have d := t.comp (T.pv.calculus.D_uniform.holAt _)
  refine derive ((slope.mul (T.component y Z 2)).add
    (((T.component y Z 0).add (d.mul (.const y))).div rho hn)) ?_
  simp only [dz_vec,Plane.getFour,T.pv.calculus.D_dif,x]
  rw [eq_sub_of_add_eq (T.pv.width (Z 3))]
  field_simp
  ring

variable [ArcTheory]

lemma dx : HasDifZ T.x Z (T.dz y Z) (T.u y Z) := by
  refine derive (((T.dt y Z).comp (T.pv.ρ_reg.holAt _)).mul (T.component y Z 2)) ?_
  simp only [dz_vec,Plane.getFour,u]
  have := (T.pv.ρ_pos (Z 3)).ne'
  field_simp

variable [PlaneTheory] [TransferTheory] [FilterTheory]

lemma du : HasDifZ (T.u y) Z (T.dz y Z) (T.force (T.x Z) (Z 3) (T.b y Z)) := by
  refine derive (T.u_eqn y Z) ?_
  unfold Plane.k Plane.f force b A B C
  ring

lemma dlast :
    HasDifZ (T.last y) Z (T.dz y Z) (T.strain (T.x Z) (Z 3) (T.b y Z)) := by
  have hn := (T.pv.A_pos (Z 3)).ne'
  have t := T.dt y Z
  have x := T.dx y Z
  have g := ((HasDifZ.const y).sub ((t.comp (T.pv.B_reg.holAt _)).mul x)).div
    (t.comp (T.pv.A_reg.holAt _)) hn
  refine derive (((((T.du y Z).pow 2).add (g.pow 2)).sub
    ((t.comp (T.pv.C_reg.holAt _)).mul (x.pow 2))).neg.div (.const 2) two_ne_zero) ?_
  unfold strain force b A B C
  push_cast
  field_simp
  ring

lemma geodesic : ∀ i, HasDifZ (fun Z => T.covector y Z i) Z (T.dz y Z)
    (T.slope (T.x Z) (Z 3) (T.b y Z) i) :=
  Plane.byFour (.const y) (.const 1) (T.du y Z) (T.dlast y Z)

variable [IntegrationTheory]

lemma dwind (i) :
    HasDifZ (fun Y => (T.atChart Y).air i) Z (T.dz y Z)
      (difZ (fun Y => T.wind Y i) (T.world Z) (T.tangent y Z)) := by
  let v := T.tangent y Z
  let lift (Y : K4) : K4 := ![(Y 3-Z 3)*v 0, (Y 3-Z 3)*v 1, T.x Y, Y 3]
  have center : lift Z = T.world Z := by simp [lift,world,section4]
  have unit (a : K) : HasDifZ (fun Y => (Y 3-Z 3)*a) Z (T.dz y Z) a := by
    simpa using ((T.dt y Z).sub (.const (Z 3))).mul (.const a)
  have dl : HasDifZ lift Z (T.dz y Z) v :=
    hasDifZ_pi_iff.mpr (Plane.byFour (unit _) (unit _) (T.dx y Z) (T.dt y Z))
  obtain ⟨d,h⟩ := T.breeze
  have e (Y) : T.atWorld (lift Y) = T.atChart Y := by
    simp only [lift,atWorld,Plane.getFour,x,mul_div_cancel_left₀ _ (T.pv.ρ_pos _).ne',atChart]
  rw [←center]
  simpa only [wind,e] using dl.comp ((h.uniform.holAt _).apply i)

theorem momentum_law :
    HasDifZ (T.impulse y) Z (T.dz y Z)
      (castOn T.s.toPlane (pullWind T.s T.wind) (phase y Z) / 2) := by
  rw [show T.impulse y = _ from funext (T.impulse_basis y)]
  change HasDifZ _ _ _ (onVec (T.tangent y Z)
    (EE.Spot.lieCov T.wind T.s.rest.gc (T.world Z))/2)
  rw [EE.Spot.lieCov, lie_id, Finset.sum_div]
  · refine HasDifZ.sum fun i _ => ?_
    obtain ⟨d,h⟩ := T.breeze
    rw [T.lowering, T.stress _ rfl, ← dvec (h.uniform.holAt _)]
    have eq : T.wind (T.world Z) = (T.atChart Z).air := by
      simp only [wind,atWorld,world,section4,x,Plane.getFour,
        mul_div_cancel_left₀ _ (T.pv.ρ_pos _).ne',atChart]
    rw [eq]
    convert! (T.geodesic y Z i).smul (T.dwind y Z i) using 1
    simp only [world,section4,lift_tan,Plane.getFour,KC.smul_def]
    ring
  · intro i j
    exact congrArg KC.ofK ((T.shop.valid.sym (T.world Z)).apply j i)

end Subject
namespace Subject
variable [Request] [Design] [Forecast] [Stencil]
variable (T : Subject) (y : K) (Z : K4)

/-! ## Differentiating the separation formula -/

lemma read_hol : Hol (fun Z => T.R (phase y Z)) (disc T.w Z) := by
  refine (T.ray.uniform.hol (phase y Z)).comp
    (((Hol.id.apply 2).pair (Hol.id.apply 3)).pair ((Hol.const y).pair (Hol.id.apply 0))) ?_
  intro U h
  simp only [phase,mem_disc,Prod.mk_sub_mk,sub_self]
  have g := mem_disc.mp h
  exact ((g.apply 2).pair (g.apply 3)).pair (High.zero.pair (g.apply 0))

lemma read_dif [ArcTheory] :
    HasDifZ (fun Z => T.R (phase y Z)) Z (T.dz y Z)
      (ride T.s.toPlane T.R (phase y Z)) := by
  have h : HasDifZ (phase y) Z (T.dz y Z) (sail T.s.toPlane (phase y Z)) :=
    ((T.component y Z 2).pair (T.component y Z 3)).pair
      ((HasDifZ.const y).pair (T.component y Z 0))
  exact h.comp (T.ray.uniform.holAt _)

lemma angle {f : K → K} (h : UniformZ (T.s.fy T.s.geom) f) :
    Hol (fun Z => f (Z 3)) (disc T.w Z) :=
  ((h.mono' (plane_rate T.s)).hol _).comp (Hol.id.apply 3)
    (fun _ hz => mem_disc.mpr ((mem_disc.mp hz).apply 3))

lemma reed {f} (h : T.Reed f) : Hol f (disc T.w Z) :=
  let ⟨_,h⟩ := h; h.uniform.hol _

def act := (T.atChart Z).act y (Z 0)

lemma inv_hol (p : Spot T) : Hol (p.invPart y) Set.univ := by
  refine Hol.sub (Hol.sub ?_ ((Hol.id.add (.const _)).smul (.const _))) (.const _)
  unfold Spot.page
  refine Hol.sum fun i _ => ?_
  split
  · exact ((((Hol.const _).mul Hol.id).sub (.const _)).pow _).smul (.const _)
  · exact .const _

variable [PlaneTheory]

lemma impulse_hol [ArcTheory] [IntegrationTheory] :
    Hol (T.impulse y) (disc T.w Z) := by
  have d := T.angle Z T.pv.calculus.D_uniform
  have e := T.angle Z T.pv.calculus.E.uniform
  have c := T.reed Z (T.chartLeaf 0 0)
  have h : Hol (fun Z => (T.atChart Z).ham y (Z 0)) (disc T.w Z) := by
    simp only [Spot.ham,div_eq_mul_inv]
    exact ((((Hol.id.apply 0).add (d.mul (.const _))).pow _).add
      (e.mul (.const _))).mul (.const _)
  exact (((Hol.id.apply 0).smul (T.reed Z (T.chartTest 0))).add
    (h.smul (T.reed Z T.chartBeta))).add (c.add ((Hol.const _).smul
      ((T.reed Z (T.chartLeaf 1 0)).sub c)))

lemma act_hol : Hol (T.act y) (disc T.w Z) := by
  unfold act Spot.act
  simp only [div_eq_mul_inv]
  exact (((Hol.id.apply 0).pow _).add (((Hol.id.apply 2).sub
    ((T.angle Z T.pv.calculus.d.uniform).mul (.const y))).pow _)).mul (.const _)

lemma act_dif [ArcTheory] :
    HasDifZ (T.act y) Z (T.dz y Z) 0 := by
  refine derive ((((T.component y Z 0).pow 2).add (((T.component y Z 2).sub
    (((T.dt y Z).comp (T.pv.calculus.d.holAt _)).mul (.const y))).pow 2)).div
      (.const 2) two_ne_zero) ?_
  simp only [dz_vec,Plane.getFour,T.pv.calculus.d_dif]
  push_cast
  ring

lemma price_dz (hX : Price 0 (Z 2)) (hy : Price 0 y) (hv : Price 0 (Z 0)) :
    Price 0 (T.dz y Z) := by
  have h := T.pv.bounds
  have r := ((h.ρ_unit (Z 3)).pow 2).inv.price
  rw [dz_vec]
  apply Plane.byFour <;> simp only [Plane.getFour,div_eq_mul_inv]
  · exact pm (hX.sub (pm (h.d.value _).price hy)).neg r
  · exact .zero
  · exact pm (hv.add (pm (h.D.value _).price hy)) r
  · exact .one

end Subject

namespace Subject
variable [Request] [Design] [Forecast] [Stencil] (T : Subject)

/-- Field modulo the Lie variation. -/
def rest := T.L - pullWind T.s T.wind

abbrev r := T.rate - T.w

lemma cast_rest (z : PathPoint) :
    castOn T.s.toPlane T.rest z =
      castOn T.s.toPlane T.L z - castOn T.s.toPlane (pullWind T.s T.wind) z := by
  simp only [castOn,rest,Pi.sub_apply,Matrix.sub_apply,smul_sub,Finset.sum_sub_distrib]

variable [PlaneTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]

lemma null_post (P : Patch T) (y : K) (Z : K4)
    (hs : Shadows (Z 2) P.e.X) (ht : Shadows (Z 3) P.e.s)
    (hy : Price 0 y) (hv : Price 0 (Z 0)) :
    Price T.r (castOn T.s.toPlane T.rest (phase y Z)) := by
  let p : Post P := ⟨T.atChart Z,hs,ht⟩
  let f := p.invPart y
  have hh : Hol f Set.univ := T.inv_hol y p.toSpot
  let g (Z) := f (T.act y Z)
  let e (Z) := T.R (phase y Z) - (T.impulse y Z + g Z)
  have ha : Hol e (disc T.w Z) :=
    (T.read_hol y Z).sub ((T.impulse_hol y Z).add
      (hh.comp (T.act_hol y Z) (fun _ _ => Set.mem_univ _)))
  have hp : ∀ U ∈ disc T.w Z, Price T.rate (e U) := by
    intro U hU
    have h := mem_disc.mp hU
    let u : Post P := ⟨T.atChart U, follow hs T.wp (mem_disc.mpr (h.apply 2)),
      follow ht T.wp (mem_disc.mpr (h.apply 3))⟩
    have huv : Price 0 (U 0) := by
      simpa using ((h.apply 0).price.mono T.wp).add hv
    exact u.separation p hy huv
  have dg : HasDifZ g Z (T.dz y Z) 0 := by
    simpa only [difZ_dir_zero] using (T.act_dif y Z).comp
      (show HolAt f (T.act y Z) from ⟨0,hh.mono (Set.subset_univ _)⟩)
  have de := ((T.read_dif y Z).sub ((T.momentum_law y Z).add dg)).difZ
  have dp := ha.price_difZ_disc hp mem_disc_self (T.price_dz y Z hs.price hy hv)
  change difZ e Z _ = _ at de
  rw [add_zero,de] at dp
  have h := dp.sub ((T.ray.eqn (phase y Z) ⟨hs.price,hy,hv⟩).mono
    ((sub_le_self _ T.wp).trans (sub_le_self _ T.wp)))
  rw [T.cast_rest]
  convert! h.add h using 1
  ring

end Subject

end

/-!
# Veil: The conformal ambiguity

A polynomial tensor nearly vanishing on null vectors must be
nearly conformal.
-/

section

open ZoomCalc

variable [Zoom]

lemma trim {p : ℝ} {z : KC} (h : Price p z) {x : K} (hx : Price 0 x) :
    Price p (x • z) :=
  (hx.smul h).mono (zero_add _).ge

lemma quartic {p : ℝ} {a b c d e : KC}
    (h : ∀ x : K, Price 0 x →
      Price p ((x ^ 4 / 4) • a - x ^ 3 • b + x ^ 2 • c + (2*x) • d + e)) :
    Price p a ∧ Price p b ∧ Price p c ∧ Price p d ∧ Price p e := by
  have he : Price p e := by simpa using h 0 .zero
  have u := h 1 .one
  have v := h (-1) (Price.one.neg)
  have s := h 2 (by zprice [])
  have t := h (-2) (by zprice [])
  have r : Price p ((1/4:K) • a + c) := by
    convert! (trim (u.add v) (show Price 0 (1/2:K) from by zprice [])).sub he using 1
    module
  have r' : Price p (a+c) := by
    convert! trim (((s.sub he).add (t.sub he))) (show Price 0 (1/8:K) from by zprice []) using 1
    module
  have ha : Price p a := by
    convert! trim (r'.sub r) (show Price 0 (4/3:K) from by zprice []) using 1
    module
  have hb : Price p b := by
    convert! trim (((u.sub v).add (u.sub v)).sub (s.sub t))
      (show Price 0 (1/12:K) from by zprice []) using 1
    module
  refine ⟨ha,hb, by simpa using r'.sub ha,?_,he⟩
  convert! trim (((u.sub v).add hb).add hb)
    (show Price 0 (1/4:K) from by zprice []) using 1
  module

def cone (d : K → K) (x y : K) : K4 :=
  ![x,d x - y^2/2,y,1]

lemma null_price {p : ℝ} {F : Matrix (Fin 4) (Fin 4) KC} (hs : F.IsSymm) (h0 : F 1 3 = 0)
    {d : K → K} (hd : ∀ x, Price 0 x → Price 0 (d x))
    (h : ∀ x y, Price 0 x → Price 0 y → Price p (onVec (cone d x y) F)) :
    Price p F := by
  let f (x : K) := x^2 • F 0 0 + (2*x) • F 0 3 + F 3 3
  have slice {x : K} (hx : Price 0 x) :
      Price p (F 1 1) ∧ Price p (F 1 2) ∧
      Price p (F 2 2 - x • F 0 1 - d x • F 1 1) ∧
      Price p (x • F 0 2 + d x • F 1 2 + F 2 3) ∧
      Price p (f x + (2*x*d x) • F 0 1 + (d x)^2 • F 1 1) := by
    refine quartic fun y hy => ?_
    convert! h x y hx hy using 1
    simp only [f,onVec,cone,Fin.sum_univ_four,Plane.getFour,
      hs.apply 0 1, hs.apply 0 2, hs.apply 0 3,
      hs.apply 1 2, hs.apply 1 3, hs.apply 2 3, h0]
    module
  have a := (slice .zero).1
  have b := (slice .zero).2.1
  have c {x : K} (hx : Price 0 x) : Price p (F 2 2 - x • F 0 1) := by
    simpa using (slice hx).2.2.1.add (trim a (hd _ hx))
  have k {x : K} (hx : Price 0 x) : Price p (x • F 0 2 + F 2 3) := by
    convert! (slice hx).2.2.2.1.sub (trim b (hd _ hx)) using 1; abel
  have cc : Price p (F 2 2) := by simpa using c .zero
  have ck : Price p (F 2 3) := by simpa using k .zero
  have e : Price p (F 0 1) := by simpa using cc.sub (c .one)
  have g : Price p (F 0 2) := by simpa using (k .one).sub ck
  have hf {x : K} (hx : Price 0 x) : Price p (f x) := by
    simpa using (((slice hx).2.2.2.2.sub (trim a (pp (hd _ hx) 2))).sub
      (trim e (pm (pm (show Price 0 (2:K) from by zprice []) hx) (hd _ hx))))
  obtain ⟨_,_,_,_,_⟩ := quartic (p := p) (a := 0) (b := 0) (c := F 0 0) (d := F 0 3)
    (e := F 3 3) (fun x hx => by simpa [f] using hf hx)
  have j : Price p (F 1 3) := h0.symm ▸ Price.zero
  apply Plane.byFour <;> apply Plane.byFour <;> first | assumption | rw [hs.apply]; assumption

namespace Subject
variable [Request] [Design] [Forecast] [Stencil] (T : Subject)

def φ (Y : K4) := T.rest Y 1 3

def veil : MF := fun Y => T.φ Y • T.s.rest.gc Y

def err : MF := T.rest - T.veil

lemma slot (Y) : T.err Y 1 3 = 0 := by
  change T.φ Y - T.φ Y * KC.ofK 1 = 0
  rw [KC.ofK_one,mul_one,sub_self]

lemma sym : SymF T.rest :=
  T.bud.gaussian.sym.sub (T.shop.laws.sym_lie _)

lemma sym_err : SymF T.err :=
  T.sym.sub (fun Y => (T.shop.laws.sym_gc Y).smul _)

def curve (x t b : K) :=
  -(T.A t ^ 2 * b ^ 2 + 2*T.B t*x*b + T.C t*x^2)/2

lemma on_err (x t b u : K) :
    onVec (cone (T.curve x t) b u) (T.err (section4 x t)) =
      onVec (cone (T.curve x t) b u) (T.rest (section4 x t)) := by
  have n : T.energy (cone (T.curve x t) b u) (section4 x t) = 0 := by
    simp only [energy,cone,curve,section4,Plane.getFour]
    ring
  have k := T.energy_on (cone (T.curve x t) b u) rfl (section4 x t)
  rw [n,KC.ofK_zero] at k
  simp only [onVec,err,veil,Pi.sub_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_sub,Finset.sum_sub_distrib]
  simp_rw [smul_comm _ (T.φ _), ← Finset.smul_sum]
  unfold onVec at k
  rw [k,smul_zero,sub_zero]

lemma to_cone (X t b u : K) :
    let x := T.s.ρ t * X
    let y := T.A t^2*b + T.B t*x
    let v := (u-difZ T.s.ρ t 1 * X) * T.s.ρ t - T.s.D t * y
    T.tangent y ![v,0,X,t] = cone (T.curve x t) b u := by
  intro x y v
  have hi : T.u y ![v,0,X,t] = u := by
    change difZ T.s.ρ t 1 * X + (v + T.s.D t * y) / T.s.ρ t = u
    rw [show v = _ from rfl,sub_add_cancel,mul_div_cancel_right₀ _ (T.pv.ρ_pos t).ne',
      add_sub_cancel]
  have na := (T.pv.A_pos t).ne'
  have hb : T.b y ![v,0,X,t] = b := by
    change (T.s.A t ^ 2 * b + T.B t * x - T.B t * x)/T.s.A t ^ 2 = b
    rw [add_sub_cancel_right,mul_div_cancel_left₀ _ (pow_ne_zero _ na)]
  have h : -(u^2+y^2/T.A t^2-T.s.k t*x^2)/2 = T.curve x t b - u^2/2 := by
    unfold curve Plane.k y A B C
    field_simp
    ring
  rw [T.lift_tan,hb,hi,show T.x ![v,0,X,t] = x from rfl,(Plane.getFour ..).2.2.2,h]
  rfl

variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]

lemma rest_twig : ∃ d, Twig T.s T.ell d T.rest :=
  let ⟨_,h⟩ := T.breeze
  ⟨_,(T.bud.twig.mono (le_max_left ..)).sub ((T.shop.twig_pull h).mono (le_max_right ..))⟩

lemma reed_phi : T.Reed T.φ :=
  let ⟨_,h⟩ := T.rest_twig; ⟨_,h.entry 1 3⟩

lemma veil_twig : ∃ d, Twig T.s T.ell d T.veil :=
  let ⟨_,h⟩ := T.reed_phi; ⟨_,Twig.matrix fun i j => h.mul (T.shop.twig_gc.entry i j)⟩

lemma err_twig : ∃ d, Twig T.s T.ell d T.err :=
  let ⟨_,h⟩ := T.rest_twig
  let ⟨_,g⟩ := T.veil_twig
  ⟨_,(h.mono (le_max_left ..)).sub (g.mono (le_max_right ..))⟩

variable [ElemTheory]

lemma patch_price (P : Patch T) {X t} (hX : Shadows X P.e.X) (ht : Shadows t P.e.s) :
    Price T.r (T.err (section4 (T.s.ρ t * X) t)) := by
  let x := T.s.ρ t * X
  have h := T.pv.bounds
  have ra := pp (h.A.value t).price 2
  have rr := (h.ρ.value t).price
  have rb := (h.B.value t).price
  have rx : Price 0 x := pm rr hX.price
  refine null_price (d := T.curve x t) (T.sym_err _) (T.slot _) ?_ ?_
  · intro b hb
    exact phalf ((((pm ra (pp hb 2)).add
      (pm (pm (pm (by zprice []) rb) rx) hb)).add
      (pm (h.C.value t).price (pp rx 2))).neg)
  intro b u hb hu
  let y := T.A t^2*b + T.B t*x
  let v := (u-difZ T.s.ρ t 1 * X) * T.s.ρ t - T.s.D t * y
  have hy : Price 0 y := (pm ra hb).add (pm rb rx)
  have hv : Price 0 v := (pm (hu.sub (pm (h.ρ.dif t).price hX.price)) rr).sub
    (pm (h.D.value t).price hy)
  change Price _ (onVec _ (T.err (section4 x t)))
  rw [T.on_err,← show T.tangent y ![v,0,X,t] = _ from T.to_cone X t b u]
  exact T.null_post P y ![v,0,X,t] hX ht hy hv

end Subject

lemma angles (t : K) : ∃ u k, Limited u ∧ IntK k ∧ t = u + 2*K.pi*k := by
  obtain ⟨k,hk,a,b⟩ := IntK.exists_floor (t / (2*K.pi))
  rw [le_div_iff₀ Plane.two_kpi_pos] at a
  rw [div_lt_iff₀ Plane.two_kpi_pos,add_mul,one_mul,add_comm] at b
  exact ⟨_,k,Plane.shadows_two_pi.limited.of_le (sub_nonneg.mpr a)
    (sub_lt_iff_lt_add.mpr b).le,hk,by ring⟩

variable [Request] [Design] [Forecast]

lemma price_twist {s : Stage} {f : K4 → KC} {ℓ d p}
    (h : Twig s ℓ d f) (x : K)
    (hl : ∀ t, Limited t → Price p (f (section4 x t))) (t : K) :
    Price p (f (section4 x t)) := by
  obtain ⟨u,k,a,b,rfl⟩ := angles t
  rw [h.twist _ _ _ b]
  have r : Price 0 (ph (mute ℓ) 0 0 k) := Price.phase _
  exact (r.mul (hl _ a)).mono (zero_add _).ge

namespace Subject
variable [Stencil] (T : Subject)
variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [ElemTheory] [StencilLaw] [HitsTheory]

lemma err_price : Balm T.r T.err := by
  obtain ⟨d,h⟩ := T.err_twig
  intro Y hy
  rw [h.sect Y]
  intro i j
  refine price_twist (h.entry i j) _ ?_ _
  rintro t ⟨u,ht⟩
  obtain ⟨P,rfl⟩ := T.cover u
  have g : Poly (fun X => T.err (section4 (T.s.ρ t * X) t) i j) :=
    ⟨_, ((h.entry i j).low t).comp ((LowDegree.const (d := 0) _).mul .X)⟩
  have r := T.pv.bounds.ρ_unit t
  simpa only [mul_inv_cancel_left₀ r.ne] using
    g.extend P.e.X (fun _ hX => T.patch_price P hX ht i j) _ (pm r.inv.price hy)

end Subject

end

/-!
# Hess: Conformal remainder: Hessian bound

Apply linearized Einstein to constrain the remaining conformal
field. In particular we use here that the test is Jacobi.
-/

section

open ZoomCalc

namespace Subject
variable [Request] [Design] [Forecast] [Zoom] [Stencil] (T : Subject)

abbrev loss := T.r - 10000*T.w

open EE.Spot Cal

def H := hess T.s.rest.gc T.φ

variable [PlaneTheory]

lemma det (X : K4) : -(T.s.rest.gc X).det = KC.ofK (T.s.A (X 3)^2) := by
  rw [Rest.gc, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  change -KC.ofK (T.s.metric X).det = _
  rw [T.pv.geometry.metric_det,KC.ofK_neg,neg_neg]

lemma mu (X : K4) : T.s.rest.mu X = T.s.A (X 3) :=
  congrArg KC.ofK (T.pv.geometry.vol X)

lemma rawL : T.s.rest.L = Raw.L 0 T.s.rest.gc := by
  have e : Raw.vol T.s.rest.gc = T.s.rest.mu := by
    funext X
    have a := T.pv.A_pos (X 3)
    rw [Raw.vol,T.det,T.mu,KC.sqrt_ofK (sq_pos_of_pos a), K.sqrt_sq a.le]
  funext f
  rw [Rest.L,Workshop.lam,Raw.L,e]

lemma raw_patch {X : K4} (hx : Price 0 (X 2)) :
    Raw.Patch T.w T.s.rest.gc X where
  nonneg := T.wp
  hol := T.shop.twig_gc.uniform.hol X
  price _ hy := (T.shop.balm_gc _ (unit_disc T.wp hx hy)).mono (neg_nonpos.mpr T.wp)
  symm Y _ := T.shop.laws.sym_gc Y
  pos := by rw [T.det, KC.ofK_re]; exact sq_pos_of_pos (T.pv.A_pos _)
  low := by rw [T.det, KC.ofK_re]; exact ((T.pv.bounds.A_unit _).pow 2).exactPrice.low.mono T.wp

variable [Cal.ZoomTheory]

lemma gamma (X i j k) :
    christ T.s.rest.gc X i j k = T.s.gamma X i j k := by
  unfold Rest.gc
  rw [(scalarMap_algebraMap K KC).christ_map (T.shop.laws.metricAt X).nice]
  exact congrArg KC.ofK (congrArg (fun f => f i j k) (T.pv.geometry.christ X))

lemma L_to_lin {p : ℝ} {f : MF} (h : Balm p (T.s.rest.L f)) :
    Balm p (linEinstein 0 T.s.rest.gc f) := by
  intro X hx
  have k : ExactPrice 0 (2 * T.s.rest.mu X) := by
    rw [T.mu]
    zprice [(T.pv.bounds.A_unit (X 3)).exactPrice]
  have l := k.inv.price.smul (h X hx)
  rw [T.shop.L_eq, inv_smul_smul₀ k.low.ne_zero] at l
  rw [← (T.shop.laws.metricAt_c X).isMetric.lower_raise (linEinstein _ _ _ _)]
  have m := T.shop.balm_gc X hx
  exact ((m.matMul l).matMul m).mono (by simp)

variable [TransferTheory] [FilterTheory] [ArcTheory] [IntegrationTheory]

omit [Cal.ZoomTheory] in
lemma D_torus (i : Fin 4) (h2 : 2 ≠ i) (h3 : 3 ≠ i) : D i T.φ = fun _ => 0 := by
  obtain ⟨_,h⟩ := T.reed_phi
  funext X
  rw [D_zoom, ← difZ_dir_zero T.φ X]
  refine difZ_congr_line (Filter.Eventually.of_forall fun t => h.proj ?_ ?_) <;>
    simp [h2,h3]

omit [Cal.ZoomTheory] in
lemma D0 : D 0 T.φ = fun _ => 0 := T.D_torus _ (by decide) (by decide)
omit [Cal.ZoomTheory] in
lemma D1 : D 1 T.φ = fun _ => 0 := T.D_torus _ (by decide) (by decide)

lemma H_eq (X i j) :
    T.H X i j = D i (D j T.φ) X - T.s.gamma X 2 i j • D 2 T.φ X := by
  simp only [H,hess,EE.hess,EE.nablaCov,Matrix.of_apply,dds,dv,ds,
    Fin.sum_univ_four,T.gamma,T.D0,T.D1,mul_zero,zero_add,
    Plane.gamma_last,KC.ofK_zero,zero_mul,add_zero,KC.smul_def]

lemma slot31 (X) : T.H X 3 1 = 0 := by
  rw [T.H_eq,T.D1,D_const,Plane.gamma_one_right,zero_smul,sub_zero]

lemma rest_jac : T.s.rest.L T.rest = 0 := by
  obtain ⟨_,h⟩ := T.breeze
  rw [rest,T.shop.laws.L_sub T.bud.twig.reg (T.shop.twig_pull h).reg,T.bud.jacobi,
    pullWind,T.shop.L_lie h.reg,sub_zero]

variable [ElemTheory] [HitsTheory] [StencilLaw] [RawTheory]

lemma L_veil : Balm T.loss (T.s.rest.L T.veil) := by
  obtain ⟨_,hr⟩ := T.rest_twig
  obtain ⟨_,hv⟩ := T.veil_twig
  obtain ⟨_,he⟩ := T.err_twig
  have eq : T.s.rest.L T.err = -(T.s.rest.L T.veil) := by
    rw [err,T.shop.laws.L_sub hr.reg hv.reg,T.rest_jac,zero_sub]
  intro X hx
  have h : Price T.loss (T.s.rest.L T.err X) := by
    rw [T.rawL]
    exact RawTheory.L_price (T.raw_patch hx) .zero (he.uniform.hol X)
      (fun Y hy => T.err_price _ (unit_disc T.wp hx hy))
  rw [eq,Pi.neg_apply] at h
  simpa using h.neg

variable [EE.Theory]

lemma hess_price : Balm T.loss T.H := by
  intro X hx
  let tr := EE.pair (T.s.rest.gc X)⁻¹ (T.H X)
  have k := T.L_to_lin T.L_veil X hx
  obtain ⟨_,h⟩ := T.reed_phi
  unfold veil at k
  rw [linEinstein_conformal T.shop.laws.metricAt_c h.reg.nice] at k
  change Price _ (-T.H X + tr • _) at k
  have a := k 3 1
  change Price _ (-T.H X 3 1 + tr * KC.ofK 1) at a
  rw [T.slot31,neg_zero,zero_add,KC.ofK_one,mul_one] at a
  simpa using ((a.smul (T.shop.balm_gc X hx)).mono (add_zero _).ge).sub k

lemma xx : Balm T.loss (D 2 (D 2 T.φ)) := by
  intro X hx
  have h := T.hess_price X hx 2 2
  rwa [T.H_eq,show T.s.gamma X 2 2 2 = 0 from rfl,zero_smul,sub_zero] at h

lemma tx : Balm T.loss (D 3 (D 2 T.φ)) := by
  intro X hx
  have h := T.hess_price X hx 3 2
  rwa [T.H_eq,show T.s.gamma X 2 3 2 = 0 from rfl,zero_smul,sub_zero] at h

lemma tt (t) : Price T.loss (D 3 (D 3 T.φ) (section4 0 t)) := by
  have h := T.hess_price (section4 0 t) Price.zero 3 3
  have g : T.s.gamma (section4 0 t) 2 3 3 = 0 := mul_zero _
  rwa [T.H_eq,g,zero_smul,sub_zero] at h

lemma kill (t) : Price T.loss (T.s.B t • D 2 T.φ (section4 0 t)) := by
  have h := T.hess_price (section4 0 t) Price.zero 3 0
  rw [T.H_eq,T.D0,D_const,show T.s.gamma _ 2 3 0 = -T.s.B t / 2 from rfl] at h
  convert! h.add h using 1
  module

omit [Cal.ZoomTheory] [TransferTheory] [FilterTheory] [ElemTheory]
  [HitsTheory] [StencilLaw] [RawTheory] [EE.Theory] in
lemma pivot : ∃ t, Limited t ∧ Low 0 (T.s.B t) := by
  let q := 2*K.pi
  have qp : 0 < q := Plane.two_kpi_pos
  have u := T.pv.calculus.W_uniform
  obtain ⟨t,h,e⟩ := mean_valueZ qp (u.lifts.mono (Set.subset_univ _))
    (fun t _ => (u.holAt t).hasDifZ 1)
  have neg : T.s.W q - T.s.W 0 < 0 := by
    have f := T.pv.calculus.W_quasi 0 1 .one
    rw [one_mul,zero_add,one_mul] at f
    unfold q
    rw [f,add_sub_cancel_left]
    exact mul_neg_of_neg_of_pos T.pv.bounds.c_neg (mul_pos (by norm_num) K.pi_pos)
  rw [e,sub_zero] at neg
  have l := neg_of_mul_neg_left neg qp.le
  rw [T.pv.calculus.W_dif,Plane.f,div_mul_eq_mul_div,sub_neg,
    div_lt_div_iff_of_pos_right (sq_pos_of_pos (T.pv.A_pos _))] at l
  have low : Low 0 (T.s.B t * T.s.ξ t) :=
    ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact l.le.trans (le_abs_self _))
  refine ⟨t,Plane.shadows_two_pi.limited.of_le h.1.le h.2.le,?_⟩
  intro k
  exact low (by simpa using k.mul_price (T.pv.bounds.ξ.value t).price)

lemma radial : Balm T.loss (D 2 T.φ) := by
  obtain ⟨_,h⟩ := T.reed_phi
  have f := h.D 2
  obtain ⟨a,ha,low⟩ := T.pivot
  have k := low.inv.smul (T.kill a)
  rw [inv_smul_smul₀ low.ne_zero,neg_zero,zero_add] at k
  refine f.balmX (price_twist f 0 fun t ht => ?_) T.xx
  have g := chord (f.liftsT 0 _) (fun _ _ => f.dT _ _)
    (fun _ _ => T.tx _ Price.zero) (ht.price.sub ha.price)
  simpa using g.add k

end Subject

end

/-!
# Seam: Monodromy and the contact theorem

The fast-tag gap rules out resonant scalings.
-/

section

open ZoomCalc

variable [Request] [Design] [Forecast] [Stencil]

namespace Subject
variable [Zoom] (T : Subject)

def factor := ph (mute T.ell) 0 0 1

lemma ell_eq : T.ell = T.s.τ * (T.k*T.s.fast) := by
  simp [ell,tag,Frame.lab,Label.ell,Stage.frame]

lemma factor_wave : T.factor = KC.wave T.ell := by
  simp [factor,ph,mute,Label.ell,KC.wave]

abbrev margin := T.s.ny 0.0001

lemma margin_pos : 0 ≤ T.margin := by eprice [T.s.weight_pos]

lemma gap (hn : T.k ≠ 0) : Low T.margin (T.factor - 1) := by
  obtain ⟨m,hm,hm'⟩ := IntK.exists_nearest T.ell
  rw [T.factor_wave, ← KC.wave_sub_int _ hm]
  refine Low.wave_sub_one ?_ hm'
  obtain ⟨n,r⟩ := T.valid.gap T.k 0 (2*T.s.Q*m) T.ok.1 .zero
    (((show IntK 2 from by rw [← one_add_one_eq_two]; exact IntK.one.add .one).mul T.valid.int_Q).mul hm) (.inl hn)
    (T.ok.2.mono (by eprice [T.s.weight_pos])) .zero
  rw [T.ell_eq]
  rw [Stage.test, zero_mul, add_zero, ← mul_sub] at n r
  intro h
  have k := h.mul_price ((Price.ofNat 2).mul T.valid.Q_price)
  rw [mul_comm] at k
  have l := k.mul_price r
  rw [mul_inv_cancel₀ n] at l
  exact ExactPrice.one.low (l.mono (by eprice [T.s.weight_pos]))

abbrev finish := T.loss - T.margin - T.margin

lemma quiet_tag (hk : T.k = 0) : T.ell = 0 := by simp [T.ell_eq,hk]

lemma toll {f d p} (h : Twig T.s T.ell d (f : K4 → KC)) (hk : T.k ≠ 0)
    (hf : Price p (f (section4 0 (2*K.pi)) - f (section4 0 0))) :
    Price (p - T.margin) (f (section4 0 0)) := by
  have g := h.twist 0 0 1 .one
  rw [mul_one,zero_add] at g
  have a : Price p ((T.factor - 1) * f (section4 0 0)) := by
    rwa [sub_mul,one_mul,factor,← g]
  simpa only [mul_div_cancel_left₀ _ (T.gap hk).ne_zero] using a.div (T.gap hk)

open Cal

variable [PlaneTheory] [TransferTheory] [FilterTheory] [ArcTheory] [IntegrationTheory]
variable [ElemTheory] [StencilLaw] [HitsTheory] [RawTheory] [Cal.ZoomTheory] [EE.Theory]

lemma slope_diff (t) (ht : Price 0 t) :
    Price T.loss (D 3 T.φ (section4 0 t) - D 3 T.φ (section4 0 0)) := by
  obtain ⟨_,h⟩ := T.reed_phi
  have f := h.D 3
  exact chord (f.liftsT ..) (fun _ _ => f.dT _ _) (fun _ _ => T.tt _) (by simpa)

lemma slow (hk : T.k = 0) : Price T.loss (D 3 T.φ (section4 0 0)) := by
  obtain ⟨_,h⟩ := T.reed_phi
  let q := (2*K.pi)
  have qp : 0 < q := Plane.two_kpi_pos
  have p := Plane.shadows_two_pi.price
  let c := D 3 T.φ (section4 0 0)
  let f t := T.φ (section4 0 t) - t • c
  have g : Price T.loss (f q - f 0) := by
    refine chord ((h.liftsT _ _).sub (LiftsOn.id.smul (.const c)))
      (fun _ _ => (h.dT _ _).sub (HasDifZ.id.smul (.const c))) ?_ (by simpa)
    intro t ht
    rw [one_smul,smul_zero,add_zero]
    rw [Set.uIcc_of_le qp.le] at ht
    exact T.slope_diff t (p.of_abs_le
      (by rw [abs_of_nonneg ht.1]; exact ht.2.trans (le_abs_self _)))
  have e := h.twist 0 0 1 .one
  rw [mul_one,zero_add,T.quiet_tag hk,show mute 0 = 0 from rfl, ph_zero,one_mul] at e
  have k : Price T.loss (q • c) := by simpa [f,q,e] using g.neg
  have r := Plane.shadows_two_pi.low (mul_pos zero_lt_two Real.pi_pos).ne'
  simpa only [neg_zero,zero_add,q,inv_smul_smul₀ r.ne_zero] using r.inv.smul k

lemma slope_all :
    ∀ t, Price (T.loss - T.margin) (D 3 T.φ (section4 0 t)) := by
  obtain ⟨_,h⟩ := T.reed_phi
  have c : Price (T.loss - T.margin) (D 3 T.φ (section4 0 0)) := by
    by_cases hk : T.k = 0
    · exact (T.slow hk).mono (sub_le_self _ T.margin_pos)
    exact T.toll (h.D 3) hk (T.slope_diff _ Plane.shadows_two_pi.price)
  refine price_twist (h.D 3) _ fun t ht => ?_
  simpa using ((T.slope_diff t ht.price).mono (sub_le_self _ T.margin_pos)).add c

lemma value_diff (t) (ht : Limited t) :
    Price (T.loss - T.margin) (T.φ (section4 0 t) - T.φ (section4 0 0)) :=
  let ⟨_,h⟩ := T.reed_phi
  chord (h.liftsT ..) (fun _ _ => h.dT _ _) (fun _ _ => T.slope_all _)
    (by simpa using ht.price)

theorem scale :
    ∃ χ : KC, (T.k ≠ 0 → χ = 0) ∧ Balm T.finish (fun X => T.φ X - χ) := by
  obtain ⟨d,h⟩ := T.reed_phi
  have b : T.finish ≤ T.loss - T.margin := sub_le_self _ T.margin_pos
  have r := T.radial.mono (b.trans (sub_le_self _ T.margin_pos))
  by_cases hk : T.k = 0
  · let c := T.φ (section4 0 0)
    have hc : Twig T.s T.ell d (fun _ => c) := by rw [T.quiet_tag hk]; exact .const c
    refine ⟨c,fun n => (n hk).elim,(h.sub hc).balmX
      (price_twist (h.sub hc) _ fun t ht => (T.value_diff t ht).mono b) ?_⟩
    intro X hx
    rw [D_sub (h.reg.nice X) (hc.reg.nice X), D_const,sub_zero]
    exact r X hx
  refine ⟨0,fun _ => rfl,?_⟩
  simp only [sub_zero]
  refine h.balmX (price_twist h _ fun t ht => ?_) r
  simpa using ((T.value_diff t ht).mono b).add
    (T.toll h hk (T.value_diff _ Plane.shadows_two_pi.limited))

theorem recovered :
    ∃ d χ, Twig T.s T.ell d T.wind ∧ (T.k ≠ 0 → χ = 0) ∧
      Balm (T.s.ny 0.001) (T.L - outline T.s T.wind χ) := by
  obtain ⟨d,h⟩ := T.breeze
  obtain ⟨χ,f,c⟩ := T.scale
  have g : T.s.ny 0.001 ≤ T.finish := by eprice [T.s.weight_pos]
  have j : T.s.ny 0.001 ≤ T.r := by eprice [T.s.weight_pos]
  refine ⟨d,χ,h,f,fun X hx => ?_⟩
  have a := (T.err_price X hx).mono j
  have b := ((c X hx).smul (T.shop.balm_gc X hx)).mono (g.trans (add_zero _).ge)
  convert! a.add b using 1
  change T.L X - (pullWind T.s T.wind X + χ • T.s.rest.gc X) =
    T.L X - pullWind T.s T.wind X - T.φ X • T.s.rest.gc X + _
  rw [sub_smul]
  abel

end Subject

theorem theory [PlaneTheory] [ProfileTheory]
    [TransferTheory] [FilterTheory] [ArcTheory] [IntegrationTheory]
    [ElemTheory] [StencilLaw] [HitsTheory] [RawTheory] [Cal.ZoomTheory] [EE.Theory] :
    Contact where
  rigid := by
    intro _ s k L R hs hk hL hR h
    have pv := hs.frame.plane
    let T : Subject :=
      ⟨s,k,L,R,hs,hk,hL,hR,pv.matches_model pv.model_jcond pv.models,
        ⟨hs,(ProfileTheory.rest pv.geometry.valid).1,(ProfileTheory.plane pv).2.1⟩, h⟩
    obtain ⟨d,χ,a,b,c⟩ := T.recovered
    exact ⟨d,T.wind,χ,a,b,c⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.Contact.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Contact

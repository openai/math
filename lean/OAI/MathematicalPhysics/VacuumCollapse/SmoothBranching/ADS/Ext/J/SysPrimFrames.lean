module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Trench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prim.Wallet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldSleeve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Frames for long words

For the long price argument we use two frames on the junction
background. Near the site of interest, use precisely the translated
frame. Elsewhere we can use a constant boost that restores ordinary
scale of all entries of the physical background. This avoids losses
proportional to the valence in estimating a nonlinear vertex.
-/

/-!
# Pullback algebra for long prices

In a long word we measure fields after changing frame. The differential
recipe used in constructing the series is not a derivation, so we
apply curvature covariance as an algebraic identity of jets. We need
a little bookkeeping: for instance, secular cell selection commutes
with metric pullback (which is linear in input jets), even though
it is not multiplicative.

We begin with this algebra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealArith

section
open scoped Matrix

variable {R S : Type} [CommRing R] [CommRing S]

namespace Pod.MJ

def pull (J g : MJ R) : MJ R where
  g := EE.pull J.g g.g
  dg := EE.pullD J.g J.dg g.g g.dg
  ddg := EE.pullDD J.g J.dg J.ddg g.g g.dg g.ddg

end Pod.MJ

namespace Prim

open Pod

abbrev Four := Fin 4
abbrev Square (R : Type) := Matrix Four Four R

/-! ## Passing linear estimates through pullback

A single rule for passing through pullback a linear relation
between two sets of inputs. We can use this, for example, for the
graph of cell extraction, with the frame class the quantities of
degree zero with no spectral variation.

The index `p` also lets us use this rule for rough difference or
price estimates, counting how many frame factors occur.
-/

structure Bridge (R S : Type) [CommRing R] [CommRing S] where
  frame : R → S → Prop
  r : ℕ → R → S → Prop
  zero : ∀ p, r p 0 0
  mono {p q x y} : r p x y → p ≤ q → r q x y
  add {p x y u v} : r p x y → r p u v → r p (x + u) (y + v)
  mul {p x y u v} : frame x y → r p u v → r (p+1) (x*u) (y*v)

structure Paired (r : R → S → Prop) (g : MJ R) (g' : MJ S) : Prop where
  base : ∀ i j, r (g.g i j) (g'.g i j)
  d : ∀ k i j, r (g.dg k i j) (g'.dg k i j)
  dd : ∀ k l i j, r (g.ddg k l i j) (g'.ddg k l i j)

namespace Bridge

variable (B : Bridge R S) {p q : ℕ}

theorem sum {ι : Type} (s : Finset ι) {f : ι → R} {g : ι → S}
    (h : ∀ i, B.r p (f i) (g i)) :
    B.r p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.zero p
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact B.add (h _) ih

abbrev mat (p : ℕ) (A : Square R) (A' : Square S) := ∀ i j, B.r p (A i j) (A' i j)

abbrev frameM (A : Square R) (A' : Square S) := ∀ i j, B.frame (A i j) (A' i j)

variable {A C : Square R} {A' C' : Square S}

theorem mat_mono (h : B.mat p A A') (hp : p ≤ q) :
    B.mat q A A' := fun i j => B.mono (h i j) hp

theorem mat_add (ha : B.mat p A A') (hc : B.mat p C C') :
    B.mat p (A + C) (A' + C') := fun i j => B.add (ha i j) (hc i j)

theorem mat_left (ha : B.frameM A A') (hc : B.mat p C C') :
    B.mat (p+1) (A*C) (A'*C') :=
  fun i j => B.sum Finset.univ (fun k => B.mul (ha i k) (hc k j))

theorem mat_right (ha : B.mat p A A') (hc : B.frameM C C') :
    B.mat (p+1) (A*C) (A'*C') := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply B.sum
  intro k
  simpa only [mul_comm (C k j), mul_comm (C' k j)] using B.mul (hc k j) (ha i k)

theorem transp (ha : B.frameM A A') : B.frameM Aᵀ (A')ᵀ :=
  fun i j => ha j i

theorem mat_smul {x y} (hx : B.frame x y) (ha : B.mat p A A') :
    B.mat (p+1) (x • A) (y • A') :=
  fun i j => B.mul hx (ha i j)

theorem mat_sum {D : Four → Square R} {D' : Four → Square S}
    (h : ∀ i, B.mat p (D i) (D' i)) : B.mat p (∑ i, D i) (∑ i, D' i) := by
  intro i j
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact B.sum _ (fun _ => h _ i j)

theorem base (ha : B.frameM A A') (hc : B.mat p C C') :
    B.mat (p+2) (EE.pull A C) (EE.pull A' C') :=
  B.mat_right (B.mat_left (B.transp ha) hc) ha

theorem d {J g : MJ R} {J' g' : MJ S} (hJ : Paired B.frame J J')
    (hg : B.mat p g.g g'.g)
    (hd : ∀ i, B.mat p (g.dg i) (g'.dg i)) (i) :
    B.mat (p+3) ((J.pull g).dg i) ((J'.pull g').dg i) :=
  let h₁ := B.mat_left (B.transp (hJ.d i)) hg
  let h₂ := B.mat_left (B.transp hJ.base)
    (B.mat_sum fun a => B.mat_smul (hJ.base a i) (hd a))
  let h₃ := B.mat_right (B.mat_add (B.mat_mono h₁ (Nat.le_succ _)) h₂) hJ.base
  let h₄ := B.mat_right (B.mat_left (B.transp hJ.base) hg) (hJ.d i)
  B.mat_add h₃ (B.mat_mono h₄ (Nat.le_succ _))

theorem pull {J g : MJ R} {J' g' : MJ S} (hJ : Paired B.frame J J')
    (hg : Paired (B.r p) g g') :
    Paired (B.r (p+4)) (J.pull g) (J'.pull g') := by
  refine ⟨B.mat_mono (B.base hJ.base hg.base) (by omega),
    fun i => B.mat_mono (B.d hJ hg.base hg.d i) (Nat.le_succ _), ?_⟩
  intro i j
  have t := B.transp hJ.base
  have w k := B.transp (hJ.d k)
  have hd k := B.mat_sum (fun a => B.mat_smul (hJ.base a k) (hg.d a))
  have hdd := B.mat_sum (fun b => B.mat_add
    (B.mat_mono (B.mat_smul (hJ.d i b j) (hg.d b)) (Nat.le_succ _))
    (B.mat_smul (hJ.base b j) (B.mat_sum (fun a => B.mat_smul (hJ.base a i) (hg.dd a b)))))
  have h₁ := B.mat_add
    (B.mat_mono (B.mat_left (B.transp (hJ.dd i j)) hg.base) (Nat.le_succ _))
    (B.mat_left (w j) (hd i))
  have h₂ := B.mat_add
    (B.mat_mono (B.mat_left (w i) (hd j)) (Nat.le_succ _))
    (B.mat_left t hdd)
  have H := B.mat_right (B.mat_add (B.mat_mono h₁ (Nat.le_succ _)) h₂) hJ.base
  have cross k l := B.mat_right
    (B.mat_add (B.mat_mono (B.mat_left (w k) hg.base) (Nat.le_succ _))
      (B.mat_left t (hd k)))
    (hJ.d l)
  have low := B.mat_right (B.mat_left t hg.base) (hJ.dd i j)
  exact B.mat_add (B.mat_add H (B.mat_mono (cross j i) (Nat.le_succ _)))
    (B.mat_mono (B.mat_add (cross i j) (B.mat_mono low (Nat.le_succ _))) (Nat.le_succ _))

theorem vec {v : Four → R} {v' : Four → S} (ha : B.frameM A A')
    (hv : ∀ i, B.r p (v i) (v' i)) (i) :
    B.r (p+1) ((A *ᵥ v) i) ((A' *ᵥ v') i) :=
  B.sum Finset.univ (fun j => B.mul (ha i j) (hv j))

end Bridge

structure Unimod (J : MJ R) : Prop where
  det : J.g.det = 1
  jac : EE.IsJacJet J.g J.dg J.ddg

namespace Unimod

variable {J : MJ R}

theorem det_pull (h : Unimod J) (g : MJ R) :
    (J.pull g).g.det = g.g.det := by
  simp only [MJ.pull, EE.pull, Matrix.det_mul, Matrix.det_transpose, h.det, one_mul, mul_one]

theorem map (h : Unimod J) (φ : R →+* S) :
    Unimod (J.map φ) := by
  have e : (J.map φ).g.det = 1 :=
    (φ.map_det J.g).symm.trans (by rw [h.det, map_one])
  refine ⟨e, by rw [e]; exact isUnit_one,
    fun i j k => congrArg φ (h.jac.mixed i j k),
    fun a i j k => congrArg φ (h.jac.dd_mixed a i j k),
    fun i j => congrArg (fun m : Square R => m.map φ) (h.jac.comm i j)⟩

theorem inv_map (h : Unimod J) (φ : R →+* S) :
    (J.map φ).g⁻¹ = J.g⁻¹.map φ :=
  EE.inv_map φ h.jac.isUnit_det

theorem pi {ι : Type} {K : MJ (ι → R)}
    (h : ∀ i, Unimod (K.map fun f => f i)) : Unimod K := by
  have det : K.g.det = 1 := funext fun i =>
    ((Pi.evalRingHom (fun _ => R) i).map_det K.g).trans (h i).det
  refine ⟨det, by rw [det]; exact isUnit_one,
    fun _ _ _ => funext fun i => (h i).jac.mixed ..,
    fun _ _ _ _ => funext fun i => (h i).jac.dd_mixed .., ?_⟩
  intro a b
  exact Matrix.ext fun i j => funext fun k =>
    congrArg (fun m : Square R => m i j) ((h k).jac.comm a b)

theorem cancel_den (h : Unimod J) (f : Square R) :
    J.g⁻¹ * (J.g * f * J.gᵀ) * (J.g⁻¹)ᵀ = f := by
  have h₁ := Matrix.nonsing_inv_mul _ h.jac.isUnit_det
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.transpose_mul, h₁, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]

theorem cancel_vec (h : Unimod J) (v : Four → R) :
    J.g⁻¹ *ᵥ J.g *ᵥ v = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h.jac.isUnit_det, Matrix.one_mulVec]

variable [Algebra ℚ R] [EE.Theory] {g v : MJ R}

theorem density (h : Unimod J) (hg : EE.IsMetricJet g.g g.dg g.ddg) (Λ μ : R) :
    J.g⁻¹ * EE.density Λ μ g.g g.g⁻¹ g.dg g.ddg * (J.g⁻¹)ᵀ =
      EE.density Λ μ (J.pull g).g (J.pull g).g⁻¹ (J.pull g).dg (J.pull g).ddg := by
  have := (h.jac.pullFacts hg).density_pull Λ μ 1
  rw [one_smul, one_mul] at this
  rw [← this, h.cancel_den]
  rfl

theorem boundary (h : Unimod J) (hg : EE.IsMetricJet g.g g.dg g.ddg)
    (hv : EE.IsSymmJet v.g v.dg v.ddg) (μ : R) :
    J.g⁻¹ *ᵥ EE.boundary μ g.g⁻¹ g.dg v.g v.dg =
      EE.boundary μ (J.pull g).g⁻¹ (J.pull g).dg (J.pull v).g (J.pull v).dg := by
  have := ((h.jac.pullFacts hg).lin hv).boundary_pull μ 1
  rw [one_smul, one_mul] at this
  rw [← this, h.cancel_vec]
  rfl

end Unimod

/-! Formal units are consistent with unimodular pullback. -/

section
open Series

variable {σ : Type} [Finite σ] {J : MJ (Series σ R)}

theorem Unimod.volume (h : Unimod J) (g : MJ (Series σ R))
    (half di vol0 : Series σ R) :
    volM half di vol0 (J.pull g).g = volM half di vol0 g.g := by
  rw [volM, h.det_pull]
  rfl

theorem inv_series {g : Square (Series σ R)} {di : Series σ R}
    (h : di 0 * g.det 0 = 1) :
    g⁻¹ = invM di g :=
  Matrix.inv_eq_left_inv (invM_mul h)

end

/-! ## Frames and looking at a cell

Here `S` is the coefficient atom field (complex), `X` the
spacetime, `R` the ring of series on ghost angles. For one cell
(e.g. a particular degree, word and tone), we suppose given
extraction `read`, linear with respect to regular (`Plain`) basis
elements. We express this with `Shows`. For example Shows can mean
both

* the series has suitable decomposition and regularity; and
* extraction, evaluated at x, gives this value.

This way we can keep any partial domain checks inside Shows.
-/

variable {X : Type}

structure View (basic : (X → S) →+* R) (Plain : (X → S) → Prop) where
  Shows : X → R → S → Prop
  zero : ∀ x, Shows x 0 0
  add {x a b c d} : Shows x a b → Shows x c d → Shows x (a+c) (b+d)
  mul {x a b f} : Plain f → Shows x a b → Shows x (basic f * a) (f x * b)

structure Suited (Plain : (X → S) → Prop) (J : X → MJ S) : Prop where
  unimod : ∀ x, Unimod (J x)
  g : ∀ i j, Plain (fun x => (J x).g i j)
  dg : ∀ i j k, Plain (fun x => (J x).dg i j k)
  ddg : ∀ i j k l, Plain (fun x => (J x).ddg i j k l)
  inv : ∀ i j, Plain (fun x => (J x).g⁻¹ i j)

def bundle (J : X → MJ S) : MJ (X → S) where
  g := Matrix.of fun i j x => (J x).g i j
  dg k := Matrix.of fun i j x => (J x).dg k i j
  ddg k l := Matrix.of fun i j x => (J x).ddg k l i j

def rise (basic : (X → S) →+* R) (J : X → MJ S) : MJ R :=
  (bundle J).map basic

variable {basic : (X → S) →+* R} {Plain : (X → S) → Prop} {J : X → MJ S}

theorem Suited.bundle (h : Suited Plain J) : Unimod (bundle J) :=
  Unimod.pi h.unimod

theorem Suited.rise (h : Suited Plain J) : Unimod (rise basic J) :=
  h.bundle.map basic

theorem Suited.inv_rise (h : Suited Plain J) (i j) :
    (Prim.rise basic J).g⁻¹ i j = basic (fun x => (J x).g⁻¹ i j) := by
  have e : (Prim.bundle J).g⁻¹ i j = (fun x => (J x).g⁻¹ i j) := by
    funext x
    have := h.bundle.inv_map (Pi.evalRingHom (fun _ => S) x)
    exact congrArg (fun m : Square S => m i j) this.symm
  unfold Prim.rise
  rw [h.bundle.inv_map, ← e]
  rfl

namespace View

variable (V : View basic Plain)

def bridge (x : X) : Bridge R S where
  frame a b := ∃ f, Plain f ∧ a = basic f ∧ b = f x
  r _ := V.Shows x
  zero _ := V.zero x
  mono h _ := h
  add := V.add
  mul := by rintro _ _ _ _ _ ⟨_, hf, rfl, rfl⟩; exact V.mul hf

theorem frame (h : Suited Plain J) (x : X) :
    Paired (V.bridge x).frame (rise basic J) (J x) :=
  ⟨fun i j => ⟨_, h.g i j, rfl, rfl⟩,
   fun k i j => ⟨_, h.dg k i j, rfl, rfl⟩,
   fun k l i j => ⟨_, h.ddg k l i j, rfl, rfl⟩⟩

theorem frame_inv (h : Suited Plain J) (x : X) :
    (V.bridge x).frameM (rise basic J).g⁻¹ (J x).g⁻¹ :=
  fun i j => ⟨_, h.inv i j, h.inv_rise i j, rfl⟩

theorem pull {g : MJ R} {g' : MJ S} {x : X}
    (h : Suited Plain J) (hg : Paired (V.Shows x) g g') :
    Paired (V.Shows x) ((rise basic J).pull g) ((J x).pull g') :=
  (V.bridge x).pull (p := 0) (V.frame h x) hg

theorem den {f : Square R} {f' : Square S} {x : X}
    (h : Suited Plain J) (hf : ∀ i j, V.Shows x (f i j) (f' i j)) (i j) :
    V.Shows x
      (((rise basic J).g⁻¹ * f * ((rise basic J).g⁻¹)ᵀ) i j)
      (((J x).g⁻¹ * f' * ((J x).g⁻¹)ᵀ) i j) :=
  let B := V.bridge x
  let a := V.frame_inv h x
  B.mat_right (B.mat_left (p := 0) a hf) (B.transp a) i j

theorem vec {f : Four → R} {f' : Four → S} {x : X}
    (h : Suited Plain J) (hf : ∀ i, V.Shows x (f i) (f' i)) (i) :
    V.Shows x (((rise basic J).g⁻¹ *ᵥ f) i) (((J x).g⁻¹ *ᵥ f') i) :=
  (V.bridge x).vec (p := 0) (V.frame_inv h x) hf i

end View

/-! The Ward boundary expression has one variant jet whose
extraction differs by a rotation charge factor; we record that this
factor survives pullback as well. For convenience we represent such
a jet also with second derivatives (or zeros, if not evaluated). -/

def View.scaled (V : View basic Plain) (a : S) :
    View basic Plain where
  Shows x r v := V.Shows x r (a * v)
  zero := by intro x; rw [mul_zero]; exact V.zero x
  add := by intros; rw [mul_add]; exact V.add ‹_› ‹_›
  mul := by
    intro x r v f hf hr
    rw [mul_left_comm]
    exact V.mul hf hr

theorem View.pull_one (V : View basic Plain) {g : MJ R} {g' : MJ S} {x : X}
    (h : Suited Plain J)
    (hg : ∀ i j, V.Shows x (g.g i j) (g'.g i j))
    (hd : ∀ k i j, V.Shows x (g.dg k i j) (g'.dg k i j)) :
    (∀ i j, V.Shows x (((rise basic J).pull g).g i j) (((J x).pull g').g i j)) ∧
    (∀ k i j, V.Shows x (((rise basic J).pull g).dg k i j) (((J x).pull g').dg k i j)) :=
  ⟨(V.bridge x).base (p := 0) (V.frame h x).base hg,
    (V.bridge x).d (p := 0) (V.frame h x) hg hd⟩

/-! ## Rough prices on jet defects

At a cell the jet will be compared with a phase factor times a main
jet at an effective label. We need this comparison after pulling;
defect terms here, unlike the main jet, need not have sharp prices.
-/

section

open ZoomCalc

variable [Prices R] [PriceGroup R] [PriceMul R]

def defectBridge (z : R) (a : ℝ) {w : ℝ} (hw : 0 ≤ w) : Bridge R R where
  frame x y := x = y ∧ Price (-w) x
  r p x y := Price (a - p * w) (x - z * y)
  zero := by
    intro
    rw [mul_zero, sub_zero]
    exact .zero
  mono h hp := h.mono (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) hw) _)
  add := by
    intro _ _ _ _ _ h g
    rw [mul_add, add_sub_add_comm]
    exact h.add g
  mul := by
    rintro p x _ u v ⟨rfl, h⟩ g
    rw [mul_left_comm z, ← mul_sub, Nat.cast_add, Nat.cast_one]
    exact (h.mul g).mono (by rarith)

def defect (z : R) (a : ℝ) : MJ R → MJ R → Prop :=
  Paired (fun x y => Price a (x - z * y))

def Rough (a : ℝ) (J : MJ R) : Prop :=
  (∀ i j, Price a (J.g i j)) ∧
  (∀ k i j, Price a (J.dg k i j)) ∧
  (∀ k l i j, Price a (J.ddg k l i j))

theorem defect.pull {z : R} {a w : ℝ} {g g' J : MJ R}
    (hg : defect z a g g') (hw : 0 ≤ w) (hJ : Rough (-w) J) :
    defect z (a - 4*w) (J.pull g) (J.pull g') := by
  let B := defectBridge z a hw
  have hj : Paired B.frame J J :=
    ⟨fun _ _ => ⟨rfl, hJ.1 ..⟩, fun _ _ _ => ⟨rfl, hJ.2.1 ..⟩,
      fun _ _ _ _ => ⟨rfl, hJ.2.2 ..⟩⟩
  have hp : Paired (B.r 0) g g' := by
    change defect z (a - (0 : ℕ) * w) g g'
    rwa [Nat.cast_zero, zero_mul, sub_zero]
  simpa using (show defect z (a - (4 : ℕ) * w) _ _ from B.pull hj hp)

omit [PriceGroup R] [PriceMul R] in
theorem defect_zero {a : ℝ} {g g' : MJ R} :
    defect 0 a g g' ↔ Rough a g := by
  simp only [defect, zero_mul, sub_zero]
  exact ⟨fun h => ⟨h.base, h.d, h.dd⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem Rough.pull {a w : ℝ} {g J : MJ R}
    (hg : Rough a g) (hw : 0 ≤ w) (hJ : Rough (-w) J) :
    Rough (a - 4*w) (J.pull g) :=
  defect_zero.mp (((defect_zero (g' := g)).mpr hg).pull hw hJ)

end

end Prim
end

namespace Prim
open Pod ZoomCalc WF
open scoped Matrix

variable [Zoom]

/-! ## Actual jets in changed coordinates -/

def actual (u : MF) (X : X4) : MJ KC :=
  ⟨u X, EE.Spot.dm u X, EE.Spot.ddm u X⟩

def basis (w : X4 → X4) : MF := EE.Spot.jac KC w

def jac (w : X4 → X4) := actual (basis w)

variable {X : X4} {w : X4 → X4}

section
variable [Cal.Laws K K] [Cal.Laws K KC]

theorem actual_pull [Cal.City K] (hw : Reg w) {u : MF} (hu : Reg u) (X) :
    actual (EE.Spot.pull w u) X = (jac w X).pull (actual u (w X)) := by
  conv => lhs; rw [actual]
  rw [EE.Spot.dm_pull (hw.niceV _) (hu.niceM _),
      EE.Spot.ddm_pull (hw.niceV _) (hu.niceM _)]
  rfl

theorem unimod_jac (hw : Reg w) (h : (Cal.Jac w X).det = 1) :
    Unimod (jac w X) :=
  ⟨((algebraMap K KC).map_det _).symm.trans (by rw [h, map_one]),
   EE.Spot.IsChartAt.jet _ ⟨hw.niceV _, by rw [h]; exact one_ne_zero⟩⟩

end

/-! ## Slow scalar fields -/

theorem price_dir (i : Fin 4) : Price 0 (Pi.single i 1 : X4) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

/-- The central belt in the site frame. -/
def center : Set X4 := {X | Price 0 (X 2)}

theorem central_disc (hx : X ∈ center) {N : ℝ} (hn : 0 ≤ N)
    {Y} (hy : Y ∈ disc N X) : Y ∈ center := by
  have h := (((show High N (Y-X) from hy).price.mono hn).apply 2).add hx
  rwa [Pi.sub_apply, sub_add_cancel] at h

structure Glaze {A B : Type} [Arcs A] [Prices A] [Reps A B]
    (r a : ℝ) (f : X4 → A) : Prop where
  uniform : UniformZ r f
  price : ∀ X ∈ center, Price a (f X)

namespace Glaze

variable {r a b : ℝ}

theorem mono {A B : Type} [Arcs A] [Prices A] [Reps A B] {f : X4 → A}
    (h : Glaze r a f) (hb : b ≤ a) : Glaze r b f :=
  ⟨h.uniform, fun _ hx => (h.price _ hx).mono hb⟩

theorem entry {f : MF} (h : Glaze r a f) (i j) : Glaze r a (fun X => f X i j) :=
  ⟨h.uniform.entry i j, fun _ hx => (h.price _ hx).entry i j⟩

variable [ArcTheory] [FilterTheory] [TransferTheory]

theorem D {f : X4 → KC} (h : Glaze r a f) (hr : 0 ≤ r) (i) :
    Glaze r (a-r) (Cal.D i f) := by
  refine ⟨h.uniform.difZ_dir _, fun X hx => ?_⟩
  have := (h.uniform.hol X).price_difZ_disc
    (fun _ hy => h.price _ (central_disc hx hr hy)) mem_disc_self (price_dir i)
  rwa [add_zero] at this

theorem rough {f : MF} (h : Glaze r a f) (hr : 0 ≤ r) (hb : b ≤ a-r-r)
    (hx : X ∈ center) : Rough b (actual f X) :=
  ⟨fun i j => ((h.entry i j).price X hx).mono (by rarith [hb, hr]),
   fun k i j => (((h.entry i j).D hr k).price X hx).mono (by rarith [hb, hr]),
   fun k l i j => ((((h.entry i j).D hr l).D hr k).price X hx).mono hb⟩

omit [ArcTheory] [FilterTheory] [TransferTheory] in
theorem slow {W : Window} {f : X4 → KC} (h : Glaze r a f)
    (hr : r < W.N) (hx : W.X ∈ center) : W.Slow a f :=
  ⟨⟨_, hr, h.uniform.lifts.mono (Set.subset_univ _), fun Y _ => h.uniform.hol Y⟩,
   fun Y hy => h.price Y (central_disc hx le_rfl hy)⟩

end Glaze

variable [Request] [Design] [Forecast] {s : Stage}

inductive Seat
  | near
  | far (Z : X4)

namespace Seat

/-- The far seats sample only the local origin. -/
def snap : Seat → X4 → X4
  | near => id
  | far _ => fun _ => 0

variable (s : Stage) (y : K)

def target : Seat → X4 → X4
  | near => s.site y
  | far Z => fun _ => Z

def Used : Seat → Prop
  | near => True
  | far Z => s.site (-y) Z ∉ center

theorem cover (Z) :
    ∃ (t : Seat) (_ : t.Used s y) (X : X4), X ∈ center ∧ t.target s y X = Z := by
  by_cases h : s.site (-y) Z ∈ center
  · exact ⟨near, trivial, _, h, by
      rw [target, Plane.site_site, add_neg_cancel, Plane.site_zero]⟩
  · exact ⟨far Z, h, 0, Price.zero (A := K), rfl⟩

omit [Request] [Design] [Forecast] in
theorem snap_center {t : Seat} (hx : X ∈ center) : t.snap X ∈ center := by
  cases t
  · exact hx
  · exact Price.zero (A := K)

def weight (i : Fin 4) := s.α / dilWeight s.α i

/-- Affine boosted frame at any distant point. -/
def boost (Z X : X4) : X4 := fun i => Z i + weight s i * X i

def chart : Seat → X4 → X4
  | near => s.site y
  | far Z => boost s Z

theorem chart_snap (t : Seat) (X) : t.chart s y (t.snap X) = t.target s y X := by
  cases t
  · rfl
  · funext i
    simp only [chart, snap, boost, Pi.zero_apply, mul_zero, add_zero, target]

def back : Seat → X4 → X4
  | near => s.site (-y)
  | far _ => fun _ => 0

theorem back_target (t : Seat) (X) : t.back s y (t.target s y X) = t.snap X := by
  cases t
  · rw [back, target, Plane.site_site, neg_add_cancel, Plane.site_zero]; rfl
  · rfl

/-- Jacobian jet at original coordinates, for algebra on fields. -/
def frame (t : Seat) (Z : X4) := jac (t.chart s y) (t.back s y Z)

theorem frame_target (t : Seat) (X) :
    t.frame s y (t.target s y X) = jac (t.chart s y) (t.snap X) := by
  rw [frame, back_target]

abbrev width : ℝ := s.fy s.b'
abbrev cost : ℝ := s.fy 5

theorem width_pos : 0 < width s := by eprice [s.weight_pos]

theorem width_lt : width s < s.bandN := by eprice [s.weight_pos]

theorem cost_nonneg : 0 ≤ cost s := by eprice [s.weight_pos]

/-- Common properties for the two frames. -/
structure Laws (t : Seat) : Prop where
  back : Lifts (t.back s y)
  target : Lifts (t.target s y)
  reg : Reg (t.chart s y)
  det (X : X4) : (Cal.Jac (t.chart s y) X).det = 1
  glaze : Glaze (width s) (-cost s / 4) (Cal.Jac (t.chart s y))
  bg {G} : s.Timber G → Glaze (width s) 0 (EE.Spot.pull (t.chart s y) (G.pen s.α).gc)

abbrev red : ℝ := s.fy ((1 - s.β)/2)
abbrev radial : ℝ := width s - red s

theorem alpha_price : ExactPrice (red s) s.α := by unfold Params.α; ezprice []

theorem radial_le : radial s ≤ width s := by eprice [s.weight_pos]

variable {s y} {G : Rest}

section Near
variable [ProfileTheory]

theorem penCoat (hs : s.Valid) (hg : s.Timber G) :
    (G.pen s.α).Coat (radial s) (width s) :=
  hs.fieldStage.plane.fieldTape.coat_pen hg (alpha_price s)

theorem siteCoat (hs : s.Valid) (hy : Price (-s.pitchR) y) (hg : s.Timber G) :
    ((G.pen s.α).site s.toPlane y).Coat (radial s) (width s) :=
  (penCoat hs hg).field.site hs.fieldStage.plane (hy.mono (by eprice [s.weight_pos]))

theorem near_bg (hs : s.Valid) (hy : Price (-s.pitchR) y) (hg : s.Timber G) :
    Glaze (width s) 0 ((G.pen s.α).site s.toPlane y).gc := by
  refine ⟨((siteCoat hs hy hg).field.gc.uniform).mono'
    (max_le (radial_le s) le_rfl), fun X hx => ?_⟩
  have hp := hs.fieldStage.plane.fieldTape
  have hX : Price 0 (X 2) := hx
  have base := (hp.tape (X := X) (le_refl 0) (by simpa using hX) 0).gc.center
  rw [mul_zero] at base
  have p := Marking.pitch_nonneg s
  have gap := (hp.tape_site hg (alpha_price s) le_rfl p
    (by eprice [s.weight_pos]) hy (X := X) (hX.mono (neg_nonpos.mpr p))).gc.gap
  simpa only [sub_add_cancel] using (gap.mono (show 0 ≤ _ by eprice [s.weight_pos])).add base

theorem laws_near [PlaneTheory] (hs : s.Valid) (hy : Price (-s.pitchR) y) :
    near.Laws s y := by
  have hp := hs.fieldStage.plane
  have reg := hp.fieldSite.reg_site
  refine ⟨(reg _).lifts, (reg _).lifts, reg _, hp.geometry.site_det _, ?_, ?_⟩
  · have t := hp.fieldTape
    refine ⟨((t.sleeve_jac (width s) y).uniform).mono' (max_le le_rfl le_rfl),
      fun X hx => ?_⟩
    have p := Marking.pitch_nonneg s
    exact (t.price_jac p hy (Price.mono hx (neg_nonpos.mpr p))).mono
      (by eprice [s.weight_pos])
  · intro G hg
    have e := (penCoat hs hg).toValid.field.site_gc hp y
    change Glaze (width s) 0 (s.siteF y (G.pen s.α).gc)
    exact e ▸ near_bg hs hy hg

end Near

section Far
variable (s)

theorem det_diag : (Matrix.diagonal (weight s)).det = 1 := by
  have ha := (alpha_price s).ne_zero
  rw [Matrix.det_diagonal, Fin.prod_univ_four]
  change (s.α / s.α) * (s.α / s.α^2) * (s.α/s.α) * (s.α/1) = 1
  field_simp

theorem price_diag : Price (-cost s / 4) (Matrix.diagonal (weight s)) := by
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · fin_cases i
    · change Price _ (s.α / s.α); ezprice [alpha_price s, s.weight_pos]
    · change Price _ (s.α / s.α^2); ezprice [alpha_price s, s.weight_pos]
    · change Price _ (s.α / s.α); ezprice [alpha_price s, s.weight_pos]
    · change Price _ (s.α / 1); ezprice [alpha_price s, s.weight_pos]
  · exact .zero

theorem dil_boost (Z X) :
    dil s.α (boost s Z X) = s.α • X + dil s.α Z := by
  funext i
  have h := dilWeight_ne_zero (alpha_price s).ne_zero i
  rw [dil, boost, weight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dil]
  field_simp
  ring

theorem boost_reg (Z) : Reg (boost s Z) :=
  ⟨0, .pi fun _ => .add' (.const _) (.mul' (.const _) (UniformZ.id.apply _))⟩

variable [Cal.City K] [Cal.Laws K K]

theorem boost_jac (Z X) : Cal.Jac (boost s Z) X = Matrix.diagonal (weight s) := by
  ext i j
  change Cal.D j (fun Y => Z i + weight s i * Y i) X = _
  have hj := Cal.nice_proj (x := X) i
  have hf : Reg (fun Y : X4 => weight s i * Y i) := ⟨0, .mul' (.const _) (UniformZ.id.apply _)⟩
  rw [Cal.D_add (Cal.nice_const _) (hf.nice _), Cal.D_const,
    zero_add, Cal.D_const_mul _ hj, Cal.D_proj, Matrix.diagonal_apply]
  simp only [eq_comm (a := j)]
  split
  · exact mul_one _
  · exact mul_zero _

variable [ProfileTheory]

theorem boost_pull (hg : G.Valid) (Z X : X4) :
    EE.Spot.pull (boost s Z) (G.pen s.α).gc X = G.gc (s.α • X + dil s.α Z) := by
  have e : EE.Spot.jac KC (boost s Z) X =
      Matrix.diagonal (fun i => (weight s i : KC)) := by
    ext i j : 1
    rw [EE.Spot.jac, boost_jac, Matrix.map_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    split
    · rfl
    · exact map_zero _
  rw [EE.Spot.pull, hg.field.pen_gc, e, EE.pull, Matrix.diagonal_transpose]
  ext i j : 1
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, penF, Matrix.of_apply, dil_boost, KC.smul_def]
  have h : weight s i * (dilWeight s.α i * dilWeight s.α j / s.α^2) * weight s j = 1 := by
    have ha := (alpha_price s).ne_zero
    have hi := dilWeight_ne_zero ha i
    have hj := dilWeight_ne_zero ha j
    unfold weight
    field_simp
  rw [← mul_assoc, mul_right_comm, ← KC.ofK_mul, ← KC.ofK_mul, h, KC.ofK_one, one_mul]

theorem far_bg (hg : s.Timber G) (Z) :
    Glaze (width s) 0 (EE.Spot.pull (boost s Z) (G.pen s.α).gc) := by
  rw [funext (boost_pull s hg.valid Z)]
  constructor
  · have u : UniformZ (width s) G.gc := .matrix (fun _ _ => (hg.uniform.entry ..).ofK)
    exact (u.translate (dil s.α Z)).pre_linear (w := width s) (s.α • LinearMap.id : X4 →ₗ[K] X4)
      (fun _ hx =>
        ((alpha_price s).price.smul_high hx).mono (by eprice [s.weight_pos]))
  · intro X _ i j
    exact (hg.g_price.apply _ |>.entry i j).ofK

theorem laws_far (Z) : (far Z).Laws s y := by
  refine ⟨.const _, .const _, boost_reg s Z, fun X => ?_, ?_, fun h => far_bg s h Z⟩
  · rw [chart, boost_jac, det_diag]
  · rw [chart, funext (boost_jac s Z)]
    exact ⟨.const _, fun _ _ => price_diag s⟩

end Far

theorem laws [ProfileTheory] [PlaneTheory] [Cal.City K] [Cal.Laws K K]
    (hs : s.Valid) (hy : Price (-s.pitchR) y) (t : Seat) :
    t.Laws s y := by
  cases t
  · exact laws_near hs hy
  · exact laws_far ..

namespace Laws

variable {t : Seat} (h : t.Laws s y)

include h

theorem basis_glaze :
    Glaze (width s) (-cost s / 4) (basis (t.chart s y)) :=
  ⟨.matrix fun i j => (h.glaze.uniform.entry i j).ofK,
   fun X hx i j => ((h.glaze.price X hx).entry i j).ofK⟩

theorem basis_det (Z) : (basis (t.chart s y) Z).det = 1 :=
  ((algebraMap K KC).map_det _).symm.trans (by rw [h.det, map_one])

variable [ArcTheory]

theorem inv_glaze : Glaze (width s) (-cost s) (fun Z => (basis (t.chart s y) Z)⁻¹) := by
  refine ⟨h.basis_glaze.uniform.inv_matrix (p := 0) (fun Z => by rw [h.basis_det]; exact .one),
    fun X hx => ?_⟩
  rw [Matrix.inv_def, h.basis_det, Ring.inverse_one, one_smul]
  apply (h.basis_glaze.price X hx).adjugateZ.mono
  rw [Fintype.card_fin]
  push_cast
  rarith [cost_nonneg s]

theorem price_inv (hx : X ∈ center) :
    Price (-cost s) (t.frame s y (t.target s y X)).g⁻¹ := by
  rw [frame_target]
  exact h.inv_glaze.price _ (snap_center hx)

variable [FilterTheory] [TransferTheory]

theorem rough (hx : X ∈ center) : Rough (-cost s) (t.frame s y (t.target s y X)) := by
  rw [frame_target]
  exact h.basis_glaze.rough (width_pos s).le (by eprice [s.weight_pos]) (snap_center hx)

theorem suited [Cal.Laws K K] [Cal.Laws K KC] : Suited Lifts (t.frame s y) := by
  have go {f : X4 → KC} {a} (g : Glaze (width s) a f) :
      Lifts (fun X => f (t.back s y X)) :=
    g.uniform.lifts.comp h.back (Set.mapsTo_univ ..)
  have hw := (width_pos s).le
  exact ⟨fun Z => unimod_jac h.reg (h.det _),
   fun i j => go (h.basis_glaze.entry i j),
   fun k i j => go ((h.basis_glaze.entry i j).D hw k),
   fun k l i j => go (((h.basis_glaze.entry i j).D hw l).D hw k),
   fun i j => go (h.inv_glaze.entry i j)⟩

end Laws

abbrev floorWidth (s : Stage) := s.fy (s.v 1)

def Distant (s : Stage) (y : K) : Set X4 :=
  {X | s.site (-y) X ∉ center}

theorem floor_pos (s : Stage) : 0 ≤ floorWidth s := by eprice [s.weight_pos]

theorem distant_disc [ArcTheory] (hs : s.Valid) (hy : Price (-s.pitchR) y)
    {Z} (hz : Z ∈ Distant s y) : disc (floorWidth s) Z ⊆ Distant s y := by
  intro Y hY cen
  have hp := hs.frame.plane
  have u : UniformZ (s.fy s.geom) s.ξ := ⟨hp.ξ_reg.lifts, hp.ξ_reg.hol⟩
  have p : Price 0 s.ξ := by
    intro x
    obtain ⟨_, r, _, d⟩ := Marking.plane hp x
    have := d.price.mul r.price
    rwa [Plane.d, div_mul_cancel₀ _ r.ne_zero, add_zero] at this
  have h : High (floorWidth s) (Y-Z) := hY
  have g := hy.neg.mul ((u.high_sub p (h.apply 3)).price)
  have d : Price 0 (s.site (-y) Y 2 - s.site (-y) Z 2) := by
    change Price 0 (Y 2 + -y * s.ξ (Y 3) - (Z 2 + -y * s.ξ (Z 3)))
    rw [add_sub_add_comm, ← mul_sub]
    exact ((h.apply 2).price.mono (floor_pos _)).add (g.mono (by eprice [s.weight_pos]))
  have := (show Price 0 (s.site (-y) Y 2) from cen).sub d
  rw [sub_sub_cancel] at this
  exact hz this

end Seat

/-! ## Receipts, for solved metric coefficients

At positive grade we want the wallet predicate on the jet formed
by the recipe, in each seat. We infer this from a simpler receipt
on the metric field. It records the packet wallet near, and a crude
price threshold outside. It is for a particular choice of markings
(i.e., ticket).

Distant points are sampled as constants, so we can always use
the quiet (zero axial residue) budget there. Virgin input fields
(pre) can meet even the most stringent price requirement; thus we
just ask for more there.
-/

open Seat Prim.Window

variable {A : Type}

namespace Place

structure Receipt (P : Place A) (s : Stage) (T : Ticket) (pre : Prop)
    (a : ℝ) (u : MF) : Prop where
  near : P.Expense s T pre a (s.siteF P.y u)
  far (Z) (hZ : Z ∈ Distant s P.y) (p : ℝ) (h : ¬ T.Pure →
    p ≤ a + 318 * fee s ∨ (pre ∧ p ≤ a + 378 * fee s)) :
    Price p (u Z)

namespace Receipt

variable {P : Place A} {T : Ticket} {pre : Prop} {a b : ℝ} {u v : MF}

theorem mono (hu : P.Receipt s T pre a u) (h : b ≤ a) : P.Receipt s T pre b u := by
  refine ⟨hu.near.mono h, fun Z hZ p hp => hu.far Z hZ p fun ht => ?_⟩
  exact (hp ht).imp (fun q => q.trans (by rarith [h]))
    (And.imp_right fun q => q.trans (by rarith [h]))

variable [PacketTheory]

theorem zero : P.Receipt s T pre a 0 := by
  refine ⟨?_, fun _ _ _ _ => .zero⟩
  have e : s.siteF P.y (0 : MF) = 0 := by
    funext X
    rw [Plane.siteF, Pi.zero_apply, mul_zero, zero_mul]
    rfl
  rw [e]; exact fun _ _ _ _ => .zero

theorem add (hu : P.Receipt s T pre a u) (hv : P.Receipt s T pre a v) :
    P.Receipt s T pre a (u+v) := by
  refine ⟨?_, fun _ _ _ hp => (hu.far _ ‹_› _ hp).add (hv.far _ ‹_› _ hp)⟩
  have e : s.siteF P.y (u+v) = s.siteF P.y u + s.siteF P.y v := by
    funext X
    rw [Plane.siteF, Pi.add_apply, mul_add, add_mul]
    rfl
  rw [e]
  exact fun X hx i j => (hu.near X hx i j).add (hv.near X hx i j)

variable {note : A → Note}

omit [PacketTheory] in
theorem weaken (hu : P.Receipt s T True a u) (hs : s.Valid) (hp : P.Fit s note) :
    P.Receipt s T pre a u :=
  ⟨fun X hx i j => (hu.near X hx i j).weaken (hp.ok hs X),
   fun Z hZ p h => hu.far Z hZ p (fun ht => (h ht).imp id (And.imp_left fun _ => trivial))⟩

end Receipt
end Place

/-- Index an individual scalar entry of a jet. -/
inductive Comp
  | g (i j : Four)
  | d (k i j : Four)
  | dd (k l i j : Four)

section
variable {R S : Type}

def Comp.val : Comp → MJ R → R
  | .g i j, v => v.g i j
  | .d k i j, v => v.dg k i j
  | .dd k l i j, v => v.ddg k l i j

def Comp.order : Comp → ℕ
  | .g .. => 0
  | .d .. => 1
  | .dd .. => 2

omit [Zoom] [Request] [Design] [Forecast]
theorem Comp.map (i) (v : MJ R) (f : R → S) :
    i.val (v.map f) = f (Comp.val i v) := by cases i <;> rfl

theorem Paired.val {r : R → S → Prop} {v v'} (h : Paired r v v') (i : Comp) :
    r (i.val v) (i.val v') := by
  cases i
  · exact h.base ..
  · exact h.d ..
  · exact h.dd ..

end

omit [Request] [Design] [Forecast] in
theorem Rough.val {a : ℝ} {v : MJ KC} (h : Rough a v) (i : Comp) : Price a (i.val v) := by
  cases i
  · exact h.1 ..
  · exact h.2.1 ..
  · exact h.2.2 ..

namespace Place

/-- Scalar component of a spacetime jet, pulled in one seat. -/
def look (P : Place A) (s : Stage) (t : Seat) (i : Comp)
    (v : X4 → MJ KC) (Z : X4) : KC :=
  i.val ((t.frame s P.y Z).pull (v Z))

variable {P : Place A} {T : Ticket} {pre : Prop} {a p : ℝ}
  {u : MF} {note : A → Note} {t : Seat}

theorem expense_actual [PacketTheory]
    (hu : P.Expense s T pre a u)
    (ok : (P.window s X).Ok) (hx : X ∈ center) (c : Comp) :
    (P.window s X).Wallet T pre (a - c.order * s.bandN)
      (fun Y => c.val (actual u Y)) := by
  cases c with
  | g i j =>
    rw [Comp.order, Nat.cast_zero, zero_mul, sub_zero]
    exact hu X hx i j
  | d k i j =>
    simp only [Comp.order, Nat.cast_one, one_mul]
    exact (hu X hx i j).der ok (price_dir k)
  | dd k l i j =>
    rw [Comp.order, Nat.cast_ofNat, two_mul, ← sub_sub]
    exact ((hu X hx i j).der ok (price_dir l)).der ok (price_dir k)

section

variable [Cal.City K] [Cal.Laws K K] [Cal.Laws K KC]

theorem look_actual (h : t.Laws s P.y) (hu : Reg u) (c : Comp) :
    P.look s t c (actual u) ∘ t.target s P.y =
      fun X => c.val (actual (EE.Spot.pull (t.chart s P.y) u) (t.snap X)) := by
  funext X
  rw [actual_pull h.reg hu, chart_snap, Function.comp_apply, look, frame_target]

end

variable [ArcTheory] [TransferTheory] [FilterTheory]

omit [TransferTheory] [FilterTheory] in
theorem distant_D (hs : s.Valid) (hp : P.Fit s note)
    {f : X4 → KC} (h : UniformZ (floorWidth s) f)
    (hf : ∀ Z ∈ Distant s P.y, Price a (f Z)) (i) :
    ∀ Z ∈ Distant s P.y, Price (a - floorWidth s) (Cal.D i f Z) := by
  intro Z hZ
  have := (h.hol Z).price_difZ_disc (fun _ hx => hf _ (distant_disc hs hp.y hZ hx))
    mem_disc_self (price_dir i)
  rwa [add_zero] at this

theorem Receipt.distant_rough (hu : P.Receipt s T pre a u)
    (hs : s.Valid) (hp : P.Fit s note) (un : UniformZ (floorWidth s) u)
    (h : ¬ T.Pure → p ≤ a + 318 * fee s ∨ (pre ∧ p ≤ a + 378 * fee s))
    {Z} (hZ : Z ∈ Distant s P.y) :
    Rough (p - floorWidth s - floorWidth s) (actual u Z) :=
  let g i j Y hy := (hu.far _ hy _ h).entry i j
  let d k i j := distant_D hs hp (un.entry i j) (g i j) k
  ⟨fun i j => (g i j Z hZ).mono (by rarith [floor_pos s]),
   fun k i j => (d k i j Z hZ).mono (by rarith [floor_pos s]),
   fun k l i j => distant_D hs hp ((un.entry i j).difZ_dir _) (d l i j) k Z hZ⟩

variable [PacketTheory]

omit [Request] [Design] [Forecast] [ArcTheory] [FilterTheory] [TransferTheory] in
theorem wallet_constant {W : Window} (ok : W.Ok) {z : KC}
    (hp : ∀ p, (¬ T.Pure → p ≤ a + 312 * W.fee ∨ (pre ∧ p ≤ a + 372 * W.fee)) →
      Price p z) : W.Wallet T pre a (fun _ => z) := by
  by_cases h : pre
  · by_cases ht : T.Pure
    · have e : z = 0 := by
        exact zero_of_price (fun p => hp p (fun e => (e ht).elim))
      rw [e]; exact .zero
    exact Wallet.easy ok ht (.const ..)
      (fun _ _ => hp _ (fun _ => .inr ⟨h, le_rfl⟩))
  · have e : pre = False := eq_false h
    rw [e]
    exact Wallet.soft_in ok (Quiet.const _ _) (.const ..)
      (fun _ _ p h => hp p (fun e => .inl (h e)))

variable [Cal.City K] [Cal.Laws K K] [Cal.Laws K KC]

theorem Receipt.jet (hu : P.Receipt s T pre a u)
    (hs : s.Valid) (hp : P.Fit s note) (un : UniformZ (floorWidth s) u)
    (h : t.Laws s P.y) (ht : t.Used s P.y) (hx : X ∈ center) (c : Comp) :
    (P.window s X).Wallet T pre (a - c.order * s.bandN)
      (P.look s t c (actual u) ∘ t.target s P.y) := by
  have ok := hp.ok hs X
  cases t with
  | near =>
    rw [look_actual h ⟨_, un⟩]
    exact expense_actual hu.near ok hx c
  | far Z =>
    refine wallet_constant (z := P.look s (.far Z) c (actual u) Z) ok fun p cp => ?_
    have budget : floorWidth s + floorWidth s + 4 * cost s ≤ fee s := by eprice [s.weight_pos]
    have j := hu.distant_rough hs hp un (p := p + fee s) ?_ ht
    · exact ((j.pull (cost_nonneg s) (h.rough hx)).val c).mono (by rarith [budget])
    · have z := mul_nonneg (Nat.cast_nonneg (α := ℝ) c.order) (Marking.n_pos s).le
      change ∀ _, p ≤ a - ↑c.order * s.bandN + 312 * fee s ∨ _ at cp
      intro e
      refine (cp e).imp (fun hp => ?_) (And.imp_right fun hp => ?_)
      · rarith [hp, z, fee_nonneg s]
      · change p ≤ _ + 372 * fee s at hp
        rarith [hp, z, fee_nonneg s]

section Background

variable [ProfileTheory] {G : Rest}

omit [ArcTheory] [TransferTheory] [FilterTheory] [Cal.City K] [Cal.Laws K K] [Cal.Laws K KC]
  [ProfileTheory] in
theorem snap_slow {f : X4 → KC} (g : Glaze (width s) a f) (hx : X ∈ center)
    (t : Seat) : (P.window s X).Slow a (f ∘ t.snap) := by
  cases t
  · exact g.slow (width_lt s) hx
  · exact Slow.const (g.price 0 (Price.zero (A := K)))

theorem slow_jet (hs : s.Valid) (hg : s.Timber G)
    (h : t.Laws s P.y) (hx : X ∈ center) (c : Comp) :
    (P.window s X).Slow (-(c.order * s.bandN))
      (P.look s t c (actual (G.pen s.α).gc) ∘ t.target s P.y) := by
  rw [look_actual h (penCoat hs hg).toValid.field.reg_gc]
  have g := h.bg hg
  have w := (width_pos s).le
  have v := (width_lt s).le
  cases c with
  | g i j =>
    rw [Comp.order, Nat.cast_zero, zero_mul, neg_zero]
    exact snap_slow (g.entry i j) hx t
  | d k i j =>
    rw [Comp.order, Nat.cast_one, one_mul]
    exact snap_slow (((g.entry i j).D w k).mono (by rarith [v])) hx t
  | dd k l i j =>
    rw [Comp.order, Nat.cast_ofNat]
    exact snap_slow ((((g.entry i j).D w l).D w k).mono (by rarith [v])) hx t

omit [ArcTheory] [TransferTheory] [FilterTheory] [Cal.City K] [Cal.Laws K K] [Cal.Laws K KC] in
theorem slow_mu (hs : s.Valid) (hg : s.Timber G) (hp : P.Fit s note)
    (hx : X ∈ center) (t : Seat) :
    (P.window s X).Slow 0 ((G.pen s.α).mu ∘ t.target s P.y) := by
  have co := penCoat hs hg
  cases t with
  | near =>
    have c := siteCoat hs hp.y hg
    have e : (G.pen s.α).mu ∘ near.target s P.y = ((G.pen s.α).site s.toPlane P.y).mu :=
      (funext (co.toValid.field.site_mu hs.frame.plane P.y)).symm
    rw [e]
    exact Glaze.slow
      ⟨c.field.mu.uniform.mono' (max_le (radial_le s) le_rfl),
       fun X _ => (c.toValid.fieldCost.mu X).price⟩ (width_lt s) hx
  | far Z => exact Slow.const (co.toValid.fieldCost.mu Z).price

omit [Cal.City K] [Cal.Laws K K] [Cal.Laws K KC] [TransferTheory] [FilterTheory] in
theorem slow_di (hs : s.Valid) (hg : s.Timber G) (h : t.Laws s P.y)
    (hx : X ∈ center) :
    (P.window s X).Slow 0
      (fun Y => ((G.pen s.α).gc (t.target s P.y Y)).det⁻¹) := by
  have co := penCoat hs hg
  have d (Z) :
      ((G.pen s.α).gc (t.chart s P.y Z)).det =
        (EE.Spot.pull (t.chart s P.y) (G.pen s.α).gc Z).det := by
    rw [EE.Spot.pull_det, show (EE.Spot.jac KC _ Z).det = 1 from h.basis_det Z, one_pow, one_mul]
  simp only [← chart_snap]
  refine snap_slow (f := fun Z => ((G.pen s.α).gc (t.chart s P.y Z)).det⁻¹)
    (P := P) (a := 0) (X := X) ?_ hx t
  have u : UniformZ (width s) (fun Z => ((G.pen s.α).gc (t.chart s P.y Z)).det) := by
    rw [funext d]; exact (h.bg hg).uniform.det
  exact ⟨u.inv fun _ => co.toValid.fieldCost.det _, fun _ _ =>
    ((co.toValid.fieldCost.det _).inv.price).mono (by rw [neg_zero])⟩

end Background

end Place

/-! ## Screening

The jets we start with are components with bands, hence
screened in the seat. We need this property after actual pullback.
-/

section

variable [PacketTheory]

def screenView (N : ℝ) (X : X4) :
    View (RingHom.id _) (fun f => Screen N f X) where
  Shows Z f a := Screen N f X ∧ f Z = a
  zero _ := ⟨.const .., rfl⟩
  add h k := ⟨h.1.add k.1, congrArg₂ _ h.2 k.2⟩
  mul hf h := ⟨hf.mul h.1, congrArg _ h.2⟩

omit [Request] [Design] [Forecast] in
theorem shows_screen {N : ℝ} {f g : X4 → KC}
    (h : ∀ Z, (screenView N X).Shows Z f (g Z)) :
    Screen N g X := by
  rw [← funext (fun Z => (h Z).2)]
  exact (h X).1

omit [Request] [Design] [Forecast] in
theorem screen_pull {N : ℝ} {v L : X4 → MJ KC}
    (hv : ∀ c : Comp, Screen N (fun Y => c.val (v Y)) X)
    (h : Suited (fun f => Screen N f X) L) (c : Comp) :
    Screen N (fun Y => c.val ((L Y).pull (v Y))) X :=
  have g (Y) : Paired ((screenView N X).Shows Y) (bundle v) (v Y) :=
    ⟨fun _ _ => ⟨hv (.g ..), rfl⟩,
     fun _ _ _ => ⟨hv (.d ..), rfl⟩,
     fun _ _ _ _ => ⟨hv (.dd ..), rfl⟩⟩
  shows_screen (fun Y => ((screenView N X).pull h (g Y)).val c)

variable [ArcTheory] [TransferTheory] [FilterTheory] [Cal.Laws K K] [Cal.Laws K KC]

namespace Place

variable {P : Place A} {t : Seat} (h : t.Laws s P.y) (hx : X ∈ center)

include h hx

theorem suited_screen :
    Suited (fun f => Screen s.bandN f X) (t.frame s P.y ∘ t.target s P.y) := by
  simp only [Function.comp_def, frame_target]
  have go {f a} (g : Glaze (width s) a f) : Screen s.bandN (f ∘ t.snap) X :=
    (snap_slow (P := P) g hx t).screen
  have g := h.basis_glaze
  have w := (width_pos s).le
  exact ⟨fun Z => unimod_jac h.reg (h.det _),
   fun i j => go (g.entry i j),
   fun k i j => go ((g.entry i j).D w k),
   fun k l i j => go (((g.entry i j).D w l).D w k),
   fun i j => go (h.inv_glaze.entry i j)⟩

theorem screen_look {v : X4 → MJ KC}
    (hv : ∀ c : Comp, Screen s.bandN (fun Y => c.val (v (t.target s P.y Y))) X) (c : Comp) :
    Screen s.bandN (P.look s t c v ∘ t.target s P.y) X :=
  screen_pull hv (suited_screen h hx) c

end Place

end

omit [Request] [Design] [Forecast] in
theorem Window.Wallet.small [PacketTheory] {W : Window} (ok : W.Ok) {T : Ticket} {pre : Prop}
    {a : ℝ} {f : X4 → KC} (sf : Screen W.N f W.X)
    (hf : ∀ p, (¬ T.Pure → p ≤ a + 372*W.fee) → ∀ Y ∈ disc 0 W.X, Price p (f Y)) :
    W.Wallet T pre a f := by
  refine ⟨sf, ?_⟩
  intro k p h
  obtain ⟨Y, hy, bad⟩ := h.point sf
  obtain ⟨ht, hb⟩ := Classical.not_imp.mp (show ¬(¬ T.Pure → p ≤ a + 372*W.fee)
    from fun hp => bad (hf p hp Y hy))
  exact Paid.easy ok.fee ht (le_of_not_ge hb)

omit [Request] [Design] [Forecast] in
theorem Window.Wallet.change [PacketTheory] {W : Window} (ok : W.Ok) {T : Ticket} {pre : Prop}
    {a : ℝ} {f g : X4 → KC} (hg : W.Wallet T pre a g)
    (sf : Screen W.N f W.X)
    (hf : ∀ p, (¬ T.Pure → p ≤ a + 372*W.fee) → ∀ Y ∈ disc 0 W.X, Price p (f Y - g Y)) :
    W.Wallet T pre a f := by
  have hd : Screen W.N (f-g) W.X := by
    change Screen W.N (fun x => f x - g x) W.X
    simpa only [neg_one_mul,
      ← sub_eq_add_neg] using sf.add ((Screen.const _ (-1 : KC) _).mul hg.screen)
  simpa only [sub_add_cancel] using (Wallet.small ok hd hf).add hg

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [PacketTheory]
  [Cal.Laws K K] [Cal.Laws K KC] [Cal.City K]

namespace Place

variable {P : Place A} {t : Seat} {T : Ticket} {pre : Prop} {note : A → Note}
  {u : MF} {a : ℝ}

theorem Receipt.with_error
    (hu : P.Receipt s T pre a u)
    (hs : s.Valid) (hp : P.Fit s note) (un : UniformZ (floorWidth s) u)
    (h : t.Laws s P.y) (ht : t.Used s P.y) (hx : X ∈ center)
    {z : X4 → KC} (hz : (P.window s X).Slow 0 (z ∘ t.target s P.y))
    {v : X4 → MJ KC}
    (hv : ∀ c : Comp, Screen s.bandN (fun Y => c.val (v (t.target s P.y Y))) X)
    (err : ∀ p, (¬ T.Pure → p ≤ a + 373 * fee s) →
      ∀ Z, defect (z Z) p (v Z) (actual u Z))
    (c : Comp) :
    (P.window s X).Wallet T pre (a - c.order * s.bandN)
      (P.look s t c v ∘ t.target s P.y) := by
  have g := hz.wallet (hu.jet hs hp un h ht hx c)
  rw [zero_add] at g
  refine Wallet.change (hp.ok hs X) g (screen_look h hx hv c) ?_
  intro p cp Y hY
  have b : 4 * cost s ≤ fee s := by eprice [s.weight_pos]
  have hp' (ht : ¬ T.Pure) : p + 4 * cost s ≤ a + 373 * fee s := by
    have g : p ≤ a - c.order * s.bandN + 372 * fee s := cp ht
    have z := mul_nonneg (Nat.cast_nonneg (α := ℝ) c.order) (Marking.n_pos s).le
    rarith [b, g, z]
  have d := (err _ hp' (t.target s P.y Y)).pull (cost_nonneg s)
    (h.rough (central_disc hx le_rfl hY))
  rw [add_sub_cancel_right] at d
  exact Paired.val d c

end Place

end

/-! ## Density wallet and crude prices in the original frame

The algebra gives the packet wallet at each used seat. This is
before dressing (temporal phase correction). For a hard solve
near the site it will suffice to feed in its near-seat conclusion.
For soft and nonmatching hard labels we use instead a crude price,
converted back from all seats. We also record here the rough price
conversion for metric and current.
-/

namespace Place

def seeDen (P : Place A) (s : Stage) (t : Seat) (f : MF) (Z : X4) : Square KC :=
  (t.frame s P.y Z).g⁻¹ * f Z * ((t.frame s P.y Z).g⁻¹)ᵀ

abbrev Current := X4 → Four → KC

def seeCur (P : Place A) (s : Stage) (t : Seat) (f : Current) (Z : X4) : Four → KC :=
  (t.frame s P.y Z).g⁻¹ *ᵥ f Z

def Bill (P : Place A) (s : Stage) (T : Ticket) (pre : Prop) (a : ℝ)
    (f : MF) : Prop :=
  ∀ t : Seat, t.Used s P.y →
    P.Expense s T pre (a - 2*s.bandN) (P.seeDen s t f ∘ t.target s P.y)

/-- Central seat field has only packets with zero axial residue. -/
def Quiet (P : Place A) (s : Stage) (f : MF) :=
  ∀ X ∈ center, ∀ i j, (P.window s X).Quiet (fun Y => f Y i j)

section Matrix

omit [Request] [Design] [Forecast]

variable {v M : Square KC} {p r : ℝ}

theorem price_pull (hp : Price p v) (hr : Price (-r) M) :
    Price (p - 2*r) (EE.pull M v) :=
  have ht : Price (-r) Mᵀ := fun i j => hr.entry j i
  ((ht.matMul hp).matMul hr).mono (by rarith)

theorem price_of_pull (hp : Price p (EE.pull M v))
    (hr : Price (-r) M⁻¹) (hd : M.det = 1) : Price (p - 2*r) v := by
  have h := price_pull hp hr
  have e := Matrix.mul_nonsing_inv M (hd.symm ▸ isUnit_one)
  rwa [EE.pull, EE.pull, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.transpose_mul, e, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h

theorem price_of_den (hp : Price p (M⁻¹ * v * M⁻¹ᵀ))
    (hr : Price (-r) M) (hd : M.det = 1) : Price (p - 2*r) v := by
  have ht : Price (-r) Mᵀ := fun i j => hr.entry j i
  have h := (hr.matMul hp).matMul ht
  have e := Matrix.mul_nonsing_inv M (hd.symm ▸ isUnit_one)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.transpose_mul, e, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h
  exact h.mono (by rarith)

end Matrix

variable {P : Place A} {t : Seat} {T : Ticket} {pre : Prop} {note : A → Note}
  {a p : ℝ} {u f : MF}

structure Ready (P : Place A) (s : Stage) : Prop where
  ok (X : X4) : (P.window s X).Ok
  laws (t : Seat) : t.Laws s P.y

theorem Fit.ready [PlaneTheory] [ProfileTheory] [Cal.City K] [Cal.Laws K K]
    (hp : P.Fit s note) (hs : s.Valid) : P.Ready s :=
  ⟨hp.ok hs, Seat.laws hs hp.y⟩

def siteMatrix (P : Place A) (s : Stage) (X : X4) :=
  basis (near.chart s P.y) X

namespace Ready

variable (r : P.Ready s)

include r

theorem det_site (X) : (P.siteMatrix s X).det = 1 :=
  (r.laws near).basis_det X

theorem site_price (hx : X ∈ center) : Price (-cost s) (P.siteMatrix s X) :=
  ((r.laws near).basis_glaze.price _ hx).mono (by rarith [cost_nonneg s])

theorem frame_price (hx : X ∈ center) :
    Price (-cost s) (t.frame s P.y (t.target s P.y X)).g := by
  rw [frame_target]
  exact ((r.laws t).basis_glaze.price _ (snap_center hx)).mono (by rarith [cost_nonneg s])

theorem frame_det (Z) : (t.frame s P.y Z).g.det = 1 :=
  (r.laws t).basis_det _

theorem to_site (hx : X ∈ center) (hu : Price p (u (s.site P.y X))) :
    Price (p - 2 * cost s) (s.siteF P.y u X) :=
  price_pull hu (r.site_price hx)

theorem from_site [ArcTheory] (hx : X ∈ center) (hu : Price p (s.siteF P.y u X)) :
    Price (p - 2 * cost s) (u (s.site P.y X)) :=
  price_of_pull hu ((r.laws near).inv_glaze.price _ hx) (r.det_site X)

theorem from_den (hx : X ∈ center) (hf : Price p (P.seeDen s t f (t.target s P.y X))) :
    Price (p - 2 * cost s) (f (t.target s P.y X)) :=
  price_of_den hf (r.frame_price hx) (r.frame_det _)

theorem near_den (f : MF) :
    P.seeDen s near f ∘ near.target s P.y = s.siteDen P.y f := by
  funext X
  have e := EE.inv_map (algebraMap K KC)
    (((r.laws near).det X).symm ▸ isUnit_one)
  rw [Function.comp_apply, seeDen, frame_target]
  change (P.siteMatrix s X)⁻¹ * f (s.site P.y X) * (P.siteMatrix s X)⁻¹ᵀ = _
  have b : (P.siteMatrix s X)⁻¹ = _ := e
  rw [b]
  rfl

end Ready

theorem Bill.near (b : P.Bill s T pre a f) (r : P.Ready s) :
    P.Expense s T pre (a - 2 * s.bandN) (s.siteDen P.y f) := by
  rw [← r.near_den]
  exact b _ trivial

private theorem room (s : Stage) : 2 * s.bandN + 2 * cost s ≤ fee s := by
  eprice [s.weight_pos]

private theorem room' (s : Stage) : 2 * cost s ≤ fee s := by
  eprice [s.weight_pos]

variable [PacketTheory]

theorem Receipt.coarse [ArcTheory]
    (hu : P.Receipt s T pre a u) (r : P.Ready s) :
    Price (a - 2 * fee s) u := by
  intro Z
  obtain ⟨t, ht, X, hx, rfl⟩ := cover s P.y Z
  cases t with
  | near =>
    have g : Price (a - fee s) (s.siteF P.y u X) := fun i j =>
      (hu.near X hx i j).coarse (r.ok X)
    exact (r.from_site hx g).mono (by rarith [room' s])
  | far W => exact hu.far W ht _ (fun _ => .inl (by rarith [fee_nonneg s]))

theorem Bill.coarse (b : P.Bill s T pre a f) (r : P.Ready s) :
    Price (a - 2 * fee s) f := by
  intro Z
  obtain ⟨t, ht, X, hx, rfl⟩ := cover s P.y Z
  have g : Price (a - 2*s.bandN - fee s) (P.seeDen s t f (t.target s P.y X)) :=
    fun i j => (b t ht X hx i j).coarse (r.ok X)
  exact (r.from_den hx g).mono (by rarith [room s])

theorem Bill.soft (b : P.Bill s T True a f) (r : P.Ready s)
    (hq : P.Quiet s (s.siteDen P.y f)) (hp : ¬ T.Pure → p ≤ a + 322*fee s) :
    Price p f := by
  intro Z
  obtain ⟨t, ht, X, hx, rfl⟩ := cover s P.y Z
  have q : P.Quiet s (P.seeDen s t f ∘ t.target s P.y) := by
    cases t with
    | near => rw [r.near_den]; exact hq
    | far W =>
      intro _ _ i j
      exact Window.Quiet.const _ (P.seeDen s (.far W) f W i j)
  have g : Price (p + 2*cost s) (P.seeDen s t f (t.target s P.y X)) := by
    intro i j
    apply (b t ht X hx i j).soft_out (r.ok X) (q X hx i j)
    intro ht
    change _ ≤ _ + 323 * fee s
    rarith [hp ht, room s]
  simpa only [add_sub_cancel_right] using r.from_den hx g

theorem Receipt.soft (r : P.Ready s) (su : Seen s (s.siteF P.y u))
    (hq : P.Quiet s (s.siteF P.y u))
    (hu : ∀ p, (¬ T.Pure → p ≤ a + 318*fee s) → Price p u) :
    P.Receipt s T False a u := by
  refine ⟨fun X hx i j => ?_, fun Z _ p hp => ?_⟩
  · refine Wallet.soft_in (r.ok X) (hq X hx i j) (su X hx i j) ?_
    intro Y hy p hp
    have du := hu (p + 2 * cost s) (fun ht => by
      have h : p ≤ a + 312 * fee s := hp ht
      rarith [h, room' s, fee_nonneg s])
    have g := r.to_site (central_disc hx le_rfl hy) (du.apply _)
    rw [add_sub_cancel_right] at g
    exact g.entry i j
  · exact (hu p (fun ht => (hp ht).elim id (fun e => e.1.elim))).apply Z

theorem Receipt.easy (r : P.Ready s) (su : Seen s (s.siteF P.y u)) (ht : ¬ T.Pure)
    (hu : Price (a + 378 * fee s) u) : P.Receipt s T pre a u := by
  refine ⟨fun X hx i j => ?_, fun Z _ p hp => ?_⟩
  · refine Wallet.easy (r.ok X) ht (su X hx i j) (fun Y hy => ?_)
    have g := r.to_site (central_disc hx le_rfl hy) (hu.apply _)
    exact (g.entry i j).mono (show a + 372 * fee s ≤ _ by rarith [room' s, fee_nonneg s])
  · exact (hu.apply Z).mono ((hp ht).elim (fun g => by rarith [g, fee_nonneg s]) And.right)

theorem price_cur (r : P.Ready s) {v : Current}
    (hv : ∀ t : Seat, t.Used s P.y → ∀ X ∈ center, ∀ i,
      (P.window s X).Wallet T pre p (fun Y => P.seeCur s t v (t.target s P.y Y) i)) :
    Price (p - 2 * fee s) v := by
  intro Z
  obtain ⟨t, ht, X, hx, rfl⟩ := cover s P.y Z
  have g : Price (p - fee s) (P.seeCur s t v (t.target s P.y X)) :=
    fun i => (hv t ht X hx i).coarse (r.ok X)
  have h := (r.frame_price (t := t) hx).mulVec g
  rw [seeCur, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((r.frame_det _).symm ▸ isUnit_one), Matrix.one_mulVec] at h
  exact h.mono (by rarith [room' s, fee_nonneg s])

theorem Ready.seen [ArcTheory] [TransferTheory] [FilterTheory] [Cal.Laws K K] [Cal.Laws K KC]
    (r : P.Ready s) (su : Seen s (s.centered P.y u)) :
    Seen s (s.siteF P.y u) := by
  intro X hx i j
  let v : X4 → MJ KC := fun Z => ⟨u Z, fun _ => u Z, fun _ _ => u Z⟩
  have hv (c : Comp) : Screen s.bandN (fun Y => c.val (v (near.target s P.y Y))) X := by
    cases c with
    | g i j => exact su X hx i j
    | d k i j => exact su X hx i j
    | dd k l i j => exact su X hx i j
  have g := screen_look (r.laws near) hx hv (.g i j)
  simp only [Function.comp_def, look, frame_target] at g
  exact g

end Place

/-! ## Dressing is free -/

def sticker (s : Stage) (δ : K) (Z : X4) := KC.phase (δ * s.frame.t Z)

section

variable {δ y : K}
variable [PlaneTheory]

private theorem price_W_sub (hs : s.Valid) {x y : K} (h : Price 0 (x-y)) :
    Price 0 (s.W x - s.W y) := by
  have p := hs.frame.plane.bounds
  have e : s.W x - s.W y =
      ((s.W x - 2*s.c*x) - (s.W y - 2*s.c*y)) + 2*s.c*(x-y) := by ring
  rw [e]
  refine ((p.W x).price.sub (p.W y).price).add ?_
  have hp : ExactPrice 0 s.c := p.c.exactPrice
  ezprice [hp, h]

private theorem t_disc (hs : s.Valid) (hy : Price (-s.pitchR) y)
    {Z} (h : High (width s) (Z-X)) :
    High 0 (s.frame.t (s.site y Z) - s.frame.t (s.site y X)) := by
  change High 0 (s.α*s.ct*(Z 0 + y*s.W (Z 3)) + s.τ * Z 3 -
    (s.α*s.ct*(X 0 + y*s.W (X 3)) + s.τ * X 3))
  rw [add_sub_add_comm, ← mul_sub, add_sub_add_comm, ← mul_sub, ← mul_sub]
  have h₀ : High (width s) (Z 0 - X 0) := h.apply _
  have h₃ : High (width s) (Z 3 - X 3) := h.apply _
  have hw := price_W_sub hs (h₃.price.mono (width_pos s).le)
  have a : Price _ s.ct := hs.frame.drift.ct_price
  have t : Price _ s.τ := hs.frame.drift.τ_price
  ezprice [s.weight_pos, hw, h₀, hy, alpha_price s, h₃, a, t]

variable [ElemTheory]

theorem sticker_site (hs : s.Valid) (hy : Price (-s.pitchR) y)
    (hd : Price 0 δ) :
    UniformZ (width s) (sticker s δ ∘ s.site y) := by
  have b := (hs.frame.plane.geometry.site_uniform y).linear' s.frame.tLin
  have c : UniformZ (width s) (fun X => δ * s.frame.t (s.site y X)) :=
    .mul' (.const _) (b.mono' (by eprice [s.weight_pos]))
  refine UniformZ.phase.comp c (fun X Z h => ?_)
  change High 0 (_ - _)
  rw [← mul_sub]
  simpa only [zero_add] using hd.mul_high (t_disc hs hy h)

theorem sticker_uniform (hs : s.Valid) (hd : Price 0 δ) :
    UniformZ (width s) (sticker s δ) := by
  have e : s.site 0 = id := funext s.site_zero
  simpa only [e, Function.comp_id] using sticker_site hs .zero hd

theorem dress_uniform (hs : s.Valid) (hd : Price 0 δ)
    {u : MF} (hu : UniformZ (floorWidth s) u) :
    UniformZ (floorWidth s) (s.frame.modulate δ u) :=
  ((sticker_uniform hs hd).mono' (by eprice [s.weight_pos])).smul hu

namespace Place

variable [PacketTheory]
  {P : Place A} {T : Ticket} {pre : Prop} {a : ℝ} {u : MF}

theorem sticker_slow (hs : s.Valid) (hy : Price (-s.pitchR) P.y)
    (hd : Price 0 δ) (t : Seat) (X) :
    (P.window s X).Slow 0 (sticker s δ ∘ t.target s P.y) := by
  cases t with
  | near =>
    have g := sticker_site hs hy hd
    exact ⟨⟨_, width_lt s, g.lifts.mono (Set.subset_univ _), fun Y _ => g.hol Y⟩,
      fun _ _ => Price.phase _⟩
  | far Z => exact Slow.const (Price.phase (δ*s.frame.t Z))

theorem Receipt.modulate (hu : P.Receipt s T pre a u)
    (hs : s.Valid) (hy : Price (-s.pitchR) P.y) (hd : Price 0 δ) :
    P.Receipt s T pre a (s.frame.modulate δ u) := by
  constructor
  · have e : s.siteF P.y (s.frame.modulate δ u) =
        fun X => (sticker s δ ∘ Seat.near.target s P.y) X • s.siteF P.y u X := by
      funext X
      rw [Plane.siteF, Frame.modulate, Matrix.mul_smul, Matrix.smul_mul]
      rfl
    rw [e, ← zero_add a]
    exact hu.near.mul (fun X _ => sticker_slow hs hy hd Seat.near X)
  · intro Z hZ p hp
    rw [Frame.modulate, ← zero_add p]
    exact (Price.phase _).smul (hu.far Z hZ p hp)

theorem Bill.modulate (hu : P.Bill s T pre a u)
    (hs : s.Valid) (hy : Price (-s.pitchR) P.y) (hd : Price 0 δ) :
    P.Bill s T pre a (s.frame.modulate δ u) := by
  intro t ht
  have e : P.seeDen s t (s.frame.modulate δ u) ∘ t.target s P.y =
      fun X => (sticker s δ ∘ t.target s P.y) X •
        (P.seeDen s t u ∘ t.target s P.y) X := by
    funext X
    rw [Function.comp_apply, seeDen, Frame.modulate, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [e, ← zero_add (a - _)]
  exact (hu t ht).mul (fun X _ => sticker_slow hs hy hd t X)

end Place
end

end Prim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

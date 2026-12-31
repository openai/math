module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseFrequencies
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Cylindrical fields: definitions

This file sets up the interfaces to physical space:
`coeff`, `toFn`, `CRep`, and their spatial counterparts
`scoeff`, `stoFn`, `SRep`. Also elementary operators.
See Base.Frequencies for conventions about weights, modes, and conjugation.

Analysis (`coeff`) uses a linear extension of integration.
Synthesis (`toFn`) uses a linear extension of the small-ball limit.
For L² data it yields a physical representative, recovering even
pointwise wherever a continuous representative exists locally.
Outside this regime, synthesized values should be treated as
non-canonical.

Operators are matrices as in RMicro.Matrix (`COp`, `SOp`). This includes
multiplication by physical fields (`matrixOp`, `scalarOp`),
operators at fixed temporal frequency (`fiberOp`), frame derivatives
(`frameOp`, `sframeOp`), and symmetries (`mirrorOp`, `shiftOp`).
For conjugation of such operators use `barMat`.
As usual in this calculus, application to arrays is total but should only
be relied on in appropriate domains; e.g., the action of `fiberOp` only
need match separate action on each fiber under convergence assumptions.

Also in this file:

* `PeterAPI` — the basic spherical harmonics properties needed as input;
* `CRadial` — symmetry condition for weights;
* `Signed` — signed permutation involutions, used for mirrors and conjugation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section
noncomputable section

open Micro MeasureTheory Set Filter
open scoped ComplexConjugate Topology

variable {I J K X : Type}

/-! ## Analysis and synthesis definitions -/

private theorem extendLim (l : Filter X) [l.NeBot] :
    ∃ g : Arr X →ₗ[ℂ] ℂ, (∀ {u z}, Tendsto u l (𝓝 z) → g u = z) ∧
      ∀ u, g (star u) = star (g u) := by
  let M : Submodule ℂ (Arr X) := {
    carrier := {u | ∃ z, Tendsto u l (𝓝 z)}
    zero_mem' := ⟨0, tendsto_const_nhds⟩
    add_mem' := by
      rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨_, ha.add hb⟩
    smul_mem' := by
      rintro c _ ⟨a,ha⟩
      exact ⟨_, ha.const_smul c⟩
  }
  have h (x : M) : Tendsto x.val l (𝓝 (l.limUnder x.val)) := by
    obtain ⟨z,hz⟩ := x.2
    exact hz.limUnder_eq.symm ▸ hz
  let f : M →ₗ[ℂ] ℂ := {
    toFun := fun x => l.limUnder x.val
    map_add' := fun x y => ((h x).add (h y)).limUnder_eq
    map_smul' := fun c x => ((h x).const_smul c).limUnder_eq
  }
  obtain ⟨g,hg⟩ := f.exists_extend
  have hlim {u z} (hu : Tendsto u l (𝓝 z)) : g u = z :=
    (DFunLike.congr_fun hg ⟨u,z,hu⟩).trans hu.limUnder_eq
  let g' : Arr X →ₗ[ℂ] ℂ := {
    toFun := fun u => (g u + star (g (star u))) / 2
    map_add' := by
      intro x y
      rw [star_add, map_add, map_add, star_add]
      ring
    map_smul' := by
      intro c x
      rw [star_smul, map_smul, map_smul, star_smul, star_star,
        ← smul_add, smul_eq_mul, mul_div_assoc]
      rfl
  }
  refine ⟨g', ?_, ?_⟩
  · intro u z hu
    have hstar : Tendsto (star u) l (𝓝 (star z)) := hu.star
    change (g u + star (g (star u))) / 2 = z
    rw [hlim hu, hlim hstar, star_star]
    ring
  · intro u
    change (g (star u) + star (g (star (star u)))) / 2 =
      star ((g u + star (g (star u))) / 2)
    simp [add_comm]

/-- An extension of ultralimit at small positive scales. -/
def smallLim : Arr ℝ →ₗ[ℂ] ℂ :=
  (extendLim (Ultrafilter.of (𝓝[>] (0:ℝ)))).choose

theorem smallLim_ultra {u z} (hu : Tendsto u (Ultrafilter.of (𝓝[>] (0:ℝ))) (𝓝 z)) :
    smallLim u = z :=
  (extendLim _).choose_spec.1 hu

theorem smallLim_eq {u z} (hu : Tendsto u (𝓝[>] 0) (𝓝 z)) : smallLim u = z :=
  smallLim_ultra (hu.mono_left (Ultrafilter.of_le _))

theorem smallLim_star (u) : smallLim (star u) = star (smallLim u) :=
  (extendLim (X:=ℝ) (Ultrafilter.of (𝓝[>] (0:ℝ)))).choose_spec.2 u

@[expose] section

/-- Analysis/synthesis setup. -/
structure Modes (X K : Type) [MeasurableSpace X] where
  μ : Measure X
  mode : K → X → ℂ
  /-- For periodic analysis, wrap points into the fundamental domain; otherwise id. -/
  wrap : X → X

namespace Modes

variable [MeasurableSpace X] (w : Modes X K)

/-- Scalar analysis. -/
def cf₀ : Arr X →ₗ[ℂ] Arr K :=
  LinearMap.pi fun k => hintegral w.μ ∘ₗ diagOp (fun x => conj (w.mode k x))

theorem cf₀_def (f) (k) :
    w.cf₀ f k = hintegral w.μ (fun x => conj (w.mode k x) * f x) := rfl

attribute [irreducible] cf₀

/-- Analysis for systems. -/
def cf : (X → Arr I) →ₗ[ℂ] Arr (K × I) where
  toFun f p := w.cf₀ (fun x => f x p.2) p.1
  map_add' f g := funext fun p => congrFun (w.cf₀.map_add
    (fun x => f x p.2) (fun x => g x p.2)) p.1
  map_smul' c f := funext fun p => congrFun (w.cf₀.map_smul c
    (fun x => f x p.2)) p.1

theorem cf_def (f : X → Arr I) (p) :
    w.cf f p = w.cf₀ (fun x => f x p.2) p.1 := rfl

attribute [irreducible] cf

/-- In pairing with a set indicator, divided by mass. -/
def avg (s : Set X) : Arr K →ₗ[ℂ] ℂ :=
  (w.μ.real s : ℂ)⁻¹ •
    (hsum ∘ₗ diagOp (fun k => conj (w.cf₀ (s.indicator 1) k)))

theorem avg_def (s : Set X) (u) :
    w.avg s u = (w.μ.real s : ℂ)⁻¹ * pair (w.cf₀ (s.indicator 1)) u := by
  rw [pair_def]; rfl

variable [MetricSpace X]

/-- Scalar synthesis. -/
def fn₀ : Arr K →ₗ[ℂ] Arr X :=
  LinearMap.pi fun x =>
    smallLim ∘ₗ LinearMap.pi (fun r => w.avg (Metric.closedBall (w.wrap x) r))

theorem fn₀_def (u) (x) :
    w.fn₀ u x = smallLim (fun r => w.avg (Metric.closedBall (w.wrap x) r) u) := rfl

attribute [irreducible] fn₀

/-- Synthesis for systems. -/
def fn : Arr (K × I) →ₗ[ℂ] X → Arr I :=
  LinearMap.pi fun x => LinearMap.pi fun i => LinearMap.proj x ∘ₗ w.fn₀ ∘ₗ pr i

theorem fn_def (u : Arr (K × I)) (x i) :
    w.fn u x i = w.fn₀ (pr i u) x := rfl

attribute [irreducible] fn

theorem fn_wrap (u : Arr (K × I)) {x y} (h : w.wrap x = w.wrap y) :
    w.fn u x = w.fn u y := by
  funext i
  rw [fn_def, fn_def, fn₀_def, fn₀_def, h]

end Modes

/-! ## Time and slicing -/

section
variable [Period]

/-- Our temporal fundamental-domain measure (one cell). -/
def timeVol : Measure ℝ := volume.restrict (Ioc 0 Period.len)

instance : IsFiniteMeasure timeVol := by unfold timeVol; infer_instance

def timeWrap : ℝ → ℝ := toIocMod Period.len_pos 0

theorem timeWrap_per : Function.Periodic timeWrap Period.len :=
  toIocMod_add_right Period.len_pos 0

def timeWaves : Modes ℝ ℤ := ⟨timeVol, tmode, timeWrap⟩

def tcoeff : Arr ℝ →ₗ[ℂ] Arr ℤ := timeWaves.cf₀
def ttoFn : Arr ℤ →ₗ[ℂ] Arr ℝ := timeWaves.fn₀

theorem ttoFn_per (u) : Function.Periodic (ttoFn u) Period.len := fun t => by
  rw [ttoFn, Modes.fn₀_def, Modes.fn₀_def,
    show timeWaves.wrap (t + Period.len) = timeWaves.wrap t from timeWrap_per t]

def timeCoeff : (ℝ → Arr I) →ₗ[ℂ] Arr (ℤ × I) := timeWaves.cf

theorem timeCoeff_apply (f : ℝ → Arr I) (p) :
    timeCoeff f p = tcoeff (fun t => f t p.2) p.1 := Modes.cf_def ..

def timeFn : Arr (ℤ × I) →ₗ[ℂ] ℝ → Arr I := timeWaves.fn

theorem timeFn_apply (u : Arr (ℤ × I)) (t i) :
    timeFn u t i = ttoFn (pr i u) t := Modes.fn_def ..

theorem timeFn_per (u : Arr (ℤ × I)) : Function.Periodic (timeFn u) Period.len :=
  fun t => Modes.fn_wrap timeWaves u (timeWrap_per t)

end

/-- Reassociation with time outermost. -/
def asTime : CField I ≃ₗ[ℂ] Arr (ℤ × (S3.Freq × I)) where
  toFun u p := fiber p.1 u p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u p := u (p.1.1, p.1.2, p.2)
  left_inv _ := rfl
  right_inv _ := rfl

section
variable [Period]

/-- Temporal synthesis on cylinder coefficients. -/
def atTime : CField I →ₗ[ℂ] ℝ → SField I :=
  timeFn ∘ₗ asTime.toLinearMap

theorem atTime_apply (u : CField I) (t p) :
    atTime u t p = ttoFn (fun k => fiber k u p) t :=
  timeFn_apply (asTime u) t p

theorem atTime_per (u : CField I) : Function.Periodic (atTime u) Period.len :=
  timeFn_per (asTime u)

/-- Temporal analysis back into cylinder coefficients. -/
def byTime : (ℝ → SField I) →ₗ[ℂ] CField I :=
  asTime.symm.toLinearMap ∘ₗ timeCoeff

theorem fiber_byTime (k : ℤ) (f : ℝ → SField I) (p) :
    fiber k (byTime f) p = tcoeff (fun t => f t p) k :=
  timeCoeff_apply f (k,p)

end

/-! ## Space and cylinder -/

def spaceWaves : Modes S3 S3.Freq := ⟨area3, S3.psi, id⟩

def scoeff : (S3 → Arr I) →ₗ[ℂ] SField I := spaceWaves.cf

def stoFn : SField I →ₗ[ℂ] S3 → Arr I := spaceWaves.fn

/-- Spatial L² representation. -/
structure SRep [Fintype I] (u : SField I) (f : S3 → Arr I) : Prop where
  memLp : MemLp f 2 area3
  coeff_eq : scoeff f = u

section
variable [Period]

/-- Cylinder measure (one cell). -/
def cylVol : Measure ESU := timeVol.prod area3

instance : IsFiniteMeasure cylVol := by unfold cylVol; infer_instance

def cylWrap (p : ESU) : ESU := (timeWrap p.1, p.2)

theorem cylWrap_per : Per cylWrap := fun p => Prod.ext (timeWrap_per p.1) rfl

def cylWaves : Modes ESU CIdx := ⟨cylVol, cmode, cylWrap⟩

/-- Fourier coefficients on cylinder fields. -/
def coeff : (ESU → Arr I) →ₗ[ℂ] CField I := cylWaves.cf

/-- Fourier synthesis on cylinder arrays. -/
def toFn : CField I →ₗ[ℂ] ESU → Arr I := cylWaves.fn

theorem toFn_per (u : CField I) : Per (toFn u) :=
  fun p => Modes.fn_wrap cylWaves u (cylWrap_per p)

/-- Periodic L² representation. -/
structure CRep [Fintype I] (u : CField I) (f : ESU → Arr I) : Prop where
  per : Per f
  memLp : MemLp f 2 cylVol
  coeff_eq : coeff f = u

end

/-! ## Multiplication matrices -/

abbrev COp (I J : Type) := MatOp (CIdx × I) (CIdx × J)
abbrev SOp (I J : Type) := MatOp (S3.Freq × I) (S3.Freq × J)

/-- Put a scalar on the diagonal, avoiding `DecidableEq` instances. -/
def scalarMat : ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun a := Matrix.of fun j i => a * unit i j
  map_add' _ _ := Matrix.ext fun _ _ => add_mul ..
  map_smul' _ _ := Matrix.ext fun _ _ => mul_assoc ..

theorem scalarMat_apply (a : ℂ) (j i : I) : scalarMat a j i = a * unit i j := rfl

theorem scalarMat_eq [DecidableEq I] (a : ℂ) :
    scalarMat a = a • (1 : Matrix I I ℂ) := by
  ext j i
  simp [scalarMat_apply, unit_apply, Matrix.one_apply]

namespace Modes
open scoped Matrix

variable [MeasurableSpace X] (w : Modes X K)

/-- Generic multiplication matrix. -/
def mop : (X → Matrix J I ℂ) →ₗ[ℂ] MatOp (K × I) (K × J) where
  toFun F := ⟨fun q p => w.cf₀ (fun x => F x q.2 p.2 * w.mode p.1 x) q.1⟩
  map_add' F G := by
    refine MatOp.ext fun q p => ?_
    change w.cf₀ (fun x => (F x q.2 p.2 + G x q.2 p.2) * w.mode p.1 x) q.1 = _
    simp only [add_mul]
    exact congrFun (w.cf₀.map_add _ _) q.1
  map_smul' c F := by
    refine MatOp.ext fun q p => ?_
    change w.cf₀ (fun x => (c * F x q.2 p.2) * w.mode p.1 x) q.1 = _
    simp only [mul_assoc]
    exact congrFun (w.cf₀.map_smul c _) q.1

theorem mop_get (F : X → Matrix J I ℂ) (q p) :
    (w.mop F).get q p = w.cf₀ (fun x => F x q.2 p.2 * w.mode p.1 x) q.1 := rfl

attribute [irreducible] mop

theorem dag_mop (F : X → Matrix J I ℂ) :
    (w.mop F)† = w.mop (fun x => (F x)ᴴ) := by
  refine MatOp.ext fun p q => ?_
  rw [MatOp.dag_get, mop_get, mop_get, cf₀_def, cf₀_def, Complex.star_def.symm,
    ← hintegral_star]
  congr 1
  funext x
  simp [mul_assoc, mul_comm, mul_left_comm]

def sop : (X → ℂ) →ₗ[ℂ] MatOp (K × I) (K × I) :=
  w.mop ∘ₗ LinearMap.pi fun x => scalarMat ∘ₗ LinearMap.proj x

theorem sop_eq (f : X → ℂ) :
    w.sop (I := I) f = w.mop (fun x => scalarMat (f x)) := rfl

theorem dag_sop (f : X → ℂ) :
    (w.sop (I := I) f)† = w.sop (fun x => conj (f x)) := by
  classical
  rw [sop_eq, dag_mop, sop_eq]
  simp [scalarMat_eq]

end Modes

open scoped Matrix

/-- Multiplication by a matrix field on the sphere. -/
def smatrixOp : (S3 → Matrix J I ℂ) →ₗ[ℂ] SOp I J := spaceWaves.mop

/-- Scalar multiplication on the sphere. -/
def sscalarOp : (S3 → ℂ) →ₗ[ℂ] SOp I I := spaceWaves.sop

theorem dag_smatrixOp (F : S3 → Matrix J I ℂ) :
    (smatrixOp F)† = smatrixOp (fun x => (F x)ᴴ) :=
  Modes.dag_mop ..

theorem dag_sscalarOp (f : S3 → ℂ) :
    (sscalarOp (I := I) f)† = sscalarOp (fun x => conj (f x)) :=
  Modes.dag_sop ..

theorem sscalarOp_eq (f : S3 → ℂ) :
    sscalarOp (I := I) f = smatrixOp (fun x => scalarMat (f x)) := rfl

section
variable [Period]

/-- Multiplication by a matrix field on the cylinder. -/
def matrixOp : (ESU → Matrix J I ℂ) →ₗ[ℂ] COp I J := cylWaves.mop

/-- Scalar multiplication on the cylinder. -/
def scalarOp : (ESU → ℂ) →ₗ[ℂ] COp I I := cylWaves.sop

theorem dag_matrixOp (F : ESU → Matrix J I ℂ) :
    (matrixOp F)† = matrixOp (fun x => (F x)ᴴ) :=
  Modes.dag_mop ..

theorem dag_scalarOp (f : ESU → ℂ) :
    (scalarOp (I := I) f)† = scalarOp (fun x => conj (f x)) :=
  Modes.dag_sop ..

theorem scalarOp_eq (f : ESU → ℂ) :
    scalarOp (I := I) f = matrixOp (fun x => scalarMat (f x)) := rfl

end

/-! ## Fiber-wise operators -/

/-- Act on each temporal frequency independently. -/
def fiberOp : (ℤ → SOp I J) →ₗ[ℂ] COp I J where
  toFun A := ⟨fun q p => if q.1.1 = p.1.1 then
    (A q.1.1).get (q.1.2, q.2) (p.1.2, p.2) else 0⟩
  map_add' A B := by
    refine MatOp.ext fun q p => ?_
    let g (C : ℤ → SOp I J) := (C q.1.1).get (q.1.2, q.2) (p.1.2, p.2)
    change (if q.1.1 = p.1.1 then g A + g B else 0) =
      (if q.1.1 = p.1.1 then g A else 0) + (if q.1.1 = p.1.1 then g B else 0)
    rw [ite_add_ite, add_zero]
  map_smul' c A := by
    refine MatOp.ext fun q p => ?_
    let a := (A q.1.1).get (q.1.2, q.2) (p.1.2, p.2)
    change (if q.1.1 = p.1.1 then c * a else 0) = c * if q.1.1 = p.1.1 then a else 0
    rw [mul_ite, mul_zero]

theorem fiberOp_get (A : ℤ → SOp I J) (q p) :
    (fiberOp A).get q p = if q.1.1 = p.1.1 then
      (A q.1.1).get (q.1.2, q.2) (p.1.2, p.2) else 0 := rfl

attribute [irreducible] fiberOp

theorem dag_fiberOp (A : ℤ → SOp I J) :
    (fiberOp A)† = fiberOp (fun k => (A k)†) := by
  refine MatOp.ext fun p q => ?_
  rw [MatOp.dag_get, fiberOp_get, fiberOp_get]
  by_cases h : p.1.1 = q.1.1
  · rw [ite_eq_left h, ite_eq_left h.symm, MatOp.dag_get, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]

theorem fiberOp_col (A : ℤ → SOp I J) (p) :
    (fiberOp A).col p = inject p.1.1 ((A p.1.1).col (p.1.2, p.2)) :=
  funext fun q => by
    rw [MatOp.col_apply, fiberOp_get, inject_apply]
    split
    · next h => rw [h]; rfl
    · rfl

@[simp] theorem fiberOp_one :
    fiberOp (fun _ => 1) = (1 : COp I I) := by
  classical
  apply MatOp.ext
  rintro ⟨⟨k, l⟩, i⟩ ⟨⟨k', l'⟩, j⟩
  simp only [fiberOp_get, MatOp.one_get, unit_apply, Prod.mk.injEq, and_assoc,
    ← ite_and]

/-! ## Differential operators -/

/-- Single spatial frame derivative. -/
def sframeOp (a : Fin 3) : SOp I I :=
  ⟨fun q p => spaceWaves.cf₀ (Qderiv a (S3.psi p.1)) q.1 * unit p.2 q.2⟩

theorem sframeOp_get (a : Fin 3) (q p : S3.Freq × I) :
    (sframeOp a).get q p =
      spaceWaves.cf₀ (Qderiv a (S3.psi p.1)) q.1 * unit p.2 q.2 := rfl

attribute [irreducible] sframeOp

/-- Iterated derivatives, outermost first. -/
def sframesOp : List (Fin 3) → SOp I I
  | [] => 1
  | a :: l => sframeOp a ⊚ sframesOp l

@[simp] theorem sframesOp_nil : sframesOp [] = (1 : SOp I I) := rfl

@[simp] theorem sframesOp_cons (a l) :
    sframesOp (I := I) (a :: l) = sframeOp a ⊚ sframesOp l := rfl

attribute [irreducible] sframesOp

/-- Frame derivative on a spatial slice at temporal frequency t. -/
def sliceFrame (t : ℝ) : Fin 4 → SOp I I :=
  Fin.cases ((-Complex.I * t) • 1) sframeOp

theorem sliceFrame_zero (t : ℝ) :
    sliceFrame (I := I) t 0 = (-Complex.I * t) • 1 := rfl

theorem sliceFrame_succ (t : ℝ) (a : Fin 3) :
    sliceFrame (I := I) t a.succ = sframeOp a :=
  Fin.cases_succ ..

attribute [irreducible] sliceFrame

section
variable [Period]

/-- Single frame derivative; index 0 is ∂t. -/
def frameOp (a : Fin 4) : COp I I := fiberOp fun k => sliceFrame (tau k) a

theorem frameOp_eq (a : Fin 4) :
    frameOp (I := I) a = fiberOp (fun k => sliceFrame (tau k) a) := rfl

theorem frameOp_succ (a : Fin 3) :
    frameOp (I := I) a.succ = fiberOp (fun _ => sframeOp a) := by
  simp only [frameOp, sliceFrame_succ]

/-- Iterated derivatives, outermost first. -/
def framesOp : List (Fin 4) → COp I I
  | [] => 1
  | a :: l => frameOp a ⊚ framesOp l

@[simp] theorem framesOp_nil : framesOp [] = (1 : COp I I) := rfl

@[simp] theorem framesOp_cons (a l) :
    framesOp (I := I) (a :: l) = frameOp a ⊚ framesOp l := rfl

attribute [irreducible] framesOp

end

/-! ## Symmetries -/

/-- Spatial mirror pullback, on arguments only. -/
def smirrorOp : SOp I I :=
  ⟨fun q p => smirrorSign q.1 * unit p (smirrorIdx q.1, q.2)⟩

/-- Antipode pullback. -/
def soppositeOp : SOp I I :=
  MatOp.diag fun p => (-1) ^ S3.deg p.1

def mirrorOp : COp I I := fiberOp fun _ => smirrorOp

def oppositeOp : COp I I := fiberOp fun _ => soppositeOp

/-- Pullback by positive temporal shift. -/
def shiftOp [Period] (t : ℝ) : COp I I :=
  MatOp.diag fun p => tchar p.1.1 t

/-! ## Inputs from harmonic analysis -/

open scoped ContDiff Real
open S3 (psi deg)

/-- Spherical harmonic API needed by this calculus. We use normalized
matrix coefficients on S³, with right-invariant orthonormal frame. -/
class PeterAPI : Prop where
  psi_cm (l) : Cm S3 ∞ (psi l)
  psi_ortho (l j) :
    (∫ q, conj (psi l q) * psi j q ∂area3) = unit j l
  psi_complete {f : S3 → ℂ} (hf : MemLp f 2 area3)
    (h : ∀ l, (∫ q, conj (psi l q) * f q ∂area3) = 0) : f =ᵐ[area3] 0
  psi_projector (n : ℕ) (q) :
    (∑ ij : Fin (n+1) × Fin (n+1), ‖psi ⟨n, ij⟩ q‖ ^ 2) =
      ((n : ℝ) + 1) ^ 2 / (2 * π ^ 2)
  psi_lap (l) (q) :
    ∑ i, Qderiv i (Qderiv i (psi l)) q =
      -((deg l : ℂ) * (deg l + 2 : ℂ)) * psi l q
  psi_deriv_off (i) {l j} (hne : deg l ≠ deg j) :
    (∫ q, conj (psi l q) * Qderiv i (psi j) q ∂area3) = 0
  psi_coord_off (i : Fin 4) {l j} (h₁ : deg l ≠ deg j + 1) (h₂ : deg j ≠ deg l + 1) :
    (∫ q, conj (psi l q) * ((q.1 i : ℂ) * psi j q) ∂area3) = 0
  conj_psi (l) (q) : conj (psi l q) = sbarSign l * psi (sbarIdx l) q
  psi_mirror (l) (q) : psi l (S3.mirror q) = smirrorSign l * psi (smirrorIdx l) q
  psi_neg (l) (q) : psi l (-q) = (-1) ^ deg l * psi l q

/-! ## Radial weights

We use "radial" in the modest sense of constant on degree shells at each
absolute time frequency (for each fixed fiber component).
-/

/-- Constancy along fibers of `key`. -/
def ShellWt (key : I → K) (w : Wt I) : Prop :=
  ∀ ⦃i j⦄, key i = key j → w i = w j

namespace ShellWt
variable {key : I → K} {w z : Wt I}

theorem one : ShellWt key 1 := fun _ _ _ => rfl

theorem mul (h : ShellWt key w) (g : ShellWt key z) : ShellWt key (w * z) :=
  fun _ _ h' => congrArg₂ (· * ·) (h h') (g h')

theorem div (h : ShellWt key w) (g : ShellWt key z) : ShellWt key (w / z) :=
  fun _ _ h' => congrArg₂ (· / ·) (h h') (g h')

theorem inv (h : ShellWt key w) : ShellWt key w⁻¹ :=
  fun _ _ h' => congrArg Inv.inv (h h')

theorem rpow (h : ShellWt key w) (s : ℝ) : ShellWt key (w.rpow s) :=
  fun _ _ h' => congrArg (· ^ s) (h h')

end ShellWt

def sShell (p : S3.Freq × I) : ℕ × I := (deg p.1, p.2)
def cShell (p : CIdx × I) : ℤ × ℕ × I := (|p.1.1|, deg p.1.2, p.2)

abbrev SRadial (w : Wt (S3.Freq × I)) := ShellWt sShell w
abbrev CRadial (w : Wt (CIdx × I)) := ShellWt cShell w

theorem radial_slice (t s : ℝ) : SRadial (I := I) (slice t s) := by
  intro p q h
  have hd : deg p.1 = deg q.1 := congrArg Prod.fst h
  simp only [slice_apply, lamAt, slam, hd]

theorem radial_spat (s : ℝ) : SRadial (I := I) (spat s) := by
  rw [← slice_zero]
  exact radial_slice 0 s

theorem radial_cspat (s : ℝ) : CRadial (I := I) (cspat s) := by
  intro p q h
  have hd : deg p.1.2 = deg q.1.2 := congrArg (fun x => x.2.1) h
  simp only [cspat_apply, slam, hd]

section
variable [Period]

theorem cShell_tau_sq {p q : CIdx × I} (h : cShell p = cShell q) :
    tau p.1.1 ^ 2 = tau q.1.1 ^ 2 := by
  have ht : |p.1.1| = |q.1.1| := congrArg Prod.fst h
  rcases abs_eq_abs.mp ht with h | h
  · rw [h]
  · rw [h, tau_neg, neg_sq]

theorem radial_full (s : ℝ) : CRadial (I := I) (full s) := by
  intro p q h
  have hd : deg p.1.2 = deg q.1.2 := congrArg (fun x => x.2.1) h
  simp only [full_apply, lam, lamAt, slam, hd, cShell_tau_sq h]

theorem radial_temp (s : ℝ) : CRadial (I := I) (temp s) := by
  intro p q h
  simp only [temp_apply, tlam, br, cShell_tau_sq h]

end

/-! ## Algebra of signed involutions -/

structure Signed (I : Type) where
  idx : I → I
  idx_idx (i) : idx (idx i) = i
  sign : I → ℂ
  sign_idx (i) : sign (idx i) = sign i
  conj_sign (i) : conj (sign i) = sign i
  sign_self (i) : sign i * sign i = 1

namespace Signed

variable (s : Signed I) (t : Signed J)

attribute [simp] idx_idx sign_idx conj_sign sign_self

def equiv : Equiv.Perm I where
  toFun := s.idx
  invFun := s.idx
  left_inv := s.idx_idx
  right_inv := s.idx_idx

@[simp] theorem norm_sign (i) : ‖s.sign i‖ = 1 := by
  have h : ‖s.sign i‖ ^ 2 = 1 ^ 2 := by
    rw [sq, ← norm_mul, sign_self, norm_one, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h

def op : MatOp I I := ⟨fun j i => s.sign j * unit i (s.idx j)⟩

theorem op_get (j i) : s.op.get j i = s.sign j * unit i (s.idx j) := rfl

theorem op_apply (u : Arr I) (i) : s.op u i = s.sign i * u (s.idx i) := by
  classical
  apply s.op.produces
  refine (hasSum_ite_eq' (s.idx i) (s.sign i * u (s.idx i))).congr_fun fun j => ?_
  by_cases h : j = s.idx i
  · simp [op_get, h]
  · simp [op_get, Ne.symm h]

theorem dag_op : s.op† = s.op := by
  classical
  refine MatOp.ext fun j i => ?_
  rw [MatOp.dag_get, op_get, op_get, unit_apply, unit_apply]
  by_cases h : s.idx j = i
  · subst i; simp
  · have h' : s.idx i ≠ j := fun he => h (he ▸ s.idx_idx i)
    rw [ite_eq_right h, ite_eq_right h', mul_zero, mul_zero, map_zero]

theorem op_op (u : Arr I) : s.op (s.op u) = u :=
  funext fun i => by
    rw [op_apply, op_apply, idx_idx, sign_idx, ← mul_assoc, sign_self, one_mul]

theorem op_mul_op : s.op ⊚ s.op = 1 :=
  MatOp.ext fun j i => by rw [MatOp.mul_get, ← MatOp.ap_unit, op_op]; rfl

def bar : Arr I →ₗ⋆[ℂ] Arr I where
  toFun u i := s.sign i * conj (u (s.idx i))
  map_add' _ _ := funext fun _ => by simp [mul_add]
  map_smul' _ _ := funext fun _ => by simp [mul_left_comm]

theorem bar_apply (u : Arr I) (i) : s.bar u i = s.sign i * conj (u (s.idx i)) := rfl

theorem bar_bar (u : Arr I) : s.bar (s.bar u) = u :=
  funext fun _ => by simp [bar_apply, ← mul_assoc]

def bars : MatOp I J →ₗ⋆[ℂ] MatOp I J where
  toFun T := ⟨fun j i => t.sign j * s.sign i * conj (T.get (t.idx j) (s.idx i))⟩
  map_add' T U := MatOp.ext fun j i => by
    change _ * conj (T.get _ _ + U.get _ _) = _
    rw [map_add, mul_add]; rfl
  map_smul' a T := MatOp.ext fun j i => by
    change _ * conj (a * T.get _ _) = _
    rw [map_mul, mul_left_comm]; rfl

theorem bars_get (T : MatOp I J) (j i) :
    (s.bars t T).get j i = t.sign j * s.sign i * conj (T.get (t.idx j) (s.idx i)) := rfl

attribute [irreducible] bars

theorem dag_bars (T : MatOp I J) :
    (s.bars t T)† = t.bars s T† := by
  refine MatOp.ext fun i j => ?_
  simp only [MatOp.dag_get, bars_get, map_mul, conj_sign]
  rw [mul_comm (t.sign j)]

theorem bars_bars (T : MatOp I J) : s.bars t (s.bars t T) = T :=
  MatOp.ext fun j i => by
    simp only [bars_get, sign_idx, idx_idx, map_mul, conj_sign, starRingEnd_self_apply]
    rw [← mul_assoc, mul_mul_mul_comm, sign_self, sign_self, one_mul, one_mul]

theorem bars_one : s.bars s 1 = 1 := by
  classical
  refine MatOp.ext fun j i => ?_
  have h : s.idx j = s.idx i ↔ j = i := s.equiv.injective.eq_iff
  rw [bars_get, MatOp.one_get, MatOp.one_get, unit_apply, unit_apply]
  simp only [h]
  split
  · next hji => rw [hji, sign_self, map_one, one_mul]
  · rw [map_zero, mul_zero]

theorem bars_col (T : MatOp I J) (i) :
    (s.bars t T).col i = s.sign i • t.bar (T.col (s.idx i)) := by
  funext j
  rw [MatOp.col_apply, bars_get, mul_comm (t.sign j), mul_assoc]
  rfl

variable {u : Arr I} {w : Wt I} {r : ℝ}

theorem op_ball (h : ∀ i, w (s.idx i) = w i) (hu : Ball w u r) :
    Ball w (s.op u) r := by
  refine ⟨hu.nonneg, fun a => ?_⟩
  have h₀ := hu.bound (a.map s.equiv.toEmbedding)
  rw [Finset.sum_map] at h₀
  change ∑ i ∈ a, (w (s.idx i) * ‖u (s.idx i)‖) ^ 2 ≤ _ at h₀
  simp only [op_apply, norm_mul, norm_sign, one_mul]
  simpa only [h] using h₀

theorem mbd_op (h : ∀ i, w (s.idx i) = w i) : MBd w w s.op 1 where
  nonneg := zero_le_one
  ap hu := (s.op_ball h hu).mono (one_mul _).ge

theorem bar_ball (h : ∀ i, w (s.idx i) = w i) (hu : Ball w u r) :
    Ball w (s.bar u) r :=
  (s.op_ball h hu).of_le fun _ => by
    rw [bar_apply, op_apply, norm_mul, norm_mul, Complex.norm_conj]

end Signed

/-! ## Bar and mirror as signed operations -/

def sbarSigned : Signed (S3.Freq × I) where
  idx p := (sbarIdx p.1, p.2)
  idx_idx _ := by simp
  sign p := sbarSign p.1
  sign_idx _ := sbarSign_sbarIdx _
  conj_sign _ := conj_sbarSign _
  sign_self _ := sbarSign_mul_self _

theorem sbarSigned_inv {w} (h : SRadial (I := I) w) (i) :
    w (sbarSigned.idx i) = w i := h rfl

def smirrorSigned : Signed (S3.Freq × I) where
  idx p := (smirrorIdx p.1, p.2)
  idx_idx _ := by simp
  sign p := smirrorSign p.1
  sign_idx _ := smirrorSign_smirrorIdx _
  conj_sign _ := conj_smirrorSign _
  sign_self _ := smirrorSign_mul_self _

theorem smirrorSigned_inv {w} (h : SRadial (I := I) w) (i) :
    w (smirrorSigned.idx i) = w i := h rfl

theorem sbar_signed (u : SField I) : sbarOp u = sbarSigned.bar u :=
  funext fun p => sbarOp_apply u p

theorem sbar_ball {w} (h : SRadial w) {u : SField I} {r : ℝ} (hu : Ball w u r) :
    Ball w (sbarOp u) r := by
  rw [sbar_signed]
  exact Signed.bar_ball _ (sbarSigned_inv h) hu

def barSigned : Signed (CIdx × I) where
  idx p := ((-p.1.1, sbarIdx p.1.2), p.2)
  idx_idx _ := by simp
  sign p := sbarSign p.1.2
  sign_idx _ := sbarSign_sbarIdx _
  conj_sign _ := conj_sbarSign _
  sign_self _ := sbarSign_mul_self _

theorem barSigned_inv {w} (h : CRadial (I := I) w) (i) :
    w (barSigned.idx i) = w i := by
  apply h
  simp [barSigned, cShell]

def mirrorSigned : Signed (CIdx × I) where
  idx p := ((p.1.1, smirrorIdx p.1.2), p.2)
  idx_idx _ := by simp
  sign p := smirrorSign p.1.2
  sign_idx _ := smirrorSign_smirrorIdx _
  conj_sign _ := conj_smirrorSign _
  sign_self _ := smirrorSign_mul_self _

theorem mirrorSigned_inv {w} (h : CRadial (I := I) w) (i) :
    w (mirrorSigned.idx i) = w i := h rfl

theorem bar_signed (u : CField I) : barOp u = barSigned.bar u :=
  funext fun p => barOp_apply u p

theorem bar_ball {w} (h : CRadial w) {u : CField I} {r : ℝ} (hu : Ball w u r) :
    Ball w (barOp u) r := by
  rw [bar_signed]
  exact Signed.bar_ball _ (barSigned_inv h) hu

/-- Matrix of physically conjugated operator (space). Action agrees
on suitable domains; like `⊚`, composition compatibility needs bounds. -/
def sbarMat : SOp I J →ₗ⋆[ℂ] SOp I J :=
  sbarSigned.bars sbarSigned

@[simp] theorem sbarMat_one : sbarMat (I := I) (J := I) 1 = 1 :=
  Signed.bars_one _

@[simp] theorem sbarMat_sbarMat (T : SOp I J) : sbarMat (sbarMat T) = T :=
  Signed.bars_bars ..

theorem dag_sbarMat (T : SOp I J) : (sbarMat T)† = sbarMat T† :=
  Signed.dag_bars ..

/-- Matrix of physically conjugated operator. Action agrees
on suitable domains; like `⊚`, composition compatibility needs bounds. -/
def barMat : COp I J →ₗ⋆[ℂ] COp I J :=
  barSigned.bars barSigned

@[simp] theorem barMat_one : barMat (I := I) (J := I) 1 = 1 :=
  Signed.bars_one _

@[simp] theorem barMat_barMat (T : COp I J) : barMat (barMat T) = T :=
  Signed.bars_bars ..

theorem dag_barMat (T : COp I J) : (barMat T)† = barMat T† :=
  Signed.dag_bars ..

theorem smirror_signed : smirrorOp (I := I) = smirrorSigned.op := rfl

theorem mirror_signed : mirrorOp (I := I) = mirrorSigned.op := by
  classical
  apply MatOp.ext
  rintro ⟨⟨k,l⟩,i⟩ ⟨⟨k',l'⟩,j⟩
  rw [mirrorOp, fiberOp_get, smirror_signed, Signed.op_get, Signed.op_get]
  simp only [mirrorSigned, smirrorSigned, unit_apply, Prod.mk.injEq, and_assoc]
  split
  · next h => simp only [h, true_and]
  · next h => rw [ite_eq_right (fun g => h g.1), mul_zero]

theorem smirrorOp_apply (u : SField I) (p) :
    smirrorOp u p = smirrorSign p.1 * u (smirrorIdx p.1, p.2) := by
  rw [smirror_signed, Signed.op_apply]; rfl

@[simp] theorem smirrorOp_smirrorOp (u : SField I) : smirrorOp (smirrorOp u) = u := by
  rw [smirror_signed, Signed.op_op]

@[simp] theorem dag_smirrorOp : (smirrorOp (I := I))† = smirrorOp := by
  rw [smirror_signed, Signed.dag_op]

@[simp] theorem smirrorOp_mul_self : smirrorOp (I := I) ⊚ smirrorOp = 1 := by
  rw [smirror_signed, Signed.op_mul_op]

theorem mbd_smirrorOp {w} (h : SRadial (I := I) w) : MBd w w smirrorOp 1 := by
  rw [smirror_signed]
  exact Signed.mbd_op _ (smirrorSigned_inv h)

theorem mirrorOp_apply (u : CField I) (p) :
    mirrorOp u p = smirrorSign p.1.2 * u ((p.1.1, smirrorIdx p.1.2), p.2) := by
  rw [mirror_signed, Signed.op_apply]; rfl

@[simp] theorem mirrorOp_mirrorOp (u : CField I) : mirrorOp (mirrorOp u) = u := by
  rw [mirror_signed, Signed.op_op]

@[simp] theorem dag_mirrorOp : (mirrorOp (I := I))† = mirrorOp := by
  rw [mirror_signed, Signed.dag_op]

@[simp] theorem mirrorOp_mul_self : mirrorOp (I := I) ⊚ mirrorOp = 1 := by
  rw [mirror_signed, Signed.op_mul_op]

theorem mbd_mirrorOp {w} (h : CRadial (I := I) w) : MBd w w mirrorOp 1 := by
  rw [mirror_signed]
  exact Signed.mbd_op _ (mirrorSigned_inv h)

@[simp] theorem fiber_mirrorOp (k : ℤ) (u : CField I) :
    fiber k (mirrorOp u) = smirrorOp (fiber k u) :=
  funext fun p => by rw [fiber_apply, mirrorOp_apply, smirrorOp_apply]; rfl

theorem sbarOp_smirrorOp (u : SField I) :
    sbarOp (smirrorOp u) = smirrorOp (sbarOp u) :=
  funext fun _ => by
    simp only [sbarOp_apply, smirrorOp_apply, smirrorSign_sbarIdx, sbarSign_smirrorIdx,
      map_mul, conj_smirrorSign, sbarIdx_smirrorIdx]
    exact mul_left_comm ..

theorem barOp_mirrorOp (u : CField I) :
    barOp (mirrorOp u) = mirrorOp (barOp u) :=
  fiber_ext fun _ => by simp only [fiber_barOp, fiber_mirrorOp, sbarOp_smirrorOp]

/-! ## Diagonal operators -/

theorem fiberOp_diag (a : ℤ → Arr (S3.Freq × I)) :
    fiberOp (fun k => MatOp.diag (a k)) =
      MatOp.diag (fun p => a p.1.1 (p.1.2, p.2)) := by
  classical
  apply MatOp.ext
  rintro ⟨⟨k,l⟩,i⟩ ⟨⟨k',l'⟩,j⟩
  simp only [fiberOp_get, MatOp.diag, LinearMap.comp_apply, MatOp.pack_get, mat_diagOp,
    unit_apply, Prod.mk.injEq, and_assoc]
  by_cases h : k = k'
  · simp only [h, ↓reduceIte, true_and]
  · simp [h]

theorem fiberOp_scale (a : ℤ → ℂ) :
    fiberOp (I := I) (J := I) (fun k => a k • 1) =
      MatOp.diag (fun p => a p.1.1) := by
  rw [← fiberOp_diag (fun k _ => a k)]
  rfl

theorem fiberOp_proj (s : ℤ → Set (S3.Freq × I)) :
    fiberOp (fun k => MatOp.proj (s k)) =
      MatOp.proj {p | (p.1.2, p.2) ∈ s p.1.1} := by
  change fiberOp (fun k => MatOp.diag ((s k).indicator 1)) =
    MatOp.diag (Set.indicator _ 1)
  rw [fiberOp_diag]
  rfl

theorem fiberOp_weight (w : ℤ → Wt (S3.Freq × I)) :
    fiberOp (fun k => MatOp.weight (w k)) = MatOp.weight (fiberWt w) :=
  fiberOp_diag (fun k p => (w k p : ℂ))

private theorem ap_diag (d : Arr I) (u : Arr I) (i) :
    MatOp.diag d u i = d i * u i := by
  rw [MatOp.diag, LinearMap.comp_apply, MatOp.run_pack, adj_diagOp, adj_diagOp, star_star]
  rfl

private theorem get_diag (d : Arr I) (i j) :
    (MatOp.diag d).get i j = d i * unit j i := rfl

private theorem dag_diag (d : Arr I) :
    (MatOp.diag d)† = MatOp.diag (fun i => conj (d i)) := by
  rw [MatOp.diag, LinearMap.comp_apply, ← MatOp.pack_adj, adj_diagOp]
  rfl

private theorem mul_diag (d d' : Arr I) :
    MatOp.diag d ⊚ MatOp.diag d' = MatOp.diag (fun i => d i * d' i) :=
  MatOp.ext fun i j => by
    rw [MatOp.mul_get, ap_diag, MatOp.col_apply, get_diag, get_diag, mul_assoc]

private theorem bd_diag (w : Wt I) (d : Arr I) (h : ∀ i, ‖d i‖ = 1) :
    MBd w w (MatOp.diag d) 1 where
  nonneg := zero_le_one
  ap hu := by
    rw [one_mul]
    exact hu.of_le fun i => by rw [ap_diag, norm_mul, h, one_mul]

private theorem diag_one : MatOp.diag (fun _ : I => 1) = 1 :=
  MatOp.ext fun i j => one_mul (unit j i)

section
variable [Period]

theorem frameOp_zero :
    frameOp (I := I) 0 = MatOp.diag (fun p => -Complex.I * tau p.1.1) := by
  simp only [frameOp, sliceFrame_zero]
  exact fiberOp_scale _

theorem frameOp_zero_apply (u : CField I) (p) :
    frameOp 0 u p = -Complex.I * tau p.1.1 * u p := by rw [frameOp_zero, ap_diag]

theorem shiftOp_apply (t : ℝ) (u : CField I) (p) :
    shiftOp t u p = tchar p.1.1 t * u p := by rw [shiftOp, ap_diag]

@[simp] theorem fiber_shiftOp (k : ℤ) (t : ℝ) (u : CField I) :
    fiber k (shiftOp t u) = tchar k t • fiber k u :=
  funext fun _ => shiftOp_apply ..

@[simp] theorem shiftOp_zero : shiftOp (I := I) 0 = 1 := by
  simp only [shiftOp, tchar_zero, diag_one]

theorem shiftOp_add (s t : ℝ) :
    shiftOp (I := I) (s+t) = shiftOp s ⊚ shiftOp t := by
  simp only [shiftOp, tchar_add, mul_diag]

theorem dag_shiftOp (t : ℝ) :
    (shiftOp (I := I) t)† = shiftOp (-t) := by
  simp only [shiftOp, dag_diag, conj_tchar, tchar_neg]

theorem shiftOp_shiftOp (s t : ℝ) (u : CField I) :
    shiftOp s (shiftOp t u) = shiftOp (s+t) u :=
  funext fun _ => by simp only [shiftOp_apply, tchar_add, mul_assoc]

theorem shiftOp_per : Function.Periodic (shiftOp (I := I)) Period.len :=
  fun t => congrArg MatOp.diag (funext fun _ => periodic_tchar _ t)

theorem barOp_shiftOp (t : ℝ) (u : CField I) :
    barOp (shiftOp t u) = shiftOp t (barOp u) := by
  apply fiber_ext; intro k
  rw [fiber_barOp, fiber_shiftOp, fiber_shiftOp, fiber_barOp, map_smulₛₗ, conj_tchar, neg_neg]

theorem mbd_shiftOp (w : Wt (CIdx × I)) (t : ℝ) : MBd w w (shiftOp t) 1 :=
  bd_diag _ _ fun _ => norm_tchar ..

end

theorem oppositeOp_diag :
    oppositeOp (I := I) = MatOp.diag (fun p => (-1) ^ deg p.1.2) := by
  rw [oppositeOp, soppositeOp, fiberOp_diag]

theorem soppositeOp_apply (u : SField I) (p) :
    soppositeOp u p = (-1) ^ deg p.1 * u p := by rw [soppositeOp, ap_diag]

@[simp] theorem dag_soppositeOp : (soppositeOp (I := I))† = soppositeOp := by
  simp [soppositeOp, dag_diag]

@[simp] theorem soppositeOp_mul_self : soppositeOp (I := I) ⊚ soppositeOp = 1 := by
  simp only [soppositeOp, mul_diag, minusOne_pow_sqr, diag_one]

@[simp] theorem soppositeOp_soppositeOp (u : SField I) : soppositeOp (soppositeOp u) = u :=
  funext fun _ => by simp only [soppositeOp_apply, ← mul_assoc, minusOne_pow_sqr, one_mul]

theorem mbd_soppositeOp (w : Wt (S3.Freq × I)) : MBd w w soppositeOp 1 := by
  rw [soppositeOp]
  exact bd_diag _ _ fun _ => by simp

theorem oppositeOp_apply (u : CField I) (p) :
    oppositeOp u p = (-1) ^ deg p.1.2 * u p := by rw [oppositeOp_diag, ap_diag]

@[simp] theorem dag_oppositeOp : (oppositeOp (I := I))† = oppositeOp := by
  simp [oppositeOp_diag, dag_diag]

@[simp] theorem oppositeOp_mul_self : oppositeOp (I := I) ⊚ oppositeOp = 1 := by
  simp only [oppositeOp_diag, mul_diag, minusOne_pow_sqr, diag_one]

@[simp] theorem oppositeOp_oppositeOp (u : CField I) : oppositeOp (oppositeOp u) = u :=
  funext fun _ => by simp only [oppositeOp_apply, ← mul_assoc, minusOne_pow_sqr, one_mul]

theorem mbd_oppositeOp (w : Wt (CIdx × I)) : MBd w w oppositeOp 1 := by
  rw [oppositeOp_diag]
  exact bd_diag _ _ fun _ => by simp

@[simp] theorem fiber_oppositeOp (k : ℤ) (u : CField I) :
    fiber k (oppositeOp u) = soppositeOp (fiber k u) :=
  funext fun _ => by rw [fiber_apply, oppositeOp_apply, soppositeOp_apply]; rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

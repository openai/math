module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Opening
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Quintic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.BiHeight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Defs


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Theta

open CategoryTheory Abelian Polynomial Conductor Fourier

def theta : ℤ[X] := 2 * (1-X) * (X+X^4)^2

def fifth : ℤ[X] := 1 + X + X^2 + X^3 + X^4

def unitVector : Five → ℤ := fun i => if i = 0 then 1 else 0

def traceCode : Code := (1,0)
def array : Code := (1,unitVector)

def degree {A : Points ℚ} (g : A ⟶ A) : ℕ :=
  Nat.card (g.app (algebraMap ℚ Ω)).ker

variable {H : IntermediateField ℚ ℂ} [NumberField H]
  {κ : Gal(H/ℚ) ≃* Multiplicative Five} {F : Points ℚ}
  {M : Model F} (b : Hub F κ)

local notation "η" => algebraMap ℚ H

def lam : End b.A := 𝟙 _ - b.sa

def applyPoly : ℤ[X] →ₐ[ℤ] End b.A := aeval b.sa

/-- Induced polarization, all polarizations, and action of θ.
Degree here counts geometric kernel. -/
structure Polar (R : BiLine b.A b.A) : Prop where
  induced : R.IsPolarization (lam b)
  degree_induced : degree (lam b) = 25
  degrees (g) : R.IsPolarization g → ∃ a : ℕ, 0 < a ∧ degree g = 25 * a^4
  self : let u := applyPoly b (X+X^4)
         R.IsAdjoint R u u
  theta_polar : R.IsPolarization (applyPoly b theta)

/-- Four derivatives in terms of heights. `projHeight` is
⟨eⱼ x, e₋ⱼ y⟩ over H in the duality R, written out. -/
def projHeight (f : FieldData H) (R : BiLine b.A b.A) (j : Five) (x y : b.A.pts H) : ℂ :=
  ∑ r : Five, ∑ t : Five, ζ ^ (-j * r).val / 5 * (ζ ^ (j * t).val / 5) *
    (R.bc η).height (forward b.A (f.rot r).toAlgHom x) (forward b.A (f.rot t).toAlgHom y)

def gauss (χ : Character eleven 5) (j : Five) :=
  gaussSum (χ.dir (ζ ^ j.val))⁻¹ ZMod.stdAddChar

def vector (i : Five) : ℤ := ![3,4,0,-4,-3] ⟨i.val, i.val_lt⟩

/-- The identification of A(H) with integral vectors will be `n`.
This identifies with trace-zero integers via `pack`. -/
def pack (f : FieldData H) (v : Five → ℤ) : H := ∑ i, v i • f.rot i f.b

structure FieldLattice (f : FieldData H) : Prop where
  injective : Function.Injective (pack f)
  range (x) : (∃ v, pack f v = x) ↔ IsIntegral ℤ x
  trace (v) : Algebra.trace ℚ H (pack f v) = -↑(∑ i, v i)
  gram (i j) :
    Algebra.trace ℚ H (f.rot i f.b * f.rot j f.b) = (if i = j then 11 else 0) - 2
  marked : pack f vector = α f

variable {f : FieldData H}

structure Height (χ : Character eleven 5) (y : F.rational)
    (R : BiLine b.A b.A) (v : ℝ) (N : Kernel f F b.A) where
  n : b.A.pts H →+ (Five → ℤ)
  chart (x i) : N.chart (.id ℚ H) x i = n x i • F.map η rfl y
  injective : Function.Injective n
  range (w) : (∃ x, n x = w) ↔ ∑ i, w i = 0
  D : (Five → ℤ) →+ b.A.pts H
  D_coord (w i) : n (D w) i = w i - w (i-1)
  D_kernel (w) : D w = 0 ↔ ∀ i, w i = w 0
  D_surj : Function.Surjective D
  pairing (x w) : (R.bc η).height x (D w) = 5 * h * ↑(∑ i, n x i * w i)
  image (x) : (lam b).app η x = D (n x)
  index (w) : (∃ x, (lam b).app η x = D w) ↔ 5 ∣ ∑ i, w i

  Q : b.A.pts H
  n_Q : n Q = vector
  theta_Q (i) : n ((applyPoly b theta).app η Q) i = 2 * (5 * unitVector i - 1)
  determines (x : b.A.pts H) :
    (lam b).app η ((applyPoly b theta).app η x) = (10:ℤ) • D unitVector ↔ x = Q

  /-- The left side is the derivative, by `Phase`. -/
  formula (j) : j ≠ 0 →
    8 * (v:ℂ)^4 * h / 121 * d f j =
      8 * (v:ℂ)^4 / 121 * gauss χ j * projHeight b f R j Q (D unitVector)

variable {N : Kernel f F b.A}

def push {A : Points ℚ} (g : A ⟶ A) (z : Galois ℚ → A.geom) (σ : Galois ℚ) : A.geom :=
  g.app _ (z σ)

/-- Sha is cyclic as a ℤ[X]-module via shift; a generator is the
specified array, and the annihilator ideal is (Φ₅,θ). -/
structure Presentation (T : Coding M N) : Prop where
  cyclo : applyPoly b fifth = 0
  locally (C p) : LocallySplit b.A C (push (applyPoly b p) (T.z array))
  kernel (p) : Boundary b.A (push (applyPoly b p) (T.z array)) ↔
    ∃ s t, p = fifth * s + theta * t
  spans (C z) : LocallySplit b.A C z →
    ∃ p, Boundary b.A (z - push (applyPoly b p) (T.z array))

def tau (T : Coding M N) (C : Completions ℚ) : Sel b.A C ⊤ :=
  Sel.shaCl _ (T.locally C traceCode)

structure Obstacle (R : BiLine b.A b.A) (T : Coding M N) : Prop where
  cost (C) : ∃ c, R.IsPairing C c ∧ c (tau b T C) (tau b T C) ≠ 0
  kills (g) : R.IsPolarization g → Boundary b.A (push g (T.z traceCode))

/-- `N` uses the literal coordinates of the restriction of scalars,
numbered according to the rotation.
`T` uses y and has quintic cocycle the trace class. -/
structure Linked (y : F.rational) (T : Coding M N) : Prop where
  rotation (i) : f.rot i = κ.symm (Multiplicative.ofAdd i)
  coord {L : Type} [Field L] [CharZero L] (o : H →ₐ[ℚ] L) (x i) :
    N.chart o x i =
      F.resBCoord _ _ (o.comp (f.rot i).toAlgHom).comp_algebraMap (b.i.app _ x)
  point : T.P = F.map (algebraMap ℚ Ω) rfl y
  trace : b.IsTau y (T.z traceCode)

def Detects {χ y v R} (T : Coding M N) (L : Height b χ y R v N) : Prop :=
  let x : b.A.geom := forward b.A T.i (L.D unitVector)
  ∀ σ, push (lam b) (T.z traceCode) σ = b.A.act σ x - x

open Three89

variable (M)

/-- Full conclusion for a hub, point y, autoduality P (negative principal),
and conductor-eleven character. -/
structure Exhibit (y : F.rational) (P : BiLine F F) (χ : Character eleven 5) where
  generator : Function.Bijective (fun n : ℤ => n • y)
  localTrace (C : Completions ℚ) (w) : Function.Surjective (b.tr.app (algebraMap ℚ (C.atPlace w).F))
  globalTrace (n : ℤ) : (∃ x, b.tr.app (algebraMap ℚ ℚ) x = n • y) ↔ 5 ∣ n
  av : b.A.IsAV
  dim : b.A.dim = 4
  empty : ∀ x : b.A.rational, x = 0

  dataField : FieldData H
  fieldLattice : FieldLattice dataField
  coords : Kernel dataField F b.A
  coding : Coding M coords
  link : Linked b y coding
  exhaustive : coding.Exhaustive
  optimal : Optimal coding
  columns : Columns coding

  period : Elliptic.IsPeriod F1 F.period
  overField : Over H F F.period h
  phase : Phase dataField b.A F.period h
  sound : χ.Sound F
  theta_exact : χ.IsTheta F theta

  R : BiLine b.A b.A
  induced : b.InducedA P R
  dual : R.IsDuality

  polar : Polar b R
  lattice : Height b χ y R F.period coords
  detects : Detects b coding lattice
  presentation : Presentation b coding
  obstacle : Obstacle b R coding

def Claim (c : Case) : Prop :=
  Nonempty (Exhibit c.M c.hub c.y c.P c.χ)

def Statement : Prop := ∃ c, Claim c

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Theta

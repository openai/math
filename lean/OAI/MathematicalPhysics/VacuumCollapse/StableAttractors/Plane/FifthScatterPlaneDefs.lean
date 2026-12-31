module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCollision
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinNumerator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Nil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthIncidentPullTen

/-!
# Plane collision coefficient: definition via squarefree recurrence

We use reduced wave normalization and multiply by det², which leaves
the full coefficient unchanged once the proper equations hold. On the
last leg we conjugate the incoming polarization. The factor i/2 comes
from solving the resonant transport after integration along the ray.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Plane

set_option autoImplicit false

open ER

variable {ι R : Type} [CommRing R] [Algebra ℚ R]

/-- Minkowski diagonal. -/
def eta : Ten R := pack fun i j =>
  if i = j then (if i = 0 then -1 else 1) else 0

/-- `p i` is the **derivative** weight (i times signed momentum). -/
def d (p : ι → Four R) (a : Fin 4) (z : Nil ι R) : Nil ι R :=
  ⟨fun t => (∑ i ∈ t, p i) a * z.coeff t⟩

def symbol (p : ι → Four R) (t : Finset ι) : R :=
  Raw.quad eta (∑ i ∈ t, p i)

def inp (p : ι → Four R) (g : Ten (Nil ι R)) : Inp (Nil ι R) :=
  Inp.mk g (fun i a => d p i (g a)) (fun i j a => d p i (d p j (g a))) 0

def residual (p : ι → Four R) (g : Ten (Nil ι R)) : Ten (Nil ι R) :=
  (inp p g).num

variable [Fintype ι]

def seed (v : ι → Ten R) : Ten (Nil ι R) :=
  fun a => Nil.C (eta a) + ∑ i, Nil.single {i} (v i a)

/-- One step to clear residuals, updating simultaneously every middle
mode. `inv` supplied with the symbol inverses there. -/
def improve (p : ι → Four R) (inv : Finset ι → R)
    (g : Ten (Nil ι R)) : Ten (Nil ι R) :=
  g - fun a => ⟨fun t =>
    if 2 ≤ t.card ∧ t.card < Fintype.card ι then inv t * (residual p g a).coeff t else 0⟩

/-- Finite recursion (triangular in subset cardinality). -/
def solve (p : ι → Four R) (inv : Finset ι → R)
    (v : ι → Ten R) : Ten (Nil ι R) :=
  (improve p inv)^[Fintype.card ι] (seed v)

def output (p : ι → Four R) (inv : Finset ι → R) (v : ι → Ten R) : Ten R :=
  fun a => (residual p (solve p inv v) a).coeff Finset.univ

/-! ### Complex helicity coordinates -/

open Complex (I)

/-- Basis element of helicity. -/
def basis : Hel → Two ℂ
  | .pos => ![1, -I]
  | .neg => ![1, I]

def split (v : Two ℂ) : Amp
  | .pos => (v 0 + I * v 1) / 2
  | .neg => (v 0 - I * v 1) / 2

def inverseSplit (a : Amp) : Two ℂ :=
  ![a .pos + a .neg, -I * (a .pos - a .neg)]

/-- Change of basis from screen shear components to helicities. -/
def helicities : Two ℂ ≃ₗ[ℂ] Amp where
  toFun := split
  invFun := inverseSplit
  map_add' x y := by
    funext h
    cases h <;> simp only [Pi.add_apply, split] <;> ring
  map_smul' r x := by
    funext h
    cases h <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, split] <;> ring
  left_inv x := by
    funext i
    fin_cases i
    · change split x .pos + split x .neg = x 0
      simp only [split]; ring
    · change -I * (split x .pos - split x .neg) = x 1
      simp only [split]; linear_combination -x 1 * Complex.I_sq
  right_inv a := by
    funext h
    cases h <;> simp [split, inverseSplit, ← mul_assoc]

theorem split_linear : IsLinearMap ℂ split := helicities.toLinearMap.isLinear

theorem inverseSplit_linear : IsLinearMap ℂ inverseSplit := helicities.symm.toLinearMap.isLinear

theorem split_inverseSplit (a : Amp) : split (inverseSplit a) = a := helicities.right_inv _

theorem inverseSplit_split (v : Two ℂ) : inverseSplit (split v) = v := helicities.left_inv _

def axes (L : Label) : Basis2 ℝ := ![X.cons 0 L.e₁, X.cons 0 L.e₂]

def complexify (e : Basis2 ℝ) : Basis2 ℂ :=
  fun a i => e a i

def pol (L : Label) (h : Hel) : Ten ℂ :=
  Raw.liftTT eta (complexify (axes L)) (basis h)

def read (e : Basis2 ℝ) (v : Ten ℂ) : Amp :=
  split (Raw.readTT (complexify e) v)

variable {n : ℕ}

def weights (P : Collision n) (i : Fin n) : Four ℂ :=
  fun a => I * Far.sign i * (P.leaf i).cov a

def invSym (P : Collision n) (t : Finset (Fin n)) : ℂ :=
  if 2 ≤ t.card ∧ t.card < n then (symbol (weights P) t)⁻¹ else 0

/-- Unit representative input to test the event on pure positive-sheet
polarizations. Conjugates the last leaf. -/
def input (P : Collision n) (hv : Fin n → Hel) (i : Fin n) : Ten ℂ :=
  fun a => Far.signAct i (pol (P.leaf i) (hv i) a)

def coefficients (P : Collision n) (hv : Fin n → Hel) : Amp :=
  (I / 2) • read (axes P.out) (output (weights P) (invSym P) (input P hv))

def pullVec (A : Mat 4) (v : Four ℂ) : Four ℂ :=
  fun i => ∑ j, A j i * v j

def pullAll (A : Mat 4) (g : Ten (Nil (Fin n) ℂ)) : Ten (Nil (Fin n) ℂ) :=
  fun j => ⟨fun s => pullSymℂ A (fun i => (g i).coeff s) j⟩

def Lorenz (L : Label) (h : Ten ℂ) : Prop :=
  Raw.symC eta (fun i => (L.cov i : ℂ)) h = 0

/-- Mode metric in Minkowski. Includes η base, given singleton
inputs, zero full displacement (for collision arities). -/
def fill (P : Collision n) (v : Fin n → Ten ℂ) (s : Finset (Fin n)) : Ten ℂ :=
  fun j => (solve (weights P) (invSym P) v j).coeff s

/-- Full residual in Minkowski. Project and normalize by i/2 to get the
interaction output in helicity coordinates. -/
def fire (P : Collision n) (v : Fin n → Ten ℂ) : Ten ℂ :=
  output (weights P) (invSym P) v

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Plane

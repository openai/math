module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotDefs

/-!
# Polarization and squarefree coefficient extraction

Analytic calculus for the circuit (Part V). In extracting mixed
coefficients we can work with first, directional derivatives exclusively.
These are defined by the same **internal** quadrature as `pcoeff`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

noncomputable section
set_option autoImplicit false

section Internal

variable (K : Scale) [Cur] {V E ι : Type*}
variable [AddCommMonoid V] [SMul ℝ V] [AddCommMonoid E] [SMul ℝ E]

/-- First derivative in direction `v`, in powers. -/
def polarD (v : V) (f : V → E) (x : V) : E :=
  K.pcoeff .arc (fun u => f (x + u • v)) 1

/-- Polarization (unnormalized) on the indicated sublist at the given base point. -/
def polarAt (f : V → E) (v : ι → V) (s : Finset ι) : V → E :=
  s.toList.foldr (fun i => K.polarD (v i)) f

/-- Polarization on the full list, at zero. -/
def polar [Fintype ι] (f : V → E) (v : ι → V) : E :=
  K.polarAt f v Finset.univ 0

/-- Coefficient of the squarefree monomial with support `s`. -/
def mix (f : (ι → ℝ) → E) (s : Finset ι) : E :=
  open Classical in K.polarAt f (fun i => Pi.single i 1) s 0

end Internal

variable (K : Scale)
variable {V : ℋ (Type*)} [∀ [Cur], AddCommMonoid V] [∀ [Cur], SMul ℝ V]
variable {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]

/-- Subpower-stable disk for testing polarization. -/
structure IsDisk (D : (ℋ V) → Prop) : Prop where
  zero : D 0
  add {x y : ℋ V} : D x → D y → D (x + y)
  smul {t : ℋ ℝ} {x : ℋ V} : K.Bd 0 t → D x → D (t • x)

/-- Analytic along lines (enough to control all mixed coefficients). -/
def ArcMap (D : (ℋ V) → Prop) (f : ℋ (V → E)) : Prop :=
  ∀ x v : ℋ V, D x → D v → K.Plot .arc (fun t => f (x + t • v))

/-- Multivariate plot on the subpower polydisk. -/
def GridPlot {ι : Type*} [Fintype ι] (f : ℋ ((ι → ℝ) → E)) : Prop :=
  K.ArcMap (V := ι → ℝ) (E := E) (fun x => K.Bd 0 x) f

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

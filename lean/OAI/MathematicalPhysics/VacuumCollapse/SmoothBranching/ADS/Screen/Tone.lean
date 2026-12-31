module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Scope.HearScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverCore

/-!
# Weighted fields for exterior problems

For ADS qscreen. We consider tensors with a bound and expansion
after weighting by a power of radius. This goes both for fields on
both matching faces and for fields on just the outer one (the latter
**can** be singular). Separate out symmetry conditions and gauge
conditions. We work with families including orbit agreement.

In the outer problems one solves a Jacobi equation around
a regular metric (`Master`), a regular filling of the whole disk.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo Hear

variable [Request] [Design] [Block] [Loom]
variable {X R : Type}

/-- Weight by power of radius. -/
def pitch {A : Type} [SMul K A] (n : ℕ) (f : X → TField A) : X → TField A :=
  fun a θ x => rhoDisk x ^ n • f a θ x

theorem pitch_zero {A : Type} [MulAction K A] (f : X → TField A) :
    pitch 0 f = f := by
  funext a θ x
  rw [pitch, pow_zero, one_smul]

namespace Scope

variable [Reps X R] (S : Scope X)

/-- Also require speed small as for Echo solvers. -/
structure Strike (j : ℝ) : Prop extends S.Valid j where
  fast (a) : a ∈ S.F.dom → Price (reserve S.F.k) (S.σ a)

/-- Wall signal. -/
structure Hymn (v : ℝ) (p : X → WallTen) : Prop extends S.Face v p where
  signal (a) : a ∈ S.F.dom → SignalW (p a)

/-- The solution at which to linearize in the outer problem. -/
structure Master (w : ℝ) (g : X → LabTen) : Prop where
  metric : S.F.Metric S.σ w g
  vac (a) : a ∈ S.F.dom → Vac (S.σ a) (g a)
  agree {a b r} : S.sync a b r → AgreeT r (g a) (g b) kTube

/-- Tensor with symmetries. -/
structure Lyric (m : K) (j : ℝ) (n : ℕ) (v : ℝ) (f : X → LabTen) : Prop where
  field : S.FieldOK m j v (pitch n f)
  symm (a) : a ∈ S.F.dom → ∀ θ x, x ∈ fieldSet m → (f a θ x).IsSymm
  invt (a) : a ∈ S.F.dom → InvtT (f a) (fieldSet m)

/-- Variation (basic radial gauge and drive constraints). -/
structure Line (m : K) (j : ℝ) (n : ℕ) (v : ℝ) (h : X → LabTen) : Prop
    extends S.Lyric m j n v h where
  radial (a) : a ∈ S.F.dom → ∀ θ x, x ∈ fieldSet m → (S.F.strip a).Collar x →
    FG.RadialVar (h a θ) x
  coef1 (a) : a ∈ S.F.dom → coef 1 (h a) = 0
  atf (a) : a ∈ S.F.dom → ATFW (Lab.dDrive (S.σ a) (h a))
  odd (a) : a ∈ S.F.dom → OddW (Lab.dDrive (S.σ a) (h a))

/-- Clean variation. -/
structure Hold (m : K) (j : ℝ) (n : ℕ) (v : ℝ) (g h : X → LabTen) : Prop
    extends S.Line m j n v h where
  clean (a) : a ∈ S.F.dom → CleanVar (S.σ a).ν (g a) (h a)

/-! ## Operators -/

def dDrive (h : X → LabTen) : X → WallTen :=
  fun a => Lab.dDrive (S.σ a) (h a)

def dmom (g h : X → LabTen) : X → WallTen :=
  fun a => Lab.dmom (S.σ a) (g a) (h a)

def linRes (g h : X → LabTen) : X → LabTen :=
  fun a => Lab.linRes (S.σ a).ν (g a) (h a)

def divB (g h : X → LabTen) : X → TField (KV 4) :=
  fun a => Lab.divB (S.σ a).ν (g a) (h a)

def crop {A : Type} [SMul K A] (j : ℝ) (f : X → TField A) : X → TField A :=
  fun a => Hear.crop (S.F.strip a) j (f a)

end Scope

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

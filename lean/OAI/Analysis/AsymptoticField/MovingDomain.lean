module

public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Embedding


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable {T X E : Type}

/-- Freeze a field at one time/parameter. -/
abbrev freeze (f : T × X → E) (t : T) (x : X) : E := f (t, x)

/-- Freeze a domain. -/
def fibre (S : Set (T × X)) (t : T) := {x | (t, x) ∈ S}

@[simp] theorem mem_fibre {S : Set (T × X)} {t : T} {x : X} : x ∈ fibre S t ↔ (t, x) ∈ S := .rfl

lemma fibre_mono {D S : Set (T × X)} (hs : D ⊆ S) (t : T) : fibre D t ⊆ fibre S t :=
  fun _ hx => hs hx

lemma fibre_prod_of_mem {U : Set T} {t : T} (ht : t ∈ U) (Ω : Set X) :
    fibre (U ×ˢ Ω) t = Ω := by ext; simp [ht]

/-- Coordinates changed in each fibre. -/
def along (Y : T × X → E) (p : T × X) : T × E := (p.1, Y p)

/-- Compact containment (an intermediate `KSet`). -/
def Inset {X₀ : ℕ → Type} [Model X X₀] (S K : Set X) : Prop :=
  ∃ L, KSet L ∧ K ⊆ L ∧ L ⊆ S

/-- Nonzero points lie inside `K` (only checked on `S`). -/
def Inside [Zero E] (S K : Set X) (f : X → E) : Prop :=
  ∀ ⦃p⦄, p ∈ S → f p ≠ 0 → p ∈ K

/-- Compact containment over compact parameter sets. Think `K` well inside
the workspace `S`, locally uniformly in time; `K` not necessarily closed. -/
structure Inlage {T₀ X₀ : ℕ → Type} [Model T T₀] [Model X X₀]
    (U : Set T) (S K : Set (T × X)) : Prop where
  op_base : OpenRep U
  op : OpenRep S
  time : ∀ ⦃p⦄, p ∈ S → p.1 ∈ U
  sub : K ⊆ S
  inner : ∀ ⦃B⦄, KSet B → B ⊆ U → Inset S (K ∩ (B ×ˢ univ))

variable [Scale]

/-- Spatial Jacobian. -/
def frame (Y : T × AsymptoticVector3 → AsymptoticVector3)
    (p : T × AsymptoticVector3) : AsymptoticMatrix3 :=
  jacobianWithin univ (freeze Y p.1) p.2

/-- Partial derivative in time. -/
abbrev dot [NormedAddCommGroup E] [NormedSpace 𝓡 E] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] : (𝓡 × X → E) → (𝓡 × X → E) :=
  dirDerivWithin univ (1, 0)

/-- Volume-preserving coordinates. Non-volume version: `AsymptoticField.SpatialIntegral.IsChange`. -/
structure Place (S : Set AsymptoticVector3)
    (Y : AsymptoticVector3 → AsymptoticVector3) : Prop extends IsChange S Y where
  vol : ∀ x ∈ S, (jacobianWithin univ Y x).det = 1

section
variable {T₀ : ℕ → Type} [Model T T₀] [NormedAddCommGroup T] [NormedSpace 𝓡 T]

/-- Parameterized change of coordinates (no volume assumption). -/
structure Travel (S : Set (T × AsymptoticVector3))
    (Y : T × AsymptoticVector3 → AsymptoticVector3) : Prop where
  op : OpenRep S
  reg : RegularOn Y S
  inj : ∀ t, InjOn (freeze Y t) (fibre S t)
  det : ∀ p ∈ S, (frame Y p).det ≠ 0

/-- Moving, volume preserving coordinates. -/
structure Move (S : Set (T × AsymptoticVector3))
    (Y : T × AsymptoticVector3 → AsymptoticVector3) : Prop extends Travel S Y where
  vol : ∀ p ∈ S, (frame Y p).det = 1

end

variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Transport a field to physical space; no Jacobians. -/
abbrev put (S : Set AsymptoticVector3) (Y : AsymptoticVector3 → AsymptoticVector3)
    (f : AsymptoticVector3 → E) : AsymptoticVector3 → E := chartPush S Y f

/-- Transport a density. -/
def denPush (S : Set AsymptoticVector3) (Y : AsymptoticVector3 → AsymptoticVector3)
    (f : AsymptoticVector3 → E) : AsymptoticVector3 → E :=
  put S Y fun x => |(jacobianWithin univ Y x).det|⁻¹ • f x

/-- Transport a field, parameterized. -/
def put2 (S : Set (T × AsymptoticVector3)) (Y : T × AsymptoticVector3 → AsymptoticVector3)
    (f : T × AsymptoticVector3 → E) (q : T × AsymptoticVector3) : E :=
  put (fibre S q.1) (freeze Y q.1) (freeze f q.1) q.2

/-- Transport a density, parameterized. -/
def denPush2 (S : Set (T × AsymptoticVector3))
    (Y : T × AsymptoticVector3 → AsymptoticVector3) (f : T × AsymptoticVector3 → E)
    (q : T × AsymptoticVector3) : E :=
  denPush (fibre S q.1) (freeze Y q.1) (freeze f q.1) q.2

end AsymptoticField.MovingDomain

end

end OAI.Analysis

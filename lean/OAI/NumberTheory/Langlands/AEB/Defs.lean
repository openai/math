module

public import OAI.NumberTheory.Langlands.Spectral
public import OAI.NumberTheory.Langlands.HilbRep.KFinite

/-!
# HC convention for cuspidal representations

Side dictionary for Paper 5 (the Satake equations; cf. its centering lemma).
Here: a form-space version and a spectral version. They agree.

Throughout this file we have in mind positive rank; and a maximal compact at
infinity. We don't put these restrictions on the definitions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AEB

open LieTheory.Langlands

set_option autoImplicit false

open Filter Topology _root_.MeasureTheory MGL
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "A" => ArchGL n F

/-! ### Form spaces -/

structure MaxCompact (K : Subgroup A) : Prop where
  compact : IsCompact (K : Set A)
  max (H : Subgroup A) : IsCompact (H : Set A) → K ≤ H → H ≤ K

variable (n F) in
/-- The standard maximal compact at infinity. -/
def stdK : Subgroup A where
  carrier := {g | ∀ v, g v ∈ maxK n _}
  one_mem' _ := Subgroup.one_mem _
  mul_mem' ha hb v := Subgroup.mul_mem _ (ha v) (hb v)
  inv_mem' ha v := Subgroup.inv_mem _ (ha v)

def right (g : G) : (G → ℂ) →ₗ[ℂ] G → ℂ where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Lie action (real Lie algebra of the archimedean factors):
differentiate right translation. Only used on smooth functions. -/
def D (X : LieAlg A) (f : G → ℂ) (g : G) : ℂ :=
  leftDeriv X (fun a => f (g * ofArch a)) 1

/-- Indices for the operators defining stability, simplicity and isomorphism. -/
inductive Cmd (K : Subgroup A) : Type
  | rt (g : G) (h : arch g ∈ K)
  | lie (X : LieAlg A)

def act (K : Subgroup A) : Cmd K → (G → ℂ) → G → ℂ
  | .rt g _ => right g
  | .lie X => D X

section

variable {I E E' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']

def Stable (a : I → E → E) (W : Submodule ℂ E) : Prop :=
  ∀ i {x}, x ∈ W → a i x ∈ W

structure Simple (a : I → E → E) (W : Submodule ℂ E) : Prop where
  stable : Stable a W
  ne : W ≠ ⊥
  eq_of {V} (le : V ≤ W) (st : Stable a V) (hne : V ≠ ⊥) : V = W

/-- Intertwining, on stable subspaces. -/
def Respects (a : I → E → E) (b : I → E' → E') {W : Submodule ℂ E} {V : Submodule ℂ E'}
    (e : W → V) : Prop :=
  ∀ i (x y : W), a i x.val = y.val → b i (e x).val = (e y).val

def Iso (a : I → E → E) (b : I → E' → E') (W : Submodule ℂ E) (V : Submodule ℂ E') : Prop :=
  ∃ e : W ≃ₗ[ℂ] V, Respects a b e

end

/-- Base conditions on functions. Cusp: pointwise vanishing of constant terms
along maximal proper standard parabolics; level: finite with no preset bound;
moderate growth: relative to the two-sided adelic height. -/
structure Base (f : G → ℂ) : Prop where
  continuous : Continuous f
  rational : ∀ (γ : MGL n F) g, f (rat γ * g) = f g
  cusp : IsCuspidal f
  level : ∀ᶠ k : FinGL n F in 𝓝 1, right k.val f = f
  growth : ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ g, ‖f g‖ ≤ C * height g ^ d

def ArchSmooth (f : G → ℂ) : Prop :=
  ∀ g, Smooth (fun a : A => f (g * ofArch a))

def KFinite (K : Subgroup A) (f : G → ℂ) : Prop :=
  (Submodule.span ℂ (Set.range fun k : K => right (ofArch k.val) f)).FG

/-- Irreducible HC module in cusp forms. We need no Z-finiteness,
central character, or uniform growth hypotheses. -/
structure HC (K : Subgroup A) (W : Submodule ℂ (G → ℂ)) : Prop where
  simple : Simple (act K) W
  base : ∀ {f}, f ∈ W → Base f
  smooth : ∀ {f}, f ∈ W → ArchSmooth f
  kfinite : ∀ {f}, f ∈ W → KFinite K f

abbrev Isomorphic (K : Subgroup A) := Iso (act K) (act K)

/-- Common positive scalars at infinity act trivially. -/
def Centered (W : Submodule ℂ (G → ℂ)) : Prop :=
  ∀ f ∈ W, ∀ t g, f (split n F t * g) = f g

/-- Admits an invariant positive definite Hermitian form. -/
def Unitarizable (K : Subgroup A) (W : Submodule ℂ (G → ℂ)) : Prop :=
  ∃ b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ,
    (∀ f f', conj (b f f') = b f' f) ∧
    (∀ f, f ≠ 0 → 0 < (b f f).re) ∧
    (∀ g : G, arch g ∈ K → ∀ f f' h h' : W,
      right g f.val = h.val → right g f'.val = h'.val → b h h' = b f f') ∧
    (∀ X : LieAlg A, ∀ f f' h h' : W,
      D X f.val = h.val → D X f'.val = h'.val → b h f' = - b f h')

/-! ### Spectral models -/

/-- K-finite smooth vectors, including the finite-level condition. -/
def fin (K : Subgroup A) (π : HilbRep G) : Submodule ℂ π.ASmooth :=
  (π.arch.res K).finitePart.comap π.aVal.toLinearMap

def step (K : Subgroup A) (π : HilbRep G) : Cmd K → π.ASmooth → π.ASmooth
  | .rt g _ => π.aρ g
  | .lie X => π.adρ X

/-- Image in an isometric realization (cf. `CuspRealization`). -/
def space (K : Subgroup A) {π : HilbRep G} (r : CuspRealization π) :
    Submodule ℂ (G → ℂ) :=
  (fin K π).map r.form

/-- Twist a space by `|det|^s`. -/
def twist (s : ℂ) : (G → ℂ) →ₗ[ℂ] G → ℂ where
  toFun f g := nu s g * f g
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' a f := funext fun g => mul_left_comm (nu s g) a (f g)

/-- Spectral version. -/
def Model (K : Subgroup A) (W : Submodule ℂ (G → ℂ)) (π : UCusp F n) (s : ℂ) : Prop :=
  ∃ r : CuspRealization π.rep, W = (space K r).map (twist s)

end OAI.NumberTheory.Langlands.AEB

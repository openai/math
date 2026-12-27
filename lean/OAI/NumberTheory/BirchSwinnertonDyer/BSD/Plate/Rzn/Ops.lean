module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Raw.RawProof

/-!
# Realization operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ
open scoped Topology

namespace Rzn

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]

variable (X : Rzn V) (Y : Rzn W)
variable {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)]

namespace Raw

theorem unit_good : unit.Good := by
  exact good_unit

theorem twist_good (m : ℤ) : (twist X m).Good := by
  exact good_twist X m

theorem pull_good (f : W →ₗ[ℚ] V) (hf : Injective f) (h : X.Stable f.range) :
    (pull X f).Good := by
  exact good_pull X f hf h

theorem push_good (f : V →ₗ[ℚ] W) (hf : Surjective f) (h : X.Stable f.ker) :
    (push X f).Good := by
  exact good_push X f hf h

theorem prod_good : (prod X Y).Good := by
  exact good_prod X Y

theorem pi_good [Finite ι] (A : ∀ i, Rzn (M i)) : (pi A).Good := by
  exact good_pi A

theorem tensor_good : (tensor X Y).Good := by
  exact good_tensor X Y

end Raw

def unit : Rzn ℚ := Raw.unit.make Raw.unit_good

/-- Tate twist (cyclotomic power m). -/
def twist (m : ℤ) : Rzn V := (Raw.twist X m).make (Raw.twist_good ..)

def tate (m : ℤ) : Rzn ℚ := unit.twist m

/-- Transport to a stable subrepresentation along an injection. -/
def pull (f : W →ₗ[ℚ] V) (hf : Injective f) (h : X.Stable f.range) : Rzn W :=
  (Raw.pull X f).make (Raw.pull_good X f hf h)

/-- Transport to a quotient along a surjection. -/
def push (f : V →ₗ[ℚ] W) (hf : Surjective f) (h : X.Stable f.ker) : Rzn W :=
  (Raw.push X f).make (Raw.push_good X f hf h)

def sub (p : Submodule ℚ V) (h : X.Stable p) : Rzn p :=
  X.pull p.subtype p.subtype_injective (by rwa [Submodule.range_subtype])

def quot (p : Submodule ℚ V) (h : X.Stable p) : Rzn (V ⧸ p) :=
  X.push p.mkQ p.mkQ_surjective (by rwa [Submodule.ker_mkQ])

theorem stable_top {l : Filter (GalAbs ℚ)} : X.Stable ⊤ l := by
  constructor
  · rw [Submodule.baseChange_top, DefinedOver]
    simpa using X.form.span
  · rw [Submodule.baseChange_top]
    constructor <;> intros <;> trivial
  · simp

def map (e : V ≃ₗ[ℚ] W) : Rzn W :=
  X.pull e.symm.toLinearMap e.symm.injective (by
    rw [LinearMap.range_eq_top.mpr e.symm.surjective]
    exact X.stable_top)

def prod : Rzn (V × W) := (Raw.prod X Y).make (Raw.prod_good ..)

def pi [Finite ι] (A : ∀ i, Rzn (M i)) : Rzn (∀ i, M i) :=
  (Raw.pi A).make (Raw.pi_good ..)

def tensor : Rzn (V ⊗[ℚ] W) := (Raw.tensor X Y).make (Raw.tensor_good ..)

/-! ## Some definitional equations -/

theorem unit_D {x} : x ∈ unit.D ↔ aug ℂ x ∈ alg := by
  change aug ℂ x ∈ (1 : Submodule alg ℂ) ↔ _
  rw [Submodule.mem_one]
  exact ⟨by rintro ⟨a,h⟩; rw [←h]; exact a.2, fun h => ⟨⟨_,h⟩,rfl⟩⟩

theorem unit_H : unit.H = Hodge.tate _ 0 := rfl

@[simp] theorem unit_ρ (g) : unit.ρ g = 1 := rfl

theorem twist_D (m : ℤ) {x} : x ∈ (X.twist m).D ↔ tpi ^ m • x ∈ X.D := Iff.rfl

theorem twist_H (m : ℤ) : (X.twist m).H = X.H.twist m := rfl

theorem twist_F (m i : ℤ) : (X.twist m).F i = X.F (i + m) := rfl

theorem twist_ρ (m : ℤ) (g) : (X.twist m).ρ g = cycl₂ g ^ m • X.ρ g := rfl

theorem tate_D (m : ℤ) {x} : x ∈ (tate m).D ↔ tpi ^ m * aug ℂ x ∈ alg := by
  rw [tate, twist_D, unit_D, map_smul, smul_eq_mul]

theorem tate_H (m : ℤ) : (tate m).H = Hodge.tate _ m := by
  change (Hodge.tate _ 0).twist m = _
  unfold Hodge.twist Hodge.tate Hodge.spot
  congr 1 <;> funext i <;> simp <;> split_ifs <;> first | rfl | omega

theorem tate_ρ (m : ℤ) (g) : (tate m).ρ g = cycl₂ g ^ m • (1 : Module.End _ _) := rfl

end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

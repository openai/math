module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereRotation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereHarmDef

/-!
# Spin harmonic fields

A field combines a scalar and a tangent vector on the unit sphere. We
always use the same radial extension so fields live in ordinary subspaces
of the function space.

`Mode l` captures spin l by imposing a harmonic mode condition
on Spin (so eigenvalue for degree 2l). See `Mode` for properties
and `Target` for the high mode constructions for C7.5.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin

set_option autoImplicit false

open scoped Accelerate FastAdditive

/-- Co-rotated pullback of a scalar and spatial vector. -/
def orbit (p : X 4) (f : X 3 → X 4) (x : X 3) : X 4 :=
  actT (conj p) (f (act p x))

/-- Infinitesimal rotation on fields. -/
def derive (i : Fin 3) (f : X 3 → X 4) (x : X 3) : X 4 :=
  fderiv ℝ (fun p => orbit p f x) one (gen i)

structure IsField (f : X 3 → X 4) : Prop where
  at_zero : f 0 = 0
  radial : ∀ x, f (ang x) = f x
  tan : ∀ x ∈ shell 3, x ⬝ᵥ X.tail (f x) = 0

/-- Single angular momentum mode. Harmonicity here is tested on
the orbit (a function of a unit quaternion). -/
structure Mode (l : ℕ) (f : X 3 → X 4) : Prop extends IsField f where
  harm : IsHarm (2*l) (fun p => orbit p f)

variable (p q : X 4) (f g : X 3 → X 4)

@[simp] lemma orbit_one : orbit one f = f := by
  funext x
  simp only [orbit, conj_one', act_one, actT_one]

lemma orbit_mul : orbit (mul p q) f = orbit q (orbit p f) := by
  funext x
  rw [orbit, conj_mul', actT_mul, act_mul]
  rfl

@[simp] lemma orbit_zero : orbit p 0 = 0 := by
  funext x
  simp only [orbit, Pi.zero_apply, actT_zero]

@[simp] lemma orbit_add : orbit p (f+g) = orbit p f + orbit p g := by
  funext x
  simp only [orbit, Pi.add_apply, actT_add]

@[simp] lemma orbit_smul (c : ℝ) : orbit p (c • f) = c • orbit p f := by
  funext x
  simp only [orbit, Pi.smul_apply, actT_smul]

def orbitL : (X 3 → X 4) →ₗ[ℝ] (X 3 → X 4) where
  toFun := orbit p
  map_add' := orbit_add p
  map_smul' c f := orbit_smul p f c

lemma orbitL_apply : orbitL p f = orbit p f := rfl

variable {f g} {l : ℕ}

lemma IsField.zero : IsField 0 := by
  refine ⟨rfl, fun _ => rfl, fun x _ => ?_⟩
  simp

lemma IsField.add (hf : IsField f) (hg : IsField g) : IsField (f + g) where
  at_zero := by rw [Pi.add_apply, hf.at_zero, hg.at_zero, add_zero]
  radial x := by rw [Pi.add_apply, Pi.add_apply, hf.radial, hg.radial]
  tan x hx := by rw [Pi.add_apply, X.tail_add, dotProduct_add, hf.tan x hx, hg.tan x hx, add_zero]

lemma IsField.smul (hf : IsField f) (c : ℝ) : IsField (c • f) where
  at_zero := by rw [Pi.smul_apply, hf.at_zero, smul_zero]
  radial x := by rw [Pi.smul_apply, Pi.smul_apply, hf.radial]
  tan x hx := by rw [Pi.smul_apply, X.tail_smul, dotProduct_smul, hf.tan x hx, smul_zero]

lemma Mode.zero : Mode l 0 :=
  ⟨IsField.zero, by simp only [orbit_zero]; exact IsHarm.zero⟩

lemma Mode.add (hf : Mode l f) (hg : Mode l g) : Mode l (f + g) :=
  ⟨hf.toIsField.add hg.toIsField, by
    simp only [orbit_add]
    exact hf.harm.add hg.harm⟩

lemma Mode.smul (hf : Mode l f) (c : ℝ) : Mode l (c • f) :=
  ⟨hf.toIsField.smul c, by
    simp only [orbit_smul]
    exact hf.harm.smul c⟩

def fields : Submodule ℝ (X 3 → X 4) where
  carrier := {f | IsField f}
  zero_mem' := IsField.zero
  add_mem' := IsField.add
  smul_mem' := fun c _ h => IsField.smul h c

lemma mem_fields : f ∈ fields ↔ IsField f := Iff.rfl

def modes (l : ℕ) : Submodule ℝ (X 3 → X 4) where
  carrier := {f | Mode l f}
  zero_mem' := Mode.zero
  add_mem' := Mode.add
  smul_mem' := fun c _ h => Mode.smul h c

lemma mem_modes : f ∈ modes l ↔ Mode l f := Iff.rfl

/-- Finite sums of modes of index ≥ L. -/
def high (L : ℕ) : Submodule ℝ (X 3 → X 4) :=
  ⨆ l, ⨆ (_ : L ≤ l), modes l

lemma high_le_fields (L : ℕ) : high L ≤ fields :=
  iSup_le fun _ => iSup_le fun _ => fun _ h => (mem_modes.mp h).toIsField

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin

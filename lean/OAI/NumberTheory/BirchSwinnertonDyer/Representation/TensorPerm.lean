module

public import OAI.NumberTheory.BirchSwinnertonDyer.RepBasic
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Tensoring with a permutation representation

For a transitive finite G-set X, tensoring with R[X] is isomorphic to
coinducing the restriction to a stabilizer. We allow auxiliary groups:
`X` is a D-set with G-action through `φ : G → D`; `ψ : E → G` maps onto
the stabilizer. Special case: coset action (`tprodPerm`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.Representation

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.Representation

open scoped RepNotation _root_.TensorProduct

variable {R V G D E X : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable [Group G] [Group D] [Group E]

namespace TensorPerm

/-- Tensor to functions via coefficients. -/
def coeff [Finite X] :
    (V ⊗[R] MonoidAlgebra R X) ≃ₗ[R] (X → V) := by
  classical
  letI := Fintype.ofFinite X
  exact TensorProduct.congr (.refl R V)
    (MonoidAlgebra.coeffLinearEquiv R ≪≫ₗ Finsupp.linearEquivFunOnFinite R R X) ≪≫ₗ
    TensorProduct.piRight R R V (fun _ : X => R) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ => _root_.TensorProduct.rid R V)

@[simp]
theorem coeff_tmul [Finite X] (v : V) (p : MonoidAlgebra R X) (x : X) :
    coeff (v ⊗ₜ p) x = p.coeff x • v := rfl

variable [MulAction D X] (ρ : Representation R G V) (φ : G →* D)

theorem coeff_action [Finite X] (g : G) (z : V ⊗[R] MonoidAlgebra R X) (x : X) :
    coeff (ρ.tprod ((ofMulAction R D X).pull φ) g z) x =
      ρ g (coeff z ((φ g)⁻¹ • x)) := by
  induction z using _root_.TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, Pi.add_apply, hz, hw]
  | tmul => simp [tprod_apply]

variable (ψ : E →* G) (x : X)
variable (hstab : ∀ g, g ∈ ψ.range ↔ φ g • x = x)

include hstab in
private theorem fixed (s : E) : (φ (ψ s))⁻¹ • x = x := by
  rw [inv_smul_eq_iff, (hstab _).mp ⟨s, rfl⟩]

/-- Associate to a function on X a vector in the coinduction. -/
def orbit (hstab : ∀ g, g ∈ ψ.range ↔ φ g • x = x) :
    (X → V) →ₗ[R] coindV ψ (ρ.pull ψ) where
  toFun f := ⟨fun g => ρ g (f ((φ g)⁻¹ • x)), by
    intro s g
    simp [mul_smul, fixed φ ψ x hstab]⟩
  map_add' f f' := Subtype.ext <| funext fun g => map_add (ρ g) _ _
  map_smul' r f := Subtype.ext <| funext fun g => map_smul (ρ g) _ _

theorem bijective_orbit (htrans : ∀ y, ∃ g, (φ g)⁻¹ • x = y) :
    Function.Bijective (orbit ρ φ ψ x hstab) := by
  constructor
  · intro f f' h
    funext y
    obtain ⟨g, rfl⟩ := htrans y
    have : ρ g (f ((φ g)⁻¹ • x)) = ρ g (f' ((φ g)⁻¹ • x)) :=
      congrFun (congrArg Subtype.val h) g
    simpa [← Module.End.mul_apply, ← map_mul] using congrArg (ρ g⁻¹) this
  · intro u
    choose t ht using htrans
    let f := fun y => ρ (t y)⁻¹ (u.val (t y))
    refine ⟨f, Subtype.ext (funext fun g => ?_)⟩
    let y := (φ g)⁻¹ • x
    have : g * (t y)⁻¹ ∈ ψ.range := by
      rw [hstab, map_mul, map_inv, mul_smul, ht]
      exact smul_inv_smul _ _
    obtain ⟨s, hs⟩ := this
    change ρ g (ρ (t y)⁻¹ (u.val (t y))) = u.val g
    rw [← Module.End.mul_apply, ← map_mul, ← hs]
    simpa [hs] using (u.property s (t y)).symm

/-- Tensor with a transitive permutation representation is coinduction. -/
def equiv [Finite X]
    (hstab : ∀ g, g ∈ ψ.range ↔ φ g • x = x)
    (htrans : ∀ y, ∃ g, (φ g)⁻¹ • x = y) :
    ρ.tprod ((ofMulAction R D X).pull φ) ≃ᵣ coind ψ (ρ.pull ψ) :=
  .ofLinearEquiv
    (coeff ≪≫ₗ LinearEquiv.ofBijective _ (bijective_orbit ρ φ ψ x hstab htrans))
    (fun g z => Subtype.ext (funext fun s => by
      change ρ s (coeff _ ((φ s)⁻¹ • x)) =
        ρ (s*g) (coeff z ((φ (s*g))⁻¹ • x))
      rw [coeff_action, map_mul, map_mul, Module.End.mul_apply, mul_inv_rev, mul_smul]))

end TensorPerm

/-- Tensor with a permutation representation (coset action). -/
def tprodPerm (ρ : Representation R G V)
    (H : Subgroup D) [Finite (D ⧸ H)]
    (φ : G →* D) (ψ : E →* G)
    (hφ : Function.Surjective φ) (hψ : ψ.range = H.comap φ) :
    ρ.tprod ((perm R H).pull φ) ≃ᵣ coind ψ (ρ.pull ψ) :=
  TensorPerm.equiv ρ φ ψ (↑(1:D) : D ⧸ H)
    (fun g => by
      change _ ↔ (↑(φ g * 1) : D ⧸ H) = ↑(1:D)
      simp [hψ, QuotientGroup.eq])
    (fun y => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨g, hg⟩ := hφ (y⁻¹)
      refine ⟨g, ?_⟩
      change (↑((φ g)⁻¹ * 1) : D ⧸ H) = ↑y
      simp [hg])

end OAI.NumberTheory.BirchSwinnertonDyer.Representation

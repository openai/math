module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aural

/-!
# Betti lift cocycle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common _root_.CategoryTheory CategoryTheory Function

namespace Marking

variable {Y : Primary} (B : Marking Y) (p : Nat.Primes)

open scoped _root_.Matrix
local notation "K" => ℚ_[p]
local notation "Γ" => GalAbs ℚ

/-- The strict cocycle: differential of the Betti-lift column,
pulled back to Y. -/
def z (g : Γ) : Y.obj.ι → K :=
  let y : B.E.obj.ι → K := fun i => B.lift i
  B.r.castInt K *ᵥ (B.E.obj.actQ p g *ᵥ y - y)

lemma hears_z : B.Hears p (B.z p) := by
  let i := B.ι.hom.matrix.castInt K
  let q := B.π.hom.matrix.castInt K
  let e : Matrix.Splitting i q := B.splitting.map (Int.castRingHom K)
  intro g
  let y : B.E.obj.ι → K := fun j => B.lift j
  let x := B.E.obj.actQ p g *ᵥ y - y
  have h : Primary.unit.obj.actQ p g = 1 := by
    rw [Coeff.actQ_apply]
    erw [Coeff.triv_act]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have u : q *ᵥ x = 0 := by
    dsimp only [x]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      ← B.π.hom.actQ, h, Matrix.one_mul, sub_self]
  change i *ᵥ (e.r *ᵥ x) = x
  rw [Matrix.mulVec_mulVec]
  calc
    _ = (i * e.r + e.s * q) *ᵥ x := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec x _ q,
        u, Matrix.mulVec_zero, add_zero]
    _ = x := by rw [e.id,Matrix.one_mulVec]

variable {p} in
lemma z_eq {z : Γ → Y.obj.ι → K} (h : B.Hears p z) : B.z p = z :=
  funext fun g => (B.splitting.map (Int.castRingHom K)).injective
    ((B.hears_z p g).trans (h g).symm)

end Marking
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

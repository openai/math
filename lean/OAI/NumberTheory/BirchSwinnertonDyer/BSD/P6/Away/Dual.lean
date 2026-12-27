module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Fog
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Inertia coinvariants from invariants of the Tate dual (away case)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Away
open Common CRep

variable {k F : Type} [Field k] [NontriviallyNormedField F] [LocalFld F]
    (X Y : CRep k (GalAbs F))

/-- For example: arithmetic Frobenius lift f, b = 1, a = inverse residue cardinality. -/
lemma charpoly_duet [FiniteDimensional k X] [FiniteDimensional k Y]
    (B : Y ≃ₗ[k] Module.Dual k X)
    (hI : ∀ g ∈ localInertia F, ∀ y x, B (Y.ρ g y) (X.ρ g x) = B y x)
    (f : GalAbs F) (a b : k)
    (hF : ∀ y x, a * B (Y.ρ f y) (X.ρ f x) = b * B y x) :
    LinearMap.charpoly (a • X.ash f) =
      LinearMap.charpoly (b • Y.ρ.toInvariants (localInertia F) f⁻¹) := by
  let C := X ⧸ X.soot
  let A := Representation.invariants (Y.ρ.comp (localInertia F).subtype)
  let j : Module.Dual k C →ₗ[k] Y := B.symm.toLinearMap.comp X.soot.mkQ.dualMap
  have jx (c : Module.Dual k C) (x : X) : B (j c) x = c (X.soot.mkQ x) := by
    rw [show j c = B.symm (c.comp _) from rfl, LinearEquiv.apply_symm_apply]
    rfl
  let J : Module.Dual k C →ₗ[k] A := j.codRestrict A (by
    intro c g
    apply B.injective
    ext x
    obtain ⟨y,rfl⟩ : ∃ y, X.ρ g y = x :=
      ⟨X.ρ (g.val)⁻¹ x, by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl⟩
    change B (Y.ρ g (j c)) _ = _
    rw [hI _ g.2, jx, jx]
    exact congrArg c ((Submodule.Quotient.eq _).mpr (X.mem_soot g.2 y)).symm)
  have bj : Function.Bijective J := by
    constructor
    · intro c d h
      have e : j c = j d := congrArg Subtype.val h
      apply LinearMap.ext
      intro x
      obtain ⟨x,rfl⟩ := X.soot.mkQ_surjective x
      rw [← jx, ← jx, e]
    rintro ⟨y,hy⟩
    have zero : X.soot ≤ LinearMap.ker (B y) :=
      X.soot_le fun g hg x => by
        have e := hI g hg y x
        rw [show Y.ρ g y = y from hy ⟨g,hg⟩] at e
        rw [LinearMap.mem_ker, map_sub, e, sub_self]

    refine ⟨X.soot.liftQ _ zero, Subtype.ext (B.injective ?_)⟩
    exact LinearMap.ext fun x => jx _ x
  let e := LinearEquiv.ofBijective J bj
  let u : Module.End k C := a • X.ash f
  have conj : b • Y.ρ.toInvariants (localInertia F) f⁻¹ = e.conj u.dualMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨c,rfl⟩ := e.surjective y
    change _ = e (u.dualMap (e.symm (e c)))
    rw [LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change b • Y.ρ f⁻¹ (j c) = j (u.dualMap c)
    apply B.injective
    ext x
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hF _ x, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply, jx, jx]
    change _ = c (a • X.soot.mkQ (X.ρ f x))
    rw [map_smul, smul_eq_mul]
  rw [conj, LinearEquiv.charpoly_conj]
  change u.charpoly = _
  let b := Module.Free.chooseBasis k C
  classical
  rw [← LinearMap.charpoly_toMatrix _ b, ← LinearMap.charpoly_toMatrix _ b.dualBasis,
      LinearMap.dualMap_def, LinearMap.toMatrix_transpose, Matrix.charpoly_transpose]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Away

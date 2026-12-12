module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.InitialDatum
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Motions

/-!
# Realizing the shear

Our Jacobi seat realizes the initial shear data via its defining
representation at the corresponding translate of the base point.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix

def natural (G : QGrp) : G.Rep G.n where
  hom := G.std.codRestrict ⊤ (fun _ => trivial)
  regular := regular_subtype_val.subtype_mk _
  gal _ _ := rfl

lemma realized [DomainLaws] [Needs] (A : Shear) : A.Realized (initial A).jac := by
  let S := initial A
  let j := S.N A.v A.c
  have hj : j ∈ S.jac.moves := S.N_moves (A.vr cc (fun _ => Complex.conj_ofReal _)) A.c
  have e (x b y) : A.lifts x b y = run j.val (Tri.tri x b y) := by
    rw [S.run_N]
    have h : S.E A.v b = A.v ⬝ᵥ A.ψ *ᵥ b := toBilin'_apply' ..
    rw [h]
    rfl

  refine ⟨S.jac.act j S.jac.pt,natural S.J,fun s x b y => ?_⟩
  rw [PointedDomain.h_act hj, S.jac_base, e, e]
  change run (_ * _ * _ : S.J).val _ = _
  rw [← run_mul, ← Subgroup.coe_mul,inv_mul_cancel_right,
    Subgroup.coe_mul,run_mul,S.run_jacH]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.Boundary

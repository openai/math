module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Eval
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ModuleEvaluation.Affine
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DualVB

/-!
# Consequences of the tangent-bundle theorem
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} (G : AGp S) [Smooth G.alg.π]
  {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R} {s' : S.pt R'}

lemma vb_lieBundle : G.lieBundle.VB :=
  G.vb_invBundle.fdual

instance (s : S.pt R) : Module.Finite R (G.Tan s) := by
  have := G.vb_lieBundle.fp.finite_pt s
  exact Module.Finite.equiv (G.tanEquiv s).symm

instance (s : S.pt R) : Module.Projective R (G.Tan s) := by
  have := G.vb_lieBundle.projective_pt s
  exact Module.Projective.of_equiv' (G.tanEquiv s).symm

lemma isBC_tanMap (φ : R →+* R') (h : s.map φ = s') : IsBC φ (G.tanMap φ h) := by
  rw [show ⇑(G.tanMap φ h) =
      fun v => (G.tanEquiv s').symm (G.lieBundle.ptMap φ h (G.tanEquiv s v))
    from funext fun v => (G.tanEquiv s').eq_symm_apply.mpr (tanEquiv_tanMap φ h v)]
  exact (IsBC.of_linearEquiv _).comp ((G.vb_lieBundle.fp.qc.isBC_ptMap φ h).comp
    (IsBC.of_linearEquiv _))

end OAI.NumberTheory.Transcendence.AGp

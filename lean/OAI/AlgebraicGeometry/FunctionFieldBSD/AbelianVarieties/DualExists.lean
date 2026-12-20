module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualCore
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.RepSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.TanSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.ClosedSmooth
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.ImageAV
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rdim
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-!
# Existence and dimension of the dual

The ample polarization gives an isogeny onto a closed abelian-variety
subgroup of the neutral Picard scheme. Comparing the dimension of this
subgroup to the dimension of the tangent space (given by coherent H¹),
the closed immersion must be an isomorphism.
-/

open CategoryTheory _root_.AlgebraicGeometry OAI.AlgebraicGeometry.FunctionFieldBSD

namespace OAI.NumberTheory.Transcendence.AGp

variable [RigidTheory] [PicCore.Tangent] [Lift.AVUpper]

lemma both {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D}
    (r : P.Rep) (a : A.AbVar) (b : GeometricallyConnected D.alg.π) :
    D.AbVar ∧ D.dim = A.dim := by
  have le : D.dim ≤ A.dim := (PicCore.Tangent.h r).le.trans
    ((Lift.AVUpper.bound a (A.zeroHom.hom default)).trans_eq (a.rdim_eq _))
  obtain ⟨L,hl⟩ := a.ample_exists
  obtain ⟨f,hf⟩ := r.polar a (A.alg.X.pic L)
  have fin := hf.finite (r.bi a b) a hl
  obtain ⟨C,q,i,e,c,s,t,cl⟩ := a.image f
  have : IsFinite (q.alg.hom ≫ i.alg.hom) := by
    rw [← SFT.comp_hom, ← comp_alg,e]; exact fin
  have hq : Isogeny q := ⟨IsFinite.of_comp _ i.alg.hom,t,s⟩
  have ac := hq.dim a.toGood c.toGood
  have := isIso_closed i cl c.smooth b (le.trans_eq ac)
  have := SFT.isIso_of_hom i.alg
  have := isIso_of_alg i
  have d := c.of_cart (Cart.ofIso (asIso i).symm)
  exact ⟨d, (ac.trans ((Isogeny.of_isIso i).dim c.toGood d.toGood)).symm⟩

public lemma dualExistence [PicCore.Picard] : DualExistence where
  exists_dual {k} _ {A} h := by
    have := h.projective
    have := h.smooth
    have := h.geo
    obtain ⟨D,P,-,b,r⟩ := PicCore.Picard.exists_rep A.alg A.zeroHom
    exact ⟨D,P,h,(both (A := A) (P := P) r h b).1,r⟩
  dim h := (both h.rep h.left h.right.geo).2

end OAI.NumberTheory.Transcendence.AGp

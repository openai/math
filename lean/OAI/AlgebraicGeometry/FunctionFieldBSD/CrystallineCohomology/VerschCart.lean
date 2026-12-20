module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomVersch
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomCart
/-!
# Cart presentation of HomOver Frobenius and Verschiebung
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp.HomOver

variable {k R : Type} [CommRing k] [CommRing R] {A : AGp (Sp k)}
    {p : ℕ} [Fact p.Prime] {h : (p : R) = 0} {s t : k →+* R}
    (e : (fro p h).comp s = t)

abbrev spFro (h : (p : R) = 0) : Sp R ⟶ Sp R :=
  (Sp R).iterateFrobenius p (Scheme.natCast_zero_Sp p h) 1

lemma spFro_comp (e : (fro p h).comp s = t) : spFro h ≫ Sp.map s = Sp.map t := by
  rw [spFro, Scheme.iterateFrobenius_Sp' _ h, ← Sp.map_comp]
  exact congrArg Sp.map e

variable {B C : AGp (Sp R)} (b : Cart (Sp.map s) B A) (c : Cart (spFro h) C B)

def frTargetCart (e : (fro p h).comp s = t) (b : Cart (Sp.map s) B A)
    (c : Cart (spFro h) C B) : Cart (Sp.map t) C A :=
  (c.comp b).cast (spFro_comp e)

lemma fr_toHom : (fr A p h e).toHom b (frTargetCart e b c) = c.fr := by
  apply Hom.ext_atPt
  intro T _ i x
  apply ((frTargetCart e b c).overPt i).injective
  rw [overPt_toHom, fr_pt, Cart.overPt_eq, Cart.overPt_eq, frTargetCart, Cart.cast_pt,
      Cart.comp_pt _ _ rfl _ _, c.fr_pt]
  · rw [mapPt_eq]
    exact (b.pt_map ..).symm
  · rw [← Scheme.pt.pt_comp, spFro_comp e]; simp

lemma versch_toHom [Smooth A.alg.π] :
    (versch A p h e).toHom (frTargetCart e b c) b = c.versch := by
  have : Smooth B.alg.π :=
    MorphismProperty.of_isPullback b.alg.pb (by infer_instance)
  rw [← toHom_ofHom (frTargetCart e b c) b c.versch]
  congr 1
  apply cancel_fr e
  apply (equiv b b).injective
  rw [equiv_apply, equiv_apply, versch_fr, toHom_comp _ (frTargetCart e b c),
      fr_toHom, toHom_ofHom, Cart.fr_comp_versch, pow_one]
  apply Hom.ext_atPt
  intro T _ i x
  simp [toHom_apply]

end OAI.NumberTheory.Transcendence.AGp.HomOver

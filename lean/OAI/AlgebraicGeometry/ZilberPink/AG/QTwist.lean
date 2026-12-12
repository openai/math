module

public import OAI.AlgebraicGeometry.ZilberPink.AG.QMorph

/-!
# Semilinear twist of the lifted q-model
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

def twistBase (σ : QGal) : Sp ℂ ⟶ Sp ℂ := Sp.map σ.toAlgHom.toRingHom

lemma twistBase_eq (σ : QGal) :
    twistBase σ ≫ Sp.map (algebraMap qbar ℂ) = Sp.map (algebraMap qbar ℂ) := by
  rw [twistBase, ← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext σ.commutes)

variable {X Y : Type} [Var X] [Var Y] [QForm X] [QForm Y]

def twistMap (σ : QGal) : (model X).X ⟶ (model X).X :=
  (qcart X).pb.lift (qcart X).hom ((model X).π ≫ twistBase σ)
    (by rw [SFT.Cart.over, Category.assoc,twistBase_eq])

def twistCart (σ : QGal) (X : Type) [Var X] [QForm X] :
    SFT.Cart (twistBase σ) (model X) (model X) where
  hom := twistMap σ
  pb := by
    apply IsPullback.of_right _ _ (qcart X).pb
    · rw [twistMap, IsPullback.lift_fst, twistBase_eq]
      exact (qcart X).pb
    · exact IsPullback.lift_snd ..

@[reassoc] lemma twistCart_eq (σ : QGal) :
    (twistCart σ X).hom ≫ (qcart X).hom = (qcart X).hom :=
  IsPullback.lift_fst ..

lemma QMorph.twist_comm {f : X → Y} (hf : QMorph f) (σ : QGal) :
    (twistCart σ X).Comm (twistCart σ Y) hf.morph.arrow hf.morph.arrow := by
  apply (qcart Y).pb.hom_ext <;> simp [twistCart_eq,hf.comm.eq,twistCart_eq_assoc]

lemma twistCart_qconj (σ : QGal) (x : X) :
    (twistCart σ X).hom.pt (points X (qconj σ x)).val =
      (points X x).val.map σ.toAlgHom.toRingHom := by
  apply (qcart X).pb.pt_ext
  · rw [← Scheme.pt.pt_comp, twistCart_eq, Scheme.pt.pt_map, ← qpoints_val, ← qpoints_val,
        qpoints_qconj]
  · rw [← Scheme.pt.pt_comp,SFT.Cart.over,Scheme.pt.pt_comp,(points X _).property,
        twistBase,Sp.map_pt,Scheme.pt.pt_map,(points X x).property]
    simp

lemma twistCart_supp (σ : QGal) (x : X) :
    (twistCart σ X).hom (supp (qconj σ x)) = supp x := by
  rw [supp, ← Scheme.pt.support_pt, twistCart_qconj, Scheme.pt.support_map]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.AG

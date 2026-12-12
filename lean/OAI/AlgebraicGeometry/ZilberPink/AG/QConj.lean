module

public import OAI.AlgebraicGeometry.ZilberPink.AG.QSupport

/-!
# Galois conjugation preserves the Zariski topology
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X : Type} [Var X] [QForm X]

private def twist (σ : QGal) : (model X).X ⟶ (model X).X :=
  (qcart X).pb.lift (qcart X).hom
    ((model X).π ≫ Sp.map (σ⁻¹).toAlgHom.toRingHom) (by
      rw [SFT.Cart.over, Category.assoc, ← Sp.map_comp]
      congr 2
      exact (RingHom.ext (fun a => (σ⁻¹).commutes a)).symm)

attribute [local instance high] zar

lemma zcontinuous_qconj (σ : QGal) : Continuous (qconj (X := X) σ) := by
  refine supp_isEmbedding.continuous_iff.mpr ?_
  suffices supp ∘ qconj (X := X) σ = twist σ ∘ supp from
    this.symm ▸ (twist σ).continuous.comp supp_isEmbedding.continuous
  ext x
  have e : (points X (qconj σ x)).val =
      ((twist σ).pt (points X x).val).map σ.toAlgHom.toRingHom := by
    apply (qcart X).pb.pt_ext
    · rw [← qpoints_val, qpoints_qconj, Scheme.pt.pt_map, ← Scheme.pt.pt_comp,
        twist, IsPullback.lift_fst, qpoints_val]
    · rw [Scheme.pt.pt_map, ← Scheme.pt.pt_comp, twist, IsPullback.lift_snd,
        Scheme.pt.pt_comp, (points X x).property, (points X _).property, Sp.map_pt]
      simp
      exact congrArg Sp.pt (RingHom.ext (fun a => (σ.apply_symm_apply a).symm))
  simp only [Function.comp_apply, supp, e, Scheme.pt.support_map, Scheme.pt.support_pt]

def qconjHomeo (σ : QGal) : X ≃ₜ X where
  toEquiv := qconjEquiv σ
  continuous_toFun := zcontinuous_qconj σ
  continuous_invFun := zcontinuous_qconj σ⁻¹

variable {s : Set X}

lemma zcl_qconj (σ : QGal) (s : Set X) : zcl (qconj σ '' s) = qconj σ '' zcl s :=
  ((qconjHomeo σ).image_closure s).symm

lemma Defined.zcl (h : Defined s) : Defined (zcl s) := by
  intro σ
  exact h σ |>.closure (zcontinuous_qconj _)

end OAI.AlgebraicGeometry.ZilberPink.AG

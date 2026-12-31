module

public import OAI.NumberTheory.Langlands.AG.InvSystem.System
public import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.AlgebraColim.Algebra
import OAI.NumberTheory.Langlands.AG.InvSystem.BaseChange
import OAI.NumberTheory.Langlands.AG.InvSystem.Spec

/-! # Integral projections -/

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι] [IsDirectedOrder ι]
    {s : InvSystem k ι} {X : Space k} {π : ∀ i, X ⟶ s.obj i}

private lemma aux [Nonempty ι] (h : s.IsLimit π) {R}
    (f : ∀ i, s.obj i ⟶ Spec R) (p : X ⟶ Spec R)
    (fp : ∀ i, π i ≫ f i = p) (hf : ∀ i, IntegralMap (f i)) :
    IntegralMap p := by
  obtain ⟨A, c, hc, e, e', _, n⟩ :=
    h.exists_model (fun i => (hf i).affine.isAffine (.spec _))
  obtain ⟨q, hq⟩ := Spec.map_surjective (e'.hom ≫ p)
  rw [show p = e'.inv ≫ Spec.map q from by rw [hq, Iso.inv_hom_id_assoc]]
  refine (IntegralMap.of_isIso _).comp ((integralMap_spec _).mpr ?_)
  intro x
  obtain ⟨i, y, rfl⟩ := AlgebraColim.lift hc x
  obtain ⟨g, hg⟩ := Spec.map_surjective ((e i).hom ≫ f i)
  have hi := (integralMap_spec g).mp (hg ▸ (IntegralMap.of_isIso _).comp (hf i))
  let z : A.obj i ⟶ c.pt := c.ι.app i
  have n' : e'.hom ≫ π i = Spec.map z ≫ (e i).hom := n i
  have w : q = g ≫ z := by
    apply Spec.map_injective
    rw [hq, Spec.map_comp, hg, ← Category.assoc, ← n', Category.assoc, fp]
  rw [w]
  exact (hi y).map z.hom.toRingHom

public lemma IsLimit.integralMap (h : s.IsLimit π) (i : ι)
    (hf : ∀ {j} (a : i ≤ j), IntegralMap (s.map a)) :
    IntegralMap (π i) :=
  AffineWith.of_test fun r =>
    aux (h.baseChange r) (fun j => pb.snd (s.map j.property) r) _ (fun _ => rfl)
      (fun j => (hf j.property).pb_snd _)

end OAI.NumberTheory.Langlands.AG.InvSystem

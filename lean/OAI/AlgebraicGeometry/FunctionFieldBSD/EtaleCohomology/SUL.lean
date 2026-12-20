module

public import OAI.NumberTheory.Transcendence.Deep.Et.Loc
import OAI.NumberTheory.Transcendence.Deep.CD.Field
public import OAI.NumberTheory.Transcendence.Geo.Limit.Base
public import OAI.NumberTheory.Transcendence.Geo.Limit.Examples

/-! Strict unique lifting for pro-étale projections and separable field extensions. -/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.StrictUniqueLift
open CategoryTheory _root_.AlgebraicGeometry Spread

lemma tower {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (X : Tower I) (hx : X.Limiting) {S : Scheme.{0}}
    (f : ∀ i, X.obj i ⟶ S)
    (nat : ∀ ⦃i j⦄ (h : i ≤ j), X.map h ≫ f i = f j)
    (hf : ∀ i : Stage I, StrictUniqueLift (f i)) :
    StrictUniqueLift (f ⊤) where
  existsLift p h g a w := by
    choose b hb he using fun i : Stage I =>
      exists_lift (f i) p h g (a ≫ X.map le_top) (by rw [Category.assoc, nat, w])
    obtain ⟨l,hl⟩ := hx.exists_lift b (fun i j hij => ext (f i) p h
      (by rw [Category.assoc,nat,hb,hb])
      (by rw [← Category.assoc,he,Category.assoc,Tower.map_comp,he]))
    let i : Stage I := Classical.ofNonempty
    refine ⟨l,?_,hx.hom_ext (fun j => (Category.assoc ..).trans (by rw [hl,he]))⟩
    rw [← nat (le_top (a := i.val)), ← Category.assoc, hl, hb]
  homExt p h u v w e := hx.hom_ext fun i => ext (f i) p h
    (by rw [Category.assoc,Category.assoc,nat,w])
    (by rw [← Category.assoc,e,Category.assoc])

attribute [local implicit_reducible] WithTop.recTopCoe

lemma of_separable (k L : Type) [Field k] [Field L] [Algebra k L]
    [Algebra.IsSeparable k L] : StrictUniqueLift (Sp.map (algebraMap k L)) := by
  let X := (RingTower.alg k L).spec
  let f : ∀ i, X.obj i ⟶ Sp k :=
    WithTop.recTopCoe (Sp.map (algebraMap k L))
      (fun i => Sp.map (algebraMap k (IntermediateField.adjoin k (i : Set L))))
  refine tower X X.limiting f ?_ ?_
  · intro i j h
    induction i using WithTop.recTopCoe with
    | top =>
      obtain rfl : j = ⊤ := le_antisymm le_top h
      rw [Tower.map_refl,Category.id_comp]
    | coe i =>
      let E := IntermediateField.adjoin k (i : Set L)
      induction j using WithTop.recTopCoe with
      | top =>
        exact (Sp.map_comp E.val.toRingHom (algebraMap k E)).symm
      | coe j =>
        let e : E →ₐ[k] IntermediateField.adjoin k (j : Set L) :=
          IntermediateField.inclusion
            (IntermediateField.adjoin.mono k _ _ (show i ≤ j from WithTop.coe_le_coe.mp h))
        exact (Sp.map_comp e.toRingHom (algebraMap k E)).symm
  · rintro ⟨i,hi⟩
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    have := RingTower.finite_alg k L i
    have : Etale (f i) := Deep.CD.sp_etale (K := k)
      (L := IntermediateField.adjoin k (i : Set L))
    exact inferInstanceAs (StrictUniqueLift (f i))

end OAI.NumberTheory.Transcendence.StrictUniqueLift

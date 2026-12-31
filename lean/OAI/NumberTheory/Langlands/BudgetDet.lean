module

public import OAI.NumberTheory.Langlands.AG.WeakCut
public import OAI.NumberTheory.Langlands.AG.EQC.DetTwist
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
import OAI.NumberTheory.Langlands.ExteriorRank
import OAI.NumberTheory.Langlands.HasRankExact

/-!
# Determinant section shades
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

open Function _root_.CategoryTheory AG AG.Space



lemma exterior_zero_of_notbij {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {n} (hv : HasRank K V n) (hw : HasRank K W n) (f : V →ₗ[K] W)
    (h : ¬ Bijective f) : exteriorPower.map n f = 0 := by
  have := hw.finite
  have e : f.range ≠ ⊤ := by
    rw [Ne, LinearMap.range_eq_top]
    intro g
    exact h ⟨hv.injective_of_surjective hw g, g⟩
  have l := Submodule.finrank_lt e
  rw [hw.finrank] at l
  have q : HasRank K f.range (Module.finrank K f.range) := by
    simpa using HasRank.of_basis (Module.finBasis K f.range)
  have := q.exterior_subsingleton l
  have e : f = f.range.subtype.comp f.rangeRestrict := rfl
  conv_lhs => rw [e, exteriorPower.map_comp]
  exact LinearMap.ext fun x =>
    (congrArg _ (Subsingleton.elim ((exteriorPower.map n f.rangeRestrict) x) 0)).trans
      (map_zero ((exteriorPower.map n f.range.subtype)))


namespace AG.EQC

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {A : CommAlgCat.{0} k} (x : X A)
variable {M N : EQC G}

def associatedMap {D : ELine G} (f : D.sheaf ⟶ M) :
    unit G ⟶ D.dual.sheaf.tensor M :=
  D.evalIso.inv ≫ tensorHom (𝟙 _) f

lemma associated_ne [Nontrivial A] {D : ELine G} (f : D.sheaf ⟶ M)
    (h : Bijective (f.hom.app x)) :
    (associatedMap f).hom.app x 1 ≠ 0 := by
  let e := QC.appEquiv ((forget G).mapIso D.evalIso.symm) x
  let i := TensorProduct.congr (LinearEquiv.refl A (D.dual.sheaf.val.obj x))
    (LinearEquiv.ofBijective (f.hom.appL x) h)
  change i (e (1:A)) ≠ 0
  erw [Ne, map_eq_zero_iff i i.injective, map_eq_zero_iff e e.injective]
  exact (one_ne_zero (α:=A))

lemma associated_eq {D : ELine G} (f : D.sheaf ⟶ M)
    (h : f.hom.appL x = 0) :
    (associatedMap f).hom.app x 1 = 0 := by
  change TensorProduct.map LinearMap.id (f.hom.appL x)
    (show TensorProduct A (D.dual.sheaf.val.obj x) (D.sheaf.val.obj x) from
      D.evalIso.inv.hom.app x 1) = 0
  simp [h]


public lemma shade_det {n} (hm : M.val.HasRank n) (hn : N.val.HasRank n) (f : M ⟶ N) :
    ∃ U, EPicR.Shade (EPicR.cls (N.det hn) - EPicR.cls (M.det hm)) U ∧
      ∀ (K : Type) [Field K] [Algebra k K] (x : X (CommAlgCat.of k K)),
        point x ⊥ ∈ U ↔ Bijective (f.hom.app x) := by
  let g : (M.det hm).sheaf ⟶ (N.det hn).sheaf := f.exterior n
  let L := (M.det hm).dual.mul (N.det hn)
  let s : L.sheaf.val.Sec := QC.Sec.ofHom (associatedMap g).hom
  refine ⟨s.nonvanishing, ?_, ?_⟩
  · rw [EPicR.cls, EPicR.cls, ← map_sub]
    apply EPic.Cut.shade
    refine ⟨L, ?_, s, fun _ _ _ _ h => ((associatedMap g).app_act h 1).symm, rfl⟩
    rw [sub_eq_neg_add, ← ELine.cls_dual, ← ELine.cls_mul]
  · intro K _ _ x
    rw [s.point_mem_nonvanishing_bot L.isLine.isBundle]
    constructor
    · contrapose!
      exact fun h => associated_eq x g
        (exterior_zero_of_notbij (K:=K) (hm x) (hn x) (f.hom.appL x) h)
    · intro h
      apply associated_ne x g
      change Bijective (exteriorPower.map n (f.hom.appL x))
      rw [← Exterior.map_linear]
      exact (Exterior.congr n (LinearEquiv.ofBijective (f.hom.appL x) h)).bijective

end AG.EQC
end OAI.NumberTheory.Langlands

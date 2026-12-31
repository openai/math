module

public import OAI.NumberTheory.Langlands.AG.ProjB.Cell
import OAI.NumberTheory.Langlands.AG.ProjB.Slice
import OAI.NumberTheory.Langlands.AG.Grass.Lift
import OAI.NumberTheory.Langlands.AG.Grass.Kernel
import OAI.NumberTheory.Langlands.QCProd
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-!
# Vector bundles as cells

For a vector bundle `E`, `totalProj E` is a cell. This follows by writing
it as the locus in the total space of `E ⊕ O` where the second coordinate
is 1.

More generally for a surjection `q : E → F`, `totalMap q` is a cell over
the total space of `F`. Indeed, with `y` the tautological vector of `F`,
take `V` the kernel bundle of `(q, -y) : E ⊕ O → F`; our affine bundle
is the locus in the total space of `V` where the last coordinate is 1.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace ProjB

open QC

variable {k : Type} [CommRing k] {X : Space k} {E F : QC X} {n m : ℕ}

private lemma prodUnit (he : E.HasRank n) : (E.prod (unit X)).HasRank (n+1) :=
  fun _ x => (he x).prod (HasRank.self _)

private lemma rankAdjust (he : E.HasRank (n+1-m)) {t : E ⟶ unit X}
    (ht : QC.Surjective t) : E.HasRank (n-m+1) := by
  obtain hm | hm := le_or_gt m n
  · rwa [show n-m+1 = n+1-m by omega]
  rw [Nat.sub_eq_zero_of_le hm] at he
  intro A x
  have := (he x).subsingleton
  have : Subsingleton A := (ht x).subsingleton
  exact ⟨(he x).toFiniteProjective, isEmptyElim⟩

private lemma cellTotalProj (he : E.HasRank n) : Cell E.totalProj n := by
  let V := E.prod (unit X)
  let t : V ⟶ unit X := QC.snd _ _
  have hv : V.HasRank (n+1) := prodUnit he
  let s : ((pull E.totalProj).obj V).Sec :=
    { eval := fun {A} x => (x.2,(1 : A))
      naturality := by
        intro A B x y φ h
        subst y
        exact Prod.ext rfl (map_one φ.hom) }
  refine Slice.cell ⟨V,hv.isBundle⟩ t _ s hv ?_ (fun _ _ => rfl) ?_
  · exact fun _ _ v => ⟨(0,v),rfl⟩
  · intro A
    refine Function.bijective_iff_has_inverse.mpr ⟨(fun z => ⟨z.1,z.2.1.1⟩), (fun _ => rfl), ?_⟩
    rintro ⟨x,⟨v,a⟩,h⟩
    change a = (1 : A) at h
    subst a
    rfl

private lemma cellTotalMap (he : E.HasRank n) (hf : F.HasRank m)
    {q : E ⟶ F} (hq : QC.Surjective q) :
    Cell (totalMap q) (n-m) := by
  let p := F.totalProj
  let W := ((pull p).obj E).prod (unit F.total)
  let d : W ⟶ (pull p).obj F :=
    (QC.fst _ _ ≫ (pull p).map q) - (QC.snd _ _ ≫ F.taut.hom)
  have hd : QC.Surjective d := by
    intro A y z
    obtain ⟨v,hv⟩ := hq y.1 z
    refine ⟨(v,(0:A)),?_⟩
    change q.app y.1 v - (0:A) • y.2 = z
    rw [zero_smul,sub_zero,hv]
  let l := Grass.lift (𝟙 F.total) W (hf.pull p) d hd
  let V := (pull l).obj (Grass.K W m)
  let t : V ⟶ unit F.total := (pull l).map (Grass.ι W m) ≫ QC.snd _ _
  have ht : QC.Surjective t := by
    intro A y a
    change A at a
    obtain ⟨v,hv⟩ := hq y.1 (a • y.2)
    exact ⟨⟨(v,a),show q.app y.1 v - a • y.2 = 0 from sub_eq_zero.mpr hv⟩,rfl⟩
  let s : ((pull (totalMap q)).obj V).Sec :=
    { eval := fun {A} x =>
        ⟨(x.2,(1 : A)), show q.app x.1 x.2 - (1:A) • q.app x.1 x.2 = 0 by
          rw [one_smul,sub_self]⟩
      naturality := by
        intro A B x y φ h
        subst y
        exact Subtype.ext (Prod.ext rfl (map_one φ.hom)) }
  have hr : V.HasRank (n+1-m) :=
    (Grass.hasRank_K m (prodUnit (he.pull p))).pull l
  have hv := rankAdjust hr ht
  refine Slice.cell ⟨V,hv.isBundle⟩ t _ s hv ht (fun _ _ => rfl) ?_
  intro A
  refine Function.bijective_iff_has_inverse.mpr
    ⟨(fun z => ⟨z.1.1,z.2.1.1.1⟩), (fun _ => rfl), ?_⟩
  rintro ⟨⟨x,y⟩, ⟨⟨v,a⟩,hv⟩,ha⟩
  change a = (1 : A) at ha
  subst a
  change E.obj x at v
  have : q.app x v = y := by
    have e : q.app x v = (1 : A) • y := sub_eq_zero.mp hv
    rwa [one_smul] at e
  subst y
  rfl

public lemma cellAPI : CellAPI where
  cell_totalProj := cellTotalProj
  cell_totalMap he hf hq := cellTotalMap he hf hq

end ProjB
end OAI.NumberTheory.Langlands.AG

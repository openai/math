module

public import OAI.NumberTheory.Langlands.AG.GD.Product
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.ELine.Line
import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Equivariant Plücker line over product
-/

public section
open CategoryTheory hiding pi prod
namespace OAI.NumberTheory.Langlands.AG

open Space GD
variable {k : Type} [CommRing k] [AmpleAPI]

lemma RelAmple.mulProd {X X' Y Y' : Space k} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {L : QC.Line X} {M : QC.Line Y}
    (hf : RelAmple f L) (hg : RelAmple g M) :
    RelAmple (prod.map f g) ((L.pull prod.fst).mul (M.pull prod.snd)) :=
  (hf.base (prod.map_fst_pb _ _)).pb_mul (hg.base (prod.map_snd_pb _ _))
    (prod.map_pb (.id_horiz f) (.id_vert g))

lemma relAmple_tuple {ι : Type} [fi : Finite ι] {X Y : ι → Space k} {f : ∀ i, X i ⟶ Y i}
    {G : ∀ i, GD (X i)} (h : ∀ i, ∃ L : ELine (G i), RelAmple (f i) L.val) :
    ∃ L : ELine (tuple G), RelAmple (pi.map f) L.val := by
  induction ι,fi using wide.induction with
  | empty =>
    have := pi.map_iso f isEmptyElim
    exact ⟨.one _, (Affine.of_isIso _).quasiAffine.relAmple _⟩
  | step ι ih =>
    let i : ι := Classical.ofNonempty
    obtain ⟨M,hM⟩ := ih i (fun j => h j)
    obtain ⟨L,hL⟩ := h i
    exact ⟨(L.pull (tupleProj _ _)).mul (M.pull (tupleLift fun j => tupleProj G j)),
      (hL.mulProd hM).base (pi.separate_pb i f)⟩

end OAI.NumberTheory.Langlands.AG

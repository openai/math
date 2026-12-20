module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Base
public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.EtalePullback


@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
open OAI.ArithmeticGeometry.FunctionField

open Opposite OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace Represent

variable {S X Y : Scheme.{0}} [IsLocallyNoetherian S] (G : AGp S) (i : X ⟶ S)

open Et

def sections (U : X.Etale) :
    (sh (G.et i)).obj.obj (op U) ≃+ Sec G (U.hom ≫ i) :=
  ((sec _ U).symm).trans ((G.etSec i ((EtID.importChart X).obj U)).symm)

lemma germ (U : X.Etale) (a) (p : X.GeomPt) (t : p.Lift ((EtID.importChart X).obj U).hom) :
    t.span ≫ (sections G i U a).hom =
      (AGp.pt.val (stalk (G.et i) U a p t)).hom := by
  obtain ⟨s,rfl⟩ := (sections G i U).symm.surjective a
  rw [AddEquiv.apply_symm_apply]
  rfl

lemma res {U V : X.Etale} (f : U ⟶ V) (a) :
    (sections G i U ((sh _).obj.map f.op a)).hom =
      f.left ≫ (sections G i V a).hom := by
  refine EtSite.ext_span ((EtID.importChart X).obj U) fun p t => ?_
  erw [germ, stalk_res, ← germ, OverPoint.span_res, Category.assoc]

variable {i} {j : Y ⟶ S} (f : Y ⟶ X)

abbrev coeff (e : f ≫ i = j) : Et.over f (G.et i) (G.et j) where
  app := (G.etPull f e).app
  map := (G.etPull f e).map

lemma pull (e : f ≫ i = j) (U : X.Etale) (a) :
    (sections G j _ ((Et.invImage f).onSections (shPull f (coeff G f e)) U a)).hom =
      pullback.fst U.hom f ≫ (sections G i U a).hom := by
  refine EtSite.ext_span ((EtID.importChart Y).obj ((baseChange f).obj U)) fun p t => ?_
  erw [germ, stalk_shPull]
  let W := (EtID.importChart X).obj U
  let V := (EtID.importChart Y).obj ((baseChange f).obj U)
  let g : V.left ⟶ W.left := pullback.fst U.hom f
  let w : CommSq g V.hom W.hom f := ⟨pullback.condition⟩
  change Sp.map (p.mapO f) ≫ (AGp.pt.val (stalk (G.et i) U a _ (t.map w))).hom = _
  rw [← germ]
  erw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun (q : W.left.pt _) => q.hom ≫ (sections G i U a).hom) (t.spanPt_map w)

end Represent

open Et

variable {B : Base} {G : AGp (Sp B.K)} (hG : G.AbVar)

open MonObj

abbrev represented {X : Scheme} (i : X ⟶ Sp B.K) :
    Represented (B := curve B) (av hG) i where
  sheaf := sh (G.et i)
  sections U := show _ ≃+ Additive (Over.mk (U.hom ≫ i) ⟶ G.over) from
    (Represent.sections G i U).trans Sec.pushOver
  res := Represent.res G i

def restrict (G : AGp (Sp B.K)) (v : (curve B).Place) :
    H (sh (G.et (𝟙 _))) 1 →+ H (sh (G.et v.map)) 1 :=
  (isoH _ _).toAddMonoidHom.comp
    ((B.resH1 G (places B v)).comp (isoH _ _).symm.toAddMonoidHom)

lemma restrict_app (v : (curve B).Place) (x) :
    restrict G v (isoH _ _ x) = isoH _ _ (B.resH1 G (places B v) x) :=
  congrArg (fun z => isoH _ _ (B.resH1 G (places B v) z)) ((isoH _ _).symm_apply_apply _)

lemma restrict_pull (v : (curve B).Place) (x) :
    restrict G v x = (Et.invImage v.map).pull
      (shPull v.map (Represent.coeff G _ (Category.comp_id _))) 1 x := by
  obtain ⟨x,rfl⟩ := (isoH _ _).surjective x
  rw [restrict_app]
  exact isoH_pull v.map (Represent.coeff G _ (Category.comp_id _)) 1 x

def restrictions : Restrictions (B := curve B) (av hG) where
  globalA := represented hG _
  localA v := represented hG v.map
  inverseImage v := Et.invImage v.map
  coeff v := shPull v.map (Represent.coeff G _ (Category.comp_id _))
  canonical v := Represent.pull G v.map (Category.comp_id _)
  restriction := restrict G
  pull := restrict_pull

lemma restrict_zero (v : (curve B).Place) (x) :
    restrict G v (isoH _ _ x) = 0 ↔ B.resH1 G (places B v) x = 0 := by
  rw [restrict_app]
  exact show isoH _ _ (B.resH1 G (places B v) x) = 0 ↔ _ from EmbeddingLike.map_eq_zero_iff

lemma sha_mem (x) :
    x ∈ B.shaKer G ↔ isoH _ _ x ∈ Sha _ (restrictions hG) := by
  unfold Sha
  erw [Base.mem_shaKer, AddSubgroup.mem_iInf]
  change _ ↔ ∀ v, restrict G v (isoH _ _ x) = 0
  simp only [restrict_zero]
  exact ⟨fun h v => h _, fun h v => h ((places B).symm v)⟩

def shaEquiv : B.Sha G ≃ Sha _ (restrictions hG) :=
  Equiv.subtypeEquiv (isoH _ _).toEquiv (sha_mem hG)

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison

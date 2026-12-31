module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Op
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AW

/-! # Cosimplicial operation -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory
open Coeff (Arrow)

structure CoOp where
  term : ℕ → Op
  map {m n : ℕ} : Δ m n → (term m).Hom (term n)
  map_id (n : ℕ) : map (.id n) = (term n).id
  map_comp {l m n} (g : Δ m n) (f : Δ l m) :
    map (g.comp f) = (map g).comp (map f)

variable {X Y U V : Spc}

namespace CoOp

variable (O : CoOp)

@[instance_reducible]
def value (A : Coeff X) (u : U ⟶ X) : CoCx where
  c n := ((O.term n).obj A).val u
  map α := ((O.map α).app A).app u
  map_id _ _ _ := by rw [O.map_id]; rfl
  map_comp _ _ _ _ := by rw [O.map_comp]; rfl

def r (A : Coeff X) (u : U ⟶ X) (g : V ⟶ U) :
    (O.value A u).Hom (O.value A (g ≫ u)) where
  hom n := ((O.term n).obj A).r u g
  comm α i x := (((O.map α).app A).natural u g i x).symm

@[instance_reducible]
def obj (A : Coeff X) : Coeff X where
  val u := (O.value A u).total
  r u g := (O.r A u g).total
  laws.r_id u i x := by
    funext k
    exact ((O.term (k.val.1+1)).obj A).r_id u k.val.2 (x k)
  laws.r_r u f g i x := by
    funext k
    exact ((O.term (k.val.1+1)).obj A).r_r u f g k.val.2 (x k)

variable {A B C : Coeff X} {A' : Coeff Y} {u : Y ⟶ X}

def valueMap (f : Arrow u A A') (v : V ⟶ Y) :
    (O.value A (v ≫ u)).Hom (O.value A' v) where
  hom n := ((O.term n).map f).app v
  comm α i x := ((O.map α).natural_app f v i x).symm

def objMap (f : Arrow u A A') : Arrow u (O.obj A) (O.obj A') where
  app v := (O.valueMap f v).total
  natural v g _ x := by
    funext k
    exact ((O.term (k.val.1+1)).map f).natural v g k.val.2 (x k)

lemma objMap_apply (f : Arrow u A A') (v : V ⟶ Y) (i) (x) (k) :
    ((O.objMap f).app v).f i x k =
      (((O.term (k.val.1+1)).map f).app v).f k.val.2 (x k) := rfl

lemma objMap_add (f g : Arrow u A A') :
    O.objMap (f + g) = O.objMap f + O.objMap g := by
  apply Coeff.Hom.ext
  funext V v
  apply Cx.Hom.ext
  funext i
  apply AddMonoidHom.ext
  intro x
  funext k
  rw [objMap_apply, map_add]
  rfl

def valuePair (p : A.Pair B C) (w : U ⟶ X) :
    (O.value A w).Pair (O.value B w) (O.value C w) where
  pair n := ((O.term n).pair p).app w
  natural α := (O.map α).pair p w

def objPair (p : A.Pair B C) : (O.obj A).Pair (O.obj B) (O.obj C) where
  app w := (O.valuePair p w).total
  natural w g :=
    (O.valuePair p w).total_comm (O.valuePair p (g ≫ w)) (O.r A w g) (O.r B w g)
      (O.r C w g) (fun n => ((O.term n).pair p).natural w g)

@[instance_reducible]
def total : Op where
  obj := O.obj
  map := AddMonoidHom.mk' O.objMap O.objMap_add
  pair := O.objPair
  map_id A := by
    change O.objMap _ = _
    apply Coeff.Hom.ext; funext V v
    apply Cx.Hom.ext; funext i
    apply AddMonoidHom.ext; intro x
    funext k
    rw [objMap_apply, Op.map_id]; rfl
  map_comp g f := by
    change O.objMap _ = _
    apply Coeff.Hom.ext; funext V v
    apply Cx.Hom.ext; funext i
    apply AddMonoidHom.ext; intro x
    funext k
    rw [objMap_apply, Op.map_comp]; rfl
  cartesian {_ _ _ _ _ f} hf _ w i :=
    Bix.total_bijective (O.valueMap f w).bix (fun n => (O.term (n+1)).cartesian hf w) i
  compatible {_ _ _ _ _ _ _ _ _ p p' f g h} hc _ w :=
    CoCx.Pair.total_comm (O.valuePair p _) (O.valuePair p' _)
      (O.valueMap f w) (O.valueMap g w) (O.valueMap h w)
      (fun n => (O.term n).compatible hc w)

def augObj (A : Coeff X) : ((O.term 0).obj A).Hom (O.obj A) where
  app w := (O.value A w).aug
  natural w g := (O.r A w g).total_aug

def aug : (O.term 0).Hom O.total where
  app := O.augObj
  natural f := by
    apply Coeff.Hom.ext
    funext V v
    apply Cx.Hom.ext
    funext i
    exact AddMonoidHom.ext ((O.valueMap f v).total_aug i)
  pair p _ w := (O.valuePair p w).total_aug

end CoOp

/-! ## The cosimplicial object from a pointed operation -/

namespace Op

@[instance_reducible]
def power (S : Op) : ℕ → Op
  | 0 => identity
  | n+1 => S.comp (power S n)

namespace Hom

variable {S : Op} (η : identity.Hom S)
variable {l m n : ℕ}

def coMap : Δ m n → (S.power m).Hom (S.power n) :=
  Δ.fold (fun m n => (S.power m).Hom (S.power n)) (Op.id _)
    (fun h => η.insert.comp h) (fun h => h.whisker S)

lemma coMap_skip (f : Δ m n) :
    η.coMap f.skip = η.insert.comp (η.coMap f) :=
  Δ.fold_skip ..

lemma coMap_take (f : Δ m n) :
    η.coMap f.take = (η.coMap f).whisker S :=
  Δ.fold_take ..

lemma coMap_id (n) : η.coMap (.id n) = (S.power n).id := by
  induction n with
  | zero => exact Δ.fold_id_zero ..
  | succ n ih => rw [← Δ.take_id, coMap_take, ih]; exact whisker_id

lemma comp_assoc {R S T V : Op} (h : T.Hom V) (g : S.Hom T) (f : R.Hom S) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

lemma coMap_comp (g : Δ m n) (f : Δ l m) :
    η.coMap (g.comp f) = (η.coMap g).comp (η.coMap f) := by
  induction g using Δ.induction generalizing l with
  | zero =>
    cases l
    · rw [Subsingleton.elim f (.id 0), Subsingleton.elim ((Δ.id 0).comp _) (.id 0), coMap_id]
      rfl
    · exact (f 0).elim0
  | skip g ih =>
    rw [Δ.skip_comp, coMap_skip, ih, coMap_skip]
    exact (comp_assoc ..).symm
  | take g ih =>
    cases f using Δ.cases with
    | skip f =>
      rw [Δ.take_comp_skip, coMap_skip, ih, coMap_take, coMap_skip]
      rw [← comp_assoc, ← whisker_insert]
      exact comp_assoc ..
    | take f =>
      rw [Δ.take_comp_take, coMap_take, ih, coMap_take, coMap_take]
      exact whisker_comp ..

@[instance_reducible]
def powers : CoOp where
  term := S.power
  map := η.coMap
  map_id := η.coMap_id
  map_comp := η.coMap_comp

end Hom
end Op
end OAI.AlgebraicGeometry.Langlands.EtaleTheory

module

public import OAI.NumberTheory.Langlands.AG.GD.Tower.AffineLimit
public import OAI.NumberTheory.Langlands.AG.Net.K.Coil
public import OAI.NumberTheory.Langlands.AG.GD.Lift
public import OAI.NumberTheory.Langlands.AG.InvSystem.Cone
import OAI.NumberTheory.Langlands.AG.AlgebraColim.Algebra
import OAI.NumberTheory.Langlands.AG.InvSystem.Spec
import OAI.NumberTheory.Langlands.AG.InvSystem.BaseChange

/-!
# Piers

Given a token in a groupoid of a tower, pull it back to each later stage
and to the limit. The stagewise rings and limit ring form a canal. We
prepare comparison maps along token arrows and along the tower.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open scoped InvSystem
open Fluid Space GD Net.K

namespace Net

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]
  {X : Space k} {G : GD X} {S : InvSystem k ι} {π : ∀ i, X ⟶ S.obj i}
  {T : G.Tower π} {i : ι}
  {A B : CommAlgCat.{0} k}

structure Pier (h : T.IsAffineLimit) (x : S.obj i A) where
  c : Canal k (Set.Ici i)
  point (j : Set.Ici i) : S.obj j (c.R j)
  pointTop : X c.top
  base (j) : A ⟶ c.R j
  baseTop : A ⟶ c.top
  pb (j : Set.Ici i) : BaseToken (S.map j.property) x (base j) (point j)
  pbTop : BaseToken (π i) x baseTop pointTop
  scalar {j l} (a : j ≤ l) : base j ≫ c.map a = base l
  scalarTop (j) : base j ≫ c.ιmap j = baseTop
  change {j l : Set.Ici i} (a : j ≤ l) :
    (S.obj j).map (c.map a) (point j) = (S.map a).app (point l)
  changeTop (j : Set.Ici i) :
    (S.obj j).map (c.ιmap j) (point j) = (π j).app pointTop

namespace Pier

private lemma model {Y : Space k} {x : Y A} {f : X ⟶ Y}
    (e : Spec B ≅ Space.pb f (ofPoint x)) :
    BaseToken f x (e.hom.app (𝟙 B)).val.2 (e.hom.app (𝟙 B)).val.1 := by
  change IsPullback (ofPoint ((e.hom ≫ pb.snd _ _).app (𝟙 B)))
    (ofPoint ((e.hom ≫ pb.fst _ _).app (𝟙 B))) _ _
  rw [ofPoint_app_id, ofPoint_app_id]
  exact (pb.isPullback ..).flip.of_iso e.symm (.refl _) (.refl _) (.refl _)
    (by simp) (by simp) rfl rfl

private lemma eval_move {Y : Space k} {a : Spec A ⟶ X} {b : Spec B ⟶ Y}
    {f : Y ⟶ X} {φ : A ⟶ B} (e : b ≫ f = Spec.map φ ≫ a) :
    X.map φ (a.app (𝟙 A)) = f.app (b.app (𝟙 B)) := by
  erw [← a.naturality, ← comp_app, e]
  rfl

lemma get [IsDirectedOrder ι] (h : T.IsAffineLimit) (x : S.obj i A) :
    Nonempty (Pier h x) := by
  obtain ⟨R, t, ct, e, m, u, v⟩ :=
    (h.limit.baseChange (ofPoint x)).exists_model
      (fun j => h.transition j.property (pb.isPullback ..))
  let c : Canal k (Set.Ici i) := {
    R := R.obj
    top := t.pt
    map := fun a => R.map (homOfLE a)
    ιmap := t.ι.app
    trans := fun _ _ => (R.map_comp ..).symm
    comm := fun _ => t.w _
    lift := AlgebraColim.lift ct
    eq := fun _ _ => AlgebraColim.eq_stage ct
    }
  exact ⟨{
    c := c
    point := fun j => ((e j).hom.app (𝟙 _)).val.1
    pointTop := (m.hom.app (𝟙 _)).val.1
    base := fun j => ((e j).hom.app (𝟙 _)).val.2
    baseTop := (m.hom.app (𝟙 _)).val.2
    pb := fun _ => model _
    pbTop := model _
    scalar := fun a => congrArg (·.val.2) (eval_move (u a))
    scalarTop := fun j => congrArg (·.val.2) (eval_move (v j))
    change := fun a => congrArg (·.val.1) (eval_move (u a))
    changeTop := fun j => congrArg (·.val.1) (eval_move (v j))
    }⟩

variable {h : T.IsAffineLimit} {x : S.obj i A} {y : S.obj i B}
    (p : Pier h x) (q : Pier h y)

def lift (j : Set.Ici i) : (T.map j.property).token.Lift x :=
  (p.pb j).lift (h.map j.property)

def liftTop : (T.proj i).token.Lift x :=
  p.pbTop.lift (h.proj i)

variable (f : (T.stage i).token.hom x y)

def rise (j : Set.Ici i) :
    (T.stage j).token.hom (p.point j) (q.point j) :=
  (p.pb j).map (q.pb j) (h.map j.property) f

def top : G.token.hom p.pointTop q.pointTop :=
  p.pbTop.map q.pbTop (h.proj i) f

def leg (j : Set.Ici i) :
    (T.stage j).token.hom (p.point j) ((T.proj j).token.val p.pointTop) :=
  (T.stage j).jump _ (p.changeTop j)

lemma leg_square (j : Set.Ici i) :
    p.leg j ≫ₐ (T.proj j).token.map (p.top q f) =
      p.rise q f j ≫ₐ q.leg j :=
  (p.pb j).map_naturality (q.pb j) (h.map j.property) f (h.proj i)
    (T.proj j) (T.comm j.property)
    p.pbTop q.pbTop _ _ (p.changeTop j) (q.changeTop j) (p.scalarTop j) (q.scalarTop j)

def hom : Canal.Hom p.c q.c where
  app j := ⌊p.rise q f j⌋ₐ
  top := ⌊p.top q f⌋ₐ
  comm j := congrArg (T.stage j).token.base (p.leg_square q f j)
  map {j l} a := congrArg (T.stage j).token.base
    ((p.pb j).map_naturality (q.pb j) (h.map j.property) f (h.map l.property)
      (T.map a) (T.trans j.property a)
      (p.pb l) (q.pb l) _ _ (p.change a) (q.change a) (p.scalar a) (q.scalar a))

/-! Comparing points as seen in the initial groupoid. -/

abbrev atStage (j : Set.Ici i) : (T.stage i).token.obj (p.c.R j) :=
  (T.map j.property).token.val (p.point j)

abbrev atLimit : (T.stage i).token.obj p.c.top :=
  (T.proj i).token.val p.pointTop

def arrow {j l} (a : j ≤ l) :
    (T.stage i).token.hom (p.atStage j) (p.atStage l) :=
  (T.stage i).jump (p.c.map a) (by
    have b := (p.pb j).comm
    have d := (p.pb l).comm
    change _ = p.atStage j at b
    change _ = p.atStage l at d
    rw [← b, ← d, ← Space.map_comp, p.scalar])

def endArrow (j) :
    (T.stage i).token.hom (p.atStage j) p.atLimit :=
  (T.stage i).jump (p.c.ιmap j) (by
    have b := (p.pb j).comm
    have d := p.pbTop.comm
    change _ = p.atStage j at b
    change _ = p.atLimit at d
    rw [← b, ← d, ← Space.map_comp, p.scalarTop])

set_option backward.isDefEq.respectTransparency.types false in
lemma arrow_trans {j l m} (a : j ≤ l) (b : l ≤ m) :
    p.arrow a ≫ₐ p.arrow b = p.arrow (a.trans b) := by
  apply token_ext (p.c.trans a b)
  simp [arrow, label_jump_comp]

set_option backward.isDefEq.respectTransparency.types false in
lemma arrow_end {j l} (a : j ≤ l) :
    p.arrow a ≫ₐ p.endArrow l = p.endArrow j := by
  apply token_ext (p.c.comm a)
  simp [arrow, endArrow, label_jump_comp]

def atRise (j) :
    (T.stage i).token.hom (p.atStage j) (q.atStage j) :=
  (T.map j.property).token.map (p.rise q f j)

def atTop :
    (T.stage i).token.hom p.atLimit q.atLimit :=
  (T.proj i).token.map (p.top q f)

lemma label_atRise (j) :
    label (p.atRise q f j) = (T.stage i).arr.map (q.base j) (label f) :=
  (p.pb j).map_label ..

lemma label_atTop :
    label (p.atTop q f) = (T.stage i).arr.map q.baseTop (label f) :=
  p.pbTop.map_label ..

lemma arrow_map {j l} (a : j ≤ l) :
    p.atRise q f j ≫ₐ q.arrow a = p.arrow a ≫ₐ p.atRise q f l := by
  apply token_ext ((p.hom q f).map a).symm
  unfold arrow
  erw [label_jump_comp, label_comp_jump, label_atRise, label_atRise, ← Space.map_comp, q.scalar]

lemma arrow_top (j) :
    p.atRise q f j ≫ₐ q.endArrow j = p.endArrow j ≫ₐ p.atTop q f := by
  apply token_ext ((p.hom q f).comm j).symm
  unfold endArrow
  erw [label_jump_comp, label_comp_jump, label_atRise, label_atTop,
    ← Space.map_comp, q.scalarTop]

end Pier
end Net
end OAI.NumberTheory.Langlands.AG

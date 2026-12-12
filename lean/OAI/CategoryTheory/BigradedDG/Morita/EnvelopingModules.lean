import OAI.CategoryTheory.DG.Grassmann.BimoduleActions
import OAI.CategoryTheory.DG.Grassmann.ModuleActions

/-!
A left module over a tensor product can be expressed as a bimodule over one factor and the opposite
of the other.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory DG
open DG.Grassmann hiding op
variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {i i' : I} {j j' : J}

namespace Bimodule
variable (P Q : Morita.Bimodule A B.op)

private def splitActions : CommutingActions A.toCategory B.toCategory P.c where
  col _ := {
    op := Grassmann.leftAct P
    evenLinear_left := evenLinear_leftAct_left
    evenLinear_right := evenLinear_leftAct_right P
    transform_op := transform_leftAct
    op_ident := fun _ => leftAct_ident
    op_mul := leftAct_mul }
  row _ := {
    op := fun b x => Grassmann.rightAct P x (Grassmann.op b)
    evenLinear_left := fun x => (evenLinear_rightAct_right x).comp evenLinear_op
    evenLinear_right := fun b => evenLinear_rightAct_left P (Grassmann.op b)
    transform_op := fun _ _ _ => transform_rightAct ..
    op_ident := fun _ _ => rightAct_ident _
    op_mul := fun _ _ _ => by erw [op_mul, rightAct_mul] }
  commute a b x := (rightAct_leftAct a x (Grassmann.op b)).symm

def unsplit : Morita.LeftModule (A ⊠ B) :=
  fromLeft P.splitActions.rep.toLeftModule P.splitActions.rep.unit

lemma leftAction_unsplit (a : GrassmannHom A.toCategory i i') (b : GrassmannHom B.toCategory j j')
    (x : BimoduleFiber P i j) :
    Grassmann.leftAct P.unsplit (i := (i, j)) (i' := (i', j')) (j := ()) (tensorHom a b) x =
      Grassmann.leftAct P a (Grassmann.rightAct P x (Grassmann.op b)) :=
  P.splitActions.act_rep ..

attribute [local irreducible] splitActions map Grassmann.leftAct Grassmann.rightAct Grassmann.op

abbrev unsplitMap (f : P ⟶ Q) :
    P.unsplit ⟶ Q.unsplit :=
  moduleMapOnProduct _ _ f.app (by
    intro i i' j j' a b x
    erw [leftAction_unsplit, leftAction_unsplit]
    change mapFiber f _ _ _ = _
    erw [mapFiber_leftAct, mapFiber_rightAct]; rfl)

abbrev splitUnsplitUnit : P ⟶ P.unsplit.split () :=
  bimoduleHom _ _ (fun _ _ => 𝟙 _)
    (by
      intro i i' j a x
      erw [split_l, leftAction_unsplit, map_id, map_id, op_ident, rightAct_ident])
    (by
      intro i j j' x b
      let b' := unop (A := B.toCategory) b
      have e : Grassmann.op b' = b := op_unop (A := B.toCategory) b
      erw [map_id, map_id]
      rw [← e]
      erw [split_r, leftAction_unsplit, leftAct_ident])

abbrev unsplitSplitUnit (R : Morita.LeftModule (A ⊠ B)) : R ⟶ (R.split ()).unsplit :=
  Grassmann.unsplitMap (R.split ()).splitUnsplitUnit

end Bimodule

variable {e : Bool}

section split

variable {P Q : Morita.Bimodule (A ⊠ B) C}

def BimoduleMap.split (f : BimoduleMap P Q) (k : K) : BimoduleMap (P.split k) (Q.split k) :=
  splitMap P k Q f

lemma BimoduleMap.quasiIso_split {f : BimoduleMap P Q} (hf : f.QuasiIso) (k : K) :
    (f.split k).QuasiIso :=
  fun i j => hf (i, j) k

def Zigzag.split {P Q : Morita.Bimodule (A ⊠ B) C} :
    Zigzag e P Q → (k : K) → Zigzag e (P.split k) (Q.split k)
  | .forward f h, k => .forward (f.split k) (fun s => BimoduleMap.quasiIso_split (h s) k)
  | .backward f h, k => .backward (f.split k) (BimoduleMap.quasiIso_split h k)
  | .trans f g, k => .trans (f.split k) (g.split k)

lemma Zigzag.split_cohomMap (f : Zigzag e P Q) (k : K) (x : P.cohomology (i, j) k) :
    (f.split k).cohomMap x = f.cohomMap x := by
  induction f with
  | forward => rfl
  | backward => rfl
  | trans _ _ h s => erw [Zigzag.split, Zigzag.trans_cohomMap, Zigzag.trans_cohomMap, s, h]

variable {k : K}

def PointedBimodule.split (x : PointedBimodule (A ⊠ B) C (i, j) k) : PointedBimodule A B.op i j :=
  ⟨x.bimodule.split k, x.point, x.point_degree⟩

def PointedZigzag.split {x y : PointedBimodule (A ⊠ B) C (i, j) k} (f : PointedZigzag e x y) :
    PointedZigzag e x.split y.split :=
  ⟨f.map.split k, (Zigzag.split_cohomMap f.map k x.point).trans f.map_point⟩

end split

section unsplit

variable {P Q : Morita.Bimodule A B.op}

def BimoduleMap.unsplit (f : BimoduleMap P Q) : BimoduleMap P.unsplit Q.unsplit :=
  Bimodule.unsplitMap P Q f

lemma BimoduleMap.quasiIso_unsplit {f : BimoduleMap P Q} (hf : f.QuasiIso) :
    f.unsplit.QuasiIso :=
  fun p _ => hf p.1 p.2

def Zigzag.unsplit {P Q : Morita.Bimodule A B.op} : Zigzag e P Q → Zigzag e P.unsplit Q.unsplit
  | .forward f h => .forward f.unsplit (fun s => BimoduleMap.quasiIso_unsplit (h s))
  | .backward f h => .backward f.unsplit (BimoduleMap.quasiIso_unsplit h)
  | .trans f g => .trans f.unsplit g.unsplit

lemma Zigzag.unsplit_cohomMap (f : Zigzag e P Q) (x : P.cohomology i j) :
    f.unsplit.cohomMap (i := (i, j)) (j := ()) x = f.cohomMap x := by
  induction f with
  | forward => rfl
  | backward => rfl
  | trans _ _ h s => erw [Zigzag.unsplit, Zigzag.trans_cohomMap, Zigzag.trans_cohomMap, s, h]

def PointedBimodule.unsplit (x : PointedBimodule A B.op i j) : PointedLeftModule (A ⊠ B) (i, j) :=
  ⟨x.bimodule.unsplit, x.point, x.point_degree⟩

def PointedZigzag.unsplit {x y : PointedBimodule A B.op i j} (f : PointedZigzag e x y) :
    PointedZigzag e x.unsplit y.unsplit :=
  ⟨f.map.unsplit, (Zigzag.unsplit_cohomMap f.map x.point).trans f.map_point⟩

end unsplit

def PointedBimodule.equivSplitUnsplit (x : PointedBimodule A B.op i j) :
    PointedEquivalence x x.unsplit.split :=
  ⟨.forward x.bimodule.splitUnsplitUnit (fun _ => BimoduleMap.quasiIso_id _), by
    erw [Zigzag.forward_cohomMap]; exact BimoduleMap.id_h x.point⟩

def PointedBimodule.equivUnsplitSplit (x : PointedLeftModule (A ⊠ B) (i, j)) :
    PointedEquivalence x x.split.unsplit :=
  ⟨.forward x.bimodule.unsplitSplitUnit (fun _ => BimoduleMap.quasiIso_id _), by
    erw [Zigzag.forward_cohomMap]; exact BimoduleMap.id_h x.point⟩

lemma PointedBimodule.equivSplitUnsplit_cohomology (x : PointedBimodule A B.op i j)
    (a : x.bimodule.cohomology i' j') :
    x.equivSplitUnsplit.map.cohomMap a = a := by
  unfold equivSplitUnsplit; erw [Zigzag.forward_cohomMap]; exact BimoduleMap.id_h a

def PointedZigzag.ofSplit {x y : PointedLeftModule (A ⊠ B) (i, j)}
    (f : PointedEquivalence x.split y.split) :
    PointedEquivalence x y :=
  x.equivUnsplitSplit.trans (f.unsplit.trans y.equivUnsplitSplit.symm)

end

end OAI.CategoryTheory.BigradedDG.Morita

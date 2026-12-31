module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.DFlag
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FRes

/-! # Cross product over a field extension -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory

structure Skew {K L : Type} [Field K] [Field L] (σ : K →+* L)
    (Z : Over (spec L)) (X : Over (spec K)) where
  f : Z.left ⟶ X.left
  w : f ≫ X.hom = Z.hom ≫ sp σ

variable {K L : Type} [Field K] [Field L] {σ : K →+* L}
  {X X' : Over (spec K)} {Y Z Y' Z' : Over (spec L)}

def Skew.move (a : Skew σ Z X) : (total X).Hom ((total Z).res σ) where
  f i := {
    (mapChain full σ a.f a.w).term i with
    map_smul' := fun r x => LinearMap.map_smulₛₗ ((mapChain full σ a.f a.w).term i) r x }
  flag i := by
    rintro p _ ⟨x,rfl⟩
    refine ⟨(mapChain (tail p) σ a.f a.w).term i x, ?_⟩
    exact congrArg (fun g => Cx.Hom.f g i x)
      (Raw.pull_zip (full_tail p) σ a.f a.w).symm
  comm := (mapChain full σ a.f a.w).f.comm

def rmove (σ : K →+* L) (f : Z' ⟶ Z) := (move f).res σ

lemma skew_square (a : Skew σ Z X) (a' : Skew σ Z' X')
    (u : X' ⟶ X) (v : Z' ⟶ Z) (h : v.left ≫ a.f = a'.f ≫ u.left) :
    (rmove σ v).comp a.move = a'.move.comp (move u) := by
  have e (f g : Z'.left ⟶ X.left) (k : f = g)
      (wf : f ≫ X.hom = Z'.hom ≫ sp σ) (wg : g ≫ X.hom = Z'.hom ≫ sp σ) :
      Raw.pull full σ f wf = Raw.pull full σ g wg := by subst f; rfl
  exact FCx.Hom.eq fun i x => congrArg (fun g => Cx.Hom.f g i x)
    ((Raw.pull_comp full σ (.id L) a.f v.left (w:=Z'.hom) a.w (Over.w v)).trans
      ((e _ _ h _ _).trans
        (Raw.pull_comp full (.id K) σ u.left a'.f (Over.w u) a'.w).symm))

lemma move_id (X : Over (spec K)) : move (𝟙 X) = (total X).id :=
  FCx.Hom.eq fun i x => congrArg (fun g => Cx.Hom.f g i x) (Raw.pull_id full X.hom)

lemma rmove_id (σ : K →+* L) (Y : Over (spec L)) :
    rmove σ (𝟙 Y) = ((total Y).res σ).id :=
  congrArg (·.res σ) (move_id Y)

lemma rmove_comp (σ : K →+* L) (b : Z ⟶ Y) (u : Z' ⟶ Z) :
    (rmove σ u).comp (rmove σ b) = rmove σ (u ≫ b) :=
  congrArg (·.res σ) (move_comp b u)

def cross (a : Skew σ Z X) (b : Z ⟶ Y) :
    (total X).Pair ((total Y).res σ) ((total Z).res σ) :=
  ((totalPair Z).res σ).pre a.move (rmove σ b)

lemma cross_square (a : Skew σ Z X) (b : Z ⟶ Y) (a' : Skew σ Z' X') (b' : Z' ⟶ Y')
    (u : X' ⟶ X) (v : Y' ⟶ Y) (w : Z' ⟶ Z)
    (h : w.left ≫ a.f = a'.f ≫ u.left) (k : w ≫ b = b' ≫ v) :
    (rmove σ w).comp (cross a b).desc =
      (cross a' b').desc.comp ((move u).tensor (rmove σ v)) := by
  apply FCx.eq_tensor
  intro n i j e x y
  simp only [FCx.Hom.comp, LinearMap.comp_apply,FCx.Pair.desc_pure,FCx.tensor_pure]
  have m :
      (rmove σ w).f n ((cross a b).pair e x y) =
        ((totalPair Z').res σ).pair e (((rmove σ w).comp a.move).f _ x)
          (((rmove σ w).comp (rmove σ b)).f _ y) :=
    move_pair w e _ _
  rw [m, skew_square a a' u w h, rmove_comp, k, ← rmove_comp]
  rfl

lemma cross_H (a : Skew σ Z X) (b : Z ⟶ Y) {n i j} (e : i+j=n)
    (x : H full X i) (y : H full Y j) :
    (cross a b).H e x y =
      cup (self full) Z e (map full σ a.f a.w i x) (pull full b j y) := by
  induction x using Cx.induction (total X).cx with
  | cls =>
    induction y using Cx.induction (total Y).cx with
    | cls => rfl

lemma cross_good {Y Z : Over (spec K)} (a : Z ⟶ X) (b : Z ⟶ Y)
    (h : (cross (σ:=.id K) ⟨a.left,Over.w a⟩ b (X:=X)).desc.Good) :
    (exterior a b).desc.Good := h

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

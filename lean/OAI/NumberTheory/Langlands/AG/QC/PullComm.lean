module

public import OAI.NumberTheory.Langlands.AG.QC.Move

/-!
# Pullbacks in a commutative square
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

variable {k : Type} [CommRing k] {P X T Y : Space k}

section

variable {f g : X ⟶ Y}

/-- Pullback identification given equal maps. -/
def pullCongr (h : f = g) : pull f ≅ pull g := eqToIso (congrArg pull h)

lemma pullCongr_refl (f : X ⟶ Y) : pullCongr (Eq.refl f) = Iso.refl _ := rfl

lemma pullCongr_hom_app (h : f = g) {A} (N : QC Y) (x : X A) (n : N.obj (f.app x)) :
    ((pullCongr h).hom.app N).app x n = N.move (congrArg (·.app x) h) n := by cases h; rfl

lemma pullCongr_inv_app (h : f = g) {A} (N : QC Y) (x : X A) (n : N.obj (g.app x)) :
    ((pullCongr h).inv.app N).app x n = N.move (congrArg (·.app x) h.symm) n := by cases h; rfl

end

variable {a : P ⟶ X} {b : P ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}
  (sq : CommSq a b f g)

/-- Pullbacks commute. -/
def pullCommIso : pull f ⋙ pull a ≅ pull g ⋙ pull b :=
  pullCongr sq.w

/-- Pullbacks commute, at an object. -/
def pullComm (N : QC Y) :
    (pull a).obj ((pull f).obj N) ≅ (pull b).obj ((pull g).obj N) :=
  (pullCommIso sq).app N

lemma pullCommIso_app (N : QC Y) : (pullCommIso sq).app N = pullComm sq N := rfl

@[reassoc] lemma pullComm_hom_naturality {N N' : QC Y} (u : N ⟶ N') :
    (pull a).map ((pull f).map u) ≫ (pullComm sq N').hom =
      (pullComm sq N).hom ≫ (pull b).map ((pull g).map u) :=
  (pullCommIso sq).hom.naturality u

@[reassoc] lemma pullComm_inv_naturality {N N' : QC Y} (u : N ⟶ N') :
    (pull b).map ((pull g).map u) ≫ (pullComm sq N').inv =
      (pullComm sq N).inv ≫ (pull a).map ((pull f).map u) :=
  (pullCommIso sq).inv.naturality u

include sq in
lemma commSq_app {A} (x : P A) : f.app (a.app x) = g.app (b.app x) :=
  congrArg (·.app x) sq.w

@[simp] lemma pullComm_hom_app {A} (N : QC Y) (x : P A) (n : N.obj (f.app (a.app x))) :
    (pullComm sq N).hom.app x n = N.move (commSq_app sq x) n :=
  pullCongr_hom_app sq.w N x n

@[simp] lemma pullComm_inv_app {A} (N : QC Y) (x : P A) (n : N.obj (g.app (b.app x))) :
    (pullComm sq N).inv.app x n = N.move (commSq_app sq x).symm n :=
  pullCongr_inv_app sq.w N x n

set_option backward.isDefEq.respectTransparency.types false in
lemma Sec.map_pullComm_hom {N : QC Y} (s : N.Sec) :
    ((s.pull f).pull a).map (pullComm sq N).hom = (s.pull g).pull b := by
  ext A x
  simp only [Sec.eval_map, Sec.eval_pull, pullComm_hom_app, Sec.move_eval]

set_option backward.isDefEq.respectTransparency.types false in
lemma Sec.map_pullComm_inv {N : QC Y} (s : N.Sec) :
    ((s.pull g).pull b).map (pullComm sq N).inv = (s.pull f).pull a := by
  ext A x
  simp only [Sec.eval_map, Sec.eval_pull, pullComm_inv_app, Sec.move_eval]

end QC
end OAI.NumberTheory.Langlands.AG

module

public import OAI.NumberTheory.Langlands.FRep.GermEval
public import OAI.NumberTheory.Langlands.FRep.FRepConjMap

/-!
# Transport of representatives in the germ space
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {k G H : Type} [Field k] [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]

lemma resGerm_comp {J : Type} [Group J] [TopologicalSpace J]
    (X : FRep k G) (i : H →* G) (j : J →* H)
    (hi : Continuous i) (hj : Continuous j) (z) :
    X.resGerm (i.comp j) (hi.comp hj) z = (X.comp i).resGerm j hj (X.resGerm i hi z) := by
  induction z using Germ.inductionOn; rfl

variable [TopologicalSpace k] [IsTopologicalRing k]

private lemma postGerm_germH1 {X Y : FRep k G} (f : X.Hom Y) (hf) (c : X.H1) :
    postGerm f.toLinearMap hf (X.germH1 c) = Y.germH1 (f.pushH1 c) := by
  induction c using H1.inductionOn; rfl

/-- Conjugation of the level. -/
lemma resGerm_rep_conjugate [IsTopologicalGroup G]
    (X : FRep k G) (i j : H →* G) (hi : Continuous i) (hj : Continuous j)
    (s : G) (h : ∀ g, s * i g = j g * s)
    {z : X.Germ} {c : (X.comp i).H1}
    (hz : X.resGerm i hi z = (X.comp i).germH1 c) :
    X.resGerm j hj (X.germRep s z) =
      (X.comp j).germH1 ((X.conjMapEquiv i j s h).congrH1 c) := by
  let f : (X.comp i).Hom (X.comp j) := (X.conjMapEquiv i j s h).toIntertwiningMap
  change _ = (X.comp j).germH1 (f.pushH1 c)
  rw [← postGerm_germH1 f (.of_forall (fun g x => f.isIntertwining _ _ g x)), ← hz]
  clear hz
  induction z using Germ.inductionOn with
  | mk z =>
    rw [germRep_germ, resGerm_germ, resGerm_germ, postGerm_germ]
    congr 1
    funext g
    rw [mul_assoc, ← h, inv_mul_cancel_left]
    rfl

/-- Apply coefficients on a level where the map intertwines. -/
lemma resGerm_rep_post {X Y : FRep k G} (i : H →* G) (hi : Continuous i)
    (f : (X.comp i).Hom (Y.comp i)) (hf)
    {z : X.Germ} {c : (X.comp i).H1}
    (hz : X.resGerm i hi z = (X.comp i).germH1 c) :
    Y.resGerm i hi (postGerm (X := X) (Y := Y) f.toLinearMap hf z) =
      (Y.comp i).germH1 (f.pushH1 c) := by
  rw [← postGerm_germH1 f (.of_forall (fun g x => f.isIntertwining _ _ g x)), ← hz]
  clear hz
  induction z using Germ.inductionOn; rfl

end OAI.NumberTheory.Langlands.FRep

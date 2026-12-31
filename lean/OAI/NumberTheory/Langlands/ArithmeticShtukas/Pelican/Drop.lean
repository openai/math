module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Encore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Drip

/-!
# Target endomorphisms at a fare are determined on contributions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory LatticeModifications.Cache DG

set_option backward.isDefEq.lazyProjDelta false

variable {M C : Type} [SmallCategory C] [Preadditive C]

lemma Sole.thorough {r : Row M C} (h : Sole r r) : Thorough r := by
  intro f g k
  let b : r ⟶ r := ⟨0,f - g,fun a => by rw [Preadditive.comp_sub,k,sub_self,Limits.zero_comp]⟩
  let a : r ⟶ r := ⟨0,0,fun _ => by simp⟩
  exact sub_eq_zero.mp (congrArg Row.Hom.tgt (h b a rfl))

variable {X U Y J : DGCat.{0}} [Stable X] [Stable U] [Stable Y]


lemma Repertoire.thorough [RoofLaw] {P : Price X.triCat} {Q : Price Y.triCat}
    {s : Type} [SmallCategory s] [Preadditive s] [Linear ℚ s] {a : s ⥤ X.Obj} (r : Repertoire P a)
    (y : Q.DirectComplete)
    {l : Nick M X Y} (b : P.MapBounded Q l.tgt.h) (c : Crisp l a.obj) :
    Thorough l := by
  intro f g h
  refine (r.ties y b b (fun x y => (c.neg x y).2.2)).ext fun x =>
    (c.sole x x).thorough _ _ (fun m => ?_)
  change atV (l.cash m) _ ≫ atV f _ = atV (l.cash m) _ ≫ atV g _
  rw [← atV_comp,← atV_comp,h]

lemma Octave.Fare.thorough [RoofLaw] [GeneralizedBooleanAlgebra M] {o : Octave X U Y} (t : o.Tuned)
    {R : Type} {Ω : M} {d : o.Score J R} {k q F e l w}
    (fare : o.Fare Ω d k q F e l w) :
    Thorough l :=
  t.rep.thorough t.yp fare.nick.2 (crisp_scan t.live.good fare.fat)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

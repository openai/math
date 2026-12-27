module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Multi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cross.Multi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Unary

/-!
# Extending operators to arcs, several variables
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD

open P2 Rect Arc P3 Cross Cross.Multi Extend

attribute [local instance 2000] Preorder.smallCategory
variable {I : Type*} {C : Type*} [Category* C]

section
variable {P : Type*} [Preorder P]

namespace P3.Cross

abbrev arcAll (r : I → P → P → Prop) := allPairs fun i => Arc.Rel (r i)

/-- Restrict an operator on arcs to all-sections. -/
def toSections {r : I → P → P → Prop} {F G : Net (I → Arc P) C}
    (s : Cross F G (arcAll r)) : Cross (secsNet F) (secsNet G) (allPairs r) :=
  s.pull _ _ fun _ _ h => h

end P3.Cross
end

variable [Finite I] [Preadditive C]
  {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
  {F G : Net (I → Arc P) C} {o o' : I → W}
  (f : ArcLaw o F) (g : ArcLaw o' G)

include f g

theorem P3.Cross.toSections_bijective {r : I → P → P → Prop} (hr : ∀ i, Abundant (r i)) :
    Function.Bijective (toSections (F := F) (G := G) (r := r)) := by
  classical
  exact pull_all (secs P) (secs P) (r' := r) (fun _ _ _ h => h)
    (fun _ _ h => h) (fun _ _ h => h) fun i x y => toSecs_bijective (f i x) (g i y) (hr i)

theorem P2.Rect.ArcLaw.secsNat_bijective :
    Function.Bijective (secsNat (V := F) (V' := G)) := by
  have e (x y : I → Arc P) : arcAll (fun _ => Eq) x y ↔ x = y := by
    simp [arcAll, allPairs, funext_iff]
  have bj := toSections_bijective f g fun _ => abundant_eq
  constructor
  · intro s t he
    let c (s : F ⟶ G) := (ofNat s).restrict fun x y => (e x y).mp
    have : c s = c t := bj.injective (Cross.ext fun x y r => by
      obtain rfl : x = y := funext r
      change (ofNat s).app _ _ rfl = (ofNat t).app _ _ rfl
      rw [ofNat_app, ofNat_app]
      exact NatTrans.congr_app he x)
    ext x
    rw [← ofNat_app, ← ofNat_app]
    exact congrArg (fun c => c.app x x ((e x x).mpr rfl)) this
  intro s
  obtain ⟨t, ht⟩ := bj.surjective ((ofNat s).restrict fun _ _ => funext)
  refine ⟨(t.restrict (fun x y => (e x y).mpr)).toNat, ?_⟩
  ext x
  rw [← ofNat_app s]
  exact congrArg (fun c => c.app x x (fun _ => rfl)) ht

end BSD

end OAI.NumberTheory.BirchSwinnertonDyer

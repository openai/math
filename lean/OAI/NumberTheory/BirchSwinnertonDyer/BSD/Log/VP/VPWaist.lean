module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotWaist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP.TensorCoherence

/-!
# Right unitor in VP with a transported unit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP
open CategoryTheory

variable {I : Type} {R : Type*} [Ring R] {L : Plot R} {b : Budget I}
    {S T P : I → Subring R} (h : ∀ i, Cross (S i) (T i) (P i))
    {U : VP L b T} (hu : ∀ i, Knot.Simple (U.raw i)) (X : VP L b S)

def waistW :
    Watches ((tensor h).obj X U) ((enlarge (fun i => (h i).left)).obj X) :=
  fun i => ⟨fun _ => ((hu i).label (X.raw i)).e,
    fun _ => ((hu i).label (X.raw i)).proj⟩

theorem tidy_waist (cu : U.IsConcrete) : Tidy (waistW h hu X) := by
  obtain ⟨Y,⟨f⟩,cy⟩ := X.exists_iso_isConcrete
  have t := tidy_concrete (cy.tensor h cu) (cy.enlarge _) (waistW h hu Y)
  refine t.transport (((tensor h).right U).mapIso f) ((enlarge _).mapIso f) fun i => ?_
  have e := congrArg Proj.Hom.matrix ((hu i).hom_naturality (f.hom.raw i))
  exact Proj.Hom.ext (funext (fun _ => e.symm))

variable (cu : U.IsConcrete)

def waist (hu : ∀ i, Knot.Simple (U.raw i)) (X : VP L b S) (cu : U.IsConcrete) :
    (tensor h).obj X U ≅ (enlarge (fun i => (h i).left)).obj X :=
  (tidy_waist h hu X cu).iso

theorem waist_hom_matrix (i) :
    ((waist h hu X cu).hom.raw i).matrix =
      (Knot.waist (X.raw i) (U.raw i)).hom.matrix := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP

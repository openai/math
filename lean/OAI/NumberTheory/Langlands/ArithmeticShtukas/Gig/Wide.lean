module
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw
public import OAI.NumberTheory.Langlands.UFrame.Reindex.Spreads

/-!
# Width continuation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J}

abbrev wide (U : UFrame I) := Draw.after U
abbrev size (I : Type) : Draw.Ix I → ℝ := Draw.width (fun _ => ⟨1,one_pos⟩)

lemma far (U : UFrame I) : (wide U).Far (size I) :=
  .of_forall (Draw.tendsto _ _)

variable {I' : J → Type} {U' : ∀ j, UFrame (I' j)}

abbrev stretch (π : (V.bind U').Reindex U) :
    (V.bind (fun j => Draw.frame (U' j))).Reindex (Draw.frame U) :=
  π.spreadsSample (fun _ => UFrame.omega)

lemma bridgeStretch (π : (V.bind U').Reindex U) (j) :
    (wide U).Bridges (wide (U' j)) (fun i => π ⟨j,i⟩) (fun i => stretch π ⟨j,i⟩) :=
  Draw.bridges ..

lemma bij_stretch {π : (V.bind U').Reindex U} (h : Function.Bijective π) :
    Function.Bijective (stretch π) := by
  constructor
  · rintro ⟨j,i,w⟩ ⟨j',i',w'⟩ e
    cases h.1 (a₁ := ⟨j,i⟩) (a₂ := ⟨j',i'⟩) (congrArg Sigma.fst e)
    cases show w = w' from congrArg (fun z : Draw.Ix I => z.2) e
    rfl
  · rintro ⟨i,w⟩
    obtain ⟨⟨j,i⟩,rfl⟩ := h.2 i
    exact ⟨⟨j,i,w⟩,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

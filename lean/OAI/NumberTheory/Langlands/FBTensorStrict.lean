module

public import OAI.NumberTheory.Langlands.FB.FBTensor
import OAI.CategoryTheory.Langlands.TailTensorExact
import OAI.NumberTheory.Langlands.AFExact

/-!
# Strict maps retained under tensoring
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C]

variable {A B E : FB C} {f : Mor A B} {g : Mor B E}

theorem Mor.StrictMono.tensor_left (hf : f.StrictMono) (Z : FB C) :
    (Z ◁ₐ f).StrictMono :=
  fun d => monic_win_tensor Z (killed_win d B) (hf d)

theorem Mor.StrictEpi.tensor_left (hf : f.StrictEpi) (Z : FB C) :
    (Z ◁ₐ f).StrictEpi :=
  fun d => (tLeft_rightExact (win d Z)).map_epic (hf d)

theorem StrictShort.tensor_left (h : StrictShort f g) (Z : FB C) :
    StrictShort (Z ◁ₐ f) (Z ◁ₐ g) := by
  intro d
  obtain ⟨s,t⟩ := tLeft_rightExact (win d Z) (h d).exact (h d).epic
  exact ⟨monic_win_tensor Z (killed_win d B) (h d).monic, s, t⟩

theorem Mor.StrictMono.tensor_right (hf : f.StrictMono) (Z : FB C) :
    (f ▷ₐ Z).StrictMono :=
  fun d => monic_tensor_win Z (killed_win d B) (hf d)

theorem Mor.StrictEpi.tensor_right (hf : f.StrictEpi) (Z : FB C) :
    (f ▷ₐ Z).StrictEpi :=
  fun d => (tRight_rightExact (win d Z)).map_epic (hf d)

theorem StrictShort.tensor_right (h : StrictShort f g) (Z : FB C) :
    StrictShort (f ▷ₐ Z) (g ▷ₐ Z) := by
  intro d
  obtain ⟨s,t⟩ := tRight_rightExact (win d Z) (h d).exact (h d).epic
  exact ⟨monic_tensor_win Z (killed_win d B) (h d).monic, s, t⟩

end OAI.NumberTheory.Langlands

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Inside
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Complex

/-!
# Compact MH interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate


namespace DG.MH

variable {A : DG} [Module ℂ A] [A.Linear ℂ]

/-- Bounds satisfied on cohomology of smooth varieties. -/
structure Bounds (M : A.MH) : Prop where
  f_top : M.F 0 = ⊤
  g_top : M.G 0 = ⊤
  f_bot : ∀ {i p x}, i < p → A.Deg i x → x ∈ M.F p → x = 0
  g_bot : ∀ {i p x}, i < p → A.Deg i x → x ∈ M.G p → x = 0
  w_bot : ∀ {i n x}, n < i → A.Deg i x → x ∈ M.W n → x = 0
  w_top : ∀ {i n x}, 2*i ≤ n → A.Deg i x → x ∈ M.W n

/-- Additional bound for projective. -/
def ProjBound (M : A.MH) : Prop := ∀ {i n x}, i ≤ n → A.Deg i x → x ∈ M.W n

end DG.MH

namespace Dia

variable (D E : Dia (SNC ℂ))

lemma inside_tensor :
    (D.tensor E).inside = D.inside.tensor E.inside := rfl

end Dia

namespace MHS

abbrev Album := ∀ D : Dia (SNC ℂ), ((D.inside.pt (.id ℂ)).B ℂ).MH

structure Album.Rules (M : Album) : Prop where
  good D : (M D).Good
  real D : (M D).Into (M D).swap ((D.inside.pt (.id ℂ)).extB (starRingEnd ℂ))

  pull {D E : Dia (SNC ℂ)} {k} (u : D.Hom E k) :
    (M E).Into (M D) ((u.inside.pt (.id ℂ)).B ℂ)
  product D E :
    (M D).Product (M E) (M (D.tensor E)) (D.inside.ptCup E.inside (.id ℂ) ℂ)
  f_top D : (M D).F 0 = ⊤
  g_top D : (M D).G 0 = ⊤
  bounds K : (M (.of K)).Bounds
  projBound (K : SNC ℂ) : K.U.Proj → (M (.of K)).ProjBound

end MHS

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

module

public import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore
public import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Functor transport in sector coordinates
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace AF.Scales

variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
  {f : AF C D} {r : ℝ} (h : f.Scales r)
  {S : Type*} [Finite S] (X : S → C)

def biproRankHom : RankHom (Sb (bipro X)) (Sb (bipro fun s => f (X s))) :=
  (f.biproIso X).rankHom.comp (h.rankHom (bipro X))

@[simp] theorem scale_biproRankHom : (h.biproRankHom X).scale = r := by
  simp [biproRankHom]

variable {X}

theorem biproRankHom_apply (U : Sb (bipro X)) :
    h.biproRankHom X U = (f.biproIso X).sub (f.sub U) := rfl

theorem biproRankHom_prodPi (U : ∀ s, Sb (X s)) :
    h.biproRankHom X (Sb.prodPi U) = Sb.prodPi (fun s => f.sub (U s)) :=
  f.sub_prodPi U

variable [LengthComplete C] [LengthComplete D] (F : Score (Sb (bipro X)))

def biproScore : Score (Sb (bipro fun s => f (X s))) :=
  (h.biproRankHom X).mapScore F

@[simp] theorem ge_biproScore (t : ℝ) :
    (h.biproScore F).ge t = h.biproRankHom X (F.ge t) := rfl

@[simp] theorem gt_biproScore (t : ℝ) :
    (h.biproScore F).gt t = h.biproRankHom X (F.gt t) :=
  (h.biproRankHom X).gt_mapScore ..

theorem biproScore_eq : h.biproScore F = (f.biproIso X).score (h.score F) :=
  Score.ext (funext fun _ => rfl)

end OAI.NumberTheory.Langlands.AF.Scales

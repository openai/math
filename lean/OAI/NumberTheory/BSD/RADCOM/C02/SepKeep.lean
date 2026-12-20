module
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCat
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
public import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Neutral

/-!
# Separating test in limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open Filter Sheet

universe u

class Keep : Prop where
  strong {W T : Coh} [W.Core] [T.Core] [W.C.Linear ℚ] [T.C.Linear ℚ]
    (F : Coh.Strong W T) {d : ℕ → ℕ} :
    CatSep d W.N → CatSep d T.N

class LimitKeep : Prop where
  limitTrim {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    {T : Coh} [T.Core] [T.Dense] [T.Trimmed]
    [∀ i, (W i).C.Linear ℚ] [T.C.Linear ℚ]
    (L : Coh.Limit U W V) (F : Coh.Strong T V) [F.Trim] {d : ℕ → ℕ} :
    (∀ᶠ i in U, CatSep d (W i).N) → CatSep d T.N

end OAI.NumberTheory.BSD.RADCOM.Sep

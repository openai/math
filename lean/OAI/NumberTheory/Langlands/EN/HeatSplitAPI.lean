module

public import OAI.NumberTheory.Langlands.EN.CoolingDefs
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.EN.SplitDefs

/-!
# API specification: heating splits

Paper 1 `sensors:heat` and Paper 4 `heat:split`, heat or cool one
capped factor. Quantitative estimate; exact splitting after heating
at least the cap width if the corresponding Busemann has its
maximal value.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

/-- Splitting to precision controlled by the absolute Busemann deficit.
`heat_split` gives a split at the lower cap plus heat time;
`cool_split` at the upper cap minus cooling time. -/
class HeatSplitAPI : Prop where
  heat_split {K : LabelKit} {G : Geo K} [Split G]
      (A : ALab K) {B : Lab K}
      {x : State G (A.lab.prod B)} {l u t : ℝ}
      (lo : Low A (Piece.fst _ _).toMap x l)
      (hi : High ((Shift.reg A).onFst B) x u)
      (nonneg : 0 ≤ t) (wide : u - l ≤ t) :
    let y := heat (.fst ..) x t
    dist y (anchor G A.lab (l+t) ⊗ₑ (split y).2) ^ 2 ≤
      2 * t * (-l * rate G A.lab - entropy (.fst ..) x)


  cool_split {K : LabelKit} {G : Geo K} [Split G]
      (A : ALab K) {B : Lab K}
      {x : State G (A.lab.prod B)} {l u t : ℝ}
      (lo : Low A (Piece.fst _ _).toMap x l)
      (hi : High ((Shift.reg A).onFst B) x u)
      (nonneg : 0 ≤ t) (wide : u - l ≤ t) :
    let y := cool (.fst ..) x t
    dist y (anchor G A.lab (u-t) ⊗ₑ (split y).2) ^ 2 ≤
      2 * t * (u * rate G A.lab - (coolDir G (.fst ..)).busemann 0 x)

end OAI.NumberTheory.Langlands.EN

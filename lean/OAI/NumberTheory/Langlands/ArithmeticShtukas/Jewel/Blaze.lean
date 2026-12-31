module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rosette
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Wool
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StationLaw.Budget
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Leaps

/-! # Wax pulse release -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open LatticeModifications Emission Supply PIT Cuisine Stereo Cache

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S}
  {m : S.Records} {t : Twin} {M : Type} [GeneralizedBooleanAlgebra M]
  {h : Perch x U t.fx t.fy m}
  {p : x.Buttons} {s : ℕ → ℕ} {σ : Tide.Strait t} {r : Recipe U (x.lamp m) M}


private theorem moon {a : Aglet I} {Ω : M} {v q}
    (l : Luff (h.cart σ r Ω a) v q) : h.Moon a :=
  ⟨l.core.usage, l.core.width⟩

variable [StationLaw] [DG.RoofLaw] [WoolLaw]

open Rod

private theorem blaze (H : h.Listed p s σ r)
    (Ω : M) {a : Aglet I} (ha : h.Moon a) : Rosette H Ω a := by
  have b := (StationLaw.funded H ha Ω).toBacking
  have k := WoolLaw.wool H Ω ha
  constructor
  · intro v q hot
    obtain ⟨t⟩ := b.ticket
    exact ⟨⟨hot, _, t.Y v q hot⟩⟩
  · intro v q v' q' l l' w f
    obtain ⟨z⟩ := k.reel _ _ _ _ l.hot w f
    exact z.strike detects_id rfl b b l l'
  · intro v a' l l' sun w μ rz hr rg
    obtain ⟨R, le, bk, disj⟩ := rg
    obtain ⟨z⟩ := k.roll a' (moon l') w R le bk v l.hot
    have hR : h.ey.Sounding U R :=
      (le.and H.valid.layout).mono fun _ f => f.1.trans f.2.gapX_le
    exact z.strike sun hr hR disj rfl b (StationLaw.funded H (moon l') Ω).toBacking l l' μ
  · intro n r' H' g det h' v v' l l' ve
    obtain ⟨z⟩ := k.slide g (moon l') v v' ve l.hot
    exact z.strike det rfl b (StationLaw.funded H' (moon l') Ω).toBacking l l'
  · intro J T V y n h' p' r' π κ H' g det a' κ' v v' l l' w e e'
    obtain ⟨z⟩ := k.fly g (moon l') v v' w e e' l.hot
    exact z.strike det rfl b (StationLaw.funded H' (moon l') Ω).toBacking l l'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
open LatticeModifications Cache

theorem blazeLaw [StationLaw] [DG.RoofLaw] [WoolLaw] : RosetteLaw where
  rosette := blaze

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

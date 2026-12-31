module

public import OAI.NumberTheory.Langlands.LatticeModifications.BasculeDress
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable.Pair
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WidthRatio
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidenBare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Beam.Lodge

/-!
# Homes from narrower years
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission _root_.CategoryTheory

namespace Mountain

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Script} {c : Face}

/-- Beam homes lifted from any narrower width in constant ratio. -/
def Beam.wideHome (b : Beam c) (v : Variable K S Multiplier)
    (e : I → Multiplier) (U : UFrame I) (m : (S.theme I).Records) (s : ℚ) :
    Set ((v.years e).venue U .direct c m).C.Obj :=
  {Y | ∃ d r, WidthRatio d e r ∧ ∃ X ∈ b.home (v.years d) U m s,
    Nonempty (Y ≅ ((v.pair d e).widen U .direct c m).obj X)}

lemma Beam.mem_wideHome (b : Beam c) (v : Variable K S Multiplier)
    {d e : I → Multiplier} {r} (h : WidthRatio d e r) {U : UFrame I} {m s X}
    (hX : X ∈ b.home (v.years d) U m s) :
    ((v.pair d e).widen U .direct c m).obj X ∈ b.wideHome v e U m s :=
  ⟨_, _, h, _, hX, ⟨Iso.refl _⟩⟩

lemma Beam.wideHome_iso {b : Beam c} {v : Variable K S Multiplier}
    {e : I → Multiplier} {U : UFrame I} {m s Y Y'} (hY : Y ∈ b.wideHome v e U m s)
    (i : Y ≅ Y') : Y' ∈ b.wideHome v e U m s := by
  obtain ⟨d,r,h,X,hX,⟨j⟩⟩ := hY
  exact ⟨_,_,h,_,hX,⟨i.symm ≪≫ j⟩⟩

end Mountain

end OAI.NumberTheory.Langlands.ArithmeticShtukas

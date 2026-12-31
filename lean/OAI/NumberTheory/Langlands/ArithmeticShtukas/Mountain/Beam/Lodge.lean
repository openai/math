module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo

/-!
# Year lodging for sweep
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false

open _root_.CategoryTheory LatticeModifications Supply Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I} {F : Face}

/-- For label `s`, the crew with exactly that breadth. -/
def Beam.home (b : Beam F) (x : Years K S) (U : UFrame I) (m : S.Records) (s : ℚ) :
    Set (x.venue U .direct F m).C.Obj :=
  {V | ∃ c : ((x.stage U).hedge m F).grove.V, c.val.width = b.width (-s) ∧
    Nonempty (V ≅ ((x.scene U F m).gen .direct).obj (c,0))}

variable {x : Years K S} {U : UFrame I} {m : S.Records} {b : Beam F}

lemma Beam.home_iso {s : ℚ} {X Y} (e : X ≅ Y) :
    X ∈ b.home x U m s → Y ∈ b.home x U m s := by
  rintro ⟨c,h,⟨f⟩⟩
  exact ⟨_,h,⟨e.symm ≪≫ f⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

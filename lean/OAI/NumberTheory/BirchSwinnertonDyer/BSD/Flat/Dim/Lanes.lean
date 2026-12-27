module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Sim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Binary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params

/-! SIMD lanes and their coordinate masks. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

abbrev Lanes3 (d e f : ℕ) := Binary d × Binary e × Binary f

variable {d e f : ℕ}

lemma Lanes3.card (d e f : ℕ) :
    Fintype.card (Lanes3 d e f) = 2^d * (2^e * 2^f) := by simp [Lanes3]

def Lanes3.coord : Fin d ⊕ (Fin e ⊕ Fin f) → Lanes3 d e f → ZMod 2
  | .inl i, x => x.1 i
  | .inr (.inl i), x => x.2.1 i
  | .inr (.inr i), x => x.2.2 i

def Lanes3.mask : Option (Fin d ⊕ (Fin e ⊕ Fin f)) → Lanes3 d e f → Bool
  | none => fun _ ↦ false
  | some i => fun x ↦ decide (Lanes3.coord i x = 1)

instance : Masks (Lanes3 d e f) where
  isMask m := ∃ i, m = Lanes3.mask i
  no := ⟨none,rfl⟩

abbrev Params.Lanes (p : Params) := Lanes3 p.rHi p.rLo p.rW

lemma Params.card_lanes (p : Params) : Fintype.card p.Lanes = p.H :=
  Lanes3.card ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

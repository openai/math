module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Terrain

/-!
# Intermediate decks in a change of lot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Aero Supply Emission Gov

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L] {R : RGov g K L}

/-- A cabin's Era records (not its activation), or intermediate records. -/
structure Rig (R : RGov g K L) where
  d : Deck mainU
  m : (R.script.theme MainIdx).Records

abbrev lone (i : R.Pad mainU) : Rig R := ⟨{i.card},i.data⟩

/-- Deck ready, w visible inside test lot z. Used with w ≤ z. -/
structure Cruise (v : Vista g K) (z w : Coord g) (r : Rig R) : Prop where
  under : r.d.Under z.xy.shape
  visible : r.d.Covers w.xy.shape
  tempo (c) : c ∈ r.d → c.tempo = mainTempo
  ok : (R.plainPatch v (z.xy.palette mainU)).OK r.d r.m

/-- Rise of records. -/
structure Raise (r s : Rig R) : Prop where
  sub : r.d ⊆ s.d
  agree : Theme.Agree r.d r.m s.m

lemma raise_self (r : Rig R) : Raise r r :=
  ⟨le_rfl,(Theme.agree_equivalence _).refl _⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

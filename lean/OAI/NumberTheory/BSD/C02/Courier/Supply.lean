module

public import OAI.NumberTheory.BSD.C02.Chime.Encode
public import OAI.NumberTheory.BSD.C02.Charge.Run
public import OAI.NumberTheory.BSD.C02.Packet.Arena

/-!
# Supply of arenas for packet construction
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02
open Mill
open RankCircuits hiding Config
open Spectrum hiding Arena

class ArenaSupply [Timbre] : Prop where
  get {K : Type} [Field K] [NumberField K]
      (C : Config.Costs (.cash K) scene K)
      {p : Nat.Primes} (v : FinEmb K p) (M : Bell.Market p)
      (h : ∀ {α : Type} [Finite α] [Nonempty α] (c : Config (.cash K) scene K α),
        c.Valid → C.cost (.fin ⟨p, v⟩) c = M.cost (enc v c)) :
    ∃ a : Arena C v,
      ∀ {α X : Type} [Finite α] [Nonempty α] [Finite X]
        (c : Config (.cash K) scene K α) (t : α → X),
        c.Valid → c.Holds 0 t →
        ∃ r : (enc v c).Retains 0 (Bell.pullAlg _ t),
          ∀ w : Word scene (Cp p) X,
          ((enc v c).world 0 _ r).N w = a.N c 0 0 (w.map t)

end OAI.NumberTheory.BSD.C02

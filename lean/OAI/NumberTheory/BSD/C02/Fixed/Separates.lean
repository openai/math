module
public import OAI.NumberTheory.BSD.C02.Sync.Deck
public import OAI.NumberTheory.BSD.C02.Fence.Defs
public import OAI.NumberTheory.BSD.C02.Fixed.Store

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Sync.Persona

open HeckeWeil.AR HeckeWeil.G BSD.Sep

variable {F : Frame} [Copies F] {P : Type} {ν : P → ℝ} {M : Mesh ν}

/--
For each coded request, there is a list of quoted ray families whose join
fulfills the request, simultaneously in each sample and at every time in
`(0,1]` in units of the time parameter.
-/
def Separates (D : Persona M F) (s : Schedule) : Prop :=
  ∀ e : s.Leg, ∃ (A : F) (J : Slot) (x : J → D.Family (F.copy e.D.slots ▣ A)),
    (∀ j, D.Quote (x j) 0) ∧
    ∀ ω (t : ℝ), 0 < t → t ≤ 1 →
      let y := Finset.univ.sup' Finset.univ_nonempty (fun j => x j ω t)
      shift 0 (-s.K * t) ≤ y ∧ y ≤ shift 0 (s.K * t) ∧
      1 / s.K * t ≤ (Gate.swap e.D).mDisp y ∧
      ∀ i : Fin 3, (e.req.gate i).mDisp y ≤ s.K * (e.req.ε + (e.req.gate i).err) * t

end OAI.NumberTheory.BSD.C02.Sync.Persona

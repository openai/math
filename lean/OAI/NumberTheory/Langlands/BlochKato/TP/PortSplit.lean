module

import OAI.NumberTheory.Langlands.FRep.FRepOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.PortFamily
public import OAI.NumberTheory.Langlands.BlochKato.TP.PRep

/-! # Splitting the rotor -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open FRep

variable {K : Type} [Group K] [TopologicalSpace K]
variable {p : ℕ} [Fact p.Prime]

def Rotor.Sound.gal {J : Type} [Fintype J] [DecidableEq J] {R : Rotor K p J}
    (h : R.Sound) : AbsGal ℚ →* Matrix J J ℤ_[p] where
  toFun := R.P
  map_one' := h.P_one
  map_mul' := h.P_mul

namespace Ports

variable [GalCompact K] [Stabilizers K]
variable {D I S : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → AbsGal ℚ →* Matrix D D (QpBar p)}
  {R : Rotor K p (D × I)} {bad : Finset Nat.Primes} {r : ℕ}

theorem Plate.split_gal (h : Plate A R bad r) :
    (pRepBar h.sound.gal).Iso (FRep.pi fun s : Fin 2 × S => ofMatrix (A s.2)) := by
  obtain ⟨b,hb⟩ := h.split
  refine (baseChange_ofMatrix_iso _ _).trans (Iso.symm ?_)
  refine ⟨FRep.Equiv.mkOf _ _ (Pack.vec b) (fun g x => ?_)⟩
  rw [ofMatrix_ρ_apply]
  change _ = ((R.P g).map (into p)).mulVec _
  rw [hb, Pack.mulVec]
  rfl

end Ports
end OAI.NumberTheory.Langlands.BlochKato.TP

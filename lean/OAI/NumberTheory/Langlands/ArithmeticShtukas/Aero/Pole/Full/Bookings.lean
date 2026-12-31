module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bidden
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pole

/-!
# A full pole has invitations for all its states
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pole

open LatticeModifications Supply Emission Lab

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]


variable {Ξ : Galaxy g K} {p : Pole g K} {v : Vista g K}

lemma Full.invite (h : p.Full Ξ v) (A : (p.orbit Ξ).V) :
    A ∈ Ξ.invited v p.d p.good := by
  suffices ⊤ ≤ Ξ.invited v p.d p.good by exact this Submodule.mem_top
  rw [← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨k, hk, rfl⟩
  change p.Site k v at hk
  rw [z_eq]
  exact Ξ.call_invited ⟨hk.fresh,hk.safe,hk.nonneg,hk.mono,p.fixes k⟩ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pole

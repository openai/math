module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Bite
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Range

/-!
# Identify pieces with bites over zero

Scale algebra for the TP lower bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Studio DC Function

namespace Dust

variable {R T : Type} [Ring R] [PartialOrder T]
  (F : Fabric R T) (p : F.A.Sub)

lemma bite_zero_inj : Injective (DC.Sub.cut ⊥ p).f := by
  rw [injective_iff_map_eq_zero]
  intro x e
  exact Subtype.ext ((DC.Sub.cut_zero _ _ _).mp e)

lemma piece_w_van (t i) : ((F.piece p).w t).cx.Van i ↔ ((F.bite ⊥ p).w t).cx.Van i :=
  (Hom.quasi_of_bijective ((F.biteCut ⊥ p).atW t)
    ⟨fun _ _ e => Subtype.ext (bite_zero_inj F p (Subtype.ext_iff.mp e)),
      F.biteCut_surj ⊥ p t⟩).van_iff i

variable [AddCommGroup T]

lemma iso_slot {F V : Fabric R T} {j : F.A ⟶d V.A}
    (h : F.Goes V j) (inj : Injective j.f)
    (surj : ∀ d, Surjective (h.atW d).f) (K t) : Bijective (h.map K t).f := by
  refine ⟨?_, h.map_surj K (surj _)⟩
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  intro e
  have i := (Sub.cut_zero (V.den K t) _ ((h.atW t).f x)).mp e
  rw [← h.den_map surj] at i
  obtain ⟨y,hy,ey⟩ := i
  have e' : y = x.val := inj ey
  exact (Sub.cut_zero _ _ _).mpr (e' ▸ hy)

lemma piece_slot_van (K t i) :
    ((F.piece p).slot K t).Van i ↔ ((F.bite ⊥ p).slot K t).Van i :=
  (Hom.quasi_of_bijective _ (iso_slot (F.biteCut ⊥ p) (bite_zero_inj F p)
    (F.biteCut_surj ⊥ p) K t)).van_iff i

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale

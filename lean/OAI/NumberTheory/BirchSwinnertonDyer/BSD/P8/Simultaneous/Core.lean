module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Thick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ResidualImageAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LinearPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Zarhin

/-!
# The auxiliary principally polarized carrier
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
open Common Filter CategoryTheory
open Nat (Primes)

abbrev quad (Z : AV ℚ) := (Z.prod Z).prod (Z.prod Z)

abbrev carrier (Z : AV ℚ) := (quad Z).prod (quad Z).dual

private theorem no_torsion (E : AV ℚ) (p : Primes) {c : ZMod p.val}
    (hne : c ≠ 1) {σ} (h : ∀ x, E.ρₙ p.val σ x = c • x)
    (x : E.pts ℚ) (hx : p.val • x = 0) : x = 0 := by
  let y : E.Short p.val := ⟨E.extend ℚ _ x, ntors.mem_iff.mpr (by rw [← map_nsmul, hx, map_zero])⟩
  have he : E.ρₙ p.val σ y = y := Subtype.ext ((E.val_ρₙ ..).trans (E.smul_extend _ _))
  have hz : (c - 1) • y = 0 := by rw [sub_smul, one_smul, ← h, he, sub_self]
  have hy := (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  exact E.extend_injective _ (AlgebraicClosure ℚ)
    ((congrArg Subtype.val hy).trans (map_zero _).symm)

theorem carrier_thick (Z : AV ℚ) :
    ∀ᶠ p : Primes in cofinite, (carrier Z).Thick p := by
  let E := carrier Z
  obtain ⟨f, hf, hi⟩ := Z.zarhin
  obtain ⟨P, h⟩ := Biext.linear_surjective E E (-f)
  have hf' : IsIso (-f) := ⟨-inv f, by simp, by simp⟩
  have hd : P.IsDuality := P.isDuality_iff.mpr (by rwa [h])
  have hs : P.IsAdjoint P.flip (𝟙 _) (𝟙 _) := by
    rw [Biext.isAdjoint_id_iff, Biext.linear_flip, h, AV.tHom_neg,
      (AV.tHom_eq_iff ..).mpr hf.symmetric]
  obtain ⟨_, -, -, -, _, hc⟩ := Z.residual_counts ⊤ isOpen_univ inferInstance
  filter_upwards [E.eventually_thick P hd hs, direction E P hd.1 hs, hc] with p ht hd' hc'
  obtain ⟨s, hne, σ, -, hσ⟩ := hc'.1
  have hne' : s.val ≠ 1 := fun h => hne (Units.ext h)
  exact ht ⟨_, hne', σ, hσ⟩ (hd' (no_torsion E p hne' hσ))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous

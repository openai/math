module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.FieldTag
import OAI.NumberTheory.BSD.RADCOM.C04.First.FieldOK
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Frob
import OAI.NumberTheory.RankCircuits.Place.API

/-!
# Degree and good primes in the packet tower
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.RankCircuits Filter

namespace NF

private theorem degree_imag : Module.finrank ℚ imag ≤ 2 := by
  classical
  have hd (g : Gal(KB/ℚ)) : g imagElt = imagElt ∨ g imagElt = -imagElt := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, imagElt_sq, map_neg, map_one]
  let F := adjoin (Set.finite_singleton imagElt)
  have hf (g : Gal(KB/ℚ)) : g ∈ F.fix ↔ g imagElt = imagElt := by
    unfold F; rw [mem_fix_adjoin]; simp
  have : IsGalois ℚ F := by
    rw [← fix_normal_iff]
    constructor
    intro g hg k
    rw [hf] at hg ⊢
    rw [mul_assoc, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    have : g (k⁻¹ imagElt) = k⁻¹ imagElt := by
      rcases hd k⁻¹ with h|h <;> rw [h]
      · exact hg
      · rw [map_neg, hg]
    rw [this]
    simp
  change Module.finrank ℚ F.galoisEnv ≤ 2
  rw [F.galoisEnv_eq, show 2 = Nat.card Bool by simp]
  refine F.finrank_le_card (fun g => decide (g imagElt = imagElt)) ?_
  intro g h he
  rw [hf, AlgEquiv.mul_apply]
  have iff : g imagElt = imagElt ↔ h imagElt = imagElt := by simpa using he
  have eq : h imagElt = g imagElt := by
    by_cases hg : g imagElt = imagElt
    · rw [iff.mp hg, hg]
    · rw [(hd h).resolve_left (iff.not.mp hg), (hd g).resolve_left hg]
  rw [eq]
  simp


private theorem fix_sup (F K : NF) : (F ⊔ K).fix = F.fix ⊓ K.fix :=
  IntermediateField.fixingSubgroup_sup (K := F.field) (L := K.field)

private theorem gal_sup (F K : NF) [IsGalois ℚ F] [IsGalois ℚ K] :
    IsGalois ℚ ↥((F ⊔ K : NF).field) := by
  have hF := (fix_normal_iff F).mpr inferInstance
  have hK := (fix_normal_iff K).mpr inferInstance
  rw [← fix_normal_iff, fix_sup]
  infer_instance

private theorem unram_sup (F K : NF) [IsGalois ℚ F] [IsGalois ℚ K]
    {p : Nat.Primes} (hF : Unram F p) (hK : Unram K p) :
    Unram ↥((F ⊔ K : NF).field) p := by
  have := gal_sup F K
  let v : Abs (some p) := Classical.ofNonempty
  rw [F.unram_iff v] at hF
  rw [K.unram_iff v] at hK
  rw [NF.unram_iff _ v]
  intro g hg
  rw [fix_sup]
  exact ⟨hF g (fun x hx => hg x ((show F ≤ F ⊔ K from le_sup_left) hx)),
    hK g (fun x hx => hg x ((show K ≤ F ⊔ K from le_sup_right) hx))⟩

private theorem degree_sup (F K : NF) :
    Module.finrank ℚ ↥((F ⊔ K : NF).field) ≤ Module.finrank ℚ F * Module.finrank ℚ K :=
  IntermediateField.finrank_sup_le F.field K.field

end NF
namespace Curve

private theorem packet_eq_sup (E : Curve) {k : ℕ} (hk : 0 < k) :
    E.packetField k = NF.imag ⊔ E.seedField ⊔ E.dyadicField k := by
  have := NF.gal_sup NF.imag E.seedField
  have := NF.gal_sup (NF.imag ⊔ E.seedField) (E.dyadicField k)
  rw [E.packetField_of_pos hk, NF.galoisEnv_eq]

public theorem packetFields : PacketFields where
  cof E := by
    filter_upwards [E.eventually_good, cofinite_unram NF.imag, cofinite_unram E.seedField]
      with p hp hi hs
    refine ⟨hp, fun k => ?_⟩
    change Unram (E.packetField k) p
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [packetField_zero]; exact hi
    · rw [packet_eq_sup E hk]
      have := NF.gal_sup NF.imag E.seedField
      exact NF.unram_sup _ _ (NF.unram_sup _ _ hi hs) (E.dyadicField_unram hp k)
  degree E k := by
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [packetField_zero]
      exact NF.degree_imag.trans (by norm_num)
    rw [packet_eq_sup E hk, pow_add, mul_comm]
    exact (NF.degree_sup _ _).trans (Nat.mul_le_mul
      ((NF.degree_sup _ _).trans (Nat.mul_le_mul NF.degree_imag E.seedField_degree))
      (E.dyadicField_degree k))

end Curve
end OAI.NumberTheory.BSD.RADCOM

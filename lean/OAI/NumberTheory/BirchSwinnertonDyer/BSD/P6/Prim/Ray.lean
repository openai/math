module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayCharacter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Tip

/-!
# Ray character
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open scoped West

variable (p : Primes)

abbrev ray := key p.val

theorem ray_apply (g) : ray p g = betaMod p (gaussGal g) := rfl

theorem lc_ray : IsLocallyConstant (ray p) := lc_key _

open Classical in
def rayS : Finset (FPlace gField) :=
  {sheet evenPrime 1, sheet evenPrime qbarConj, sheet p 1, sheet p qbarConj}

theorem mem_rayS (w) : w ∈ rayS p ↔ w.p = evenPrime ∨ w.p = p := by
  classical
  simp only [rayS, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl|rfl) <;> simp
  rintro (h|h)
  · rcases sheet_cases _ w h with e|e <;> tauto
  rcases sheet_cases _ w h with e|e <;> tauto

variable {p}

theorem ref_onto (hp : p.val ≠ 2) (u : GLabel p) :
    ∃ g ∈ gSub, betaMod p g = u :=
  betaMod_onto ((p.prop.coprime_iff_not_dvd.mpr (sound_iff.mp (sound_ref p hp))).symm) u

theorem ray_surjective (hp : p.val ≠ 2) : Function.Surjective (ray p) := by
  intro u
  obtain ⟨g, hg, e⟩ := ref_onto hp u
  obtain ⟨g, rfl⟩ : g ∈ gaussGal.range := by rw [gaussGal_range]; exact hg
  exact ⟨g, e⟩

variable {w : FPlace gField}

theorem ray_unram (hw : w ∉ rayS p) {g} (hg : g ∈ w.inertia) : ray p g = 1 := by
  obtain ⟨hne, hp⟩ := not_or.mp ((mem_rayS _ _).not.mp hw)
  have hne' : w.p.val ≠ 2 := fun e => hne (Subtype.ext e)
  have hd : ¬ w.p.val ∣ p.val := fun h =>
    hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq w.p.prop p.prop).mp h))
  exact key_unram (sound_ref _ hne') hd hg

theorem ray_norm_one {τ : GalAbs ℚ} (ht : τ ∈ gSub)
    (hd : τ ∈ (ratPlace p).decomp) (hn : gN (betaMod p τ) = 1) (hw : w.p = p) :
    ∃ g ∈ w.decomp, ray p g = betaMod p τ := by
  have inv : star (betaMod p τ) = (betaMod p τ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    apply Units.ext
    change (betaMod p τ).val * star (betaMod p τ).val = 1
    rw [← gN_in, ← val_gN, hn, Units.val_one, map_one]
  obtain ⟨σ, s⟩ := exists_shadow _ w hw
  obtain ⟨g, hg⟩ := (conjugate_gaussGal σ _).mpr ht
  have hg' : g ∈ w.decomp := (s.decomp _).mp (hg.symm ▸ hd)
  have e : ray p g = skewU σ (betaMod p τ) := by
    rw [ray_apply, ← hg, betaMod_conjugate _ _ (gaussGal_mem _), skewU_skewU]
  by_cases h : σ ∈ gSub
  · exact ⟨g, hg', e.trans (skewU_pos h _)⟩
  exact ⟨g⁻¹, w.decomp.inv_mem hg', by rw [map_inv, e, skewU_neg h, inv, inv_inv]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

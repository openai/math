module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Lift.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Lot.March
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta.Manifest

/-!
# Applying the model estimates to the cyclotomic tower
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
open BSDSpec.Kato BSDSpec.Mazur
open Nat (Primes)
open Common Comparator.Kato
open Comparator.Kato.Compass (tide)
open scoped Classical LocalNorm

namespace Lift
open Filter Function

variable (p : Primes) (E : EC ℚ) (s : ℚ)

variable {p E s} {u : ℕ} (M : Delta.Manifest p E s u)
include M

open Lot

private theorem volume (n : ℕ)
    {F : Type} [NontriviallyNormedField F] [LocalFld F] [NormedAlgebra (K p) F]
    (hd : localDeg (K p) F = 1)
    (i : F →ₐ[K p] Sky p)
    (hball : ∀ y, y ∈ ball p n ↔ ∃ x : LocalInt F, i x = y)
    (L : Submodule (Z p) (Sky p))
    (hL : (i.toAddMonoidHom.comp (stageLog E s)).range = L.toAddSubgroup) :
    deep p n ≤ L ∧ co (ball p n) (deep p n) ≠ 0 ∧
      p.val * Nat.card (i.toAddMonoidHom.comp (stageLog E s)).ker * co L (deep p n) =
        u * co (ball p n) (deep p n) := by
  have hc := residue_of_deg p F hd
  let := Fintype.ofFinite (LocalRes F)
  rw [Nat.card_eq_fintype_card] at hc
  let j : LocalInt F →+ Sky p :=
    (i.toRingHom.comp (algebraMap (LocalInt F) F)).toAddMonoidHom
  have hb : j.range = (ball p n).toAddSubgroup := AddSubgroup.ext (fun x => (hball x).symm)
  have hk : (p.val^2 • j).range = (deep p n).toAddSubgroup := by
    ext x
    change _ ↔ x ∈ deep p n
    simp only [mem_deep,hball]
    constructor
    · rintro ⟨y,rfl⟩; exact ⟨_,⟨y,rfl⟩,rfl⟩
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩; exact ⟨z,rfl⟩
  have h := M.vol (ZMod.ringEquivOfPrime _ p.property hc).symm i.toRingHom
  dsimp only [] at h
  rw [hb,hk,hL] at h
  exact h

theorem launch : Launch p u (layer p E s) (fun n => Nat.card (ell p E s n).ker) := by
  have hv n := volume M n (deg_tide p n) (emb p n) (ball_iff p n) (layer p E s n) rfl
  refine ⟨M.positive,layer_mono ..,fun n => (hv n).1,fun n => (hv n).2.2,fun n => (hv n).2.1,?_⟩
  intro i c d hc n f z
  refine M.specialize (emb p n).toRingHom f ?_ i c d hc n z ?_ ?_ ?_
  · intro b
    exact ((emb p n).commutes _).trans ((IsScalarTower.algebraMap_apply (Z p) (K p) (Sky p) b).symm)
  · rintro (_|m)
    · simp [z,ζ_zero]
    exact ζ_pow p m
  · intro m
    exact (ζ_primitive p m).pow_eq_one
  · intro m hm
    exact (ball_iff p n _).mp (ball_mono p hm ⟨ζ_mem p m,norm_ζ_le ..⟩)

open Filter

theorem fin : Finite (skyLog p E s).ker := by
  let k n := (ell p E s n).ker
  let t n := incl p E n '' (k n : Set _)
  change Finite ↥((skyLog p E s).ker : Set (E.pts (Sky p)))
  refine finite_bound _ t (u^2) (pow_ne_zero _ M.positive.ne') ?_ ?_
  · intro x hx
    filter_upwards [lifts p E x] with n h
    obtain ⟨y,rfl⟩ := h
    refine ⟨y,?_,rfl⟩
    exact (sky_incl p E s n y).symm.trans hx
  · filter_upwards [(launch M).bound_ker] with n hn
    have e : k n ≃ t n := Equiv.Set.image _ _ (incl_inj p E n)
    rw [← Nat.card_congr e]
    exact hn

end Lift
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

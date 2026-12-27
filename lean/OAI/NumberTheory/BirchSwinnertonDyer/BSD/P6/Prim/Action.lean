module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Tor

/-!
# Finite semilinear torsion action
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Palette]

open Complex (I)
open scoped ComplexConjugate
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

variable {d : ℕ}

private theorem lift (hd : d ≠ 0) (g : GalAbs ℚ) :
    ∃ b : Gd d, ∀ u, g • tor d u = tor d (b * skew g u) := by
  obtain ⟨b,hb⟩ := (tor_range hd (g • tor d 1)).mpr (by
    rw [← smul_comm g, smul_tor, smul_zero])
  refine ⟨b, fun u => ?_⟩
  obtain ⟨a,rfl⟩ := gCast_mod_surjective _ u
  have e : tor d (gCast _ a) = cm a (tor d 1) := by rw [cm_tor, mul_one]
  rw [e, gal_cm, ← hb, cm_tor, gCast_skew, mul_comm]

theorem exists_betaMod (hd : d ≠ 0) (g : GalAbs ℚ) :
    ∃ b : GLabel d, ∀ u, g • tor d u = tor d (b.val * skew g u) := by
  obtain ⟨b,hb⟩ := lift hd g
  obtain ⟨c,hc⟩ := lift hd (g⁻¹)
  have h : b * skew g c = 1 := tor_injective hd (by
    have e := hc 1
    rw [map_one (skew _), mul_one] at e
    rw [← hb, ← e, smul_inv_smul])
  exact ⟨⟨b,_,h,mul_comm .. |>.trans h⟩,hb⟩

def betaMod (d : ℕ) (g : GalAbs ℚ) : GLabel d :=
  if h : d ≠ 0 then (exists_betaMod h g).choose else 1

theorem gal_tor (hd : d ≠ 0) (g : GalAbs ℚ) (u : Gd d) :
    g • tor d u = tor d ((betaMod d g).val * skew g u) := by
  rw [betaMod, _root_.dite_eq_left hd]
  exact (exists_betaMod hd g).choose_spec u

theorem tor_betaMod (hd : d ≠ 0) (g : GalAbs ℚ) :
    tor d (betaMod d g).val = g • tor d 1 := by simp [gal_tor hd]

theorem betaMod_mul (d : ℕ) (g h : GalAbs ℚ) :
    betaMod d (g * h) = betaMod d g * skewU g (betaMod d h) := by
  rcases eq_or_ne d 0 with rfl|hd
  · simp [betaMod]
  apply Units.ext
  apply tor_injective hd
  rw [tor_betaMod hd, mul_smul, ← tor_betaMod hd, gal_tor hd]
  rfl

@[simp] theorem betaMod_one (d : ℕ) : betaMod d 1 = 1 := by
  simpa using (betaMod_mul d 1 1).symm

@[simp] theorem betaMod_conj (d : ℕ) : betaMod d qbarConj = 1 := by
  rcases eq_or_ne d 0 with rfl|hd
  · simp [betaMod]
  apply Units.ext
  apply tor_injective hd
  simp [tor_betaMod hd, conj_tor]

theorem dropLabel_betaMod {N : ℕ} (h : d ∣ N) (hN : N ≠ 0) (g : GalAbs ℚ) :
    dropLabel h (betaMod N g) = betaMod d g := by
  have hd := ne_zero_of_dvd_ne_zero hN h
  obtain ⟨k,hk⟩ := h
  replace hk := hk.trans (mul_comm ..)
  apply Units.ext
  apply tor_injective hd
  rw [val_dropLabel, ← tor_drop hk hN, tor_betaMod hN, ← smul_comm g,
    tor_drop hk hN, map_one (gMod _), tor_betaMod hd]

open Filter Topology

theorem lc_betaMod (d : ℕ) : IsLocallyConstant (betaMod d) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  rcases eq_or_ne d 0 with rfl|hd
  · simp [betaMod]
  have ht : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa using tendsto_const_nhds (x := g⁻¹) |>.mul (tendsto_id (x := 𝓝 g))
  filter_upwards [ht.eventually (refE.gal_eventually_smul (tor d 1))] with h hh
  apply Units.ext
  apply tor_injective hd
  rw [tor_betaMod hd, tor_betaMod hd]
  simpa [mul_smul] using congrArg (g • ·) hh

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Labels
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model

/-!
# Norm and ramification
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

section
variable {d : ℕ}

theorem zmod_pow_ext (hd : d ≠ 0) {x y : ZMod d}
    (h : ∀ (p : Primes) (n : ℕ) (hn : p.val ^ n ∣ d), n ≠ 0 →
      ZMod.castHom hn (ZMod (p.val ^ n)) x = ZMod.castHom hn (ZMod (p.val ^ n)) y) :
    x = y := by
  have : NeZero d := ⟨hd⟩
  rw [← sub_eq_zero, ← ZMod.natCast_zmod_val (x - y), ZMod.natCast_eq_zero_iff,
    Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p n hp hn
  by_cases h0 : n = 0
  · simp [h0]
  rw [← ZMod.natCast_eq_zero_iff,
    ← map_natCast (ZMod.castHom hn (ZMod (p ^ n))), ZMod.natCast_zmod_val, map_sub, sub_eq_zero]
  exact h ⟨p, hp⟩ n hn h0

variable [Plate] in
theorem dropLabel_ext (hd : d ≠ 0) {x y : GLabel d}
    (h : ∀ (p : Primes) (n : ℕ) (hn : p.val ^ n ∣ d), n ≠ 0 →
      dropLabel hn x = dropLabel hn y) :
    x = y :=
  Units.ext (QuadraticAlgebra.ext (zmod_pow_ext hd fun p n hn h0 =>
    congrArg QuadraticAlgebra.re (congrArg Units.val (h p n hn h0)))
    (zmod_pow_ext hd fun p n hn h0 =>
      congrArg QuadraticAlgebra.im (congrArg Units.val (h p n hn h0))))

end

variable [Palette]

open _root_.Matrix Matrix
variable {g : GalAbs ℚ}

theorem gN_betaMod (d : ℕ) [NeZero d] (hg : g ∈ gSub) :
    gN (betaMod d g) = cycMod ℚ d g := by
  apply Units.ext
  refine zmod_pow_ext (NeZero.ne d) fun p n hn _ => ?_
  rw [← cycMod_cast]
  change (Units.map (ZMod.castHom hn (ZMod _)).toMonoidHom _).val = _
  rw [← gN_dropLabel, dropLabel_betaMod _ (NeZero.ne d), ← redLabel_beta, gN_redLabel,
    gN_beta _ hg]
  exact cyc_toZModPow ..

abbrev Sound (q : Primes) := refE.GoodAt (ratPlace q)

variable {p q : Primes}

theorem inertia_full (hq : Sound q) (hp : p ≠ q) :
    inertiaSpace (refE.ρV p) (ratPlace q).inertia = ⊤ := by
  refine top_unique fun x _ => (mem_inertiaSpace ..).mpr fun g hg => ?_
  have h : refE.ρV p g = 1 := refE.unram_ρV _ hq p hp hg
  rw [h]; rfl

theorem degree_two (hq : Sound q) : refE.degree q = 2 := by
  obtain ⟨p, hp⟩ := exists_ne q
  rw [refE.degree_eq_finrank hp, inertia_full hq hp, finrank_top, refE.finrank_Vp_eq_two]

theorem beta_inertia (hq : Sound q) (hp : p ≠ q) (hg : g ∈ (ratPlace q).inertia) :
    beta p g = 1 := by
  have t : refE.ρT p g = 1 := refE.unram_ρT _ hq p hp hg
  have e (v : refE.cofShape → ℤ_[p]) : refE.cof.act p g *ᵥ v = v :=
    (refE.tateCofEquiv p).injective (by rw [GS.tateCofEquiv_act, t]; rfl)
  apply Units.ext
  simpa [e] using (alpha_act p g ((alpha ℤ_[p]).symm 1)).symm

theorem betaMod_inertia (hq : Sound q) {d : ℕ} (hd : ¬ q.val ∣ d)
    (hg : g ∈ (ratPlace q).inertia) :
    betaMod d g = 1 := by
  have ne : d ≠ 0 := by rintro rfl; exact hd (dvd_zero _)
  refine dropLabel_ext ne fun p n hn nn => ?_
  have hp : p ≠ q := by rintro rfl; exact hd ((dvd_pow_self _ nn).trans hn)
  rw [dropLabel_betaMod _ ne, ← redLabel_beta, beta_inertia hq hp hg, map_one, map_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

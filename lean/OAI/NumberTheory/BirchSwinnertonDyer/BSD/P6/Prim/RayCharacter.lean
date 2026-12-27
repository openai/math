module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Places

/-!
# Gaussian-side key character
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Palette]

variable (p : ℕ)

def key : GalAbs gField →* GLabel p where
  toFun g := betaMod p (gaussGal g)
  map_one' := by simp
  map_mul' g h := by rw [map_mul, betaMod_mul, skewU_pos (gaussGal_mem _)]

theorem key_apply (g) : key p g = betaMod p (gaussGal g) := rfl

theorem lc_key : IsLocallyConstant (key p) :=
  (lc_betaMod _).comp_continuous gaussGal.continuous

variable {p}
variable {w : FPlace gField}

theorem key_unram (hw : Sound w.p) (hd : ¬ w.p.val ∣ p) {g} (hg : g ∈ w.inertia) :
    key p g = 1 := by
  obtain ⟨σ, s⟩ := exists_shadow w.p w rfl
  apply (skewU σ).injective
  rw [key_apply, ← betaMod_conjugate _ _ (gaussGal_mem _), map_one]
  exact betaMod_inertia hw hd ((s.inertia _).mpr hg)

variable {q : Primes}

private theorem key_shadow (hq : Sound q) (hp : ¬ q.val ∣ p) {σ} (s : Shadow q w σ) :
    skewU σ (key p w.arithFrob) =
      betaMod p ((ratPlace q).arithFrob ^ w.inertiaDeg ℚ) := by
  rw [key_apply, ← betaMod_conjugate _ _ (gaussGal_mem _)]
  have h := betaMod_mul p (σ * gaussGal w.arithFrob * σ⁻¹ *
    ((ratPlace q).arithFrob ^ w.inertiaDeg ℚ)⁻¹) ((ratPlace q).arithFrob ^ w.inertiaDeg ℚ)
  rw [inv_mul_cancel_right, betaMod_inertia hq hp s.frob,
    skewU_pos (inertia_mem hq s.frob), one_mul] at h
  exact h

theorem key_split (hq : Sound q) (hs : ¬ IsInert q) (hp : ¬ q.val ∣ p) :
    key p (sheet q 1).arithFrob = betaMod p (ratPlace q).arithFrob ∧
    key p (sheet q qbarConj).arithFrob = star (betaMod p (ratPlace q).arithFrob) := by
  have e (τ : GalAbs ℚ) := exists_shadow q (sheet q τ) (p_sheet ..)
  constructor
  · obtain ⟨σ, s⟩ := e 1
    have h := key_shadow hq hp s
    have g : σ ∈ gSub := by
      rw [← gChar_eq_one, s.char_split q hq hs rfl, map_one]
    rwa [skewU_pos g, degree_split q hq hs _ (p_sheet ..), pow_one] at h
  obtain ⟨σ, s⟩ := e qbarConj
  have h := key_shadow hq hp s
  have g : σ ∉ gSub := by
    rw [← gChar_eq_one, s.char_split q hq hs rfl, gChar_qbarConj]
    decide
  rw [skewU_neg g, degree_split q hq hs _ (p_sheet ..), pow_one] at h
  rw [← h, star_star]

theorem key_inert (hs : IsInert q) (hp : ¬ q.val ∣ p) (hw : w.p = q) :
    (key p w.arithFrob).val = -q.val := by
  obtain ⟨σ, s⟩ := exists_shadow q w hw
  have h := key_shadow hs.sound hp s
  rw [(degree_inert q hs w hw).1] at h
  apply (skew σ).injective
  rw [← val_skewU, h]
  rw [show (betaMod p ((ratPlace q).arithFrob^2)).val = gCast _ (-q.val) from hs.chip hp]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

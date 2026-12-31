module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Light
public import OAI.NumberTheory.Langlands.Tilt.GaloisTilt

/-!
# Helpers for relative Frobenius
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

/-- Frobenius exponents for transporting an integer lag `i`.
There is no need to extract Frobenius roots in a finite representation. -/
def ex (p : ℕ) (i : ℤ) : ℕ := p ^ (-i).toNat
def ey (p : ℕ) (i : ℤ) : ℕ := p ^ i.toNat

variable {p : ℕ} [Fact p.Prime]

lemma ex_pos (i : ℤ) : 0 < ex p i := pow_pos (Fact.out : p.Prime).pos _
lemma ey_pos (i : ℤ) : 0 < ey p i := pow_pos (Fact.out : p.Prime).pos _

lemma ex_le (i : ℤ) : ex p i ≤ p ^ i.natAbs :=
  Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)

lemma ey_le (i : ℤ) : ey p i ≤ p ^ i.natAbs :=
  Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)

lemma ey_eq (i : ℤ) :
    (ey p i : ℝ) = ex p i * (p : ℝ)^i := by
  rw [ey, ex, Nat.cast_pow, Nat.cast_pow, ← zpow_natCast, ← zpow_natCast,
    ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
  congr 1
  omega

/-- Galois action on the tilt unit ball. -/
def castBy (g : Gp p) : TiltO p →+* TiltO p :=
  RingHom.codRestrict ((Tilt.galois g).comp (unitBall _).subtype) _ fun a =>
    show ‖g • a.val‖ ≤ 1 by rw [Tilt.norm_smul_galois]; exact a.property

@[simp] lemma castBy_val (g : Gp p) (c : TiltO p) :
    (castBy g c).val = g • c.val := rfl

lemma norm_castBy (g : Gp p) (c : TiltO p) :
    ‖castBy g c‖ = ‖c‖ := Tilt.norm_smul_galois ..

lemma tv_castBy (g : Gp p) (c : TiltO p) :
    tv (castBy g c) = tv c := by rw [tv, norm_castBy]; rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

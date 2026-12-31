module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Pair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Duet

/-!
# The scalar ring on a contact

Two Light actions modulo p. In it we keep the two tilt actions and the
projectors to pairs of sectors. Masks (idempotents) in this ring can be
evaluated functorially on various contacts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

variable {p : ℕ} [Fact p.Prime]

abbrev DuoLight (p : ℕ) [Fact p.Prime] := Duet p (Light p)

namespace DuoLight

def beamX : Light p →+* DuoLight p := Duet.x
def beamY : Light p →+* DuoLight p := Duet.y

def X : TiltO p →+* DuoLight p :=
  (Light.viaRed beamX Duet.p_zero).comp Steps.constant
def Y : TiltO p →+* DuoLight p :=
  (Light.viaRed beamY Duet.p_zero).comp Steps.constant

lemma X_eq (b : TiltO p) : X b = beamX (Light.teich b) := by
  rw [X, RingHom.comp_apply, ← Light.red_teich, Light.viaRed_red]

lemma Y_eq (b : TiltO p) : Y b = beamY (Light.teich b) := by
  rw [Y, RingHom.comp_apply, ← Light.red_teich, Light.viaRed_red]

/-- Phase projector. -/
def pane (U V : Sector p) : DuoLight p :=
  beamX U.ind * beamY V.ind

lemma pane_mul (U V U' V' : Sector p) :
    pane U V * pane U' V' = pane (U ⊓ U') (V ⊓ V') := by
  simp only [pane, Sector.ind_inf, map_mul]
  exact mul_mul_mul_comm ..

lemma pane_mono {U V U' V' : Sector p} (h : U' ≤ U) (h' : V' ≤ V) :
    pane U V * pane U' V' = pane U' V' := by
  rw [pane_mul, inf_eq_right.mpr h, inf_eq_right.mpr h']

lemma pane_idem (U V : Sector p) :
    pane U V * pane U V = pane U V := pane_mono le_rfl le_rfl

lemma pane_x (U V : Sector p) :
    beamX U.ind * pane U V = pane U V := by
  rw [pane, ← mul_assoc, ← map_mul, Sector.ind_mul_self]

lemma pane_y (U V : Sector p) :
    beamY V.ind * pane U V = pane U V := by
  rw [pane, mul_left_comm, ← map_mul, Sector.ind_mul_self]

/-- Discrepancy for a lag and a local Galois match. -/
def diff (g : Gp p) (i : ℤ) (c : TiltO p) : DuoLight p :=
  X (castBy g c) ^ ex p i - Y c ^ ey p i

lemma diff_pow (g : Gp p) (i : ℤ) (c : TiltO p) (n : ℕ) :
    diff g i c ^ p ^ n = X (castBy g c) ^ (p ^ n * ex p i) - Y c ^ (p ^ n * ey p i) := by
  cases subsingleton_or_nontrivial (DuoLight p)
  · exact Subsingleton.elim _ _
  have : CharP (DuoLight p) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr Duet.p_zero
  rw [diff, sub_pow_char_pow, pow_mul', pow_mul']

lemma diff_fixed (g : Gp p) (i : ℤ) {c : TiltO p} {f : ℕ} (hc : c ^ p ^ f = c) :
    diff g i c ^ p ^ f = diff g i c := by
  rw [diff_pow, pow_mul, pow_mul, ← map_pow X _ (p^f), ← map_pow (castBy g), hc]
  rw [← map_pow Y _ (p^f), hc, diff]

end DuoLight

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

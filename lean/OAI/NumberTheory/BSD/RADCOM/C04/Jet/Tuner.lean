module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Page
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Sim
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Digits
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.FA.Labels
import OAI.NumberTheory.BSD.RADCOM.EC.Local.GalCongr

/-!
# Tuner generators and the vertical convention
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Find OAI.NumberTheory.HeckeWeil.AR

variable {T : First} {E : Curve} {g : ℕ}

def colorsOf (T : First) (c : Color E) : Set T.Color :=
  NF.liftGal ⁻¹' c.colors

def slopes (R : ℝ) (s : Sim E g) (i : Fin g) : ℝ :=
  s.c i * s.box.h / R

/-- Request for vertical labels. -/
def vertical (R : ℝ) (B : Box) {k : ℕ} (σ : Gal((E.packetField k)/ℚ))
    (P : Fin g → E.Point KB) (b : Fin g → ℝ) : Sim E g where
  box := B
  color := .single k σ
  P i := E.gal (NF.liftGal σ) (P i)
  c i := b i * R / B.h

namespace Page

variable (p : Page T E (Fin g))

/-- Tuner for search at constant span R. -/
def tuner (W R : ℝ) : Tuner E g (p.X W) where
  sim s := dil s.box.h⁻¹ (p.simplex W s.box (colorsOf T s.color) (horiz T s.P) (slopes R s))
  digit q := T.digit p.dim q W

lemma tuner_digit (W R q) : (p.tuner W R).digit q = T.digit p.dim q W := rfl

variable {W R : ℝ}

lemma tuner_sim_cap (s : Sim E g) : InCap 0 1 ((p.tuner W R).sim s) := by
  have h := (p.simplex_cap W s.box (colorsOf T s.color) (horiz T s.P) (slopes R s)).dil
    (inv_nonneg.mpr s.box.h_nonneg)
  rw [mul_zero] at h
  exact ⟨h.1, h.2.trans (anchor_mono (by
    by_cases hh : s.box.h = 0
    · simp [hh]
    · exact le_of_eq (inv_mul_cancel₀ hh)))⟩

lemma dil_tuner_sim (s : Sim E g) (hs : 0 < s.box.h) :
    dil s.box.h ((p.tuner W R).sim s) =
      p.simplex W s.box (colorsOf T s.color) (horiz T s.P) (slopes R s) := by
  dsimp only [tuner]
  rw [← dil_mul hs.le (inv_nonneg.mpr hs.le), mul_inv_cancel₀ hs.ne', dil_one]

lemma vertical_fixed (hR : 0 < R) {B : Box} (hh : 0 < B.h) (hw : B.mass ≤ W)
    {k : ℕ} (σ : Gal((E.packetField k)/ℚ)) {P : Fin g → E.Point KB}
    (hP : ∀ i, P i ∈ E.rational (E.packetField k)) {b : Fin g → ℝ} (hb : 0 ≤ b) :
    (vertical R B σ P b).Fixed W :=
  { valid := {
      pos := hh
      mass := hw
      depth := le_rfl
      rational := fun i => E.gal_rational_normal _ (hP i)
      coeff := fun i => div_nonneg (mul_nonneg (hb i) hR.le) hh.le }
    single := by simp [vertical] }

/-- A vertical simplex on a fixed color agrees with a dilated horizontal one.
Note: no field inclusion needed here since `colorsOver` uses specified lifts. -/
lemma simplex_vertical (hR : 0 < R) {B : Box} (hh : 0 < B.h)
    {k : ℕ} (σ : Gal((E.packetField k)/ℚ)) {P : Fin g → E.Point KB}
    (hP : ∀ i, P i ∈ E.rational (E.packetField k)) (b : Fin g → ℝ) :
    p.simplex W B (colorsOver T σ) (fun _ => P) b =
      dil B.h ((p.tuner W R).sim (vertical R B σ P b)) := by
  let s := vertical R B σ P b
  have hb : slopes R s = b := by
    ext
    dsimp [slopes, s, vertical]
    rw [div_mul_cancel₀ _ hh.ne', mul_div_cancel_right₀ _ hR.ne']
  change _ = dil s.box.h ((p.tuner W R).sim s)
  rw [p.dil_tuner_sim s hh, hb]
  refine (p.simplex_congr_color W B (P := horiz T s.P) ?_ b).symm
  intro τ hτ
  rw [horiz_colorsOver (P := s.P) (fun i => E.gal_rational_normal _ (hP i)) hτ]
  exact funext fun i => E.gal_inv_gal _ _

end Page

end OAI.NumberTheory.BSD.RADCOM.Jet

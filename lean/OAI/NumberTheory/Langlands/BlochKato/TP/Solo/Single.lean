module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Fanfare.Festal.Procession
public import OAI.NumberTheory.Langlands.BlochKato.TP.Fanfare.DuetAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Setup
public import OAI.NumberTheory.Langlands.NormalizationAPI
public import OAI.NumberTheory.Langlands.FRep.Chi

/-!
# Single-mode instrumentation for the solo route

One common mode mapped in parallel into the compact coefficient.
`Single` records credentials and ties to the original simple arithmetic
input, for the P9 endpoint route; see also the lower-level setup station.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Capstone Crown Fanfare

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K]
    {p : ℕ} [Fact p.Prime]
    {D J d : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]

/-- One mode; n-fold incidence to cargo. -/
structure Word (_c : Cargo K p D J d) (n : ℕ) where
  R : Rotor K p (D × Fin 2)
  C : Choir K d (D × Fin 2)
  order : ℕ
  ins : Fin n → Matrix (D × J) (D × Fin 2) ℝ
  test : Fin n → Matrix (D × Fin 2) (D × J) ℝ

variable {n : ℕ} {c : Cargo K p D J d}

/-- Package for simultaneous use in the multi-mode apparatus. -/
abbrev Word.mode (w : Word c n) (i : Fin n) : Mode c (D × Fin 2) :=
  ⟨w.R, w.C, w.order, w.ins i, w.test i⟩

variable [GalCompact K] [Stabilizers K] [Fintype d] [PeriodRings] [LocalWDData]
    (H : HilbRep (TimeGroup K)) (ι : QpBar p ≃+* ℂ) (V : FRep (QpBar p) (AbsGal ℚ))
    (U : K → Matrix D D ℂ) (w : Word c n) (t : Toy 2) (u : Toy p) (r : ℕ)

structure Single : Prop where
  festal : Festal H w.mode t u r
  setup : Setup ι V U w.R.U c.R.U c.R.P w.ins w.test
  duet : Duet (modeI D) c.χ w.R.U (2 * w.order)
  bright : Bright H U w.order
  realifies : w.R = realify p U
  analytic : V.ordL ι ∅ = w.order
  height : altitude (pRep festal.legal.sound.globalRep) = (2 * n) * V.hSelmer ∅
  split : r = (2 * n) * V.dPlus

variable {H ι V U w t u r}

namespace Single

variable (h : Single H ι V U w t u r)

include h

theorem mode_time (z : TimeGroup K) :
    w.R.X z = Real.exp (1/2 * z.1.toAdd) • w.R.U z.2 := by
  rw [h.realifies, realify_U]
  rfl

theorem pack_time (z : TimeGroup K) :
    c.R.X z = Real.exp (1/2 * z.1.toAdd) • c.R.U z.2 := by
  rw [h.festal.legal.sound.X_time, h.festal.legal.rate]

theorem ins_X (i : Fin n) (z : TimeGroup K) :
    c.R.X z * w.ins i = w.ins i * w.R.X z :=
  (h.festal.solos.good i).intertwine z

theorem test_X (i : Fin n) (z : TimeGroup K) :
    w.R.X z * w.test i = w.test i * c.R.X z := by
  rw [h.mode_time, h.pack_time, Matrix.smul_mul, Matrix.mul_smul, h.setup.test_eq]

theorem modeI_X (z : TimeGroup K) :
    w.R.X z * modeI D = modeI D * w.R.X z := by
  rw [h.mode_time, h.realifies, realify_U, Matrix.smul_mul, Matrix.mul_smul, commute_modeI]

/-- Remove the coefficient amplification factors at saturation of the total-mode bound. -/
theorem earned (sat : (∑ i, 4 * (w.mode i).order) =
    2 * altitude (pRep h.festal.legal.sound.globalRep)) :
    w.order = V.hSelmer ∅ := by
  have hn := h.setup.positive
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 * n by positivity)
  rw [h.height] at sat
  change (∑ _ : Fin n, 4 * w.order) = _ at sat
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at sat
  calc
    _ = n * (4 * w.order) := by ring
    _ = _ := by rw [sat]; ring

end Single
end OAI.NumberTheory.Langlands.BlochKato.TP.Solo

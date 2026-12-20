module
public import OAI.NumberTheory.BSD.RADCOM.C14.Reel.Language
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Reel
open Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory

structure Test where
  a : ℝ
  cost : ℝ
  plus : Bool

variable {C : Sheet}

namespace Test
variable (τ : Test)

/-- Width of the test. -/
def width (m : ℝ) := if τ.plus then τ.cost+m else τ.cost

/-- Corresponding language. -/
def target (H J : ℝ → C.Cut) := if τ.plus then H ⊔ J else H

/-- Test valid in tape of width w. -/
structure Valid (m w : ℝ) : Prop where
  start : 0 ≤ τ.a
  cost : 0 ≤ τ.cost
  stop : τ.a + τ.width m ≤ w

theorem Valid.width {τ : Test} {m w} (h : τ.Valid m w) (hm : 0 ≤ m) :
    0 ≤ τ.width m := by
  unfold Test.width
  split
  · exact add_nonneg h.cost hm
  · exact h.cost

end Test

section
variable (R : Reel C) (H J : ℝ → C.Cut) (m w : ℝ)

def pass (τ : Test) : C.Cut :=
  (R.read w τ.a (τ.width m)).comap (τ.target H J (τ.width m))

def keep (s : Set Test) : C.Cut :=
  meets (R.full w) (fun τ : s => R.pass H J m w τ)

/-- Survival at threshold t under tests s. -/
def alive (s : Set Test) (t : ℝ) : C.Cut :=
  R.keep H J m w {τ ∈ s | τ.cost < t}

end

variable (R : Reel C) [C.Length]

/-- Hypothesis of a finite survival lower bound. -/
def Survival (H J : ℝ → C.Cut) (m cap mean : ℝ) : Prop :=
  ∀ w, cap ≤ w → ∀ s : Finset Test, (∀ τ ∈ s, τ.Valid m w) →
    R.ρ * w * mean ≤ ∫ t in (0:ℝ)..cap, len (R.alive H J m w s t)

/-- The extra language used to generate plus, of mass m. -/
structure Extra (J : ℝ → C.Cut) (m : ℝ) : Prop extends R.Tree J where
  nonneg : 0 ≤ m
  full : J m = R.full m
  len_eq {w} : m ≤ w → len (J w) = R.ρ * m

/-- Rate in the exact language formula. -/
def rate (H : ℝ → C.Cut) (t : ℝ) : ℝ :=
  (len (R.lang H t (t+1)) - len (H t)) / R.ρ

/-- Consequences of equality, not mentioning horizon or mean. -/
structure Sharp (H J : ℝ → C.Cut) (m : ℝ) : Prop where
  anti : AntitoneOn (R.rate H) (Set.Ici 0)
  zero : R.rate H 0 = 1
  nonneg {t} : 0 ≤ t → 0 ≤ R.rate H t
  integral {t} : 0 ≤ t → len (H t) = R.ρ * ∫ u in (0:ℝ)..t, R.rate H u
  bound {w} : m ≤ w → w * len (J w ⊓ H w) ≤ m * len (H w)
  lang_inf {t w} : 0 ≤ t → t+m ≤ w →
    len (J w ⊓ R.lang H t w) = R.ρ * m * R.rate H t
  last {d t w} : 0 ≤ d → d ≤ t → t+m ≤ w-d →
    R.last d w (H w ⊔ J w) ≤ R.last d t (H t)

/-- Entropy equality from finite survival bounds. -/
class Entropy : Prop where
  main {C : Sheet} [C.Length] [C.Complete]
    {R : Reel C} (hR : R.Calibrated)
    {H J : ℝ → C.Cut} {cap m mean : ℝ}
    (hH : R.Tree H) (hc : 0 < cap) (hs : R.Stops H cap)
    (hJ : R.Extra J m) (surv : R.Survival H J m cap mean) :
    R.ρ * mean ≤ len (H cap) ∧
      (len (H cap) = R.ρ * mean → R.Sharp H J m)

section Keep
variable [C.Complete] (H J : ℝ → C.Cut) (m w : ℝ)

@[wt] theorem keep_bound (s) : R.keep H J m w s ≤ R.full w :=
  meets_le_self ..

variable {R H J m w} {U : C.Cut} {s : Set Test}

theorem le_keep_iff :
    U ≤ R.keep H J m w s ↔ U ≤ R.full w ∧ ∀ τ ∈ s, U ≤ R.pass H J m w τ := by
  simp only [keep, le_meets_iff, Subtype.forall]

theorem le_alive_iff {t : ℝ} :
    U ≤ R.alive H J m w s t ↔ U ≤ R.full w ∧
      ∀ τ ∈ s, τ.cost < t → U ≤ R.pass H J m w τ := by
  simp only [alive, le_keep_iff, Set.mem_ofPred, and_imp]

variable (R H J m w)

theorem keep_pass {τ} (h : τ ∈ s) :
    R.keep H J m w s ≤ R.pass H J m w τ := (le_keep_iff.mp le_rfl).2 τ h

theorem keep_anti : Antitone (R.keep H J m w) :=
  fun _ _ h => le_keep_iff.mpr ⟨R.keep_bound .., fun _ hτ => R.keep_pass _ _ _ _ (h hτ)⟩

@[wt] theorem alive_bound (s t) : R.alive H J m w s t ≤ R.full w :=
  R.keep_bound ..

theorem alive_anti (s) : Antitone (R.alive H J m w s) :=
  fun _ _ h => R.keep_anti H J m w (fun _ hτ => ⟨hτ.1,hτ.2.trans_le h⟩)

theorem len_alive_anti (s) : Antitone (fun t => len (R.alive H J m w s t)) :=
  fun _ _ h => len_mono (R.alive_anti H J m w s h)

theorem alive_mono_set {s₁ s₂ : Set Test} (h : s₁ ⊆ s₂) (t : ℝ) :
    R.alive H J m w s₂ t ≤ R.alive H J m w s₁ t :=
  R.keep_anti H J m w (fun _ hτ => ⟨h hτ.1,hτ.2⟩)

end Keep
end OAI.NumberTheory.BSD.RADCOM.C14.Reel

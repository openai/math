module

public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.BiAF

/-!
# Slope bounds for graded and Fock usage

Weak interface storing only consequences needed of old prices.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock

variable (C : Ac.{0})

/-- Numerical structure: degree, mass, lower/upper slope bounds. -/
structure Belt where
  deg : C → ℝ
  mass : C → ℝ
  /-- Lower bound on slopes. -/
  hi : ℝ → C → Prop
  /-- Upper bound on slopes. -/
  lo : ℝ → C → Prop

variable {C}

/-- Additivity of real values on objects. -/
def Adds [Abel C] (d : C → ℝ) : Prop :=
  ∀ ⦃X Y Z : C⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄,
    ShortExactA f g → d Y = d X + d Z

namespace Belt

structure Valid [Abel C] (B : Belt C) (r : Length C ℝ) : Prop where
  adds : Adds B.deg
  mass_iso {X Y} (e : IsoA X Y) : B.mass X = B.mass Y
  rank_le (X) : r X ≤ B.mass X
  deg_le (X) : |B.deg X| ≤ B.mass X
  hi_mono {s t X} : B.hi t X → s ≤ t → B.hi s X
  lo_mono {s t X} : B.lo s X → s ≤ t → B.lo t X
  hi_epi {t X Y} {f : Mor X Y} : f.Epic → B.hi t X → B.hi t Y
  lo_monoMap {t X Y} {f : Mor X Y} : f.Monic → B.lo t Y → B.lo t X
  hi_deg {t X} : B.hi t X → t * r X ≤ B.deg X
  lo_deg {t X} : B.lo t X → B.deg X ≤ t * r X
  hi_mass {X} : B.hi 0 X → B.mass X ≤ r X + B.deg X
  lo_mass {X} : B.lo 0 X → B.mass X ≤ r X - B.deg X
  mass_zero : B.mass 0 = 0
  hi_zero (t) : B.hi t 0
  lo_zero (t) : B.lo t 0
  mass_bip (X Y) : B.mass (C.plus X Y) = B.mass X + B.mass Y
  hi_bip {t X Y} : B.hi t X → B.hi t Y → B.hi t (C.plus X Y)
  lo_bip {t X Y} : B.lo t X → B.lo t Y → B.lo t (C.plus X Y)
  cut (t) (X) : ∃ (H L : C) (f : Mor H X) (g : Mor X L),
    ShortExactA f g ∧ B.hi t H ∧ B.lo t L ∧ B.mass X = B.mass H + B.mass L

structure Tame [Abel C] (B : Belt C) : Prop where
  ker {X Y} (f : Mor X Y) : B.mass f.ker.obj ≤ B.mass X + B.mass Y
  coker {X Y} (f : Mor X Y) : B.mass f.range.quot ≤ B.mass X + B.mass Y

variable {D : Ac.{0}}

/-- Compatibility under scaling by a factor (usually rank of multiplying
object). -/
structure Scales (B : Belt C) (B' : Belt D) (F : AF C D) (k : ℝ) : Prop where
  deg (X) : B'.deg (F X) = k * B.deg X
  mass_le (X) : B'.mass (F X) ≤ k * B.mass X
  hi {t X} : B.hi t X → B'.hi t (F X)
  lo {t X} : B.lo t X → B'.lo t (F X)

end Belt

end OAI.NumberTheory.Langlands.Fock

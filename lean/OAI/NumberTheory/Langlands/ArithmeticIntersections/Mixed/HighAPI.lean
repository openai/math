module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Root
public import OAI.NumberTheory.Langlands.BLine.Harm
public import OAI.ArithmeticGeometry.Langlands.TeichCp

/-!
# High chamber comparison principle

For a motion request: comparison bounds on the target domain from
finite samples at actual points, uniformly over functions with the
indicated subharmonicity. `HighAPI` below (proof separate).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open BLine

variable {p : ℕ} [Fact p.Prime] {F : GField}

namespace Request

open ArithmeticGeometry.Langlands

variable (r : Request F) (ι : F →+* Cp p)

/-- Conditions for comparison. `c` can be the request's rate, or smaller. -/
structure Comparing (c : ℝ) (δ : ℚ) (h : ℝ) (f : AinfC p → ℝ → ℝ) : Prop where
  bounded {y} : Thick δ y → ∃ C : ℝ, ∀ t ∈ Set.Icc 0 h, |f y t| ≤ C
  cont_zero {y} : Thick δ y → ContinuousWithinAt (f y) (Set.Icc 0 h) 0
  close {y y'} {d : ℚ} {t} : Thick δ y → Thick δ y' → 0 < d → r.Close ι y y' d →
    t ∈ Set.Icc 0 h → t < c * d → f y t = f y' t
  fixed {y} (hy : Thick δ y) (x : BLine (Tilt p (Cp p))) (H) (harm : HarmAt x H)
    (hh : extend H x ∈ Set.Ioo 0 h) : WPSHAt x (fun z ↦ f y (H z))
  moving (x : BLine (Tilt p (Cp p))) (hx : x 0 < pRad p δ)
    (H) (harm : HarmAt x H) (hh : extend H x ∈ Set.Ioo 0 h) :
    WPSHAt x (fun z ↦ f (cpTeich z) (H z))

structure Sample (p : ℕ) [Fact p.Prime] (F : GField) where
  k : ℤ
  color : F.G
  y : AinfC p
  t : ℝ

structure High (c : ℝ) (δ : ℚ) (h : ℝ) where
  δ' : ℚ
  h' : ℝ
  K : ℝ
  samples : Finset (Sample p F)
  pos : 0 < δ'
  thinner : δ' < δ
  higher : h < h'
  K_pos : 0 < K
  thick {s} : s ∈ samples → Thick δ' s.y
  mem {s} : s ∈ samples → s.t ∈ Set.Icc 0 h'
  hits {s} : s ∈ samples → ∀ d, r.Hits ι s.k s.color s.y d
  upper {f C} : r.Comparing ι c δ' h' f →
    (∀ s ∈ samples, f s.y s.t ≤ C) →
    ∀ {y}, Thick δ y → ∀ t ∈ Set.Icc 0 h, f y t ≤ C
  lower {f C} : r.Comparing ι c δ' h' f →
    (∀ s ∈ samples, |f s.y s.t| ≤ C) →
    ∀ {y}, Thick δ y → ∀ t ∈ Set.Icc 0 h, -(K*C) ≤ f y t

end Request

class HighAPI : Prop where
  high {p : ℕ} [Fact p.Prime] {F : GField} (r : Request F)
    {ι : F →+* Cp p} (hl : r.Local ι)
    {c : ℝ} {δ : ℚ} {h : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hh : 0 < h) :
    Nonempty (r.High ι c δ h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

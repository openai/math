module

public import OAI.NumberTheory.Langlands.BLine.Harm

/-!
# Punctured disk comparison with high ceilings

Coordinates in depth units fixed by `Scale`. `Potential K s L d` is a
potential carried at depth d and capped at L. Example: finite average of
depths to poles at d, capped (after averaging).

`WidthTest` is the type of test to which we apply the comparison principle.
The principle says: given an inner depth threshold D, a rate c, and a
target maximum width T, sample sufficiently many distinct depths d≥D.
Choose L large. If, for each sample depth, the test is ≤0 on positive
widths ≤ c times that capped potential, then it's ≤0 on all depths ≥D and
all positive widths ≤T. The test only needs subharmonicity on a slightly
larger disk, widths < c*L.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BLine

structure Scale where
  c : ℝ
  pos : 0 < c

namespace Scale

variable (s : Scale) {K : Type*} [NontriviallyNormedField K]

def dep (r : ℝ) : ℝ := s.c * (-Real.log r)
def rad (d : ℝ) : ℝ := Real.exp (-d/s.c)

def v (x : BLine K) : ℝ := s.dep (x 0)

def band (d : ℝ) : Set (BLine K) := {x | 0 < x 0 ∧ d < s.v x}

end Scale

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]

structure Potential (s : Scale) (L d : ℝ) where
  u : BLine K → ℝ
  cont : ∀ x ∈ s.band 0, ContinuousAt u x
  le : ∀ x ∈ s.band 0, u x ≤ L
  ge : ∀ x ∈ s.band 0, min (s.v x) d ≤ u x
  off : ∀ x ∈ s.band 0, s.v x ≠ d → u x = min (s.v x) d
  harm : ∀ x ∈ s.band 0, u x < L → HarmAt x (fun z => u (pt z))

variable {K}

/-- Like WidthTest, but only asks for the box comparison inequality
at a fixed point and width, and allows an error budget there. -/
structure WidthBudget (U : Set (BLine K)) (T : ℝ) (f : K → ℝ → ℝ)
    (z : K) (t E : ℝ) : Prop where
  nonneg : 0 ≤ E
  upper : ∃ M, ∀ y, pt y ∈ U → ∀ a ∈ Set.Ioo 0 T, f y a ≤ M
  box (B : Box K) : pt z ∈ B.set → B.set ⊆ U →
    ∀ w, HarmOn B.set w → (∀ x ∈ B.set, extend w x ∈ Set.Ioo 0 T) →
      w z = t →
      ∀ h, HarmOn B.set h →
        (∀ x ∈ B.bd, ∀ᶠ y in x.cn, f y (w y) ≤ h y) →
        f z t ≤ E + h z

structure WidthTest (U : Set (BLine K)) (T : ℝ) (f : K → ℝ → ℝ) : Prop where
  upper : ∃ M, ∀ z, pt z ∈ U → ∀ t ∈ Set.Ioo 0 T, f z t ≤ M
  wpsh : ∀ x ∈ U, ∀ w, HarmAt x w → extend w x ∈ Set.Ioo 0 T →
    WPSHAt x (fun z => f z (w z))

namespace Scale

/-- Conditions on a finite list that suffice for high sampling. -/
structure Room (b D c T L : ℝ) {ι : Type*} [Fintype ι] (d : ι → ℝ) : Prop where
  outer : 0 < b
  inner : b < D
  rate : 0 < c
  target : 0 < T
  distinct : Function.Injective d
  deep : ∀ i, D ≤ d i
  many : T ≤ c/4 * (Fintype.card ι * (D-b))
  cap : ∑ i, d i < L

/-- The high sampling principle, for these parameters. -/
def Samples (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    (s : Scale) (b D c T L : ℝ) {ι : Type*} (d : ι → ℝ) : Prop :=
  ∀ (U : ∀ i, Potential K s L (d i))
    (f : K → ℝ → ℝ), WidthTest (s.band b) (c*L) f →
    (∀ i z, pt z ∈ s.band b → ∀ t ∈ Set.Ioo 0 (c*(U i).u (pt z)), f z t ≤ 0) →
    ∀ z : K, z ≠ 0 → D ≤ s.v (pt z) → ∀ t ∈ Set.Ioc 0 T, f z t ≤ 0

end Scale
end OAI.NumberTheory.Langlands.BLine

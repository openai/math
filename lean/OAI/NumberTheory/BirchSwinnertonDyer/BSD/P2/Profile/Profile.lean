module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileDefs
public import Mathlib.Topology.Semicontinuity.Basic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2.Profile

/-- Nonnegative compactly supported profiles. -/
structure Basic (p : Profile) : Prop where
  nonneg : 0 ≤ p
  compact : p.Compact

/-- Nonnegative compactly supported lower semicontinuous profiles. -/
structure Lsc (p : Profile) : Prop extends Basic p where
  lsc : LowerSemicontinuous p

def StrictlyInside (p q : Profile) : Prop :=
  ∃ δ > 0, ∀ᶠ u : TimeAxis in 𝓝 1, ∀ z, 0 < p z → p z + δ ≤ q (z * u)

/-- Small height and radius about `z` (colour matched at `F`). -/
structure Within (p : Profile) (F : Level) (z : TimeAxis) (δ : ℝ) : Prop where
  height (x) : p x ≤ δ
  radius (x) : p x ≠ 0 → |x.t - z.t| ≤ δ
  colour (x) : p x ≠ 0 → F.res x.g = F.res z.g

/-- Rectangle test in `p` (second height units). -/
def TestPair (p f g : Profile) : Prop :=
  ∀ x y : TimeAxis, 0 < f x → 0 < g y →
    x.R * f x + y.R * g y ≤ y.R * p (y * x⁻¹)

/-- Strict rectangle test. -/
def StrictPair (p f g : Profile) : Prop :=
  ∀ x y : TimeAxis, 0 < f x → 0 < g y →
    x.R * f x + y.R * g y < y.R * p (y * x⁻¹)

/-- Constant positive thickness on a compact set (may be empty). -/
structure IsPacket (p : Profile) : Prop where
  height : ∃ h > 0, ∀ z, p z ≠ 0 → p z = h
  compact : IsCompact {z | p z ≠ 0}

variable {p q f g : Profile}

lemma StrictPair.testPair (h : StrictPair p f g) : TestPair p f g :=
  fun x y hx hy => (h x y hx hy).le

lemma StrictlyInside.le (h : p.StrictlyInside q) (hq : 0 ≤ q) : p ≤ q := by
  obtain ⟨δ, hδ, he⟩ := h
  intro z
  by_cases hz : 0 < p z
  · exact (le_add_of_nonneg_right hδ.le).trans (by
      simpa using he.self_of_nhds z hz)
  · exact (not_lt.mp hz).trans (hq z)

lemma IsPacket.basic (h : IsPacket p) : Basic p where
  nonneg z := by
    obtain ⟨_, ht, he⟩ := h.height
    by_cases hz : p z = 0
    · exact hz.symm.le
    · exact ht.le.trans (he z hz).ge
  compact := by
    obtain ⟨b, hb⟩ := h.compact.bddAbove_image TimeType.continuous_t.abs.continuousOn
    exact ⟨b, fun z hz => hb (Set.mem_image_of_mem _ hz)⟩

variable {F : Level} {z : TimeAxis} {δ : ℝ}

lemma Within.basic (h : p.Within F z δ) (hp : 0 ≤ p) : Basic p where
  nonneg := hp
  compact := ⟨δ + |z.t|, fun x hx => calc
    |x.t| ≤ |x.t - z.t| + |z.t| := by simpa using abs_add_le (x.t - z.t) z.t
    _ ≤ _ := by gcongr; exact h.radius x hx⟩

lemma Within.mono (h : p.Within F z δ) {δ'} (hδ : δ ≤ δ') : p.Within F z δ' where
  height x := (h.height x).trans hδ
  radius x hx := (h.radius x hx).trans hδ
  colour := h.colour

lemma Within.right (h : p.Within F z δ) (u) : (p.right u).Within F (z * u) δ where
  height _ := h.height _
  radius x hx := by
    convert h.radius (x * u⁻¹) hx using 2
    simp
    ring
  colour x hx := by
    simpa using congrArg (· * F.res u.g) (h.colour (x * u⁻¹) hx)

end BSD.P2.Profile

end OAI.NumberTheory.BirchSwinnertonDyer

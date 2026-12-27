module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Geometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The source-box hypothesis for late mixed joins
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars MeasureTheory

variable {ι G : Type} {J : Finset ι}

/-- Bounds used for uniformity of crossing-root depth costs. -/
structure Fits (x U B : ℝ) (w : Window) : Prop where
  time : ∀ t, 0 < w t → |t - x| ≤ U
  height : ∀ t, w t ≤ B

lemma Fits.mono {x U U' B B' : ℝ} {w v : Window} (h : Fits x U B w)
    (l : v ≤ w) (u : U ≤ U') (b : B ≤ B') : Fits x U' B' v :=
  ⟨fun t p => (h.time t (p.trans_le (l t))).trans u, fun t => (l t).trans ((h.height t).trans b)⟩

lemma Fits.short {x U B : ℝ} {w : G → Window} (h : ∀ g, Fits x U B (w g))
    {ℓ : ℝ} (hlt : 2 * U < ℓ) : ShortWind ℓ w := by
  refine ⟨x-U, x+U, by linarith, ?_⟩
  intro g t p
  obtain ⟨l,r⟩ := abs_le.mp ((h g).time t p)
  exact ⟨by linarith, by linarith⟩

structure Cloth (J : Finset ι) where
  w : ι → Window
  radius : ℝ
  height : ℝ
  pos : 0 < radius
  fits : ∀ i ∈ J, Fits 0 radius height (w i)

namespace Cloth

def Large (C : Cloth J) (bw : ι → ℝ) : Prop :=
  ∀ i ∈ J, bw i < ∫ t, C.w i t


/-- The source-box hypothesis: each face mask includes all boxes beneath the
source windows (allow a common choice of time origin). -/
def Under [Group G] (C : Cloth J) (F : Mesh J G) : Prop :=
  ∀ (s : FaceIx J) (b : Box ι G) (z : ℝ), (∀ i ∈ s.val, 0 < b.a i ∧ b.a i < C.w i (b.t i - z)) →
    b ∈ (F.star s).mask

end Cloth

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

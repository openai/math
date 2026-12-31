module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Hor.SixthHorizonRecords

-- internal

/-!
# Horizontal rigidity (V B3.6)

This file extracts long-time comparison from finite-window comparison
with bunched attractors. Through arbitrary windows one sees frozen
dynamics; the actual geometry need not a priori have good long-time
dynamics. A maximum principle prevents a transported transverse tangent
from ending up vertical after a long time. This is a key step in
showing no-fold for propagation (both the
light-cone propagation and, in proving persistence, the graph transform).

For variations we use `fderiv ℝ (Corr.act c)` to measure in corrected
coordinates; thus even if given a full phase point and variation, one
compares directions at unit frequency and only keeps the direction
variation.

See `Records` for the proof and internal API (based on this same principle,
the graph propagation results do not literally use this wrapper file).
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Ray Set

section

open Hor -- internal

variable {s : Side} {g : ℋ GField} {c : ℋ Corr} {A B : ℋ ℝ}
    {g₀ g₁ : GField} {h₀ h₁ : Horizon} {D D₁ : Set (ℝ × Phase 3)}
    {a b : ℋ ℝ} {a₀ b₁ : ℝ}
    {z v : ℋ (Phase 3)} {z₀ v₀ z₁ v₁ : Phase 3}

/-- After long propagation the direction is on the limiting horizon. -/
theorem RayCmp.enter (m₁ : RayCmp g B g₁)
    (hh₁ : IsHorizon 2 s g₁ univ h₁) (hat₁ : Attracts s g₁ h₁)
    (hs : Ev (Segment g a b z (tube 1)))
    (hl : ∀ R : ℝ, Ev (R ≤ s.sign * (b-a)))
    (hb : Cv (b-B) b₁) (hz₁ : Cv (dflow g a b z) z₁) :
    (b₁, z₁) ∈ horSet s h₁ := /-impl-/
  Hor.enter m₁ hh₁ hat₁ hs hl hb hz₁

namespace Freezes

variable (hf : Freezes 0 s g c)
    (m₀ : WeakCmp g c A g₀ D) (hat₀ : IsAttractor 0 s g₀ h₀)
    (ha : Cv (a-A) a₀) (hz : Cv (dir z) z₀)
    (hD : ∀ u, 0 ≤ s.sign * (u-a₀) → (u, dflow g₀ a₀ u z₀) ∈ D)
    (hv : Cv (fderiv ℝ (Corr.act c) (a, z) (0, v)) v₀)
include hf m₀ hat₀ ha hz hD hv

section

variable (hnt : v₀ ∉ fast s g₀ h₀ a₀ z₀)
    (hs : Ev (Segment g a b z (tube 1)))
    (hl : ∀ R : ℝ, Ev (R ≤ s.sign * (b-a)))
include hnt hs hl

/-- After long propagation, a transported vector arising from any
non-fast limiting initial variation limits (up to correction and
normalization) to a horizon-lift tangent. -/
theorem horizontal
    (m₁ : WeakCmp g c B g₁ D₁) (hat₁ : IsAttractor 0 s g₁ h₁)
    (hb : Cv (b-B) b₁) (hz₁ : Cv (dflow g a b z) z₁)
    (hD₁ : ∀ u, 0 ≤ s.sign * (b₁-u) → (u, dflow g₁ b₁ u z₁) ∈ D₁)
    {r : ℋ ℝ}
    (hv₁ : Cv (r • fderiv ℝ (Corr.act c) (b, dflow g a b z)
      (0, fderiv ℝ (dflow g a b) z v)) v₁) :
    ∃ w, v₁ = fderiv ℝ (horLift s h₁ b₁) (ang z₁.1) w := /-impl-/ by
  have R : ReadyRun s ⟨g, c, a, z, v⟩ :=
    .of_start hf (hs.mono admits_start) m₀ hat₀ ha hz hD hv hnt
  have W : Window s ⟨g, c, a, z, v⟩ b B g₁ h₁ D₁ b₁ z₁ v₁ r :=
    ⟨R.travel, hl 0, hat₁, m₁, hb, hz₁, hv₁⟩
  exact ⟨turn z₁ v₁, R.horizontal hl W hD₁⟩

/-- The propagated variation cannot be vertical. -/
theorem horizontal_fst : Ev ((fderiv ℝ (dflow g a b) z v).1 ≠ 0) := /-impl-/ by
  have R : ReadyRun s ⟨g, c, a, z, v⟩ :=
    .of_start hf (hs.mono admits_start) m₀ hat₀ ha hz hD hv hnt
  obtain ⟨_, _, h⟩ := R.fst_control (t := b) hl
  exact h.mono And.right

theorem horizontal_fst_full : Ev ((fderiv ℝ (flow g 0 a b) z v).1 ≠ 0) := /-impl-/ by
  evt [hs, hf.horizontal_fst m₀ hat₀ ha hz hD hv hnt hs hl] with hs h
  rwa [hs.flows.ddflow, fderiv_dir_fst hs.flows.ne_flow] at h

end

/-- Fast kernels pass to the limit in corrected coordinates. -/
theorem fast_limit {h : ℋ Horizon}
    (hat : Ev (IsAttractor 0 s g h))
    (pc : Ev (∃ L > (0 : ℝ), Corr.Periodic c L))
    (hx : Ev (z.1 ∈ ball 1)) (hn : Ev (z.2 ≠ 0))
    (hvf : Ev (v ∈ fast s g h a z)) :
    v₀ ∈ fast s g₀ h₀ a₀ z₀ := /-impl-/ by
  by_contra hnt
  have had : Ev (Admits z) := by
    evt [hx, hn]
    exact ⟨hx, hn⟩
  have R : ReadyRun s ⟨g, c, a, z, v⟩ := .of_start hf had m₀ hat₀ ha hz hD hv hnt
  exact R.not_fast hat pc hvf

end Freezes

end

/-- In a single attractor, lower growth for position variations after
long propagation; uniform near a non-fast vector. -/
theorem IsAttractor.not_fast_fst_cv
    {k : ℕ} {s : Side} {g : GField} {h : Horizon} {μ : ℝ}
    {a b : ℋ ℝ} {z v : ℋ (Phase 3)} {a₀ : ℝ} {z₀ v₀ : Phase 3}
    (ha : IsAttractor k s g h) (hw : HorGrowth s g h μ)
    (ca : Cv a a₀) (cz : Cv z z₀) (cv : Cv v v₀) (hn : z₀.2 ≠ 0)
    (hs : Ev (Segment g a b z (tube 1)))
    (hl : ∀ R : ℝ, Ev (R ≤ s.sign * (b-a)))
    (hv : v₀ ∉ fast s g h a₀ z₀) :
    ∃ c > (0 : ℝ), Ev (c * Real.exp (-μ * |b-a|) ≤ ‖(fderiv ℝ (dflow g a b) z v).1‖) := /-impl-/
  Hor.lower_cv ha hw ca cz cv hn hs hl hv

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

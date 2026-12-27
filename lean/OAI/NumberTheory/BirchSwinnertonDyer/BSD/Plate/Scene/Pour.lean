module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Wet

/-!
# Push to a curve

A map proper away from a single point. The push is in ordinary (not
compact-support) Betti cohomology. Adjunction with pulling compact
degree one via Poincaré duality.

For a source X of complex dimension t + 1,
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.pour`
sends degree 2t + 1 on X to degree one on the curve E. Pairing a
degree-one class on E with the push gives the same value as pairing
its compactly supported pullback with the input on X. This identity
is proved in
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.pdOver_pour`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene

open Sing _root_.Topology Topology Filter

variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
variable {A : Scene X} {B : Scene E} {t : ℕ} {e : E} {f : X → E}
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable {R : Type} [CommRing R]

namespace Feeds
variable (h : A.Feeds B t e f)
include h

/-- Push Betti to a curve. Takes degree `2t+1` to degree `1`, vanishes
on all other input degrees. -/
noncomputable def pour (_h : A.Feeds B t e f) (M : Type) [AddCommGroup M] :
    Betti X M →+ Betti E M := by
  exact wet _h M

theorem deg_pour (a : Betti X M) : (Betti E M).Deg 1 (h.pour M a) := by exact h.wet_deg a

theorem pour_part (a : Betti X M) :
    h.pour M ((Betti X M).part (2*t+1) a) = h.pour M a := by exact h.wet_part a

theorem pour_bCoeff (u : M →+ N) (a : Betti X M) :
    h.pour N (bCoeff X u a) = bCoeff E u (h.pour M a) := by exact h.wet_bCoeff u a

theorem pour_smul [Module R M] (r : R) (a : Betti X M) :
    h.pour M (r • a) = r • h.pour M a := by
  rw [← bCoeff_scale, pour_bCoeff, bCoeff_scale]

@[expose] noncomputable def pourL (h : A.Feeds B t e f) (R : Type) [CommRing R] :
    Betti X R →ₗ[R] Betti E R :=
  { h.pour R with map_smul' := h.pour_smul }

/-- Precomposition by proper. -/
theorem pre (C : Scene Y) (s : ℕ) (dim : ∀ y, C.cdim y = s+1)
    {g : Y → X} (hg : IsProperMap g) :
    C.Feeds B s e (f ∘ g) :=
  ⟨dim, h.target, h.compact, h.connected, h.continuous.comp hg.continuous,
    h.tends.comp (hasBasis_cocompact.tendsto_right_iff.mpr fun K hk =>
      show g ⁻¹' Kᶜ ∈ cocompact Y from (hg.isCompact_preimage hk).compl_mem_cocompact)⟩

end Feeds

/-! Ordinary Betti dimension bound, when no compact components. -/

/-- Top or higher Betti vanishes in finite coefficients if no compact
components. Use in particular in degree two on open curves. -/
theorem top_zero_finite (dim : ∀ x, A.cdim x = t)
    (openX : ∀ x : X, ¬ IsCompact (connectedComponent x)) [Finite M]
    {n : ℤ} (hn : 2*(t:ℤ) ≤ n)
    {a : Betti X M} (ha : (Betti X M).Deg n a) : a = 0 := by exact wet_top_finite dim openX hn ha

theorem top_zero_field (dim : ∀ x, A.cdim x = t)
    (openX : ∀ x : X, ¬ IsCompact (connectedComponent x)) {K : Type} [Field K]
    {n : ℤ} (hn : 2*(t:ℤ) ≤ n)
    {a : Betti X K} (ha : (Betti X K).Deg n a) : a = 0 := by exact wet_top_field dim openX hn ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene

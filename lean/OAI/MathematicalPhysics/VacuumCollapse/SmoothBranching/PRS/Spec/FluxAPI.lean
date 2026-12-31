module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.FluxShell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Drum

/-!
# Paired scattering: physical-coordinate solver

PRS I.C; SB Rb. This interface gives a single-mode solution under
one spectral test. The forcing should be conserved and vanish near
both centers. We take angular polynomial cutoff `m` and complex
frequency `ν` (`Re ν ≥ 0`). The test is on either one half or the
other. The solution is in Cartesian coordinates, with the prescribed
frequency, but without a fixed gauge.

A second application is steering. We give control of both metric
horizon traces. Here it matters which half passes the test:
calculation is in the forward direction on the *other* half, then a
correction on the passing half.

The estimate uses trial drums on horizon collars;
this lets us resolve very small signals by cancellation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Bichar Render

open scoped Tempo
open Sphere

namespace Gate

variable (S : Box)

/-- Central vanishing required on both halves. -/
def Clear (T : Fin 2 → Met) : Prop :=
  ∀ (i : Bool) (x), x ∈ S.Core i (-3.9) → ∀ j, T j x = 0

/-- End of solver interval, in the bridge. -/
def stop (i : Bool) : ℝ := S.p.m i + 0.25

variable {m : ℕ}

/-- Mode jet on one horizon, via panel components near the horizon. -/
def Read (ν : ℂ) (h : Fin 2 → Motion) (i : Bool) (v : Drum.Strike m) : Prop :=
  ∃ p : ℝ → Polar m, p (S.p.c i) = v.1 ∧ HasDerivAt (fun y => (p y).1) v.2 (S.p.c i) ∧
    ∀ᶠ y in 𝓝 (S.p.c i), ∀ (s : ℝ) g j, (S.panel i).read (h j).g (s, y) g =
      S.a i (s, y) • realMat j (Complex.exp (-ν * s) • Polar.eval (S.q i y) g (p y))

/-- Trial on both collars. Also silence before one collar, and
a bound on forcing toward the bridge from each. Here `e` is the
half passing the test (the one whose solution is built last). -/
structure Trial (e : Bool) (δ : ℝ) (d : Bool → Drum m)
    (T : Fin 2 → Met) (u : Bool → Drum.Reg m) (D : ℝ) : Prop where
  left : ∀ i, (d i).Trial (S.p.c i) (S.p.c i - δ) (rep (S.panel i) m T) (u i) D
  right : ∀ i, (d i).Trial (S.p.c i) (S.p.c i + δ) (rep (S.panel i) m T) (u i) D
  quiet : ∀ y ∈ Ioc (-4) (S.p.c (!e) - δ), rep (S.panel (!e)) m T y = 0
  bound : ∀ i, ∀ y ∈ Ico (S.p.c i + δ) (stop S i), ‖rep (S.panel i) m T y‖ ≤ D

end Gate

open Gate

/-- A mode solver with drums and estimate. -/
structure Gate (S : Box) (k : ℕ) (ν : ℂ) (e : Bool) (δ : ℝ)
    {m : ℕ} (d : Bool → Drum m) (A : ℝ) : Prop where
  good : ∀ i, ν = 0 → (d i).Good (S.q i) (S.p.c i) δ (k+90)
  pos : 0 < A
  solve : ∀ T, WaveSource (k+100) m ν (background S).g T → Clear S T →
    ∃ h, WaveSolution k ν (background S) T h ∧ ∃ v : Bool → Drum.Strike m,
      (∀ i, Read S ν h i (v i)) ∧
      (∀ u D, Trial S e δ d T u D → ∀ i,
        ‖v i - Drum.strike (u i)‖ ≤ A * D)

class FluxAPI : Prop where
  gate {test : Pair.Test} (sound : Sound test)
      {S : Box} {k : ℕ} (H : S.High (k+100))
      {ν : ℂ} (hre : 0 ≤ ν.re) {e : Bool} {m : ℕ} (pass : test (S.p.half e) m ν) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (d : Bool → Drum m) (A : ℝ), Gate S k ν e δ d A

/-- The basic solver without estimate. -/
theorem FluxAPI.solve [FluxAPI] {test : Pair.Test} (sound : Sound test)
    {S : Box} {k : ℕ} (H : S.High (k+100)) {ν : ℂ} (hre : 0 ≤ ν.re)
    {m : ℕ} (pass : ∃ i, test (S.p.half i) m ν)
    {T : Fin 2 → Met} (src : WaveSource (k+100) m ν (background S).g T)
    (clear : Clear S T) :
    ∃ h, WaveSolution k ν (background S) T h := by
  obtain ⟨_,pass⟩ := pass
  obtain ⟨_,_,_,g⟩ := (gate sound H hre pass).exists
  obtain ⟨h,hh,_⟩ := g.solve T src clear
  exact ⟨h,hh⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

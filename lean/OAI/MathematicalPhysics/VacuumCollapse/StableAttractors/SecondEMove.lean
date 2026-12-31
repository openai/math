module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.Config

/-!
# Perturbing a background (V E3)
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Cyl ER

/-- Jet convergence along the closed tube, at converging points. -/
def Cyl.TubeCv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ∞) (u : ℋ (X 4 → F)) (u₀ : X 4 → F) : Prop :=
  ∀ (x : ℋ (X 4)) y, Cv x y → Ev (x ∈ tube 1) → CvJet k u x u₀ y

theorem Cyl.TubeCv.mono {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k : ℕ∞} {u : ℋ (X 4 → F)} {u₀ : X 4 → F}
    (h : TubeCv k u u₀) (hle : j ≤ k) : TubeCv j u u₀ := by
  intro x y hx hy
  have hj := h x y hx hy
  exact ⟨fun n hn => hj.uc n (hn.trans hle), hj.reg.of_le (WithTop.coe_le_coe.mpr hle),
    fun w hw => hj.cv w (hw.trans hle)⟩

namespace Background

/-- A perturbation of b and f to smooth settings. -/
structure SmoothMove (b : Background) (k : ℕ∞) (p : ℋ (Side → Settings)) : Prop where
  setup : Ev (Setup b.L b.H p)
  smooth : Ev (∀ s, (p s).RegBase ⊤ (tube 1))
  fixed : Ev (∀ s, p s = { b.par s with b := (p s).b, f := (p s).f })
  margin : ∃ δ : ℝ, 0 < δ ∧
    Ev (∀ x ∈ tsupport (p .outer).f, gap (b.H .outer) x ≤ -δ)
  cv_b : ∀ s, TubeCv k (p s).b (b.par s).b
  cv_f : ∀ s, TubeCv k (p s).f (b.par s).f

/-- Input to the attachment theorem. -/
structure Perturb (b : Background) (k : ℕ)
    (p : ℋ (Side → Settings)) (g : ℋ TenF) (m : ℋ Mark) : Prop where
  move : b.SmoothMove k p
  periodic : Ev (Periodic g b.L)
  reg : Ev (COn k g (tube 1))
  solves : Ev (∀ x ∈ tube 1, ((p .inner).repeated 0 b.L).F g x = 0)
  mark : Ev (IsMark (tensor g) b.L m)
  metric : TubeCv k g (b.g .inner)
  rates : Cv m.v b.mark.v
  squad : ∀ (t : ℋ ℝ) u, Cv t u → Cv (m.a t) (b.mark.a u)

end Background

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

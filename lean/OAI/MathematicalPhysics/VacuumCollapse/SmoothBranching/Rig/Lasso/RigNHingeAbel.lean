module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.CellData

/-!
# Abel comparison for the strong sockets

Suppose a scalar map represents period steps of a particular center
curve. `density` is a clock density, obtained by pulling back a simple
asymptotic density by many iterates. This density is stable with
uniformity under second derivative bounds. It agrees with the clock
reading at rays which asymptotically track the curve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Lasso

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Bichar Filter Set
open Hb hiding Phase
open scoped Topology ContDiff

structure Good (K r : ℝ) (f : ℝ → ℝ) : Prop where
  bound : 1 ≤ K
  radius : 0 < r
  bijective : Function.Bijective f
  zero : f 0 = 0
  one : deriv f 0 = 1
  cd : ∀ t, |t| ≤ r → ContDiffAt ℝ 2 f t
  lower : ∀ t, |t| ≤ r → K⁻¹ ≤ deriv f t
  parabola : ∀ t, |t| ≤ r → deriv (deriv f) t ∈ Icc (-K) (-K⁻¹)

def step (f : ℝ → ℝ) (s : End) : ℝ → ℝ := match s with
  | .stable => f
  | .unstable => Function.invFun f

def index (s : End) (n : ℕ) : ℤ := match s with
  | .stable => n
  | .unstable => -(n:ℤ)

/-- Density on the side of attraction (resp. repulsion). -/
def density (f : ℝ → ℝ) (s : End) (t : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ =>
    let h := (step f s)^[n]
    deriv h t / (h t - f (h t))

structure Center (P : ℝ) (g : Met) (c : Cell)
    (e : ℝ → Phase) (f : ℝ → ℝ) : Prop where
  cd : ContDiffAt ℝ 1 e 0
  zero : e 0 = c.dir 0
  positive : 0 < taut (e 0) (deriv e 0)
  orbit : ∀ᶠ t in 𝓝 0, rad (e t).2 = 1 ∧ Lives g 0 (e t) P ∧
    pRay g 0 (e t) P = e (f t)

section

variable {E : Type} [TopologicalSpace E]

/-- Ray from `y x` at time `τ` shadows the center curve from parameter
`l x` in the wing time direction. -/
def Tracks (P : ℝ) (g : Met) (e : ℝ → Phase) (f : ℝ → ℝ) (s : End)
    (τ : ℝ) (l : E → ℝ) (y : E → Phase) (x : E) : Prop :=
  ∃ K σ : ℝ, 0 < σ ∧
    ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 x,
      let t := index s z.1 * P
      Lives g τ (y z.2) t ∧
      dist (pRay g τ (y z.2) t) (e ((step f s)^[z.1] (l z.2))) ≤
        K * Real.exp (-σ * z.1)

end

class API : Prop where
  density_bound {K r f} (hf : Good K r f) {s : End} {t : ℝ}
      (ht : signed s t ∈ Ioo 0 r) :
    0 < density f s t ∧
      |Real.log (density f s t * (t - f t))| ≤ K^2 * |t|
  density_tends {I : Type} {l : Filter I} {F : I → ℝ → ℝ} {K r f}
      (hf : Good K r f) (h : ∀ᶠ i in l, Good K r (F i))
      (hc : TendsCOn 1 l F f (Icc (-r) r))
      {s : End} {t : ℝ} {T : I → ℝ} (ht : signed s t ∈ Ioo 0 r)
      (ht' : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => density (F i) s (T i)) l (𝓝 (density f s t))

  read {K r f} (hf : Good K r f) {P g c e} (hc : Cell.Pinned c P g)
      (he : Center P g c e f) {s t} (ht : signed s t ∈ Ioo 0 r) :
    ∃ value, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {τ : ℝ} {l : E → ℝ} {y : E → Phase} {x : E},
      DifferentiableAt ℝ l x → DifferentiableAt ℝ y x → l x = t →
      Tracks P g e f s τ l y x →
        ∀ᶠ n in atTop, ∃ a : Address,
          a.i = index s n ∧ a.x.1 = τ ∧
          a.Valid c P g s ∧ a.direction c P g s = normed (y x) ∧
          a.value c P s 0 = value ∧
          (∀ v, dotProduct (a.momentum c P g s 0) (fderiv ℝ y x v).1 =
             P * density f s t * fderiv ℝ l x v) ∧
          (Function.Surjective (fun v => (fderiv ℝ y x v).1) → a.Visible c P g s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Lasso

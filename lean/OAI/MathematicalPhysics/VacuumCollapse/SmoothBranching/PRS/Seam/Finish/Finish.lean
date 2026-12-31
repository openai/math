module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksSeamEntry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Back
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Flow

/-!
# Regularity of an individual exact cap

PRS I.D, finishing step after adiabatic pacing. Interfaces in
`Finish`:

* `FlowAPI` basic ODE lemmata (in particular, through translated
  limits, the gain of a derivative for ray flow).
* `BootAPI`: at an actual solution through low-regularity stations,
  bootstrap regularity; at a past end approaching a small-rate
  anchor, bootstrap also the exponential convergence in high norm.

Use **raw** EF y with seam at 0. For bootstrapping we use only
a fixed interval containing the seam, moving horizon and all relevant
flights, with the potential extended past this interval.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Finish

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff FastInstances

open Ultra

open Sphere Sphere.Adia

/-- Translate both times by c, then read final y and age. -/
def fly (v : Pot) (c : ℝ) (w : Phase × ℝ) : ℝ × ℝ :=
  let p := ((c+w.1.1.1,w.1.1.2),w.1.2)
  (v.Y p (c+w.2), v.age p (c+w.2))

def coords (v : Pot) (x : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.q x, v.k x, v.ky x)

class FlowAPI : Prop where
  gain {v : Hy Pot} {v₀ : Pot} {B : ℝ} {c : Hy ℝ} :
    Ev (∃ K, v.Good K) → v₀.Good B →
    (∀ (x : ℝ × ℝ) (y : Hy (ℝ × ℝ)), y ⇢ x → coords v (c+y.1,y.2) ⇢ coords v₀ x) →
    ∀ w, At 1 (fly v c) (fun z => (v₀.Y z.1 z.2, v₀.age z.1 z.2)) w
  horizon {v : Pot} {B y k : ℝ} :
    v.Good B → (∀ s, v.q (s,y) = 0) → (∀ s, v.k (s,y) = -k) →
    ∀ s t, HasDerivAt (fun x => v.Y ((s,x),0) t) (Real.exp (k*(t-s))) y
  unique {v : Pot} {B : ℝ} {y u a : ℝ → ℝ} {s t : ℝ} :
    v.Good B → a s = 0 →
    (∀ r ∈ uIcc s t,
      HasDerivAt y (v.q (r,y r) + u r/2) r ∧
      HasDerivAt u (-2*v.k (r,y r) * u r) r ∧
      HasDerivAt a (-v.k (r,y r)) r) →
    let z := ((s,y s),u s)
    y t = v.Y z t ∧ u t = v.U z t ∧ a t = v.age z t

/-! ## Bootstrapping -/

structure BoundedJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : E → ℝ) : Prop where
  cd : ContDiff ℝ n f
  bound : ∃ C, ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C

structure Traces (p : Pulse) (n : ℕ) : Prop where
  q : BoundedJet n (fun s => p.q (s,0))
  k : BoundedJet n (fun s => p.k (s,0))
  R : BoundedJet n (fun s => p.R (s,0))
  l : BoundedJet n (fun s => p.l (s,0))
  P : BoundedJet n (fun s => p.P (s,0))
  gas : BoundedJet n (fun x : ℝ × ℝ => p.gas ((x.1,0),x.2))

/-- Exact cap for this argument. v extends q,k. -/
structure Cap where
  p : Pulse
  v : Pot
  /-- Horizon -/
  H : ℝ → ℝ
  lo : ℝ
  hi : ℝ

namespace Cap
variable (c : Cap)

def J : Set ℝ := Ioo c.lo c.hi

structure Basic (n : ℕ) : Prop where
  zero : 0 ∈ c.J
  H : ∀ s, c.H s ∈ c.J
  hd : ∀ s, HasDerivAt c.H (c.p.q (s,c.H s)) s
  good : ∃ K, c.v.Good K
  q : c.p.q = c.v.q
  k : c.p.k = c.v.k
  ck : ∀ s y, y ∈ c.J →
    ContinuousAt c.p.R (s,y) ∧ ContinuousAt c.p.l (s,y) ∧ ContinuousAt c.p.P (s,y)
  radial : ∀ s y, y ∈ c.J → y ≠ c.H s →
    let p := c.p
    let t := (s,y)
    c.v.ky t = -2 + 3*p.A t + 3*p.C t ∧
    HasDerivAt (fun x => p.R (s,x)) (-p.l t * p.R t) y ∧
    HasDerivAt (fun x => p.l (s,x)) (p.l t ^ 2 - p.D t) y ∧
    HasDerivAt (fun x => p.P (s,x)) ((1 - 2*p.A t - p.C t) / 2) y
  support : ∃ Z, ∀ s y, y ∈ c.J → c.p.Support Z (s,y)
  trans : ∀ z t, c.p.gas z = c.v.factor 1 z t * c.p.gas (c.v.fly z t)
  cone : ∃ B, ∀ s y u, y ∈ c.J → c.p.gas ((s,y),u) ≠ 0 →
    |y - c.H s| ≤ B * √u
  seam : ∃ b, 0 < b ∧ ∀ s, b ≤ c.p.q (s,0)
  hit : ∃ a, c.lo < a ∧ ∀ ε, 0 < ε → ∃ T,
    ∀ s y u, y ∈ c.J → ε ≤ u → c.p.gas ((s,y),u) ≠ 0 →
      ∃ t, |t-s| ≤ T ∧ c.v.Y ((s,y),u) t = 0 ∧
        ∀ r ∈ uIcc s t, c.v.Y ((s,y),u) r ∈ Icc a (max y 0)
  traces : Traces c.p (n+3)
  late : ∀ᶠ s in atTop, ∀ y ∈ c.J, ∀ u, ContDiffAt ℝ (n+1 : ℕ) c.p.gas ((s,y),u)

structure Past (n : ℕ) (r : Radial) (v : Pot) (h : ℝ) : Prop where
  inside : h ∈ c.J
  horizon : Tendsto c.H atBot (𝓝 h)
  good : ∃ K, v.Good K
  stationary : ∀ s y, coords v (s,y) = coords v (0,y)
  low : ∀ y, Tendsto (coords c.v) (atBot ×ˢ 𝓝 y) (𝓝 (coords v (0,y)))
  match_pot : ∀ s y, y ∈ c.J → v.q (s,y) = r.q y ∧ v.k (s,y) = r.k y
  root : r.q h = 0
  rate : 0 < -r.k h ∧ 100*((n:ℝ)+10) * -r.k h < 1
  regular : ∀ s y, y ∈ c.J → r.pulse.Regular (n+2) (s,y)
  exponential : ∃ σ, 0 < σ ∧ ∀ᶠ s in atBot, ∀ y ∈ c.J,
    Low c.p r s y (Real.exp (σ*s)) ∧
    ∀ z, |c.p.f (s,y) z - r.pulse.f (s,y) z| ≤ Real.exp (σ*s)

end Cap

class BootAPI : Prop where
  regular {n : ℕ} {c : Cap} :
    c.Basic n → ∀ s y, y ∈ c.J → c.p.Regular n (s,y) ∧ c.p.Along 1 (s,y)
  high {n : ℕ} {c : Cap} {r : Radial} {v : Pot} {h : ℝ} :
    c.Basic n → c.Past n r v h → ∀ K, K ⊆ c.J → IsCompact K →
      ∃ σ, 0 < σ ∧ ∀ᶠ s in atBot, ∀ y ∈ K,
        High n c.p r.pulse s y (Real.exp (σ*s))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Finish

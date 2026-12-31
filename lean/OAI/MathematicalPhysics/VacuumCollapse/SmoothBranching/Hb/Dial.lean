module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Slot

/-! # Abel clocks (interface; Hb3.2)

We need a pair of Abel coordinates on a small interval for maps
`a ↦ f(a) - f(0) - D²`, with `f'(0)=1`, `f''(0)=-2`. Unlike
the particular construction in Hb, normalize the clock difference
*exactly* by `π / D` at each positive `D`. This is why, rather than
high regularity up to `D=0` itself, we work with the type of
regularity specified in `TendsChartAt.clock`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false
noncomputable section

open Filter Set Topology

structure Dial where
  input : ℝ
  accepts : (ℝ → ℝ) → Prop
  r : ℝ
  clock : (ℝ → ℝ) → End → ℝ → ℝ → ℝ

namespace Dial

def domain (q : Dial) : Set ℝ := Icc (-q.input) q.input

def Normal (f : ℝ → ℝ) : Prop := deriv f 0 = 1 ∧ deriv (deriv f) 0 = -2

def On (q : Dial) (s : End) (D a : ℝ) : Prop :=
  D ∈ Icc 0 q.r ∧ |a| ≤ q.r ∧ (D ≠ 0 ∨ 0 < signed s a)

structure Laws (q : Dial) (f : ℝ → ℝ) : Prop where
  cd : ∀ {s D a}, q.On s D a → ContDiffAt ℝ 5 (q.clock f s D) a
  abel : ∀ {s D a}, q.On s D a → q.On s D (f a - f 0 - D^2) →
    q.clock f s D (f a - f 0 - D^2) = q.clock f s D a - 1
  slip : ∀ {D a}, 0 < D → D ≤ q.r → |a| ≤ q.r →
    q.clock f .unstable D a - q.clock f .stable D a = Real.pi / D
  slope : ∀ {s D a}, q.On s D a →
    (a^2 + D^2) * deriv (q.clock f s D) a ∈ Icc (1/2) 2
  zero_slope : ∀ s, Tendsto (fun a => a^2 * deriv (q.clock f s 0) a)
    (𝓝[{a | 0 < signed s a}] 0) (𝓝 1)
  asymptote : ∀ s, Tendsto
    (fun a => q.clock f s 0 a + 1 / a - (deriv (deriv (deriv f)) 0 / 6 - 1) * Real.log |a|)
    (𝓝[{a | 0 < signed s a}] 0) (𝓝 0)

structure Works (q : Dial) (n : ℕ) : Prop where
  pos : 0 < q.r
  lt : q.r < q.input
  laws : ∀ {f}, q.accepts f → q.Laws f
  accepts : ∀ {ι : Type} {l : Filter ι} {F : ι → ℝ → ℝ} {f},
    q.accepts f → TendsCOn 20 l F f q.domain → (∀ᶠ i in l, Normal (F i)) →
    ∀ᶠ i in l, q.accepts (F i)
  regular {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {m : ℕ} {l : Filter ι} {F : ι → E → ℝ → ℝ} {f : E → ℝ → ℝ} {e : E}
      (hm : m ≤ n)
      (h : ∀ x ∈ q.domain, TendsCAt (m + 20) l (fun i z => F i z.1 z.2)
        (fun z => f z.1 z.2) (e, x))
      (ha : ∀ᶠ y in 𝓝 e, q.accepts (f y))
      (hb : ∀ᶠ y in l ×ˢ 𝓝 e, q.accepts (F y.1 y.2))
      {s} {σ : ι → ℝ} {σ₀ t a : ℝ}
      (hs : Tendsto σ l (𝓝 σ₀)) (hn : ∀ᶠ i in l, 0 ≤ σ i)
      (ht : 0 < t) (ho : q.On s (σ₀ * t) a) :
    TendsCAt m l (fun i z => q.clock (F i z.1) s (σ i * z.2.1) z.2.2)
      (fun z => q.clock (f z.1) s (σ₀ * z.2.1) z.2.2) (e, t, a)

end Dial

/-- For computational purposes. -/
class DialRecipe where
  ready : Dial → Prop

class DialAPI [DialRecipe] : Prop where
  make (n : ℕ) {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (reg : ContDiffAt ℝ 20 f 0)
      (norm : Dial.Normal f) :
    ∃ q : Dial, q.Works n ∧ DialRecipe.ready q ∧ q.input ≤ r ∧ q.accepts f

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

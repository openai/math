module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Angular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DPhase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.DTroupe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.StatKernel

/-!
# Local quadratic division (V.D1.5–6)

Here we work in any torus chart satisfying the basic validity
hypotheses; wave estimates use the local form of the linearized
equation. There are two interfaces:

* Local packet version of `Angular`, also usable on tilted charts.
  This allows both strong and weak prices, as in the time-weighted
  estimate needed for the tilt. We need the **linear equation** cost
  only in the weak norm, and this appears only in the bound on the
  **error**, also in the weak norm.
* Diagonal version for covariance: we apply the vertex against a
  correlation tensor, yielding a deterministic source. We get the same
  gain given a good evolution price on the covariance.

In both interfaces the output frequency is high.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Micro EAlg
open Filter
open scoped Topology Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- A form with nested cutoffs. The outer form defines the local
linearized equation; the quadratic source has the innermost cutoff. -/
structure Terrain where
  form : Form
  m₀ : V 4 → ℝ
  m₁ : V 4 → ℝ
  m₂ : V 4 → ℝ

namespace Terrain

def inner (t : Terrain) := t.form.withCut t.m₀

variable [Freq]

structure Good (t : Hy Terrain) : Prop where
  form : Form.Good t.form
  s₀ : Screen t.form.rate t.m₀
  s₁ : Screen t.form.rate t.m₁
  s₂ : Screen t.form.rate t.m₂
  n₀ : Ev (Nest t.m₀ t.m₁)
  n₁ : Ev (Nest t.m₁ t.m₂)
  n₂ : Ev (Nest t.m₂ t.form.cut)

variable {t : Hy Terrain}

theorem Good.n₁' (h : Good t) : Ev (Nest t.m₁ t.form.cut) :=
  (h.n₁.and h.n₂).mono fun ⟨a,b⟩ => a.trans b

theorem Good.n₀' (h : Good t) : Ev (Nest t.m₀ t.form.cut) :=
  (h.n₀.and h.n₁').mono fun ⟨a,b⟩ => a.trans b

theorem Good.inner (h : Good t) : Form.Good t.inner :=
  h.form.withCut h.s₀ (h.n₀'.mono fun a => a.subset)

end Terrain

/-! ## Bilinear version -/

section

variable [Freq] {I J K : Hy Type}

/-- Two prices with the second weaker. -/
structure Two (I : Hy Type) where
  strong : Rate I
  weak : Rate I
  strong_valid : strong.Valid
  weak_valid : weak.Valid
  relax : strong.Relax weak

/-- Interaction prices for the strong and weak norms. -/
structure Mix (p q r : Hy ℝ) (i : Two I) (j : Two J) (k : Two K)
    (l : Family (K → I)) (h : Family (K → J)) (C : Hy ℝ) : Prop where
  strong : Rate.Pairs p q r i.strong j.strong k.strong l h C
  left : Rate.Pairs p q r i.weak j.strong k.weak l h C
  right : Rate.Pairs p q r i.strong j.weak k.weak l h C

structure Priced (i : Rate I) (p : Hy ℝ) (f : Family (I → Tensor)) (A : Hy ℝ) : Prop where
  packet (x : Family I) : Packet p (f x)
  field : i.Field (fun x => injectField ℂ (f x)) A

structure LocalPrices (k : Two K) (r gain H : Hy ℝ)
    (s b e : Family (K → Tensor)) : Prop where
  raw : Priced k.strong r s H
  cost : Priced k.strong r b (H / (r * gain))
  error : Priced k.weak r e (H / gain)

end

abbrev LocalOp := Terrain → ℝ → ℝ → ℝ → Tensor →ₗ[ℝ] Tensor →ₗ[ℝ] Tensor

/-- Division theorem, for local quadratic sources. The linear wave
hypotheses are needed at the weak prices only. -/
def LocalGood [Freq] (op : Hy LocalOp) : Prop :=
  ∀ {t : Hy Terrain} {p q r A B C : Hy ℝ}
    {I J K : Hy Type} [Testable I] [Testable J] [Testable K]
    {i : Two I} {j : Two J} {k : Two K}
    {l : Family (K → I)} {h : Family (K → J)}
    {f : Family (I → Tensor)} {g : Family (J → Tensor)},
    Terrain.Good t → Strong p → Strong q → High r → Mix p q r i j k l h C →
    k.strong.IsReal → k.weak.IsReal →
    Priced i.strong p f A → Priced j.strong q g B →
    i.weak.Field (fun x => injectField ℂ (t.form.lhs (f x))) (A*p) →
    j.weak.Field (fun x => injectField ℂ (t.form.lhs (g x))) (B*q) →

    LocalPrices k r (min p (min q r)) (C*A*B*max p q^2)
      (fun x => tLP r (t.inner.quadOp (f (l x)) (g (h x))))
      (fun x => op t p q r (f (l x)) (g (h x)))
      (fun x => tLP r (t.inner.quadOp (f (l x)) (g (h x))) -
        t.form.lhs (op t p q r (f (l x)) (g (h x))))

/-! ## Diagonal version -/

/-- Spatial synthesis symbol and generator symbol.
Both depend on time. Frequency arguments are actual (not normalized).
Generator already includes `i` and the full scale factor. -/
structure Slot where
  J : ℝ → MSym 3 SymIx JetIx
  g : ℝ → PS 3 → ℂ

/-- Wave polarization of a jet column at physical frequency `k`. -/
def Polar (a : Ten ℝ) (k : V 4) (v : Jets ℂ) : Prop :=
  ∃ e : Ten ℝ, lorenz a k *ᵥ e = 0 ∧
    v = Jets.plane (Complex.I • injectVec ℂ k) (injectVec ℂ e)

/-- Conditions on the innermost cutoff. Here `y` is the *unwrapped* chart
variable. Polarization uses physical frequency normalized at `r`. -/
structure Slot.Phase (s : Slot) (t : Terrain) (σ : Bool) (r : ℝ) : Prop where
  phase (y : V 4) (hy : y ∈ tsupport t.m₀) (ξ : V 3)
      (hs : (y 0, sp y, ξ) ∈ tsupport (Function.uncurry s.J)) :
    ∀ᶠ z : V 4 × V 3 in 𝓝 (y, ξ),
      s.g (z.1 0) (sp z.1, z.2) = Complex.I * (t.form.val z.1).phase t.form.rate σ z.2
  polar (y : V 4) (hy : y ∈ tsupport t.m₀) (ξ : V 3) (hx : ξ ≠ 0) (i : SymIx) :
    Polar (t.form.val y).arg.g0 ((t.form.val y).key σ (r⁻¹ • ξ))
      ((s.J (y 0) (sp y, ξ)).col i)

namespace Slot

abbrev Cov := ℝ → FOp 3 SymIx SymIx

def G (s : Slot) (K t : ℝ) : FOp 3 SymIx SymIx :=
  op K 0 (fun z => s.g t z • 1)

/-- Evolution defect with both legs generating. -/
def defect (s : Slot) (K : ℝ) (T : Cov) (t : ℝ) : FOp 3 SymIx SymIx :=
  dop T t - (s.G K t ∘ₗ T t) - (T t ∘ₗ adj (s.G K t))

/-- Jet correlation. No extra normalization of covariance. -/
def diag (s : Slot) (K : ℝ) (T : Cov) (y : V 4) : Matrix JetIx JetIx ℂ :=
  let J := op K 0 (s.J (y 0))
  physKernel (J ∘ₗ T (y 0) ∘ₗ adj J) (sp y) (sp y)

/-- Contract the local principal quadratic vertex with this correlation. -/
def stress (s : Slot) (K : ℝ) (t : Terrain) (T : Cov) (y : V 4) : Ten ℂ :=
  pairJets (t.inner.wrap (fun a => quadTop a.arg.g0) y) (s.diag K T y)

variable [Freq]
local notation "N" => Freq.N

structure Good (s : Hy Slot) (t : Hy Terrain) : Prop where
  periodic_J : Ev (Function.Periodic s.J 1)
  periodic_g : Ev (Function.Periodic s.g 1)
  band_J (x : Hy ℝ) : TCompactBand N 1 1 s.J x
  band_g (x : Hy ℝ) : TCompactBand N 1 N s.g x
  phase : Ev (s.Phase t true N)

/-- Hypotheses on a correlation array: Hilbert–Schmidt cost `A`,
also for the evolution defect, and L² slice cost `bern N * A` for the
jet correlation. The final two hypotheses let the caller establish
spacetime regularity and costing by a direct construction, e.g. by
summing rank-one correlations. -/
structure Correlation (s : Hy Slot) (T : Hy Cov) (A : Hy ℝ) : Prop where
  periodic : Ev (Function.Periodic T 1)
  capped : Ev (∀ x, Box (portBox capFreq) (portBox capFreq) (T x))
  speed (i j : Hy (Port SymIx)) : Speed (N^10) (fun x => Micro.mat (T x) i j)
  tame : Tame A
  cost (x : Hy ℝ) : OBall subpow 1 (vecOp (T x)) A
  defect (x : Hy ℝ) : OBall subpow 1 (vecOp (s.defect capFreq T x)) A
  low : Low N (s.diag capFreq T)
  slice : Slice subpow (s.diag capFreq T) (bern N * A)

end Slot

abbrev DiagOp := Terrain → Slot → ℝ → Slot.Cov → V 4 → Ten ℂ

structure DiagPrices [Freq] (t : Hy Terrain) (r gain H : Hy ℝ)
    (s b : Hy (V 4 → Ten ℂ)) : Prop where
  raw : Slip True r s H
  cost : Slip True r b (H / (r * gain))
  error : Slip True r (s - t.form.lhs b) (H / gain)

/-- Division theorem, for the (projected) diagonal quadratic source. -/
def DiagGood [Freq] (op : Hy DiagOp) : Prop :=
  ∀ {t : Hy Terrain} {s : Hy Slot} {r : Hy ℝ} {T : Hy Slot.Cov} {A : Hy ℝ},
    Terrain.Good t → Slot.Good s t → High r → Slot.Correlation s T A →
    DiagPrices t r (min Freq.N r) (bern Freq.N * A)
      (tLP r (s.stress capFreq t T)) (op t s r T)

/-! ## Interface -/

class LocalAPI : Prop where
  bilinear [Freq] [Later] : ∃ op : Hy LocalOp, LocalGood op
  diagonal [Freq] [Later] : ∃ op : Hy DiagOp, DiagGood op

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division

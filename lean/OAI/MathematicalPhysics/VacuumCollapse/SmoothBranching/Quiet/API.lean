module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideNorm

/-!
# Bent quiet caps: stability and alignment

The stability theorem (Ak1) is applied across the early bottom perturbations,
and for the open class at the static end. Only compact changes, **not**
perturbations at spatial infinity, are handled here.

Orders are loose. Smooth upgrade, used for the exact past leg, requires
smoothness of the new data through a common neighborhood, but no smallness
at higher orders.

Recoloring is separate. This matches **spacetime** collar germs, simplifying
the downstream gluings, but can be done *after* perturbing. We do not require
uniformity of the width of the matched collars (nor a continuous choice of
the diffeomorphisms).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cartan Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise

/-! ### Perturbation hypotheses -/

/-- Perturbation of the Cauchy data on inner bottom, away from the static shelf
`rad ≥ R`. Convergence through a fixed open neighborhood, but vacuum constraints
need only hold through a neighborhood of the *new* disk (possibly arbitrarily thin).
`K` is the old cap; `b n` selects the new aperture at the n-th step. -/
structure Perturbs (k : ℕ∞ω) (R : ℝ) (d : Data) (K : Set (V 4))
    (f : ℕ → Data) (b : ℕ → V 3 → Prop) : Prop where
  converges {x} : tx 0 x ∈ K → rad x ≤ R → ∀ᶠ y in 𝓝 x, TendsCAt k atTop f d y
  shelf {x} : rad x = R → ∀ᶠ z in atTop ×ˢ 𝓝 x, f z.1 z.2 = d z.2
  constraints : ∀ᶠ n in atTop, ∀ x, rad x ≤ R → b n x → ∀ᶠ y in 𝓝 x, (f n).VacAt y

def SmoothInputs (R : ℝ) (K : Set (V 4)) (f : ℕ → Data) : Prop :=
  ∀ x, tx 0 x ∈ K → rad x ≤ R → ∀ᶠ z in atTop ×ˢ 𝓝 x, ContDiffAt ℝ ∞ (f z.1) z.2

/-- Perturbation of band-marking function `α`. -/
structure BandPerturbation (k : ℕ∞ω) (R : ℝ)
    (α : V 3 → ℝ) (a : ℝ) (β : ℕ → V 3 → ℝ) : Prop where
  converges {x} : 0 ≤ α x → α x ≤ a → ∀ᶠ y in 𝓝 x, TendsCAt k atTop β α y
  below {x} : α x < 0 → ∀ᶠ z in atTop ×ˢ 𝓝 x, β z.1 z.2 < 0
  above {x} : a < α x → ∀ᶠ z in atTop ×ˢ 𝓝 x, a < β z.1 z.2
  outer : ∀ᶠ n in atTop, ∀ x, R ≤ rad x → a < β n x

/-! ### Alignment hypotheses -/

structure Chamber (k : ℕ∞ω) (R : ℝ) (d : Data) (K : Set (V 4)) (S : Set (V 3))
    (g : V 4 → Mat 4 4) : Prop where
  compact : IsCompact S
  inner {x} : x ∈ S → tx 0 x ∈ K ∧ rad x < R
  vacuum {x} : x ∈ S → ∀ᶠ p in 𝓝 (tx 0 x),
    ContDiffAt ℝ k g p ∧ Sliced (g p) ∧ Coord.ricci g p = 0
  data {x} : x ∈ S → ∀ᶠ y in 𝓝 x, Coord.sliceData g 0 y = d y

def Matches (S : Set (V 3)) (g : V 4 → Mat 4 4) (c : Cap) : Prop :=
  ∀ x ∈ S, ∀ᶠ p in 𝓝 (tx 0 x), c.g p = g p ∧ c.Ω p = 1

/-! ### Stability and recoloring -/

/-- Ak1: perturbing quiet legs. -/
class Stability : Prop where
  past {k : ℕ} (hk : 20 ≤ k) {m R d c K v f}
      (leg : Past (k + 60 : ℕ) m R d c K v)
      (pert : Perturbs (k + 60 : ℕ) R d K f (fun _ _ => True)) :
      ∀ᶠ n in atTop, ∃ c' K' v', Past k m R (f n) c' K' v'
  smooth_past {m R d c K v f}
      (leg : Past 80 m R d c K v)
      (pert : Perturbs 80 R d K f (fun _ _ => True)) (sm : SmoothInputs R K f) :
      ∀ᶠ n in atTop, ∃ c' K' v', Past ∞ m R (f n) c' K' v'
  future {k : ℕ} (hk : 20 ≤ k) {m R d α a c K h f} {β : ℕ → V 3 → ℝ}
      (leg : Future (k + 60 : ℕ) m R d α a c K h)
      (pert : Perturbs (k + 60 : ℕ) R d K f (fun n x => 0 ≤ β n x))
      (band : BandPerturbation (k + 60 : ℕ) R α a β) :
      ∀ᶠ n in atTop, ∃ c' K' h', Future k m R (f n) (β n) a c' K' h'

class Recolor : Prop where
  past {k : ℕ∞ω} (hk : 2 ≤ k) (hk' : k ≤ ∞) {m R d c K v S g}
      (leg : Past (k + 10) m R d c K v)
      (ch : Chamber (k + 10) R d K S g) :
      ∃ c' K' v', Past k m R d c' K' v' ∧ Aligned m R c' ∧ Matches S g c'
  future {k : ℕ∞ω} (hk : 2 ≤ k) (hk' : k ≤ ∞) {m R d α a c K h S g}
      (leg : Future (k + 10) m R d α a c K h)
      (ch : Chamber (k + 10) R d K S g) :
      ∃ c' K' h', Future k m R d α a c' K' h' ∧ Aligned m R c' ∧ Matches S g c'

/-! ### Static edge API -/

class EdgeAPI : Prop where
  edgeWeight_pos {R : ℝ} (hR : 0 < R) (y) : 0 < edgeWeight R y
  contDiff_edgeWeight (R : ℝ) : ContDiff ℝ ∞ (edgeWeight R)
  physical {R : ℝ} (m) (hR : 0 < R) :
      (edge m R).physical =
        Coord.pullback (Static.bend m R) (Far.phys (Static.h m))
  Ω_pos_iff {R : ℝ} (m) (hR : 0 < R) (p) :
      0 < (edge m R).Ω p ↔ 0 < Static.bend m R p 0
  Ω_zero_iff {R : ℝ} (m) (hR : 0 < R) (p) :
      (edge m R).Ω p = 0 ↔ Static.bend m R p 0 = 0
  vacuum {m R p} (hR : 0 < R) (hz : Static.Zone m (Static.bend m R p))
      (hs : Sliced (Coord.pullback (Static.bend m R) (Static.h m) p)) :
      ∀ᶠ q in 𝓝 p, (edge m R).Vacuum ∞ q
  outflow {m R p} (hR : 0 < R) (hz : Static.Zone m (Static.bend m R p))
      (hs : Sliced (Coord.pullback (Static.bend m R) (Static.h m) p))
      (he : (edge m R).Ω p = 0) :
      Outflow (edge m R) (edge m R).Ω p
  pos_bottom {m R x} (hR : 20000 * m < R) (hx : Static.Outer m x) :
      0 < (edge m R).Ω (tx 0 x) ↔ rad x < 10 * R
  zero_bottom {m R x} (hR : 20000 * m < R) (hx : Static.Outer m x) :
      (edge m R).Ω (tx 0 x) = 0 ↔ rad x = 10 * R
  inner {m R x} (hR : 20000 * m < R) (hx : Static.Outer m x) (hr : rad x < 2 * R) :
      (∀ᶠ p in 𝓝 (tx 0 x), (edge m R).Ω p = 1) ∧
        Coord.sliceData (edge m R).physical 0 x = Data.schwarzschild m x
  vacuum_bottom {m R x} (hR : 20000 * m < R) (hx : Static.Outer m x)
      (hr : rad x ≤ 10 * R) :
      ∀ᶠ p in 𝓝 (tx 0 x), (edge m R).Vacuum ∞ p

/-! ### Dividing Weyl -/

class WeylAPI : Prop where
  divided {c : Cap} {k p} (hc : c.Vacuum k p) (hk : 2 ≤ k) :
      Coord.weyl c.g p = c.Ω p • c.d p
  congr {c c' : Cap} {k p} (hc : c.Vacuum k p) (hc' : c'.Vacuum k p)
      (hg : c.g =ᶠ[𝓝 p] c'.g) (hΩ : c.Ω =ᶠ[𝓝 p] c'.Ω) :
      c.d =ᶠ[𝓝 p] c'.d

/-! ### Generator flow to the cuts -/

def ray (c : Cap) (f : V 4 → ℝ) (p : V 4) : V 4 :=
  (Coord.gradUp c.g f p 0)⁻¹ • Coord.gradUp c.g f p

/-- A generator of the level set of `f` through `p`, parametrized by time. -/
structure Generator (c : Cap) (K : Set (V 4)) (f : V 4 → ℝ)
    (p : V 4) (T : ℝ) (γ : ℝ → V 4) : Prop where
  hit : γ (p 0) = p
  span : p 0 ∈ Icc 0 T
  stays : ∀ t ∈ Icc 0 T, γ t ∈ K
  time : ∀ t ∈ Icc 0 T, γ t 0 = t
  level : ∀ t ∈ Icc 0 T, f (γ t) = f p
  deriv : ∀ t ∈ Icc 0 T, HasDerivAt γ (ray c f (γ t)) t

class FlowAPI : Prop where
  /-- Each band generator goes from bottom to Scri. -/
  band {k c K h a p} (hk : 2 ≤ k)
      (cap : FutureShape k c K h a)
      (cd : ∀ x ∈ K, ContDiffAt ℝ 1 c.g x ∧ ContDiffAt ℝ 1 c.Ω x ∧ Sliced (c.g x))
      (hp : p ∈ K) (hh : h p ≤ a) :
      ∃ T γ, Generator c K h p T γ ∧ c.Ω (γ T) = 0 ∧
        ∀ t ∈ Ico 0 T, 0 < c.Ω (γ t)
  /-- Each Scri generator in `h ≥ b` goes from bottom to the cut `h = b`. -/
  scri {k c K h a p b} (hk : 2 ≤ k)
      (cap : FutureShape k c K h a)
      (cd : ∀ x ∈ K, ContDiffAt ℝ 1 c.g x ∧ ContDiffAt ℝ 2 c.Ω x ∧ Sliced (c.g x))
      (hp : p ∈ K) (hΩ : c.Ω p = 0) (hb : b ∈ Icc 0 a) (hh : b ≤ h p) :
      ∃ T γ, Generator c K c.Ω p T γ ∧ h (γ T) = b ∧
        ∀ t ∈ Ico 0 T, b < h (γ t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet

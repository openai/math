module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Old addresses

Address readout along a compact piece of optical hypersurface in slice time.
Data for this piece and its markings are `Web`; used also for the limit where the
top is at a null boundary in a conformal metric.

Two kinds of continuity enter when choosing the pulse. In the extrapolation
to null infinity the normalized generator vector fields agree along the shorter
generators. In perturbing finite slabs we have regularity through the entire piece.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise

/-- Bi-Lipschitz bijection of the unit sphere. -/
structure SphereIso (a : V 3 → V 3) : Prop where
  bij : BijOn a {n | rad n = 1} {n | rad n = 1}
  bounds : ∃ C > 0, ∀ ⦃m n⦄, rad m = 1 → rad n = 1 →
    dist (a m) (a n) ≤ C * dist m n ∧ dist m n ≤ C * dist (a m) (a n)

/-- `K` is just the horizon. Defining functions `h` for horizon (optical)
and `f` for its endpoint section. `top n` is the point there with label `n`. -/
structure Web where
  G : V 4 → Mat 4 4
  h : V 4 → ℝ
  K : Set (V 4)
  f : V 4 → ℝ
  top : V 3 → V 4

namespace Web
variable (w : Web)

abbrev ray := Eikonal.direction w.G w.h
def flow := odeC (w.ray ∘ Prod.snd)
def foot (p : V 4) : V 4 := w.flow.flow (p 0) p 0

def addr (n : V 3) : V 3 := dir (sp (w.foot (w.top n)))

/-- Intrinsic conditions on K. -/
structure Regular : Prop where
  compact : IsCompact w.K
  local_iff ⦃p⦄ : p ∈ w.K → ∀ᶠ q in 𝓝 p, q ∈ w.K ↔ 0 ≤ q 0 ∧ w.h q = 0 ∧ w.f q ≤ 0
  solution ⦃p⦄ : p ∈ w.K → Eikonal.Solution w.G w.h p
  face ⦃p⦄ : p ∈ w.K → w.f p = 0 →
    ContDiffAt ℝ 1 w.f p ∧ 0 < fderiv ℝ w.f p (w.ray p)
  inside ⦃p⦄ : p ∈ w.K → w.f p < 0 → ∀ᶠ q in 𝓝 p, w.f q < 0

/-- On the bottom the angle of the point is used as label. -/
structure Valid : Prop extends w.Regular where
  bot : ∃ sec : V 3 → ℝ,
    (∀ ⦃n⦄, rad n = 1 → 0 < sec n ∧ ContDiffAt ℝ 1 sec n) ∧
    (fun n => tx 0 (sec n • n)) '' {n | rad n = 1} = {p ∈ w.K | p 0 = 0}
  top_bij : BijOn w.top {n | rad n = 1} {p ∈ w.K | w.f p = 0}
  top_cd ⦃n⦄ : rad n = 1 → ContDiffAt ℝ 1 w.top n
  top_inv ⦃n⦄ : rad n = 1 → ∃ φ : V 4 → V 3, ContDiffAt ℝ 1 φ (w.top n) ∧
    ∀ᶠ m in 𝓝 n, rad m = 1 → φ (w.top m) = m

end Web

class WebAPI : Prop where
  reach {w : Web} {p} (h : w.Regular) (hp : p ∈ w.K) :
    ∃ γ, Eikonal.Reach w.G w.h 0 p γ ∧ MapsTo γ (uIcc 0 (p 0)) w.K

  sphere {w : Web} (h : w.Valid) : SphereIso w.addr

  tends {ι : Type} {l : Filter ι} {w : Web} {W : ι → Web} (h : w.Valid)
      (hG : ∀ p ∈ w.K, TendsCAt 2 l (fun i => (W i).G) w.G p)
      (hh : ∀ p ∈ w.K, TendsCAt 2 l (fun i => (W i).h) w.h p)
      {n} (hn : rad n = 1) (ht : TendsCAt 1 l (fun i => (W i).top) w.top n) :
    TendsCAt 1 l (fun i => (W i).addr) w.addr n

  extrapolate {ι : Type} {l : Filter ι} {w : Web} {W : ι → Web} (h : w.Valid)
      (hW : ∀ᶠ i in l, (W i).Valid ∧ ∀ p ∈ (W i).K, (W i).ray =ᶠ[𝓝 p] w.ray)
      {n} {x : ι → V 3} (hn : rad n = 1) (hx : ∀ᶠ i in l, rad (x i) = 1)
      (ht : Tendsto (fun i => (W i).top (x i)) l (𝓝 (w.top n))) :
    Tendsto (fun i => (W i).addr (x i)) l (𝓝 (w.addr n))

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

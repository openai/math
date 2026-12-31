module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFWeave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFKinematics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFHuntDispatch

/-!
# Two localized and two pure slots

Estimates to use for the mixed row solve in reflective proof (ADS hcell).
This combination comes up in testing the linearized operator: both the
unknown and the test are mixed, and the base solution contributes two
pure packets.

* `Streamer`: a packet with both helicities on a single ruling.
* `OfficeTheory`: interaction estimate for two localized packets with
two streamers, in terms of angular delays. The localized packets should
themselves be on rulings complementary to those of both streamers. All
geometry frozen at one ray per localized packet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Pack ZoomCalc Hunt

variable [Zoom]

structure Streamer where
  L : Line
  g : Fin 2 → K → K
  u : Fin 2 → Pattern KC
  /-- Reference frequency, after taking out the ℓ⁻² factor. -/
  f : K → K

namespace Streamer

variable (s : Streamer)

def packet (ℓ : K) : Rad :=
  s.L.render ℓ s.g s.u

def leaf (j : Fin 2) : Leaf := ⟨s.L, j, s.g j, s.u j⟩

def post (ψ : K) : Post := ⟨s.L, ψ, s.f ψ⟩

def mass (ψ : K) : K :=
  ∑ j, (s.leaf j).f ψ * (kip2 (s.u j ψ) (s.u j ψ)).re

structure Easy (r m : ℝ) (ℓ : K) : Prop where
  leaf (j) : (s.leaf j).Easy r m ℓ
  gap (j) : Price (r-m) (s.f - (s.leaf j).f)

end Streamer

/-- Drop frequency information. Only
the center and radius enter separation. -/
def Line.shapeBowl (L : Line) : Bowl :=
  ⟨L.τ, L.β, fun _ => 0⟩

/-- Profiling delay to caller. Geometry uses only `L` parameters. -/
def Fabric.delay (k : Fabric) (ℓ : K) (L M : Line) (m : K → K) (ψ : K) : K :=
  match k with
  | .flat => flatDelay ℓ L.shapeBowl M.shapeBowl m ψ
  | .through => thruDelay m ψ

def Fabric.box (k : Fabric) : Rad → Rad → Rad → Rad → KC :=
  match k with
  | .flat => afO 0
  | .through => throughBox

/-- The input budget for a localized packet. -/
def Hunt.Arrow.Easy (x : Arrow) (m : ℝ) : Prop :=
  x.Mild m ∧ Price (-m) x.tile

/-!
In `Office` both `x` and `z` are localized mixed slots, `z` a bra,
and `s` and `t` are pure packets. We expect a contribution only if
x,z are paired, s=t and the posts of x,z are close. We include a few
off-diagonal estimates, suitable to be used in case word/frequency
separation forces this scenario.
-/

/-- Resolution exponent to test whether a pairing can contribute. -/
def oblique (r m : ℝ) : ℝ := r - 10^40*m

structure Outlying (m : ℝ) (x z : Post) (s t : Streamer) : Prop where
  split : SplitTwo m x.L z.L s.L t.L
  /-- Mixed versus pure rays fail to overlap even in *frequency*.
  (Here stated for equal direction only.) -/
  xs : Low m (x.f - s.f x.α)
  xt : Low m (x.f - t.f x.α)
  zs : Low m (z.f - s.f z.α)
  zt : Low m (z.f - t.f z.α)

/-- Estimates for mixed testers. `s.packet` `t.packet` are streamers. -/
structure OfficeAPI (r m : ℝ) (ℓ : K) : Prop where
  skip {x z : Arrow} {s t : Streamer} :
    x.Easy m → z.Easy m → s.Easy r m ℓ → t.Easy r m ℓ →
    Outlying m x.post z.post s t → ∀ k : Fabric,
      let x' := x.signal ℓ
      let z' := z.signal ℓ
      let a := s.packet ℓ
      let b := t.packet ℓ
      Price (3*r-floss m) (k.box a x' z' b) ∧
      Price (3*r-floss m) (k.box a b z' x') ∧
      ((¬ Near (oblique r m) x.post z.post ∨ (∀ ψ, Low m (s.f ψ - t.f ψ))) →
        Price (3*r-floss m) (k.box x' a z' b))
  face {x z : Arrow} {s : Streamer} :
    x.Easy m → z.Easy m → s.Easy r m ℓ →
    x.post = z.post → Outlying m x.post z.post s s →
    Low m (z.post.L.shapeBowl.span s.L.shapeBowl) →
    ∀ k : Fabric,
      let x' := x.signal ℓ
      let z' := z.signal ℓ
      let a := s.packet ℓ
      Price (2*r-floss m) (k.box x' a z' a -
        (z.post.f / ℓ^2 * k.delay ℓ z.post.L s.L s.mass z.post.α) • kip2 z' x')
  inner {x z : Arrow} :
    x.Easy m → z.Easy m → x.post.L.frm = z.post.L.frm →
    Price (3*r-floss m) (kip2 (z.signal ℓ) (x.signal ℓ)) ∧
    (¬ Near (oblique r m) x.post z.post → kip2 (z.signal ℓ) (x.signal ℓ) = 0)

class OfficeTheory : Prop where
  office : ∀ [Zoom] {r m : ℝ} {ℓ : K}, Margin r m ℓ → 0 < m → OfficeAPI r m ℓ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

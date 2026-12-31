module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Capsule

/-!
# Capsule charts

Reflecting proof (ADS G-end). Basic coordinate properties used for
compatibility of the leg equations with the badge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

open AxK
variable [Capsule]

/-- Image of the yard. -/
def patio (σ : Bool) : Set (KV 4) :=
  {x | High (c 174) (x 0 + branch σ - K.pi / 2) ∧ High (c 174) (chi x - K.pi / 2)}

/-- Critical discs in the badge. -/
def hoops (p : ℝ) (x : KV 4) : Set (KV 4) :=
  badge ∩ disc p x

/-- Wall parametrization. -/
def mark (q : K) (n : KS2) : KV 4 :=
  let u := Lens.cut n + Pulse.pitch * q
  rot (yaw * u) (ktx (lam * u) ((K.pi / 2) • n.1))

structure Match (σ : Bool) (x : KV 4) : Prop where
  yard : x ∈ Capsule.yard
  patio : disk σ x ∈ patio σ
  back : enter σ (disk σ x) = x
  chi : chi (disk σ x) = srad x
  scale : kZ (disk σ x) = omega x
  aim : rayUnit (disk σ x) = aim x
  jac : Cal.Jac (enter σ) (disk σ x) * Cal.Jac (disk σ) x = 1

structure AtMark (q : K) (n : KS2) : Prop where
  badge : mark q n ∈ badge
  wall : z (mark q n) = 0
  offset : offset (mark q n) = q
  aim : aim (mark q n) = n

class Theory : Prop where
  yard_wide {x} : x ∈ yard → disc (c 174) x ⊆ yard
  patio_wide {σ x} : x ∈ patio σ → disc (c 174) x ⊆ patio σ
  patio_moat (σ) : patio σ ⊆ moat
  disk (σ) {x} : x ∈ yard → Match σ x
  enter {σ x} : x ∈ patio σ →
    enter σ x ∈ yard ∧ Capsule.disk σ (enter σ x) = x
  disk_satin (σ) : Satin (fun _ => Capsule.disk σ)
  jac_satin (σ) : Satin (fun _ => Cal.Jac (Capsule.disk σ))
  inv_satin (σ) : Satin (fun _ x => Cal.Jac (Capsule.enter σ) (Capsule.disk σ x))
  enter_regular (σ) : RegularZ 0 (Capsule.enter σ) (patio σ)
  aim_regular : RegularZ 0 aim yard

  offset_regular : RegularZ (1 + 3 * a₁ / 5) offset yard

  badge_yard : badge ⊆ yard
  badge_wide {x} : x ∈ badge → disc (s 860) x ⊆ badge
  mark {q} (hq : Price 0 q) (n) : AtMark q n
  mark_eq {x} (hx : x ∈ badge) (he : z x = 0) :
    Capsule.mark (offset x) (aim x) = x
  mark_lifts : LiftsOn (Function.uncurry Capsule.mark) ({q | Price 0 q} ×ˢ Set.univ)
  mark_arc {p} : 1 + 3 * a₁ / 5 ≤ p → p ≤ 1 + a₁ →
    ∀ q, Price 0 q → ∀ n,
      let D := kBall 0 q ×ˢ kBall p n
      let f := Function.uncurry Capsule.mark
      Hol f D ∧ Set.MapsTo f D (hoops p (f (q,n)))

  on_rim {ξ} (hξ : Vol ξ) {σ θ x} (hx : (θ,x) ∈ rect σ true ξ)
      (hr : High (c 174) (chi x - K.pi / 2)) :
    x ∈ patio σ
  hits {ξ} (hξ : Vol ξ) (σ θ) {x} (hx : x ∈ badge) :
    (θ, Capsule.disk σ x) ∈ rect σ true ξ ∧
    Price (s 859) (off σ true ξ θ (Capsule.disk σ x) - offset x)
  off_wall {ξ} (hξ : Vol ξ) (σ θ) {x} (hx : x ∈ yard) (he : z x = 0) :
    off σ true ξ θ (Capsule.disk σ x) = offset x
  on_badge {ξ} (hξ : Vol ξ) {σ θ x} (hx : (θ,x) ∈ rect σ true ξ)
      (hr : High (s 860) (chi x - K.pi / 2)) :
    Capsule.enter σ x ∈ badge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule

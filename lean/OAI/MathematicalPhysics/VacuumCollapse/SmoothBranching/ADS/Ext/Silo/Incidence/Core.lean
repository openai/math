module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Mask

/-!
# Incidence repair

At an incidence (glancing interaction), peeling can break the
plate fit. This file specifies the repair theorem (`Theory.repair`).
Compare ADS.

We are in the zoom field. The correction moves only the spatial
canonical map of a plate. It achieves a prescribed change of target
**exactly** off a waste set. That change must be supported on the
"hazy" directions, where we don't know that peeling preserved the
fit, and must be small. Rays from these directions are certified
to reach the waste.

The certificate interface (`Permit`) asks only for the geometry of
*nominal* rays. To propagate the actual rays, we use stability of
their ODEs in adapted frames. For repair, we dispatch the prescribed
change along actual rays, taper it to zero inside the waste, integrate
to get a primitive, and perform a canonical homotopy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Incidence

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Set Filter

open Plate

section
variable [Zoom]

/-- Hazy directions, routing region, and dispatch schedule. -/
structure Plan where
  /-- Higher = more hazy. -/
  haze : Family K
  /-- Travel to a release window. -/
  τ : Family K
  /-- Length of release window. -/
  l : K
  /-- Travel ceiling. -/
  T : K
  /-- Region for all the travel. -/
  route : K → Set (Pt K)
  /-- Where the error can be dumped. -/
  waste : K → Set (Pt K)

def Plan.releases (π : Plan) (v : K) (z : Pt K) (t : K) : Prop :=
  t ∈ Icc (π.τ v z) (π.τ v z + π.l)

/-- Nominal ray with a moving frame of controlled cost.
Time is scaled to `[0,1]` (flight time `t`). Radius exponent `d` gives
leeway around the ray; the launch point need not be exactly on the ray. -/
structure Flight (b : ℝ) (N : Family K) (π : Plan) (v : K) (z : Pt K) (t : K) where
  ξ : K → Pt K
  J : K → Pt K →ₗ[K] Pt K
  J' : K → Pt K →ₗ[K] Pt K
  Ji : K → Pt K →ₗ[K] Pt K
  c : ℝ
  d : ℝ
  c_pos : 0 < c
  radius_pos : 10 * c ≤ d
  radius_le : d ≤ b
  starts : Price (d + 5 * c) (z - ξ 0)
  flies : ∀ s ∈ Ioo 0 1, HasDifZ ξ s 1 (t • Plate.charVec (N v) (ξ s))
  lifts : LiftsOn ξ (Icc 0 1)
  band : ∀ s ∈ Icc 0 1, ξ s ∈ Plate.band
  routes : ∀ s ∈ Icc 0 1, disc d (ξ s) ⊆ π.route v
  wastes : π.releases v z t → disc d (ξ 1) ⊆ π.waste v
  left : ∀ s ∈ Icc 0 1, ∀ u, Ji s (J s u) = u
  right : ∀ s ∈ Icc 0 1, ∀ u, J s (Ji s u) = u
  price_J : ∀ s ∈ Icc 0 1, ∀ u, Price 0 u → Price (-c) (J s u)
  price_Ji : ∀ s ∈ Icc 0 1, ∀ u, Price 0 u → Price (-c) (Ji s u)
  dif_J : ∀ s ∈ Ioo 0 1, ∀ u, HasDifZ (fun r => J r u) s 1 (J' s u)
  lifts_J : ∀ u, LiftsOn (fun s => J s u) (Icc 0 1)
  lifts_J' : ∀ u, LiftsOn (fun s => J' s u) (Icc 0 1)
  lifts_Ji : ∀ u, LiftsOn (fun s => Ji s u) (Icc 0 1)
  /-- Controlled nominal Jacobian in the moving frame.
  E.g. Jacobi columns with small variation of the linearization
  within this tube. The estimate is *not* just a price. -/
  soft : ∃ C : ℝ, ∀ s ∈ Icc 0 1, ∀ x ∈ disc d (ξ s), ∀ u, Cart.size u ≤ 1 →
    Cart.size (Ji s (t • difZ (Plate.charVec (N v)) x (J s u) - J' s u)) ≤ K.real C

/-- Geometry certificate. This is used with `N` regular. -/
structure Permit (b : ℝ) (N : Family K) (π : Plan) : Prop where
  pos : 0 < b
  haze : Joint0 b π.haze
  schedule : Joint0 b π.τ
  l_pos : 0 < π.l
  l_low : Low b π.l
  l_price : Price (-b) π.l
  T_pos : 0 < π.T
  T_price : Price (-b) π.T
  schedule_ok : ∀ v z, z ∈ band → 0 < π.haze v z →
    0 ≤ π.τ v z ∧ π.τ v z + π.l ≤ π.T
  flight : ∀ v z, z ∈ band → 0 < π.haze v z →
    ∀ t ∈ Icc 0 (π.τ v z + π.l), Nonempty (Flight b N π v z t)

instance : Zero Plan := ⟨⟨0, 0, 1, 1, fun _ => ∅, fun _ => ∅⟩⟩

theorem permit_zero {b : ℝ} (hb : 0 < b) (N : Family K) : Permit b N 0 where
  pos := hb
  haze := Joint0.zero hb.le
  schedule := Joint0.zero hb.le
  l_pos := one_pos
  l_low := ExactPrice.one.low.mono hb.le
  l_price := Price.one.mono (neg_nonpos.mpr hb.le)
  T_pos := one_pos
  T_price := Price.one.mono (neg_nonpos.mpr hb.le)
  schedule_ok := fun _ _ _ h => (lt_irrefl (0 : K) h).elim
  flight := fun _ _ _ h => (lt_irrefl (0 : K) h).elim

end

/-- Repair theorem (assembly contract).
Input `D` can cut off the target discrepancy. `w` is a width,
`p` an error exponent (large). The comparison with the nominal Hamiltonian needs the weaker price
`10^8*w`, but on the routing region, not just at incidence.
No erosion or movement of the good set is required of the caller. -/
class Theory : Prop where
  repair : ∀ [Zoom] {b w p : ℝ} {N : Family K} {π : Plan} {P : Suite K} {D : Family K},
    Permit b N π → b ≤ w → 10^9 * w ≤ p →
    Joint w N → Works w P →
    (∀ v z, z ∈ band → z ∈ π.route v →
      Price (10^8 * w) ((P v).target z - N v z)) →
    Joint w D → (∀ v, Paid p (D v)) →
    (∀ v z, z ∈ band → D v z ≠ 0 → 1/1000 ≤ π.haze v z) →
    ∃ P' : Suite K,
      Works (10^8 * w) P' ∧
      (∀ v, (P' v).H = (P v).H) ∧
      (∀ v, Paid (p - 10^8 * w) ((P' v).S - (P v).S)) ∧
      (∀ v, Paid (p - 10^8 * w) ((P' v).target - (P v).target)) ∧
      (∀ v z, z ∈ band → z ∉ π.waste v →
        (P' v).target z = (P v).target z + D v z) ∧
      (∀ v z, z ∈ band → z ∉ π.route v →
        (∀ᶠ y in nhdsZ z, (P v).S y = 0) → (P' v).S z = 0) ∧
      (∀ vs t, Stays P vs t → Holds D vs t → Holds π.τ vs t → Stays P' vs t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Incidence

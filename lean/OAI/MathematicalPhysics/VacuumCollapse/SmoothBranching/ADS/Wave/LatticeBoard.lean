module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PriceTide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLeading
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Boarding

Reflecting proof; cf. ADS station synthesis and mechanics.
Transport between the small station neighborhood and deck conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom] [Loft]

namespace Sh

variable {ext : Bool} {r : ℝ} {x y : Sh}

theorem Near.stays (hx : x.Near ext r) : Loft.tray.Stays r x.lam :=
  fun i h => (hx.fits.mobile i h).2

variable [Vapor] [Through] [RawAD]

theorem Near.occ (hx : x.Near ext r) : x.lam ∈ occPool :=
  Degree.occ_mem hx.fits.lam hx.ledger.lam

theorem Near.amp (hx : x.Near ext r) : x.z ∈ ampPool :=
  hx.occ.root

theorem Near.cabin (hx : x.Near ext r) (ω : K) : (x.sloop ω).Cabin :=
  ⟨hx.ledger.scales.mono (by price []),
   (eye_X.price hx.ledger.price).mono (by price []),
   hx.ledger.d0.price.mono (by price [])⟩

variable {ω : K}

theorem Near.rot (hx : x.Near ext r) (hω : Price 0 ω) :
    Price (-Vv - 2 * Jj) (x.sloop ω).speed.Ω := by
  have ha : Price 0 axisZ := by
    intro i
    unfold axisZ
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  exact ((hω.mul hx.ledger.rate.price).smul ha).mono (by price [])

theorem Near.speed (hx : x.Near ext r) (hω : Price 0 ω) :
    Price (-c 111) (x.sloop ω).speed := by
  obtain ⟨h,_,g⟩ := Speed.price_iff.mp hx.ledger.speed
  exact Speed.price_iff.mpr ⟨h,(hx.rot hω).mono (by price []),g⟩

theorem Safe.ridge (hx : x.Safe ext r) (hω : Price 0 ω) : (x.sloop ω).Ridge where
  primary := hx.near.ledger.primary
  ordinary {i} hi h := by
    have l := hx.near.ledger
    refine ⟨l.scales i, ?_⟩
    change Low _ (x.u i)
    simpa only [neg_neg, inv_inv] using (l.ordinary hi).inv (inv_ne_zero h)
  rotation := hx.near.rot hω
  size := (eye_X.price hx.near.ledger.price).mono (by price [])
  near := by
    refine ⟨0, ?_⟩
    simp only [zero_dotProduct, KC.phase_zero, one_smul]
    exact ((eye_X.price hx.small) 0).mono (by price [])

/-! ## Motions -/

theorem move {x : K → Sh} (hx : Arc x) (h : Set.MapsTo x delta (yard ext r)) :
    Boat.Move (fun t => (x t).day) :=
  let ht := RawAD.travel hx h
  ⟨ht.grid, ht.speed, eye_X.arc hx⟩

theorem sloop_move {x : K → Sh} (hx : Arc x) (h : Set.MapsTo x delta (yard ext r))
    {ω : K → K} (hω : Arc ω) :
    Boat.Move (fun t => (x t).sloop (ω t)) := by
  have ht := RawAD.travel hx h
  obtain ⟨ha,_,hc⟩ := Speed.arc_iff.mp ht.speed
  exact ⟨ht.grid,
    Speed.arc_iff.mpr ⟨ha, (hω.mul ht.rate).smul (.const _), hc⟩, eye_X.arc hx⟩

variable [ArcTheory] [HullLaw] [LoftLaws] {p : ℝ}

theorem Near.lip_q (hx : x.Near ext r) (hy : y.Near ext r) (hp : Price p (x-y)) :
    Price (p - apron) (x.q - y.q) := by
  rw [← zero_add (p - apron)]
  exact hx.lip hy hp (fun z => z.q)
    (fun _ ha h => (RawAD.travel ha h).grid.arc.1)
    (fun _ h => h.ledger.grid.q_price)

theorem Near.lip_u (hx : x.Near ext r) (hy : y.Near ext r) (hp : Price p (x-y)) :
    Price (Vv + (p - apron)) (x.u - y.u) :=
  hx.lip hy hp (fun z => z.u)
    (fun _ ha h => (RawAD.travel ha h).grid.arc.2)
    (fun _ h => h.ledger.scales)

theorem Near.day_near (hx : x.Near ext r) (hy : y.Near ext r) (hp : Price p (x-y)) :
    x.day.Near y.day (p - c 113) where
  q := (hx.lip_q hy hp).mono (by price [])
  u := (hx.lip_u hy hp).mono (by price [])
  speed :=
    have h := hx.lip hy hp
      (fun z => (z.speed.d0, z.speed.Ω, z.speed.ν.val))
      (fun _ ha g => Speed.arc_iff.mp (RawAD.travel ha g).speed)
      (fun _ g => Speed.price_iff.mp g.ledger.speed)
    (Speed.price_iff.mpr h).mono (by price [])
  x := (eye_X.price hp).mono (by price [])

end Sh

namespace Sh
variable [Vapor] [Through] [RawAD] [LoftLaws] {ext : Bool} {r : ℝ} {x : Sh} {ω : K}

theorem Near.deck (hx : x.Near ext r) (hω : Price 0 ω) :
    (x.sloop ω).Deck Loft.tray ext r where
  tier := acres_tier hx.tier
  nosat := LoftLaws.primary
  valid i _ := (LoftLaws.valid i).mono (by price [])
  full i := (LoftLaws.valid i).fits.mono (by price [])
  drop i := (LoftLaws.drop i).mono hx.tier.1
  fits := hx.fits.X
  absent i h := ((hx.ledger.u_pos i).ne' h).elim
  reg := hx.ledger.grid.mono (by price [])
  x_price := (eye_X.price hx.ledger.price).mono (by price [])
  speed_price := (hx.speed hω).mono (by price [])
  primary := (hx.ledger.u_pos 0).ne'
  start := hx.ledger.output.dial.zero

theorem Near.day_deck (hx : x.Near ext r) :
    x.day.Deck Loft.tray ext r := by
  rw [← sloop_one]
  exact hx.deck .one

end Sh

theorem Boat.Ridge.inflate [FitTheory]
    {v : Boat} {c : Tray} {e : Bool} {p : ℝ} (h : v.Ridge) (hv : v.Deck c e p)
    {z} (hz : Price 0 z) : (v.inflate z).Ridge where
  primary := h.primary
  ordinary hi := h.ordinary hi
  rotation := h.rotation
  size := Bank.price_inflate hz h.size
  near := by rw [hv.inflate_primary]; exact h.near

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

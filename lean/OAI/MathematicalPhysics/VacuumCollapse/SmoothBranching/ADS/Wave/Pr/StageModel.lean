module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeHull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Model
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Engine.Solve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Inversion of the leading model with fixed increments

See `Price.Model` for the equations.

* Wallets here enforce liftability and bandwidth. Unlike in the main lattice
  solve, we neither require slow variation nor impose a slice. We encode the
  satellite start restrictions by a cone.
* `ModelLaw`: regularity and linearization of the leading model.
* `advance_model`: solve the leading linear packet and scalar rows together, then
  deal with angular moments and torque, allowing some bandwidth increase.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Engine

variable [Request] [Design] [Block] [Loom] [Loft]

/-! ## Wallets -/

class GradeLaw : Prop where
  ticket {ext r} : r ∈ acres → IsWallet (fun p x => Ticket.Fits ext r x ∧ Price p x)
  ticket_mono {ext ext' r r' x} : r ∈ acres → r' ∈ acres →
    Ticket.Fits ext r x → ext ≤ ext' → r ≤ r' → Ticket.Fits ext' r' x
  loss {ext r} : r ∈ acres → IsWallet (fun p x => Loss.Fits ext r x ∧ Price p x)
  loss_mono {ext ext' r r' x} : r ∈ acres → r' ∈ acres →
    Loss.Fits ext r x → ext ≤ ext' → r ≤ r' → Loss.Fits ext' r' x
  cone (room : Room) : Engine.Cone (Ticket.Cone room)

section
variable [GradeLaw]

namespace Ticket

def wallet (ext : Bool) (r : ℝ) : Wallet Ticket :=
  walletWhere (fun p x => Fits ext r x ∧ Price p x)

variable {ext ext' : Bool} {r r' p : ℝ} {x : Ticket}

theorem wallet_iff (hr : r ∈ acres) :
    wallet ext r p x ↔ Fits ext r x ∧ Price p x :=
  walletWhere_iff (GradeLaw.ticket hr)

theorem fits_of_has (hr : r ∈ acres) (h : (wallet ext r).Has x) : Fits ext r x :=
  let ⟨_, hx⟩ := h
  ((wallet_iff hr).mp hx).1

theorem wallet_le (hr : r ∈ acres) (hs : r' ∈ acres) (he : ext ≤ ext') (hrs : r ≤ r') :
    wallet ext r ≤ wallet ext' r' := by
  intro _ _ hx
  rw [wallet_iff hr] at hx
  exact (wallet_iff hs).mpr ⟨GradeLaw.ticket_mono hr hs hx.1 he hrs, hx.2⟩

theorem wallet_mono (ext : Bool) : MonotoneOn (wallet ext) acres :=
  fun _ hr _ hs => wallet_le hr hs le_rfl

end Ticket

namespace Loss

def wallet (ext : Bool) (r : ℝ) : Wallet Loss :=
  walletWhere (fun p x => Fits ext r x ∧ Price p x)

variable {ext ext' : Bool} {r r' p : ℝ} {x : Loss}

theorem wallet_iff (hr : r ∈ acres) :
    wallet ext r p x ↔ Fits ext r x ∧ Price p x :=
  walletWhere_iff (GradeLaw.loss hr)

theorem fits_of_has (hr : r ∈ acres) (h : (wallet ext r).Has x) : Fits ext r x :=
  let ⟨_, hx⟩ := h
  ((wallet_iff hr).mp hx).1

theorem wallet_le (hr : r ∈ acres) (hs : r' ∈ acres) (he : ext ≤ ext') (hrs : r ≤ r') :
    wallet ext r ≤ wallet ext' r' := by
  intro _ _ hx
  rw [wallet_iff hr] at hx
  exact (wallet_iff hs).mpr ⟨GradeLaw.loss_mono hr hs hx.1 he hrs, hx.2⟩

theorem wallet_mono (ext : Bool) : MonotoneOn (wallet ext) acres :=
  fun _ hr _ hs => wallet_le hr hs le_rfl

end Loss

end

/-! ## Bounds -/

variable [Vapor] [Keys] [Tide] [Through]

class ModelLaw : Prop where
  /-- Model regularity on each tier. -/
  regular (ext) {r} (hr : r ∈ acres) :
    OnBall (Ticket.wallet ext r) (Loss.wallet ext r)
      (c 46) (-(c 49 : ℝ)) model origin
  /-- Linearization on the wallet space. -/
  derivative {ext r} (hr : r ∈ acres) {v} (hv : (Ticket.wallet ext r).Has v) :
    difZ model origin v = L v
  /-- Induced level changes. -/
  level_ok {ds} : Lifts ds → Price 0 ds →
    Lifts (level ds) ∧ Price (-(c 49 : ℝ)) (level ds)

variable [ml : ModelLaw] [ArcTheory]
include ml

variable {ext : Bool} {room : Room} {r r' p : ℝ} {v w : Ticket} {y : Loss}

theorem L_add (hr : r ∈ acres)
    (hv : (Ticket.wallet ext r).Has v) (hw : (Ticket.wallet ext r).Has w) :
    L (v + w) = L v + L w := by
  rw [← ml.derivative hr (hv.add hw), ← ml.derivative hr hv, ← ml.derivative hr hw]
  exact (ml.regular ext hr).difZ_add Wallet.ball_self hv hw

theorem L_smul (hr : r ∈ acres)
    (hv : (Ticket.wallet ext r).Has v) (t : K) :
    L (t • v) = t • L v := by
  rw [← ml.derivative hr (hv.smul t), ← ml.derivative hr hv]
  exact (ml.regular ext hr).difZ_smul Wallet.ball_self hv t

theorem L_bound (hr : r ∈ acres)
    (hv : Ticket.wallet ext r p v) :
    Loss.wallet ext r (p - c 53) (L v) := by
  rw [← ml.derivative hr hv.has]
  exact ((ml.regular ext hr).derivative Wallet.ball_self hv).mono (by price [])

/-! ## The linear solve -/

variable [GradeLaw]

-- First solve the packet and scalar rows, without activation and
-- without changing aperture. Since local rank allows prescription
-- of site mass changes we have the freedom to solve both at once!

omit [ArcTheory] in
private theorem local_step [SiteTheory] [LocalRank]
    (room : Room) (hr : r ∈ acres) (hy : Loss.wallet ext r 0 y) :
    ∃ v ∈ Ticket.Cone room, Ticket.wallet ext r (-(c 54 : ℝ)) v ∧
      (L v).pack = y.pack ∧ (L v).scalar = y.scalar := by
  let ds : Site → K := fun _ => y.scalar
  have hs : Lifts ds := LiftsOn.const _
  obtain ⟨fy, py⟩ := (Loss.wallet_iff hr).mp hy
  obtain ⟨pq, ps, -, -⟩ := Loss.price_iff.mp py
  have pd : Price 0 ds := fun _ => ps
  obtain ⟨hl, pl⟩ := ml.level_ok hs pd
  have hp : -(c 49 : ℝ) ≤ 0 := by price []
  obtain ⟨v, fv, pv, hlam, hds, he⟩ :=
    LocalRank.solve hr fy.pack hs hl (pq.mono hp) (pd.mono hp) pl
  refine ⟨v, fun i => ?_, (Ticket.wallet_iff hr).mpr ⟨fv, pv⟩, ?_, ?_⟩
  · rw [hlam]
    exact ⟨le_rfl, fun _ => rfl⟩
  · funext i
    unfold L
    rw [hds]
    exact he i
  · simp only [L, hds, ds, Vapor.mass, siteZ_const, smul_eq_mul]
    exact mul_div_cancel_left₀ _ (add_pos Loom.N_pos one_pos).ne'

-- Then solve data in just the moment and axis rows; rescale to
-- allow for the cost of the first step.

private theorem angular_step [MomentSolve]
    (useRoom : room = .round ∨ room = .pay)
    (hr : r ∈ acres) (hr' : r' ∈ acres)
    (hl : room.lo ≤ r) (hrs : r < r') (hh : r' ≤ room.hi)
    (hy : Loss.wallet ext r p y) (hq : y.pack = 0) (hs : y.scalar = 0) :
    ∃ v ∈ Ticket.Cone room, Ticket.wallet ext r' (p - c 69) v ∧
      Loss.wallet ext r' (p + c 60) (L v - y) := by
  have h := hy.smul (Price.mon (-p))
  rw [neg_add_cancel, mon_neg] at h
  let z := (mon p)⁻¹ • y
  have hz : (⟨0, 0, z.moment, z.axis⟩ : Loss) = z :=
    Loss.ext (by simp [z, hq]) (by simp [z, hs]) rfl rfl
  obtain ⟨fz, pz⟩ := (Loss.wallet_iff hr).mp h
  obtain ⟨-, -, pm, pa⟩ := Loss.price_iff.mp pz
  obtain ⟨v, fv, pv, hv, he⟩ :=
    MomentSolve.solve useRoom hl hrs hh fz.moment fz.noCot pm pa
  have hw : Ticket.wallet ext r' (-(c 69 : ℝ)) v :=
    ((Ticket.wallet_iff hr').mpr ⟨fv, pv⟩).incl (Ticket.wallet_le hr' hr' bot_le le_rfl)
  have hd := ((L_bound hr' hw).has.sub (h.has.incl (Loss.wallet_le hr hr' le_rfl hrs.le)))
  have hb : Loss.wallet ext r' (c 60) (L v - z) :=
    (Loss.wallet_iff hr').mpr ⟨Loss.fits_of_has hr' hd, hz ▸ he⟩
  refine ⟨mon p • v, (GradeLaw.cone room).smul (mon_pos p).le hv, hw.smul (.mon p), ?_⟩
  rw [L_smul hr' hw.has]
  simpa only [smul_sub, z, smul_inv_smul₀ (mon_pos p).ne'] using hb.smul (.mon p)

/-- Approximate inversion, with arbitrary strict aperture increase. -/
theorem advance_model [SiteTheory] [LocalRank] [MomentSolve]
    (useRoom : room = .round ∨ room = .pay) (ext : Bool) :
    Advances (Ticket.wallet ext) (Loss.wallet ext) (Ticket.Cone room)
      room.lo room.hi (c 70) 1 (difZ model origin) := by
  intro r s hl hrs hh y hy
  have hr : r ∈ acres := ⟨room.lo_mem.1.trans hl, hrs.le.trans (hh.trans room.hi_mem.2)⟩
  have hs : s ∈ acres := ⟨hr.1.trans hrs.le, hh.trans room.hi_mem.2⟩
  obtain ⟨v, hv, hw, hq, hk⟩ := local_step room hr hy
  have h := L_bound hr hw
  obtain ⟨u, hu, hw', he⟩ := angular_step useRoom hr hs hl hrs hh
    ((hy.mono (show -(c 54 : ℝ) - c 53 ≤ 0 by price [])).sub h) (by simp [hq]) (by simp [hk])
  replace hw := hw.incl (Ticket.wallet_le hr hs le_rfl hrs.le)
  refine ⟨u + v, (GradeLaw.cone room).add hu hv,
    (hw'.mono (by price [])).add (hw.mono (by price [])), ?_⟩
  rw [ml.derivative hs (hw'.has.add hw.has), L_add hs hw'.has hw.has,
    add_sub_right_comm, sub_add]
  exact he.mono (by price [])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

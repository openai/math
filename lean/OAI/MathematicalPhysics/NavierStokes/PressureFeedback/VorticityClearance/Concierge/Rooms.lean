module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Hotel
public import OAI.Analysis.AsymptoticField.MovingDomain.KernelBoundsOnDiscs
public import OAI.Analysis.AsymptoticField.MovingDomain.RegularizedNewtonPotential
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Registering a workspace

Common proof of projection pricing and regularity on a rectangular spacetime
workspace, and packages (`Guest`, `FullGuest`) to get it and related bounds from kinematics.
Used both before and after clearance.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section
namespace PressureFeedback.VorticityClearance.Concierge

open Analysis.AsymptoticField MovingDomain Set Cadence HarmonicTransfer PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder (Day Hall)
open scoped FastCol FastVJet FastMatrix Matrix Matrix.Norms.Elementwise

variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [RP.BannerID]

/-!
## Aperture projection in spacetime

With the slice aperture and the motion slit theorem in hand,
the remaining work for a `Room.Developer` is joint regularity (including
offsets), and controlling that the motion price applies *without
loss*, at a **single** time-width.
-/

section
variable {r : Room} {Y : Film} {Z : ℝ} {m : ℕ}
  {T : (AsymptoticVector3 → AsymptoticVector3) → AsymptoticVector3 → AsymptoticVector3}

private theorem fare (hi : MovingDomain.Inset r.W r.core)
    (h : r.Studio Y Z) (hT : MovingDomain.CargoOp m T)
    (σ : Pitch) : r.Keeps (Y σ) T := by
  intro n hn hs t ht w hw A hA hp x hx
  have d := h.record.ok.clock
  have hl := (Inlage.prod d.openRep (h.record.ok.width t ht).region hi).lading hn hs
  have hm : MapsTo (fun s => t + s * w) MovingDomain.slit r.time :=
    fun _ a => d.mem ht (d.same_slit ht hw a)
  have hz := hm MovingDomain.zero_mem_slit
  have ha : RegularOn (fun s => t + s * w) MovingDomain.slit := .add (.const _) (.mul .id (.const _))
  have hb := (h.travel σ).reg.comp (ha.prod (.const x)) (fun _ a => ⟨hm a, hx⟩)
  rw [← mul_one A]
  refine hT.fare_emit_line (h.travel σ) hl ha hm
    (fun _ a => MovingDomain.fibre_prod_of_mem (hm a) _) hb
    (fun y hy => (h.vol σ _ ⟨hz, hy⟩).ge) hA zero_le_one hp ?_
  intro y hy _
  refine ⟨h.pairs σ t ht x hx y hy w hw, pow_le_one₀ (norm_nonneg _) ?_⟩
  exact um_sub (h.bound σ _ ⟨hz, hx⟩) (h.bound σ _ ⟨hz, hy⟩)

private theorem joint (hi : MovingDomain.Inset r.W r.core)
    (h : r.Studio Y Z) (hT : MovingDomain.CargoOp m T)
    {n} (hn : Fresh RP.banner (r.book Z) n) (hs : ∀ σ, MovingDomain.Inside r.S r.K (n σ)) :
    NearlyInternalOn (fun p => MovingDomain.pullOp T r.S (Y p.1) (n p.1) p.2) (univ ×ˢ r.S) := by
  let U := {q : Pitch × 𝓡 | q.2 ∈ r.time}
  let tie (f : Film) (p : (Pitch × 𝓡) × AsymptoticVector3) := f p.1.1 (p.1.2, p.2)
  have reg {f : Film} (hf : Fresh RP.banner (r.book Z) f) : RegularOn (tie f) (U ×ˢ r.W) :=
    (h.record.book.rules hf).joint.comp
      (.prod (.fst (.fst .id)) (.prod (.snd (.fst .id)) (.snd .id))) (fun _ a => ⟨trivial, a⟩)
  rcases r.time.eq_empty_or_nonempty with a | ⟨t, ht⟩
  · exact (NearlyInternalOn.const 0).congr fun _ hp => (a.le hp.2.1).elim
  have op : OpenRep U := h.record.ok.clock.openRep.preimage (f := Prod.snd) (by fun_prop)
  have i := Inlage.prod op (h.record.ok.width _ ht).region hi
  have ty : MovingDomain.Travel (U ×ˢ r.W) (tie Y) :=
    ⟨i.op, reg h.fresh, fun p => (h.travel p.1).inj p.2,
      fun p a => (h.travel p.1.1).det (p.1.2, p.2) a⟩
  have g := COp.reg_pullOp hT.op ty (i.lading (reg hn) (fun p a => hs p.1.1 (p := (p.1.2, p.2)) a))
  have ha : RegularOn (fun p => ((p.1, p.2.1), p.2.2)) ((univ : Set Pitch) ×ˢ r.S) :=
    .prod (.prod (.fst .id) (.fst (.snd .id))) (.snd (.snd .id))
  exact (g.comp ha (fun _ a => a.2)).ni

/-- Given studio geometry, projection through all offsets preserves
the spacetime ledger. Also a lossless price at any *single* time-width. -/
theorem developer (hi : MovingDomain.Inset r.W r.core)
    (h : r.Studio Y Z) (hT : MovingDomain.CargoOp m T) : r.Developer Y Z T := by
  refine ⟨fare hi h hT, ?_⟩
  intro n hn hs
  have g := h.record.book.rules hn
  obtain ⟨A, hA, hp⟩ := hn.bound h.record.turn
  refine h.record.book.build (A := A) (joint hi h hT hn hs) ?_ ?_
  · intro σ p a w hw
    exact fare hi h hT σ (g.reg σ) (hs σ) _ a.1 w hw A hA
      (fun y hy => hp σ (p.1, y) ⟨a.1, hy⟩ w hw) _ a.2
  intro t ht
  have e : MovingDomain.fibre r.S t = r.W :=
    MovingDomain.fibre_prod_of_mem (show t ∈ r.time from ht) _
  have c : ClearPane RP.banner r.W Z (still Y t) :=
    ⟨(h.record.book.rules h.fresh).good t ht, fun σ => e ▸ (h.travel σ).slice t,
      h.rigorous t ht⟩
  have k := ((h.record.lens t ht).book.rules (g.good t ht)).kernel c hi
    (fun σ x hx ne => (hs σ (p := (t, x)) ⟨ht, hx⟩ ne).2) hT
  change Good _ _ _ (fun σ x => T
    (MovingDomain.denPush (MovingDomain.fibre r.S t) (still Y t σ) (still n t σ)) (still Y t σ x))
  rw [e]
  exact k.pull

end

/-!
## Registration across rooms

Common room geometry. For a regular pose safe in the room, it's
enough also to work with the kinematic (hourly) bounds that pay
for probes; kernel development is automatic once we have the
still geometry and pair prices.
-/

variable [Material.Farm]
open Repinning Room

section
variable (r : Room)

/-- A rectangular workspace compatible with the incumbent time
dial and ledger. -/
structure Suite (Z : ℝ) : Prop where
  dial : RP.D.OK
  clock : r.clock.OK
  times : r.time ⊆ Ports.hours
  ord : r.time.OrdConnected
  warrant : Warrant RP.banner
  width : Width RP.banner r.W Z
  inset : MovingDomain.Inset r.W r.core
  side : IsOpen (r.W \ r.core)

variable [Return.Baseline]

/-- Our checklist for using a film on a room. Almost enough for
`Room.Ready` (the additional requirement is the projection itself);
we also keep the kinematic bounds (`pos`, `vel`) here for later use. -/
structure Guest (Y : Film) (χ : 𝓡 → 𝓡) (Z : ℝ) : Prop extends Suite r Z where
  fresh : Fresh RP.banner (r.book Z) Y
  move (σ) : MovingDomain.Move r.S (Y σ)
  vortex (σ) : MovingDomain.Inside r.S r.K (MovingDomain.curlY (Y σ) (MovingDomain.dot (Y σ)))
  pos (σ) : MovingDomain.Timely (r.book Z) (Y σ) spotCost
  vel (σ) : MovingDomain.Timely (r.book Z) (MovingDomain.dot (Y σ)) spotCost
  safe (σ) : ∀ q ∈ r.S, Safe q.1 (Y σ q)
  shutter : Shutter RP.D r.time χ (rate 300)

/-- Finer pair kinematics and slice aperture conditions for getting the
projection itself. Two uses: on the incumbent and at the beginning
of the next stage. -/
structure FullGuest (Y : Film) (χ : 𝓡 → 𝓡) (Z : ℝ) : Prop extends Guest r Y χ Z where
  pairs (σ) : ∀ t ∈ r.time, ∀ x ∈ r.W, ∀ y ∈ r.W, ∀ w ∈ RP.D.width t,
    MovingDomain.Keel (fun s => Y σ (t + s * w, x) - Y σ (t + s * w, y))
  rig : ∀ t ∈ r.time, Rigged RP.banner r.W Z (still Y t)

end

variable {r : Room} {Z : ℝ}

lemma page [Recorder] (clock : r.clock.OK)
    (warrant : Warrant RP.banner) (width : Width RP.banner r.W Z) :
    Recording RP.banner (r.page Z) :=
  Recorder.record ⟨warrant.toTicket, warrant.yaw, clock, fun _ _ => width,
    fun _ _ => rfl, ⟨Z, fun _ _ => le_rfl⟩⟩

namespace Suite
variable (a : Suite r Z)
include a

lemma record [Recorder] : Recording RP.banner (r.page Z) :=
  page a.clock a.warrant a.width

lemma inlage : MovingDomain.Inlage r.time r.S r.K :=
  .prod a.clock.openRep a.width.region a.inset

lemma spot [FarApart] [YardLaws] {Y} (h : MovingDomain.Travel r.S Y)
    (vel : MovingDomain.Timely (r.book Z) (MovingDomain.dot Y) spotCost) :
    Spot r.clock r.S r.K Y spotCost where
  travel := h
  inlage := a.inlage
  clock := a.clock
  dom := a.times
  same hp hs := ⟨a.clock.mem hp.1 hs, hp.2⟩
  geo := by tfast
  width t ht := by
    refine (mul_le_mul_of_nonneg_right (a.dial.span_le t) (sq_nonneg _)).trans ?_
    simp only [RP.D, PortEnvironment.Launch.dial, PortEnvironment.Launch.light]
    trop [Ports.reach_le_one (a.times ht)]
  labels _ hp := (YardLaws.bands.bounded _ (yard_band (by norm_num)
    (a.warrant.width.le (a.width.sub hp.2)))).trans (by tfast)
  speed := Loan.of_screen a.clock (fun _ hp => hp.1) (Real.exp_pos _).le
    (h.reg.timeDot h.op.isOpen).ni (fun _ _ hp => vel _ hp)

end Suite

variable [Recorder] [Return.Baseline] {Y : Film} {χ : 𝓡 → 𝓡}

lemma Guest.ready [YardLaws] [FarApart] (a : Guest r Y χ Z)
    (project : r.Develops Z (r.lamp Y)) :
    r.Ready Y χ Z :=
  { a with
    record := a.record
    duration := fun _ _ hs ht =>
      um_sub (Ports.norm_hours (a.times hs)) (Ports.norm_hours (a.times ht))
    open_time := a.clock.openRep
    open_W := a.width.region
    open_side := a.side
    outside := by
      rw [Room.S, Room.K, prod_sdiff_prod, sdiff_self, empty_prod, union_empty]
      exact a.clock.openRep.isOpen.prod a.side
    inlage := a.inlage
    spot := fun σ => a.spot (a.move σ).toTravel (a.vel σ)
    project := project }

namespace FullGuest
variable (a : FullGuest r Y χ Z)
include a

lemma studio : r.Studio Y Z where
  record := a.record
  fresh := a.fresh
  travel σ := (a.move σ).toTravel
  bound σ p hp := (a.safe σ p hp).here
  vol σ p hp := by rw [(a.move σ).vol p hp, norm_one]
  pairs := a.pairs
  rigorous := a.rig

variable [NearlyInternal.ColKernelTheory]

lemma develop : r.Developer Y Z NearlyInternal.cLeray :=
  developer a.inset a.studio MovingDomain.door_cLeray.cargo

lemma keeps (σ) : r.Keeps (Y σ) :=
  a.develop.fare σ

lemma ready [YardLaws] [FarApart] : r.Ready Y χ Z :=
  a.toGuest.ready a.develop.pull

end FullGuest
end PressureFeedback.VorticityClearance.Concierge

end

end OAI.MathematicalPhysics.NavierStokes

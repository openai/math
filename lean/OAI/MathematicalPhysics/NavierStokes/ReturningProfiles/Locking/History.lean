module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Board.Verification
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.Envelope
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Readout

/-!
# The record of a physical run

Papers V §§8–15; IV's mesh implementation.

Data seen by the locking argument: one laboratory solution through all
epochs, synchronized clocks and moving frames, and one film per slot.
This layer describes the actual physical comparison including feedback,
but doesn't specify *how* a film is synthesized. The richer deployment
description additionally knows all the slot inputs and wire equations;
we use it to run the longer chords for comparison.

Indices:
* `i`: scale index
* `e`: epoch, nonnegative
* `a`: age, (0) to `maxAge`
* `j`: knot, (0) to `K i`
* `b`: slot's birth epoch, `e − a`; negative on preloads.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField StableCascade.PhysicalCascade Set StableCascade.Calendar
open scoped Analysis.VectorCalculus.FastVector

variable [Params]

structure History (i : ℕ) where
  base : ℕ → Epoch
  life : EReal
  v : ℝ → Flow
  film : ℤ → Film

namespace History

variable {i : ℕ} (h : History i)

section

/-- Field in static epoch units with axes of the youngest slot. -/
def U (e : ℕ) : ℝ → Flow := (h.base e).rescale h.v

def spot (e a j : ℕ) : Spot := h.film ((e : ℤ) - a) a j

def ctrl (e a j : ℕ) : Ctrl := (h.film ((e : ℤ) - a)).raw a j

def rig (e : ℕ) : SlotFrame :=
  ⟨fun j a => (h.spot e a j).toKnot⟩

def place (e a j : ℕ) : Frame :=
  (h.rig e).place maxAge j a

def time (e j : ℕ) : ℝ :=
  (h.rig e).time j

def u (e a j : ℕ) : Flow :=
  (h.place e a j).vel (h.U e (h.time e j))

variable [Scale] [Calendar]

def out (e : ℕ) : Frame :=
  (h.rig e).out maxAge (K i)

def span (e : ℕ) : ℝ := h.time e (K i)

variable [Almanac] [Markers] [Cinema]

def site (e a j : ℕ) : Site Ctrl := (h.spot e a j).site i a j

def display (e j : ℕ) : Panel Ctrl := fun a => h.site e a j

/-- Properties of a single recording from deployment. Only used at
indices where the other movie, price, ... warranties hold. -/
structure Good (p : GeoBudget) : Prop where
  cost : Cost i p
  base_zero : h.base 0 = .initial
  next (e) : h.base (e + 1) = (h.rig e).next maxAge (K i) (h.base e)
  regular : DriftRegular p.ν p.k 0 h.life h.v 0
  verified (e) : Board.Verified p (h.display e) (fun j a => h.ctrl e a j) 0 h.life h.v (h.base e)
  pay (b) : Cinema.paid i (h.film b)
  joined (e) : ∀ a < maxAge, ∀ j ≤ K i, Joined i a j (h.spot e (a + 1) j) (h.spot e a j)

end

/-! ## Geometry and seams -/

open scoped ContDiff

@[simp] theorem time_zero (e) : h.time e 0 = 0 := (h.rig e).time_zero

theorem time_succ (e j) :
    h.time e (j + 1) = h.time e j + (h.spot e 0 j).duration :=
  (h.rig e).time_succ j

theorem place_zero (e) :
    (h.place e 0 0).still = .refl :=
  (h.rig e).anchor maxAge

theorem place_link (e j) {a} (ha : a < maxAge) :
    h.place e a j = (h.place e (a + 1) j).comp (h.spot e (a + 1) j).arm :=
  (h.rig e).place_link ha

variable [Scale] [Calendar] [Almanac] [Markers] [Cinema]

namespace Good

variable {p : GeoBudget} {h} (g : h.Good p)
include g

theorem seen (e) {a j} (ha : a ≤ maxAge) (hj : j ≤ K i) :
    Seen i a j (h.spot e a j) :=
  ⟨ha, hj, _, g.pay _, rfl⟩

theorem rig (e) : (h.rig e).Good maxAge (K i) (ratio i) p.B := by
  rw [← g.cost.W, ← g.cost.K, ← g.cost.n]
  exact (g.verified e).good

theorem panel (e) {j} (hj : j ≤ K i) :
    (h.display e j).Good p (fun a => h.place e a j) := by
  have := (g.verified e).panel (hj.trans g.cost.K.ge)
  rw [g.cost.W] at this
  exact this

theorem span (e) : h.span e ∈ Icc (1 / 2) 2 := (g.rig e).span

theorem step_time (e) : (h.base (e + 1)).t = (h.base e).timeLab (h.span e) :=
  congrArg Epoch.t (g.next e)

theorem out_len (e) :
    (h.out e).l ∈ Icc (1 / (2 * ratio i)) (2 / ratio i) :=
  (g.rig e).ratio

theorem time_mono (e) {j k} (hjk : j ≤ k) (hk : k ≤ K i) :
    h.time e j ≤ h.time e k :=
  (g.rig e).time_mono j k hjk hk

theorem time_mem (e) {j} (hj : j ≤ K i) :
    h.time e j ∈ Icc 0 (h.span e) :=
  (g.rig e).time_mem hj

theorem obs (e) {a j} (ha : a ≤ maxAge) (hj : j ≤ K i) :
    (h.site e a j).Obs p a (h.ctrl e a j) (h.u e a j) := by
  have v := g.verified e
  have hk := hj.trans g.cost.K.ge
  have m := v.obs v.trace hk (ha.trans g.cost.W.ge) (v.good.time_mem hk).2
    v.feedback (v.hit _ hk)
  rw [g.cost.W] at m
  exact m

theorem step (e) : GoodStep p.toParam h.life h.v (h.base e) (h.base (e+1)) := by
  have t := (g.verified e).transfer
  rw [g.cost.W, g.cost.K] at t
  rw [g.next]
  exact t

theorem ok (e) {a j} (ha : a ≤ maxAge) (hj : j ≤ K i) :
    (h.site e a j).OK p a :=
  (g.panel e hj).ok _ (ha.trans g.cost.W.ge)

theorem mesh (e) {j} (hj : j ≤ K i) : (h.spot e 0 j).duration ≤ p.Lmesh :=
  (g.ok e (Nat.zero_le _) hj).mesh

theorem trace (e) : p.toParam.Trace 0 h.v (h.base e) (h.span e) := by
  have v := (g.verified e).trace
  rw [g.cost.K] at v
  exact v

theorem march (e) {a j} (ha : a ≤ maxAge) (hj : j < K i) :
    (h.place e a j).March (h.place e a (j + 1)) (h.spot e 0 j).duration :=
  (g.rig e).advance j hj a ha

theorem U_smooth (e) {t} (ht : t ∈ Icc 0 (h.span e)) :
    ContDiff ℝ ∞ (h.U e t) :=
  (g.trace e).smooth ht

theorem curl_u (e a) {j} (hj : j ≤ K i) :
    curl (h.u e a j) = (h.place e a j).vort (curl (h.U e (h.time e j))) :=
  Frame.curl_vel _ ((g.U_smooth e (g.time_mem e hj)).differentiable (by simp))

/-- Velocity changes epoch coordinates exactly. -/
theorem U_out (e) :
    h.U (e + 1) 0 = (h.out e).pull (h.U e (h.span e)) := SlotFrame.rescale (g.next e)

theorem curl_issue (e) :
    curl (h.u (e + 1) 0 0) =
      (h.spot e 0 (K i)).arm.vort (curl (h.u e 0 (K i))) :=
  SlotFrame.curl_issue (g.next e) (g.U_smooth e (g.time_mem e le_rfl)) _

variable [Snapshots i]

theorem joins (e) : (h.rig e).Joins maxAge (K i) (h.rig (e + 1)) := by
  intro a ha
  simp only [History.rig, spot, Nat.cast_add, add_sub_add_right_eq_sub]
  exact (Snapshots.seam (g.pay _) ha).symm

theorem seam_place (e) {a} (ha : a < maxAge) :
    ((h.out e).comp (h.place (e + 1) (a + 1) 0)).still = (h.place e a (K i)).still :=
  (g.joins e).overlap a ha

theorem curl_survive (e) {a} (ha : a < maxAge) :
    curl (h.u (e + 1) (a + 1) 0) = curl (h.u e a (K i)) :=
  SlotFrame.curl_survive (g.next e) (g.U_smooth e (g.time_mem e le_rfl)) (g.joins e) a ha

theorem curl_pause (e) {a j} (ha : a ≤ maxAge) (hj : j < K i) (hz : ¬ Positive i j) :
    curl (h.u e a (j + 1)) = curl (h.u e a j) := by
  have s := Snapshots.armed (g.seen e (Nat.zero_le _) hj.le)
  have zd := le_antisymm (not_lt.mp (s.duration_pos.not.mpr hz)) s.prices.nonneg
  have still : (h.place e a (j + 1)).still = (h.place e a j).still := by
    obtain ⟨l, r, c⟩ := g.march e ha hj
    exact Frame.ext l r (by simpa [zd] using c) rfl
  rw [g.curl_u _ _ hj, History.time_succ, zd, add_zero, ← Frame.vort_still, still, Frame.vort_still,
    g.curl_u _ _ hj.le]

end Good

end History

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

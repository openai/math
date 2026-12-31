module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Service
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADMPredict
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Power

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.FamilyNearBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Patterns

/-!
# Chains of pulse experiments

`Ensemble` describes what we require in a fixed setting (mold, old
geometric requirements, etc.), for a choice of observation and a
choice of ADM meter.

We will obtain an ensemble by a chain of four approximations. At each
step we stay within a strict tolerance inside the approximation
regime; we start with an ideal experiment already there. The chain
implication is formulated here.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

open scoped Extensions.Matrix

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching
open Set Filter AP AP.Scri
open scoped ContDiff Topology

open ADM

lemma Manifest.Aligned.reading {a r : ℝ} {B : Bridge} {T : Tilt} {b : Booking}
    {f : Param → News} {y S} {F : Seal} {k : ℕ}
    (h : Aligned a B T b f y S)
    (hB : B.Good) (hb : Booking.Valid F k a B b r) {L}
    (ht : Sweep T L) (hts : T a = straight a)
    {z} (hz : z ∈ params) (hf : (f z).Schwartz) :
    Reading B T L a b.e.inlet.bill b.x (y z) (f z) (S z) :=
  ⟨hB,hb.inertial,ht,hts,hb.notice,hb.ancient,
    h.late z hz,h.good z hz,h.news z hz,hf,h.aim z hz⟩

lemma Manifest.Close.mono {n k : ℕ} {Z : ℝ} {a : V 3} {m m' : Manifest} {v w : ℝ}
    (h : Close k Z a m m' v) (hn : n ≤ k) (hv : 0 < v) (hle : v ≤ w) :
    Close n Z a m m' w :=
  let hi := one_div_le_one_div_of_le hv hle
  have hi' : w⁻¹ ≤ v⁻¹ := by simpa only [one_div] using hi
  ⟨h.shape.raise hle,h.chest.mono hn hle,
    fun p hp hq z hz => (h.tests.1 p hp (Icc_subset_Icc hle hi' hq) z hz).mono le_rfl hle,
    fun p hp hq z hz => (h.tests.2 p (Icc_subset_Icc le_rfl hi' hp)
      (Icc_subset_Icc hle hi' hq) z hz).mono le_rfl hle⟩

lemma Manifest.Close.self {k : ℕ} {Z : ℝ} {a : V 3} (m : Manifest) (r : ℝ) (hr : 0 < r) :
    Close k Z a m m r := by
  refine ⟨⟨?_,?_⟩,⟨hr.le, fun _ _ _ => Chest.JetNear.self.mono le_rfl hr.le,
      fun _ _ _ => Chest.JetNear.self.mono le_rfl hr.le⟩,
    fun _ _ _ _ _ => Chest.JetNear.self.mono le_rfl hr.le,
    fun _ _ _ _ _ => Chest.JetNear.self.mono le_rfl hr.le⟩
  all_goals intro _ _; rw [sub_self, jnorm_zero_fun]; exact hr.le

def waveform (f : Param → SNews) : Param → News := fun z => (f z).val

structure Yard (N : ℕ) where
  F : Seal
  Z : ℝ
  δ : ℝ
  M : Mold N
  u : Optics.Tilt N
  tol : ℝ
  width : 6 < Z
  reg : (M.edge.tilt u).Reg

namespace Yard

open Manifest
variable {N : ℕ} (Y : Yard N)

/-- Strict tolerance. -/
def Inside (k : ℕ) (m : Manifest) : Prop :=
  ∃ v < Y.tol, m.NearMold k Y.Z Y.M Y.u v

/-- Experiment in service, within tolerance. -/
def Station (k d : ℕ) (B : Bridge) (f : Param → SNews) (m : Manifest) : Prop :=
  m.Service Y.F k Y.Z Y.δ Y.M.a B (waveform f) d ∧ Y.Inside k m

/-- Ideal approximation, with an oracle chosen before the experiment. -/
def Invites (k : ℕ) : Prop :=
  ∀ mode (q : ℕ) (r : Reader q), ∃ m : Manifest,
    m.Ready k Y.Z Y.δ Y.M.a (allowable Y.F k) mode r ∧ Y.Inside k m

def Paid (mode : Mode) (w : Voltmeter) (B : Bridge) (C : NewsBook) (U : Set SNews) : Prop :=
  (∀ G, B.restSky.Uses G → C.Powered mode (fun s z => B.four w (C.f s z).val) params U G) ∧
  ∀ s ∈ U ∩ C.work mode, mode.fine s → ∀ z ∈ params,
    ∃ m, (B.predict (C.f s z).val).Sch m

/-- Actual realization of a book within tolerance. We ask nearby
stations also so as to be able to run continuity and secant tests.
We can serve even off the working subspace. -/
def Ensemble (k : ℕ) : Prop :=
  ∀ mode {q : ℕ} (T : SNews →L[ℝ] V q) (w : Voltmeter),
    ∃ (B : Bridge) (C : NewsBook) (U : Set SNews),
      IsOpen U ∧ 0 ∈ U ∧ C.Valid mode T params U ∧ Paid mode w B C U ∧
      ∀ s ∈ U, ∃ m : SNews → Manifest,
        (∀ t ∈ U, Y.Station k 0 B (C.f t) (m t)) ∧
        ∀ e > 0, ∀ᶠ t in 𝓝[U] s, Close k Y.Z Y.M.a (m t) (m s) e

variable {Y} {k j d : ℕ} {B : Bridge} {f : Param → SNews} {m : Manifest}

lemma Inside.lower (h : Y.Inside k m) (hj : j ≤ k) : Y.Inside j m :=
  let ⟨v,hv,h⟩ := h
  ⟨v,hv,h.shape,h.chest.mono hj le_rfl⟩

lemma Inside.near (h : Y.Inside k m) : m.NearMold k Y.Z Y.M Y.u Y.tol :=
  let ⟨_,hv,h⟩ := h
  ⟨h.shape.raise hv.le,h.chest.mono le_rfl hv.le⟩

lemma Station.lower (h : Y.Station k d B f m) (hj : j ≤ k) :
    Y.Station j 0 B f m :=
  ⟨h.1.lower hj,h.2.lower hj⟩

lemma Inside.room [Edge.TankAPI] (hj : 10 ≤ j) (hjk : j ≤ k)
    (h : Y.Inside k m) (hg : m.Good k Y.Z Y.δ Y.M.a) {e : ℝ} (he : 0 < e) :
    ∃ v > 0, v ≤ e ∧ ∀ m' : Manifest, Close j Y.Z Y.M.a m' m v →
      m'.Good j Y.Z Y.δ Y.M.a → Y.Inside j m' := by
  obtain ⟨r,hr,h⟩ := h.lower hjk
  obtain ⟨t,ht,ht'⟩ := exists_between (sub_pos.mpr hr)
  refine ⟨min t e,lt_min ht he,min_le_right ..,fun m' hc hg' =>
    ⟨_,lt_sub_iff_add_lt.mp ((min_le_left ..).trans_lt ht'),?_,hc.chest.trans h.chest⟩⟩
  exact hc.shape.joinEst h.shape (hg'.reg hj Y.width) (hg.reg (hj.trans hjk) Y.width) Y.reg

end Yard

def Chain (k l : ℕ) : Prop :=
  ∀ {N : ℕ} (Y : Yard N), Y.Invites l → Y.Ensemble k

class ChainAPI : Prop where
  plan (k : ℕ) (hk : 10 ≤ k) : ∃ l ≥ k, Chain k l

/-- Cost of a center family in AP units, in a form stable when we
add late marker pulses. -/
def Costed (mode : Mode) (B : Bridge) (f : Param → SNews) : Prop :=
  ∃ m : ℝ → ℝ, mode.Slope m ∧ (∀ b ∈ Icc (-2) 2, 0 < m b) ∧
    ∀ z ∈ params, (B.predict (f z).val).Sch (m z.1)

structure Initial (mode : Mode) {q : ℕ} (T : SNews →L[ℝ] V q)
    (B : Bridge) (f : Param → SNews) : Prop where
  family : PulseFamily univ (waveform f)
  reading : ∀ z ∈ params, T (f z) = T (f 0)
  line : mode = .line → StrengthAffine params (waveform f)
  cost : Costed mode B f

/-- First step of the chain: get an initial center family in service. -/
def Start (k l : ℕ) : Prop :=
  ∀ {N : ℕ} (Y : Yard N), Y.Invites l →
    ∀ mode {q : ℕ} (T : SNews →L[ℝ] V q),
      ∃ B f m, Initial mode T B f ∧ Y.Station k 3 B f m

class StartAPI : Prop where
  plan (k : ℕ) (hk : 10 ≤ k) : ∃ l ≥ k, Start k l

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

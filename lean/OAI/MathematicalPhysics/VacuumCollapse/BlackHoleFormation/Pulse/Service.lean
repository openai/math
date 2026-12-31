module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ShellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Tank.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Mail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.IntegralAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Post
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.FieldTests
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.NewsAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.FamilyNearTends
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Patterns
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark.EmbarkBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Calculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Bridge

/-!
# Perturbations on a fixed bridge

`Service` is the basic certification of actual families. They are run on
the old geometry of a booking (through-cut geometry, given the right
choice of seal), and the signal they use matches the desired waveform.
The waveform is that of the booking plus a late-only difference. Notice
the manifest itself only incorporates from the booking the cargo, i.e.
compact AP initial data and where the edge starts (plus scale information).

Service is where we synchronize the old and new geometry when making
perturbations.

* `Responds`: we can perturb **if** supplied with converging old
  geometry, a small change of AP signal matching it in a band around
  the cut, and certification of the appropriate kind. This uses
  stability of compact AP slabs and of CH fronts. The reference
  itself need not be certified.
* `step`: from an experiment in service with appropriate stability
  remaining we can perturb further. The old geometry responds to a
  Schwartz waveform perturbation through the ticket mechanism.
  To the total waveform, add this same waveform plus a late-only
  one, allowed to differ in the parameter family. This is what
  will be used for angular flux corrections, where the cross term
  from an additive perturbation is not common to the family.
  Transport to the AP gauge, in which the change is small in the
  right norms, and certify matching in a band.

In each case we can budget regularity ahead of time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

open SmoothBranching
open Set Filter AP AP.Scri
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

namespace Manifest

public structure Close (k : ℕ) (Z : ℝ) (a : V 3) (m m' : Manifest) (tol : ℝ) : Prop where
  shape : (m.patterns a).Close (m'.patterns a) tol
  chest : Chest.FamilyNear k Z m.c m'.c tol
  tests : Chest.Tests Z m.c m'.c tol

/-- Matching signal after adding late-only changes `y`. -/
public structure Aligned (a : ℝ) (B : Bridge) (T : Tilt) (b : Booking)
    (f : Param → News) (y : Param → Notice) (S : Param → Beam) : Prop where
  late (z) : z ∈ params → (y z).Late B a
  good (z) : z ∈ params → (y z).Good
  news (z) : z ∈ params → Notice.f (b.x + y z) = f z
  aim (z) : z ∈ params → ∀ p : Sky, a ≤ p.1 → p.2 ≠ 0 →
    S z p = B.aimed (Notice.σ (b.x + y z)) T p

/-- The experiment is realized on an actual booking with the given
remaining number of perturbation steps. At and after the cut, the
signal matches the booking radiation plus a late change. Around
the cut, the signal matches that of the old collar (`Dock`). -/
public structure Service (m : Manifest) (F : Seal) (k : ℕ) (Z δ : ℝ) (a : V 3)
    (B : Bridge) (f : Param → News) (d : ℕ) : Prop extends m.Good k Z δ a where
  bridge : B.Good
  actual : ∃ T : Tilt, Sweep T m.tank.L ∧
    T =ᶠ[𝓝 m.tank.a] straight ∧
    ∃ (b : Booking) (r : ℝ), b.e.toCargo = m.cargo ∧
      Booking.Valid F k m.tank.a B b r ∧ Booking.Room F k m.tank.a B d b ∧
      m.tank.Dock b.e r m.c ∧ ∃ y, Aligned m.tank.a B T b f y m.signal

/-- A marker window ending at `c` is too late to meet any of the cuts
or even their small neighborhoods. -/
@[expose] public def Safe (B : Bridge) (c : ℝ) : Prop :=
  ∀ v ≤ 0, ∀ N ∈ News.sky, c < B.send v N 0

/-- A further step: total news perturbed by an offset and a late-only
family. We spend one unit of ticket depth. -/
@[expose] public def Step (k n : ℕ) : Prop :=
  ∀ {F : Seal} {Z δ a B f d} {m : Manifest}, 6 < Z →
    m.Service F n Z δ a B f (d+1) →
    ∀ {c} {s : ℕ → News} {w}, Safe B c →
      Tendsto s atTop newsSmall → Faint c w →
      ∀ tol > 0, ∀ᶠ i in atTop, ∃ u : Manifest,
        u.Service F k Z δ a B (fun z => f z + s i + w i z) d ∧ Close k Z a u m tol

end Manifest

section

/-! ## Weakening tickets -/

variable {F : Seal} {k n d : ℕ} {a r s : ℝ} {B : Bridge} {b : Booking} {c : Cargo}

public lemma Booking.Valid.lower (h : Booking.Valid F k a B b r) (hn : n ≤ k) :
    Booking.Valid F n a B b r :=
  { h with good := h.good.lower hn }

public lemma Booking.Valid.shrink (h : Booking.Valid F k a B b r) (hs : 0 < s) (hle : s ≤ r) :
    Booking.Valid F k a B b s :=
  { h with
    good := h.good.shrink hs hle
    anchor := fun hp => h.anchor (Embark.band_mono hle hp) }

public lemma Booking.Room.lower (h : Booking.Room F k a B d b) (hn : n ≤ k) :
    Booking.Room F n a B d b := by
  induction d generalizing b with
  | zero => trivial
  | succ d ih =>
    intro seq hseq
    obtain ⟨r, u, hc, hu⟩ := h seq hseq
    exact ⟨r, u, hc.lower hn, hu.mono fun _ ⟨hv, he, hr⟩ => ⟨hv.lower hn, he, ih hr⟩⟩

lemma Ticket.lower (h : Ticket F k a c) (hn : n ≤ k) : Ticket F n a c := by
  obtain ⟨B, hB, e, he, r₀, hg, hq, r, u, hc, hu⟩ := h
  exact ⟨B, hB, e, he, r₀, hg.lower hn, hq, r, u, hc.lower hn,
    hu.mono fun _ ⟨hv, hcp, hb, hr⟩ => ⟨hv.lower hn, hcp, hb, hr.lower hn⟩⟩

public lemma allowable_lower (hn : n ≤ k) : allowable F k ⊆ allowable F n :=
  fun _ hc a => (hc a).lower hn

end

/-! ## Service basics -/

namespace Manifest

variable {m : Manifest} {k n : ℕ} {Z δ : ℝ} {a : V 3}
    {F : Seal} {f : Param → News} {d : ℕ}

public lemma Good.lower (h : m.Good k Z δ a) (hn : n ≤ k) : m.Good n Z δ a :=
  ⟨h.cargo.lower hn, h.runs.lower hn, h.rides⟩

public lemma Good.reg [Edge.TankAPI] (h : m.Good k Z δ a) (hk : 10 ≤ k) (hZ : 6 < Z) :
    (m.patterns a).Reg :=
  Edge.TankAPI.reg (by omega) (by linarith) h.runs
    (fun _ hu => ⟨(h.cargo.bound hu).1,
      (h.cargo.edge hu).of_le (by exact_mod_cast (show 9 ≤ k by omega))⟩) h.rides

public lemma Service.lower {B : Bridge} (h : m.Service F k Z δ a B f d) (hn : n ≤ k) :
    m.Service F n Z δ a B f 0 := by
  obtain ⟨T, hT, hs, b, r, he, hv, -, hd, hy⟩ := h.actual
  exact ⟨h.toGood.lower hn, h.bridge, T, hT, hs, b, r, he, hv.lower hn, trivial, hd, hy⟩

end Manifest

/-! ## Response to a matched signal perturbation -/

namespace Post
open Manifest Function Tank

/-- Given a manifest matched in the scri band to `e`, a frame and a matched
perturbation (in bookings and signal), realize nearby manifests in service.

Note that booking and radiation certification only needs to hold on the
parameter box while the scri matching must hold in a neighborhood of it.
This lets the AP slab solver use parameters as a smooth factor; then
our estimates for realized families hold even through variations in
the parameters. -/
@[expose] public def Responds (k n : ℕ) : Prop :=
  ∀ {F : Seal} {Z δ a d} {m : Manifest}, 6 < Z → m.Good n Z δ a →
    ∀ {e : Embark} {r}, e.toCargo = m.cargo →
      e.Good n m.tank.a r → m.tank.Dock e r m.c →
    ∀ {B : Bridge} {T}, B.Good → Sweep T m.tank.L → T =ᶠ[𝓝 m.tank.a] straight →
    ∀ {u : ℕ → Booking} {v : ℕ → Param → Beam} {f : ℕ → Param → News},
      Embark.Conv n m.tank.a (fun i => (u i).e) e →
      Small n v →
      (∀ᶠ y in atTop ×ˢ 𝓝ˢ params,
        m.tank.DockAt (u y.1).e r ((m.signal + v y.1) y.2)) →
      (∀ᶠ i in atTop, Booking.Valid F n m.tank.a B (u i) r ∧
        Booking.Room F n m.tank.a B d (u i) ∧
        ∃ y, Aligned m.tank.a B T (u i) (f i) y (m.signal + v i)) →
      ∀ tol > 0, ∀ᶠ i in atTop, ∃ w : Manifest,
        w.Service F k Z δ a B (f i) d ∧ Close k Z a w m tol

section
open SmoothBranching.Extensions
variable {k n : ℕ} {Z δ r : ℝ} {a : V 3} {m : Manifest}
  {e : Embark} {E : ℕ → Embark} {v : ℕ → Param → Beam}

variable (h : m.Good n Z δ a) (hv : Small n v)

-- In a neighborhood of each parameter where the previous signal is live,
-- tail formation distributes over the sum on the whole half-axis.

include h in
lemma tail_eq {V : Param → Beam} {z : Param} {p : Sky}
    (hz : Live m.tank.L (m.signal z) (Ici m.tank.a)) (hV : Sound V) (hp : p.2 ≠ 0) :
    tail ((m.signal + V) z) p = Chest.ending m.c (z, p) + tail (V z) p :=
  add_tail hV hp fun _ hv' hq => hz.cd_S (h.runs.neg.trans hv').le hq

include h hv

lemma change_of (hg : ∀ᶠ i in atTop, (E i).Good n m.tank.a r)
    (hc : Embark.Conv n m.tank.a E e)
    (hd : ∀ᶠ y in atTop ×ˢ 𝓝ˢ params,
        m.tank.DockAt (E y.1) r ((m.signal + v y.1) y.2)) :
    m.tank.Change n r e m.c E (fun i => m.signal + v i) := by
  refine ⟨hg, hc, ?_, ?_⟩
  · filter_upwards [hd, tendsto_fst.eventually hv.sound,
      tendsto_snd.eventually h.runs.near.eventually_nhdsSet]
      with y hy hV he
    have hb := he.self_of_nhds
    have hl := hb.slab.live
    refine ⟨hy, hl.add ⟨hl.cdL, hl.pos, fun _ _ hp => hV.cd_at hp, hV.spin _⟩,
      fun p hp hq => (hb.S_joint hp hq).add (hV.cd _ hq),
      fun p hp hq => ?_⟩
    refine ((hb.tail_joint hp hq).add (hV.end_cd _ hp hq)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually he,
      continuousAt_snd.snd.eventually_ne hq] with w hw hq'
    exact tail_eq h hw.slab.live hV hq'
  · rintro ⟨z, p⟩ ⟨hz, hp, hq⟩
    have hn : (n:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hs := ((h.runs.at hz).S_joint hp hq).of_le hn
    filter_upwards [hs.eventually (by simp),
      continuousAt_snd.snd.eventually_ne hq] with w hw hq'
    exact (hw.tendsCAt.add (hv.tends _ hq')).congr
      (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => add_zero _)

lemma chest_close {C : ℕ → Param → Chest} (hkn : k ≤ n)
    (hr : m.tank.Reply k Z m.c E (fun i => m.signal + v i) C)
    {tol : ℝ} (htol : 0 < tol) :
    ∀ᶠ i in atTop, Chest.FamilyNear k Z (C i) m.c tol := by
  obtain ⟨j, hj, -, hj'⟩ := hr.power
  refine Chest.FamilyNear.of_ram hj ?_ ?_ htol
  · rintro x ⟨hz, hx⟩
    have hlo : 0.01 ≤ x.2.v := hx.1.1
    exact hj' x ⟨hz, h.runs.late_subset hx,
      h.runs.neg.trans ((by norm_num : (0:ℝ) < 0.01).trans_le hlo)⟩
  · rintro ⟨z, p⟩ ⟨hz, hp, hq⟩
    have hne : p.2 ≠ 0 := hq
    refine TendsCAt.of_le ?_ (show (k:ℕ∞ω) ≤ n from by exact_mod_cast hkn)
    have hn : (n:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    refine (((((h.runs.at hz).tail_joint hp hne).of_le hn).tendsCAt.add
      (hv.end_tends _ hp hne))).congr ?_ (Eventually.of_forall fun _ => add_zero _)
    filter_upwards [tendsto_fst.eventually hv.sound,
      tendsto_snd.eventually (continuousAt_fst.eventually
        (h.runs.near.filter_mono (nhds_le_nhdsSet hz))),
      tendsto_snd.eventually (continuousAt_snd.snd.eventually_ne hne)]
      with y hV hw hq'
    rw [Chest.ending, hr.shear]
    exact (tail_eq h hw.slab.live hV hq').symm

omit hv in
lemma edge_close [Edge.TankAPI] (hZ : 6 < Z) (hn : 9 ≤ n) (hk : 9 ≤ k)
    (he : e.toCargo = m.cargo)
    (hc : Embark.Conv n m.tank.a E e)
    {C : ℕ → Param → Chest}
    (hr : m.tank.Reply k Z m.c E (fun i => m.signal + v i) C)
    {tol : ℝ} (htol : 0 < tol) :
    ∀ᶠ i in atTop,
      m.tank.Rides Z δ a (.seed (E i).edge) (C i) ∧
      (m.tank.patterns a (.seed (E i).edge) (C i)).Close (m.patterns a) tol := by
  refine Edge.TankAPI.stable (ws := fun i => (E i).edge) (Cs := C)
    (by linarith) h.runs (fun _ hx => (h.cargo.bound hx).1) h.rides ?_ ?_ htol
  · intro N hN
    rw [← he]
    exact (hc.edge hN).of_le (by exact_mod_cast hn)
  · exact fun z hz p hp hw => (hr.tends (z, p) ⟨hz, hp, hw⟩).self_of_nhds.of_le
      (by exact_mod_cast hk)

end

public lemma responds [PerturbAPI] [Edge.TankAPI] (k : ℕ) (hk : 10 ≤ k) :
    ∃ n ≥ k, Responds k n := by
  obtain ⟨n, hn, hchange⟩ := PerturbAPI.change k
  have hkn : k ≤ n := by omega
  refine ⟨n, hkn, ?_⟩
  intro F Z δ a d m hZ h e r he he' hed B T hB hT hTe u v f hc hv hd hu tol htol
  have hchg := change_of h hv (hu.mono fun _ hi => hi.1.good) hc hd
  obtain ⟨C, hr⟩ := hchange he'
    (show m.tank.Runs n Z e.inlet m.c by rw [he]; exact h.runs) hed hchg
  have ht : ∀ᶠ i in atTop, Chest.Tests Z (C i) m.c tol := by
    obtain ⟨j,hj,-,hj'⟩ := hr.power
    refine Chest.tests hj hZ ?_ ?_ htol
    · rintro x ⟨hz,hx⟩
      exact (hj' x ⟨hz,h.runs.late_subset hx,h.runs.neg.trans
        ((by norm_num : (0:ℝ) < 0.01).trans_le hx.1.1)⟩).of_le
          (by exact_mod_cast (show 7 ≤ k by omega))
    · rintro x ⟨hz,hx,hq⟩
      unfold Chest.signal
      simp only [hr.shear]
      exact (hchg.tends x ⟨hz,h.runs.neg.le.trans hx,hq⟩).self_of_nhds.of_le
        (by exact_mod_cast (show 7 ≤ n by omega))
  filter_upwards [hr.runs, edge_close h hZ (by omega) (by omega) he hc hr htol,
    chest_close h hv hkn hr htol, hu, hd.curry, ht]
    with i hrun hride hchest hbook hdock htests
  obtain ⟨hvalid, hroom, y, halign⟩ := hbook
  have hvalid' := hvalid.lower hkn
  let w : Manifest := ⟨(u i).e.toCargo, m.tank, C i⟩
  have heq : w.signal = _ := funext (hr.shear i)
  refine ⟨w, ⟨⟨hvalid'.good.cargo, hrun, hride.1⟩,
    hB, T, hT, hTe, u i, r, rfl, hvalid', hroom.lower hkn,
    hdock.mono (fun z hz => ?_), y, ?_⟩, hride.2, hchest, htests⟩
  · show m.tank.DockAt _ _ (w.signal z)
    rw [heq]
    exact hz
  · rw [heq]
    exact halign

end Post

/-! ## One full-news perturbation -/

namespace Post
open Manifest

variable {k n : ℕ} {F : Seal}
    {a r : ℝ} {B : Bridge} {T : Tilt} {b b' : Booking}

public lemma aim_add (_hB : B.Good) (x y : Notice) (p : Sky) :
    B.aimed (Notice.σ (x+y)) T p = B.aimed x.σ T p + radio B T y p :=
  congrFun (B.aimed_add x.σ y.σ T) p

lemma shift_align (hB : B.Good) {y f} {S}
    (h : Aligned a B T b f y S) (s : News)
    (he : b'.x = b.x + acc s) :
    Aligned a B T b' (fun z => f z + s) y (S + fun _ => radio B T (acc s)) where
  late := h.late
  good := h.good
  news z hz := by
    rw [he, add_right_comm, ← h.news z hz]
    rfl
  aim z hz p hp hq := by
    rw [he, add_right_comm, aim_add hB, ← h.aim z hz p hp hq]
    rfl

lemma on_band (hb : Booking.Valid F n a B b r) (_hB : B.Good)
    (ht : EqOn T straight (Embark.band a r)) {v q}
    (hv : v ∈ Embark.band a r) (hq : q ≠ 0) :
    b.e.S (v, q) = B.aimed b.x.σ T (v, q) := by
  have he : tilt T (v, q) = v := by rw [tilt, ht hv]; exact aim_time ..
  rw [B.as_straight, he]
  exact hb.anchor hv hq

public lemma width {r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (ht : T =ᶠ[𝓝 a] straight) :
    ∃ s > 0, s ≤ r ∧ s ≤ r' ∧ EqOn T straight (Embark.band a s) := by
  obtain ⟨d, hd, ht'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  rw [Real.closedBall_eq_Icc] at ht'
  exact ⟨min (min r r') d, lt_min (lt_min hr hr') hd,
    (min_le_left ..).trans (min_le_left ..),
    (min_le_left ..).trans (min_le_right ..),
    fun _ hv => ht' (Embark.band_mono (min_le_right ..) hv)⟩

lemma align_late (hB : B.Good) {y f S}
    (h : Aligned a B T b f y S)
    {x : Param → Notice} (hg : ∀ z, (x z).Good)
    (hl : ∀ z, (x z).Late B a) :
    Aligned a B T b (fun z => f z + (x z).f) (y+x) (S + fun z => radio B T (x z)) where
  late z hz := (h.late z hz).add (hl z)
  good z hz := (h.good z hz).add (hg z)
  news z hz := by
    rw [Pi.add_apply, ← add_assoc, ← h.news z hz]
    rfl
  aim z hz p hp hq := by
    rw [Pi.add_apply y, ← add_assoc, aim_add hB, ← h.aim z hz p hp hq]
    rfl

lemma delayed [NP.G.IntegralAPI] {c} (hsafe : Safe B c)
    {w} (hw : Faint c w) :
    ∀ᶠ i in atTop, (∀ z, (acc (w i z)).Good) ∧ (∀ z, (acc (w i z)).Late B 0) := by
  obtain ⟨l, hl⟩ := hw.confined
  filter_upwards [hl, hw.eventual] with i hi he
  refine ⟨fun z => acc_good (he.schwartz (mem_univ z)), fun z v hv N hN => ?_⟩
  exact acc_early _ (fun p hp => hi z p fun e =>
    (hsafe v hv N hN).not_ge (hp.trans e.2)) le_rfl

public lemma step [NP.G.IntegralAPI] (hr : Responds k n) : Step k n := by
  intro F Z δ a B f d m hZ h c s w hsafe hs hw tol htol
  obtain ⟨T, hT, hte, b, r₀, he, hb, hroom, hdock, y, hy⟩ := h.actual
  have hB := h.bridge
  obtain ⟨r', u, hc, hu⟩ := hroom s hs
  obtain ⟨_, hvalid, -⟩ := hu.exists
  have ha := h.runs.neg
  obtain ⟨r, hr0, hr1, hr2', ht⟩ := width hb.good.width
    (lt_min hvalid.good.width (neg_pos.mpr ha)) hte
  have ⟨hr2, hr3⟩ := le_min_iff.mp hr2'
  have hdly := delayed hsafe hw
  have hb' := hb.shrink hr0 hr1
  have hd : m.tank.Dock b.e r m.c :=
    hdock.mono fun _ hz v hv => hz v (Embark.band_mono hr1 hv)
  have hnew : ∀ᶠ i in atTop,
      Booking.Valid F n m.tank.a B (u i) r ∧
      Booking.Room F n m.tank.a B d (u i) ∧
      (u i).x = b.x + acc (s i) := by
    filter_upwards [hu, hs.eventually eventually_newsSmall_schwartz]
      with i ⟨hv, hf, hroom⟩ hi
    exact ⟨hv.shrink hr0 hr2, hroom,
      hv.notice.unique (hb.notice.add (acc_good hi)) hf⟩
  have hl : Link B T := ⟨hB, _, hT, h.runs.flat_end⟩

  refine hr (u := u) (f := fun i z => f z + s i + w i z)
    hZ h.toGood he hb'.good hd hB hT hte hc ((small_single hl hs).add (small_late hl hw)) ?_ ?_ tol htol
  · filter_upwards [tendsto_fst.eventually hnew, tendsto_snd.eventually hd,
      tendsto_fst.eventually hdly]
      with z ⟨hvalid, _room, he⟩ hz hdly v hv q hq
    change (m.c z.2).S (v, q) + (radio B T (acc (s z.1)) (v, q) +
      radio B T (acc (w z.1 z.2)) (v,q)) = _
    have hzero : radio B T (acc (w z.1 z.2)) (v,q) = 0 := by
      apply radio_none
      have ht' : tilt T (v,q) = v := by rw [tilt, ht hv]; exact aim_time ..
      rw [Bridge.cast, ht']
      exact hdly.2 _ _ (by linarith only [hv.2,hr3]) _ (rad_n hq)
    rw [hzero, add_zero, hz v hv q hq, on_band hb' hB ht hv hq,
      on_band hvalid hB ht hv hq, he, aim_add hB]
  · filter_upwards [hnew, hdly] with i ⟨hv, hrm, he⟩ hdly
    refine ⟨hv, hrm, y + fun z => acc (w i z), ?_⟩
    rw [Pi.add_apply, ← add_assoc]
    exact align_late hB (shift_align hB hy _ he) hdly.1
      (fun z v hv => hdly.2 z v (hv.trans ha.le))

end Post

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

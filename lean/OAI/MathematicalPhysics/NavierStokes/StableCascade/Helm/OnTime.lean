module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Helm.HelmVoyage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.SlotSessions
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Calendar

/-!
# Through-knot causality and oscillation

Looking closely at a single voyage, a priori on a raw wire, before
game approximations or knot feedback.

* `book`: reserve enough mesh precision to pay oscillation of
  wet emissions on each slice.
* Replay through prefix; in particular, past through left knot
  plus current pose gives the sample.
* `sailing`: hence these fees are automatic on any mesh desk
  run with warranted inputs, provided ready (ticket and gust funded).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Helm

open Analysis.AsymptoticField MemoryGeometry PacketTravel CascadeTransport CapsuleExposure Ribbon
open Set
open CascadeTransport.Raw (cutPrice)
open scoped FastVector

section

variable [Scale] [Params] [Width]

namespace Pinpoint

variable [Roster] [PacketTravel.Direct] [Reservation] [Gimbal] [Wet] [Pinpoint]

/-- Booking of emission oscillation through any ready voyage, given
pose tolerances at a pair of times. -/
class Paid : Prop where
  good : Ev i, ∀ (l) (v : Voyage l i), v.Ready →
    ∀ t ∈ spin l, ∀ s ∈ spin l, |t - s| ≤ tol i →
    Raw.tame (v.vapor t) → Raw.tame (v.vapor s) →
    ‖v.vapor t - v.vapor s‖ ≤ tol i →
      ‖v.dew t - v.dew s‖ ≤ PhysicalCascade.chilly 0.1 i

end Pinpoint

variable [Roster] [PacketTravel.Direct] [Reservation] [Gimbal]

variable [Wet]

/-! ## Oscillation of the actual emissions

A single estimate does two jobs: through-slice oscillation; prefix
dependence (distance zero in this estimate). We control paths at low
order without needing any variations in high norm. -/

namespace Voyage

open Filter Topology

variable {i : ℕ}

private def Close (l) (δ : ℝ) (v w : Voyage l i) (t s : ℝ) :=
  v.Ready ∧ w.Ready ∧ t ∈ spin l ∧ s ∈ spin l ∧
  Raw.tame (v.vapor t) ∧ Raw.tame (w.vapor s) ∧
  dist t s ≤ δ ∧ dist (v.vapor t) (w.vapor s) ≤ δ ∧
  ∀ k, dist (Raw.tracksAt 0 (v.tracks k) t) (Raw.tracksAt 0 (w.tracks k) s) ≤ cutPrice i * δ

variable (h : Snap i)
include h

private lemma drip_osc (l) (k : Group l) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (v w : Voyage l i) t s, Close l δ v w t s →
      ‖vis i k.1 • drip t (v.plume k) - vis i k.1 • drip s (w.plume k)‖ ≤ ε := by
  have hp : 0 < ‖vis i k.1‖ + 1 := by positivity
  obtain ⟨d, hd, osc⟩ := (h l k.1).osc (cutPrice i) _ (div_pos he hp)
  have hc : 0 < cutPrice i := scalePower_pos ..
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hd hc))]
    with δ hδ hcδ v w t s close
  obtain ⟨hv, hw, ht, hs, hvt, hws, a, b, c⟩ := close
  obtain ⟨u, z⟩ := osc v.steam w.steam _ _ _ ht _ hs (hv.tracks_bound k t)
    (hw.tracks_bound k s) hvt hws (a.trans_lt hδ) (b.trans_lt hδ)
    ((c k).trans_lt ((lt_div_iff₀' hc).mp hcδ))
  rw [← smul_sub, norm_smul]
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 from zero_le_one))
    (norm_nonneg _)).trans ((le_div_iff₀' hp).mp ?_)
  rw [dist_eq_norm] at u z
  exact max_le u.le z.le

private lemma dew_osc (l) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (v w : Voyage l i) t s, Close l δ v w t s →
      ‖v.dew t - w.dew s‖ ≤ ε := by
  have hp : 0 < (Fintype.card (Group l) : ℝ) + 1 := by positivity
  filter_upwards [eventually_all.mpr (fun k => drip_osc h l k (div_pos he hp))]
    with δ paid v w t s close
  rw [dew_sum, dew_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (fun k _ => paid k v w t s close)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀' hp]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le

private lemma dew_eq {l} {v w : Voyage l i} (hv : v.Ready) (hw : w.Ready) {t} (ht : t ∈ spin l)
    (tame : Raw.tame (v.vapor t)) (e : v.vapor t = w.vapor t)
    (path : ∀ j, v.path j t = w.path j t) :
    v.dew t = w.dew t := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add (fun ε he => ?_)
  obtain ⟨δ, hδ, osc⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (dew_osc h l he)).exists
  rw [zero_add]
  change 0 < δ at hδ
  refine osc _ _ _ _ ⟨hv, hw, ht, ht, tame, e ▸ tame, by simpa using hδ.le,
    by simpa [e] using hδ.le, fun k => ?_⟩
  have eq : Raw.tracksAt 0 (v.tracks k) t = Raw.tracksAt 0 (w.tracks k) t :=
    funext fun _ => congrArg (Sm.atOrder 0) (path _)
  rw [eq, dist_self]
  exact mul_nonneg (scalePower_pos ..).le hδ.le

end Voyage

open Voyage Pinpoint Filter

private lemma booking [Wet.SnapLaw] : ∃ _ : Pinpoint, Paid := by
  let Works (i : ℕ) (x : {x : ℝ // 0 < x}) :=
    ∀ l v w t s, Close (i := i) l x v w t s →
      ‖v.dew t - w.dew s‖ ≤ PhysicalCascade.chilly 0.1 i
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → {x : ℝ // 0 < x}, Ev i, Works i (δ i) := by
    refine holds_exists.mp ?_
    filter_upwards [Wet.SnapLaw.good] with i h
    obtain ⟨x, hx, ok⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (eventually_all.mpr fun l => dew_osc h l
        (show 0 < PhysicalCascade.chilly 0.1 i from Real.exp_pos _))).exists
    exact ⟨⟨x, hx⟩, ok⟩
  let p : Pinpoint := ⟨fun i => δ i, fun i => (δ i).2⟩
  refine ⟨p, ⟨?_⟩⟩
  filter_upwards [hδ] with i hi l v hv t ht s hs time vt vs e
  exact hi _ _ _ _ _ ⟨hv, hv, ht, hs, vt, vs, time, e,
    fun k => (hv.tracks_lip k ht hs).trans
      (mul_le_mul_of_nonneg_left time (scalePower_pos ..).le)⟩
end

theorem book : WStep (Gimbal Wet.SnapLaw) (Pinpoint : Pinpoint.Paid) := by
  filter_upwards
  intros
  exact booking

namespace Voyage

variable [Scale] [Params] [Width] {l : Leg} {i : ℕ}

variable [FrameRegistration.Score] [Roster] [PacketTravel.Direct] [Reservation] [Gimbal]

/-- Prefix for voyage inputs, anticipating any cutoff in the lab. -/
structure Prefix (v w : Voyage l i) (u : ℝ) : Prop where
  left : v.Used
  right : w.Used
  pose : FrameRegistration.Raw.RegularMatch i u v.pose w.pose
  cargo : l.start ≤ u → v.cargo = w.cargo
  water : EqOn (Mesh.waterAt v.water) (Mesh.waterAt w.water) (Iio u)
  gust : EqOn v.gust w.gust (Iio u)
  proxy : ∀ t ∈ spin l, t < u → v.proxy t = w.proxy t

namespace Prefix

variable {v w : Voyage l i} {u} (h : Prefix v w u)
include h

private lemma seat {t} (le : t ≤ u) : v.seat t = w.seat t := by
  funext j
  change ((pod j).seat t).trans (v.swing t).toSeat = _
  rw [swing_same h.pose le]
  rfl

private lemma dial (j) {t} (ht : t ∈ spin l) (lt : t < u) :
    v.dial j t = w.dial j t := by
  have c := h.left.posed.vapor_eq h.right.posed h.pose ht lt
  have wide := ((h.left.posed.read ht).wide.trans (h.pose.regular lt)).trans
    (h.right.posed.read ht).wide.symm
  have beacon : v.beacon t = w.beacon t := by
    rw [v.beacon_eq, w.beacon_eq]; split
    · exact h.proxy t ht lt
    · rfl
  have near := congrArg (·.1 j) (h.water lt)
  have far := congrArg (·.2) (h.water lt)
  have add : v.addend j t = w.addend j t := by
    apply DFunLike.coe_injective
    rw [h.left.ready.airborne, h.right.ready.airborne,
      indicator_of_mem ht, indicator_of_mem ht, uplift, uplift,
      swing_same h.pose lt.le, h.seat lt.le, h.gust lt]
  exact Prod.ext (Prod.ext c.1 (Prod.ext c.2 wide))
    (Prod.ext far (Prod.ext beacon (congrArg₂ (· + ·) near add)))

private lemma path {t} (ht : t ∈ span l) (le : t ≤ u) (j) : v.path j t = w.path j t :=
  h.left.ready.replay h.right.ready ht (h.cargo (ht.1.trans le))
    (fun j _ hs => h.dial j ⟨hs.1, hs.2.trans_le ht.2⟩ (hs.2.trans_le le)) j

lemma q {t} (ht : t ∈ span l) (le : t ≤ u) : v.q t = w.q t := by
  simp only [Voyage.q, h.path ht le]
  rw [h.seat le]

private lemma lands (le : l.stop ≤ u) : v.lands = w.lands := by
  have gain : v.gain = w.gain := by
    rw [h.left.posed.gain_eq, h.right.posed.gain_eq]
    split
    next e =>
      rw [e] at le
      rw [h.pose.scale ((show 0.12 ≤ Leg.toMain.stop by norm_num [Leg.stop]).trans le)]
    rfl
  unfold Voyage.lands
  congr 1
  funext j
  have eq : (v.path j).pkt l.stop = (w.path j).pkt l.stop := by
    apply DFunLike.coe_injective
    rw [PktStream.coe_pkt, PktStream.coe_pkt, h.path ⟨?_, le_rfl⟩ le j]
    exact l.start_lt_stop.le
  rw [gain, eq]

private lemma dew [Wet] (snap : Snap i) {u'}
    (m : FrameRegistration.Raw.RegularMatch i u' v.pose w.pose)
    (lt : u < u') (th : FrameRegistration.Raw.thinness i ≤ 1 / 4) :
    v.dew u = w.dew u := by
  by_cases hu : u ∈ spin l
  · exact dew_eq snap h.left.ready h.right.ready hu
      ((h.left.posed.vapor_near hu).1.trans th)
      (h.left.posed.vapor_eq h.right.posed m hu lt).1 (h.path (Ico_subset_Icc_self hu) le_rfl)
  · rw [v.dew_off snap hu, w.dew_off snap hu]

end Prefix
end Voyage

/-!
## Causality and samples

Per session, per desk. The actual mesh interfaces for knots, feedback
and through-slice readings.
-/

open Mesh Calendar

section
variable [Scale] [Params] [Calendar] {i : ℕ}

variable [SlotSession]

section
variable {X Y : Type} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

private lemma fresh_first {f : Session i → ℝ → X × Y} (h : Fresh i f) :
    Fresh i (fun s t => (f s t).1) :=
  ⟨fun s t ht => congrArg Prod.fst (h.support s t ht),
    fun s j t ht => (Voyage.halves (h.quiet s j t ht)).1,
    fun a b => congrArg Prod.fst (h.sample a b)⟩

private lemma fresh_second {f : Session i → ℝ → X × Y} (h : Fresh i f) :
    Fresh i (fun s t => (f s t).2) :=
  ⟨fun s t ht => congrArg Prod.snd (h.support s t ht),
    fun s j t ht => (Voyage.halves (h.quiet s j t ht)).2,
    fun a b => congrArg Prod.snd (h.sample a b)⟩

lemma fresh_zero : Fresh i (fun _ _ => (0 : X)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => by simpa using (Real.exp_pos _).le, fun _ _ => rfl⟩

end

variable [Width] [FrameRegistration.Score] [Roster] [PacketTravel.Direct] [Reservation] [Gimbal] [Wet]
variable {l : Leg}

/-- Before feedback, all runs: paths causally consistent; emissions available
at every needed slice sample. -/
structure OnTime (v : Session i → Voyage l i) : Prop where
  used (s) : (v s).Used
  past {s s' a j} : Past s s' a j → (v s).Prefix (v s') (time i a j)
  fresh : Fresh i (fun s => (v s).dew)

namespace OnTime

variable {v : Session i → Voyage l i}

lemma delivered (h : OnTime v) : Delivered i l.stop (fun s => (v s).lands) :=
  fun p => (h.past p).lands

lemma near (h : OnTime v) : Fresh i (fun s t j => (v s).near j t) :=
  fresh_first h.fresh

lemma fax (h : OnTime v) : Fresh i (fun s => (v s).fax) :=
  fresh_first (fresh_second h.fresh)

lemma wall (h : OnTime v) : Fresh i (fun s => wallAt (v s).wall) :=
  fresh_second (fresh_second h.fresh)
end OnTime

variable [Intake] [PhysicalCascade.Almanac] [Command] [PoseLine]
variable [Pinpoint] [PoseLine.Charged] [Pinpoint.Paid] [Wet.SnapLaw]
variable [Cabled]

structure Enter (v : Session i → Voyage l i) : Prop where
  water : Stored i (fun s => waterAt (v s).water)
  cargo : Delivered i l.start (fun s => (v s).cargo)
  proxy {s s' a j} : Past s s' a j → ∀ t ∈ spin l,
    t < time i a j → (v s).proxy t = (v s').proxy t

open FrameRegistration.Raw (thinness)

lemma sailing (th : Ev i, thinness i ≤ 1 / 4) :
    Ev i, ∀ l, ∀ v : Session i → Voyage l i,
      (∀ s, (v s).pose = PoseLine.bundle s) →
      (∀ s, (v s).gust = Mesh.gust s) →
      Enter v → (∀ s, (v s).Ready) → OnTime v := by
  filter_upwards [PoseLine.Charged.good, Wet.SnapLaw.good,
    Pinpoint.Paid.good, th] with i line snap paid th l v pose gust h ready
  have posed (s) : (v s).Posed :=
    ⟨by rw [pose]; exact line.snug s, by rw [pose]; exact ⟨_, line.geared s⟩⟩
  have used (s) : (v s).Used := ⟨posed s, ready s⟩
  have past {s s' a j} (p : Past s s' a j) : (v s).Prefix (v s') (time i a j) :=
    ⟨used s, used s',
      by rw [pose, pose]; exact (line.past p).toRegularMatch,
      h.cargo p,
      fun t => h.water.earlier p t,
      by rw [gust, gust]; exact fun t => Cabled.velocity p t,
      h.proxy p⟩
  refine ⟨used, past, fun s t ht => (v s).dew_off snap (fun a => ht (spin_year _ a)),
    ?_, fun p pos => (past p.toPast).dew snap
      (by rw [pose, pose]; exact (line.now p).toRegularMatch) (time_step.mpr pos) th⟩
  intro s j t ht
  by_cases on : t ∈ spin l
  · have also := (spin_iff l ht).mp on
    have osc := line.osc s (Nat.zero_le _) ht (slice_left (slice_positive ht))
    rw [← pose] at osc
    have vp := ((posed s).vapor_osc on also osc).trans (min_le_right ..)
    have dt := line.elapsed ht (slice_left (slice_positive ht))
    exact paid _ _ (ready s) _ on _ also dt (((posed s).vapor_near on).1.trans th)
      (((posed s).vapor_near also).1.trans th) vp
  · rw [(v s).dew_off snap on, (v s).dew_off snap (mt (spin_iff l ht).mpr on), sub_self, norm_zero]
    exact (Real.exp_pos _).le

end

end StableCascade.Helm

end

end OAI.MathematicalPhysics.NavierStokes

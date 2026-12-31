module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Year
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ActiveTimeNeighborhoods
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget
import OAI.Analysis.AsymptoticField.KSet

/-!
# Right-inverse desk geometry (Paper III)

Discharges Timing and Layout of RI. Also workspace and rate
tools for other station calculations.

* K era dates: onset, sunset (gate for the solar star), rise
  (gate for the lunar star); through rise only winding lanes
  are admitted. First open workspace up (`full`), then support
  marker (`extra`); finally pin.
* Inlay: vorticity/forcing support fits compactly despite the
  changing workspace (in K use narrower lanes early, and for
  the remaining support exploit the temporal gap).
* Ledger certification for our widths, including changing
  vertical cap for K.
* Early colors jump this cap: sunset activates the wide cap;
  the narrow cap plus the solar axis buys this wide cap.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PortEnvironment

open Cadence Analysis.AsymptoticField Ports MovingDomain PressureFeedback Set
open HarmonicTransfer (FarApart)
open BufferedCylinder (Day Hall Signal Appointment Dates PaidOK)
open scoped FastCol

open Launch

variable [Scale] [p : Params]

/-! ## Workspace expansion thresholds -/

namespace Era

lemma ε_pos : 0 < ε := cpowN_pos _

lemma full_open : OpenRep full :=
  Fringe.openRep_right (norm_pos_iff.mpr ε_pos.ne') first

private lemma gap {a b x : 𝓡} (h : Fringe ‖ε‖ (0.30 + b * ε) x)
    (hab : a < b) (hn : ‖b - a‖ = 1) : 0.30 + a * ε < x :=
  h.lower (add_lt_add_right (mul_lt_mul_of_pos_right hab ε_pos) _)
    (by rw [add_sub_add_left_eq_sub, ← sub_mul, norm_mul, hn, one_mul])

lemma rise_full {x} (h : x ∈ full) : rise < x :=
  gap (b := 512) h (by norm_num) (by norm_num only [norm_ofNat_col])

lemma first_extra {x} (h : x ∈ extra) : first < x :=
  gap (b := 768) h (by norm_num) (by norm_num only [norm_ofNat_col])

lemma chain : extra ⊆ full := fun _ h => Fringe.le (first_extra h).le

lemma margin {B : Set 𝓡} (hB : KSet B) :
    MovingDomain.Inset (B ∩ full) (B ∩ extra) := by
  obtain ⟨C, hC, h₁, h₂⟩ := hB.superlevel NearlyInternalOn.id first
  exact ⟨C, hC, fun _ h => h₁ ⟨h.1, first_extra h.2⟩,
    fun _ h => ⟨(h₂ h).1, Fringe.le (h₂ h).2⟩⟩

end Era

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]

namespace Era

abbrev sunset := t2.gate (nodeV + 1)

/-- Basic timeline for K. -/
structure Map : Prop where
  onset : K.onset ≤ sunset
  rise : Before sunset Era.rise
  pier : Before Era.rise K.pin
  extra : StressInverse.after K.pin ⊆ extra

lemma cap_late {t} (h : sunset ≤ t) : cap t = wind :=
  ite_eq_left (suffixBand.mpr (.le h))

variable [FarApart] [GridOK] [BufferedCylinder.Dates]

lemma map : Map := by
  have hi : nodeV < t2.m := GridOK.v.lt
  have s : Before sunset rise := by
    have le : sunset ≤ neck := by
      have mono : StrictMonoOn t2.gate (Iic t2.m) :=
        fun _ _ _ hj lt => GridOK.timed₂.laws.gate_lt lt hj
      rw [← GridOK.finish₂]
      exact mono.monotoneOn hi self_mem_Iic hi
    have a : Before 0.295 0.30 :=
      ⟨by norm_num, by norm_num only [norm_div, norm_ofNat_col, norm_one]; tfast⟩
    exact (a.left (.le (le.trans GridOK.neck_lt.le))).right (.le before_rise)
  have p' : Before last K.pin := by
    have b : Before 0.30 K.pin := by
      rw [← show t1.gate nodeH = 0.30 from Dates.gate_mark]
      exact gate_before GridOK.timed₁ GridOK.hq GridOK.q.lt.le
    apply b.left (.ball _)
    rw [last, add_sub_cancel_left, norm_mul, norm_cpowN, norm_ofNat_col, one_mul]
    tfast
  exact
    { onset := K.onset_entry.le.trans
        (GridOK.timed₂.laws.gate_lt (Nat.lt_succ_self nodeV) hi).le
      rise := s
      pier := p'.left (.le (rise_full (chain (Fringe.le le_rfl))).le)
      extra := fun _ ht => Fringe.le (p'.right ((snow_after ht).weaken snow.le)).1.le }

end Era

/-! ## Workspace -/

namespace Launch

variable [Material.Farm] [LaunchLabels.Address]

variable (L : Launch)

lemma dom {q : StressInverse.ST} :
    q ∈ L.domain ↔ q.1 ∈ L.clock.dom ∧ q.2 ∈ yard 8 ∧
      (L = K → q.1 ∈ Era.full ∨ q.2 ∈ WindingPlacement.active) := by
  by_cases h : L = K <;> simp only [h, domain, ↓reduceIte, mem_ofPred, mem_prod,
      forall_true_left, IsEmpty.forall_iff, and_true]

lemma wrk {q : StressInverse.ST} :
    q ∈ L.work ↔ q.1 ∈ L.clock.dom ∧ q.2 ∈ yard L.edge ∧
      (L = K → q.1 ∈ Era.extra ∨ q.2 ∈ WindingPlacement.eraCore) := by
  by_cases h : L = K <;> simp only [h, work, ↓reduceIte, mem_ofPred, mem_prod,
      forall_true_left, IsEmpty.forall_iff, and_true]

omit [LaunchLabels.Address] [Material.Farm]
  [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] p [Scale] in
lemma belts : L.inner < L.body ∧ L.body < L.edge ∧ L.edge < 8 := by
  cases L <;> norm_num [inner, body, edge]

lemma full_lot {t} (ht : t ∈ L.clock.dom) (he : L = K → t ∈ Era.extra) :
    MovingDomain.fibre L.domain t = yard 8 ∧ MovingDomain.fibre L.work t = yard L.edge :=
  ⟨ext fun _ => L.dom.trans
    ⟨fun h => h.2.1, fun h => ⟨ht, h, fun e => .inl (Era.chain (he e))⟩⟩,
    ext fun _ => L.wrk.trans
    ⟨fun h => h.2.1, fun h => ⟨ht, h, fun e => .inl (he e)⟩⟩⟩

lemma prefix_lot {t} (ht : t ∈ K.clock.dom) (hs : t ≤ Era.rise) :
    MovingDomain.fibre K.domain t = Era.yardD ∧ MovingDomain.fibre K.work t =
      yard K.edge ∩ WindingPlacement.eraCore :=
  have f : t ∉ Era.full := fun h => (Era.rise_full h).not_ge hs
  ⟨ext fun _ => K.dom.trans
    ⟨fun h => ⟨h.2.1, (h.2.2 rfl).resolve_left f⟩, fun h => ⟨ht, h.1, fun _ => .inr h.2⟩⟩,
    ext fun _ => K.wrk.trans
    ⟨fun h => ⟨h.2.1, (h.2.2 rfl).resolve_left (fun a => f (Era.chain a))⟩,
      fun h => ⟨ht, h.1, fun _ => .inr h.2⟩⟩⟩

lemma lot_sub : L.work ⊆ L.domain := by
  intro q h
  obtain ⟨ht, hx, h⟩ := L.wrk.mp h
  exact L.dom.mpr ⟨ht, yard_mono L.belts.2.2.le hx,
    fun e => (h e).imp (Era.chain ·) (WindingPlacement.core_active ·)⟩

section Margin

variable [YardLaws]

lemma inlage : MovingDomain.Inlage L.clock.dom L.domain L.work := by
  have base := LaunchDepth.Track.open_screen L.track L.node
  have outer := YardLaws.region 8
  have h := YardLaws.margin L.belts.2.2 (L.belts.2.2.trans (by norm_num))
  by_cases he : L ≠ K
  · rw [domain, ite_eq_right he, work, ite_eq_right he]
    exact Inlage.prod base outer h
  replace he : L = K := not_ne_iff.mp he
  refine ⟨base, ?_, fun _ h => (L.dom.mp h).1, L.lot_sub, ?_⟩
  · rw [domain, ite_eq_left he]
    simp only [← and_assoc, ← WindingPlacement.cars_active]
    exact (base.prod outer).inter
      ((Era.full_open.preimage (f := Prod.fst) (by fun_prop)).union
      ((WindingPlacement.cars_open _).preimage (f := Prod.snd) (by fun_prop)))
  · intro B hB hb
    have early := ((Inset.of_kSet hB hb).prod (WindingPlacement.inset_core h)).left
      (fun _ g => L.dom.mpr ⟨g.1, g.2.1, fun _ => .inr g.2.2⟩)
    have late := ((Era.margin hB).prod h).left
      (fun _ g => L.dom.mpr ⟨hb g.1.1, g.2, fun _ => .inl g.1.2⟩)
    apply (early.union late).right
    intro q h
    have g := L.wrk.mp h.1
    rcases g.2.2 he with day | lane
    · exact .inr ⟨⟨h.2.1, day⟩, g.2.1⟩
    · exact .inl ⟨h.2.1, g.2.1, lane⟩

lemma marker (t) : MovingDomain.Inset (MovingDomain.fibre L.domain t) (MovingDomain.fibre L.work t) :=
  L.inlage.slice t

end Margin

private lemma carry {s t} (ht : t ∈ L.clock.dom)
    (f : L = K → s ∈ Era.full → t ∈ Era.full)
    (g : L = K → s ∈ Era.extra → t ∈ Era.extra) :
    MovingDomain.fibre L.domain s ⊆ MovingDomain.fibre L.domain t ∧
      MovingDomain.fibre L.work s ⊆ MovingDomain.fibre L.work t := by
  constructor
  · intro x hx
    obtain ⟨-, hx, h⟩ := L.dom.mp hx
    exact L.dom.mpr ⟨ht, hx, fun e => (h e).imp_left (f e)⟩
  · intro x hx
    obtain ⟨-, hx, h⟩ := L.wrk.mp hx
    exact L.wrk.mpr ⟨ht, hx, fun e => (h e).imp_left (g e)⟩

lemma later {s t} (ht : t ∈ L.clock.dom) (up : Fringe ‖Era.ε‖ s t) :
    MovingDomain.fibre L.domain s ⊆ MovingDomain.fibre L.domain t ∧
      MovingDomain.fibre L.work s ⊆ MovingDomain.fibre L.work t :=
  L.carry ht (fun _ h => Fringe.trans h up) (fun _ h => Fringe.trans h up)

lemma nearby {s t : 𝓡} (hs : s ∈ L.clock.dom) (ht : t ∈ L.clock.dom)
    (gap : ‖s - t‖ < ‖Era.ε‖) :
    MovingDomain.fibre L.domain s = MovingDomain.fibre L.domain t ∧
      MovingDomain.fibre L.work s = MovingDomain.fibre L.work t :=
  have a := L.later ht (.ball gap)
  have b := L.later hs (.ball' gap)
  ⟨a.1.antisymm b.1, a.2.antisymm b.2⟩

variable [FarApart] [GridOK] [BufferedCylinder.Dates]

lemma late {t : 𝓡} (ht : t ∈ L.clock.dom) (h : t ∈ StressInverse.after L.pin) :
    MovingDomain.fibre L.domain t = yard 8 ∧ MovingDomain.fibre L.work t = yard L.edge :=
  L.full_lot ht fun e => Era.map.extra (e ▸ h)

lemma increase {t s} (ht : t ∈ L.clock.dom) (h : s ∈ uIcc L.onset t) :
    MovingDomain.fibre L.domain s ⊆ MovingDomain.fibre L.domain t ∧
      MovingDomain.fibre L.work s ⊆ MovingDomain.fibre L.work t := by
  rcases mem_uIcc.mp h with h | h
  · exact L.later ht (.le h.2)
  · have n (e : L = K) : s ∉ Era.full := by
      subst e
      exact fun hs => (Era.rise_full hs).not_ge
        (h.2.trans (Era.map.onset.trans Era.map.rise.1.le))
    exact L.carry ht (fun e hs => (n e hs).elim) fun e hs => (n e (Era.chain hs)).elim

end Launch

/-!
## Rate comparisons

Vertical rates on the era: initially we pay the high working
rate (small cap), then we can pass to the smaller rate (wider
cap) from sunset on; even in that wide regime the active lane
constraint is stable through cap moves.
-/

section

variable [FarApart] [GridOK]
variable {s t : 𝓡}

namespace Era

lemma low_wind : StressInverse.Tier.K.payZ ≤ wind :=
  le_trans (by tfast) vertical.1

lemma wind_small : wind ≤ small := vertical.2.1

lemma high_small : small ≤ StressInverse.Tier.K.resolution := vertical.2.2

lemma wind_cap (t) : wind ≤ cap t := by
  unfold cap
  split
  · exact le_rfl
  · exact wind_small

lemma cap_small (t) : cap t ≤ small := by
  unfold cap
  split
  · exact wind_small
  · exact le_rfl

lemma cap_onset : cap K.onset = small := by
  have b : Before K.entry sunset :=
    gate_before GridOK.timed₂ (Nat.lt_succ_self nodeV) GridOK.v.lt
  exact ite_eq_right fun h =>
    Before.iff.mp (b.left (.le K.onset_entry.le)) ((suffixBand.mp h).weaken snow.le)

lemma cap_pin [BufferedCylinder.Dates] : cap K.pin = wind :=
  cap_late (map.rise.trans map.pier).1.le

lemma cap_mono (h : Fringe collar s t) : cap t ≤ cap s := by
  by_cases hs : s ∈ wide
  · have ht : t ∈ wide := suffixBand.mpr ((suffixBand.mp hs).trans h)
    simp [cap, hs, ht]
  · simpa only [cap, ite_eq_right hs] using cap_small t

end Era

namespace Launch

variable (L : Launch)

lemma payZ_le (t) : L.tier.payZ ≤ L.z t := by
  cases L
  case K => exact Era.low_wind.trans (Era.wind_cap _)
  all_goals tfast

lemma z_le (t) : L.z t ≤ L.tier.resolution := by
  cases L
  case K => exact (Era.cap_small _).trans Era.high_small
  all_goals tfast

lemma H_le (t) : L.tier.H ≤ L.z t :=
  L.tier.H_payZ.trans (L.payZ_le t)

lemma z_pos (t) : 0 < L.z t := L.tier.H_pos.trans_le (L.H_le _)

lemma z_mono (h : Fringe collar s t) : L.z t ≤ L.z s := by
  cases L
  case K => exact Era.cap_mono h
  all_goals exact le_rfl

variable [BufferedCylinder.Dates]

lemma z_either (t) : L.z t = L.z L.onset ∨ L.z t = L.z L.pin := by
  cases L
  case K =>
    simp only [z, Era.cap_onset, Era.cap_pin]
    unfold Era.cap
    split
    · exact .inr rfl
    · exact .inl rfl
  all_goals exact .inl rfl

variable [Calendar]

lemma same_short (ht : t ∈ L.clock.dom) (hs : L.clock.same t s) :
    ‖s - t‖ < ‖Era.ε‖ :=
  (hs.trans_lt (L.dial_brief ht.1)).trans (by cases L <;> tfast)

lemma same_collar (ht : t ∈ L.clock.dom) (hs : L.clock.same t s) :
    ‖s - t‖ < collar :=
  (L.same_short ht hs).trans (by tfast)

lemma same_z (ht : t ∈ L.clock.dom) (hs : L.clock.same t s) :
    L.z s = L.z t :=
  (L.z_mono (.ball' (L.same_collar ht hs))).antisymm (L.z_mono (.ball (L.same_collar ht hs)))

lemma same_lot [Material.Farm] [LaunchLabels.Address]
    (ht : t ∈ L.clock.dom) (hs : L.clock.same t s) :
    MovingDomain.fibre L.domain s = MovingDomain.fibre L.domain t ∧
      MovingDomain.fibre L.work s = MovingDomain.fibre L.work t :=
  L.nearby (L.clock_ok.mem ht hs) ht (L.same_short ht hs)

end Launch

end

/-! ## Timing, displacements, and ledgers -/

variable [Material.Farm] [LaunchLabels.Address]

namespace Launch

variable (L : Launch)
variable {t : 𝓡}

section Timing
variable [BufferedCylinder.Signal] [BufferedCylinder.Appointment]

lemma pier (c) : (L.desk c).pier = L.pin :=
  add_sub_cancel_right ..

variable [FarApart] [GridOK] [BufferedCylinder.Dates] [Calendar] [Routes] [BufferedCylinder.PaidOK]

lemma timing (c) : (L.desk c).Timing where
  dial := L.dial_ok
  gap := by
    change L.tier.smooth ^ _ ≤ ‖cpowN L.light‖
    cases L <;> tfast
  hours := inter_subset_left
  lateStart _ h := (by norm_num : (0.2 : 𝓡) ≤ 0.28).trans (L.lower h).le
  final _ h _ := L.final h
  start := L.onset_mem
  pier := (L.pier c).symm ▸ L.onset_pin.1.le
  act := by rw [pier]; exact L.activation.1.tick.1.le
  endAct := L.activation.2.1.le.trans (by norm_num)

omit [Calendar] [Routes] in
lemma days {c} (ht : t ∈ (L.desk c).days) :
    MovingDomain.fibre L.domain t = yard 8 ∧ MovingDomain.fibre L.work t = yard L.edge :=
  L.late ht.1 (.inl ((L.activation.1.right ((snow_after ht.2).weaken snow.le)).1.le))

lemma activated :
    MovingDomain.fibre L.domain L.activate = yard 8 ∧
      MovingDomain.fibre L.work L.activate = yard L.edge :=
  L.late L.act_mem (.inl L.activation.1.1.le)

lemma omega (c) : (L.desk c).omega = yard 8 := L.activated.1

end Timing

variable [FarApart] [GridOK] [YardLaws]
variable {x y : AsymptoticVector3}

/-- Through these widths (z-direction constraint only in K),
lots and support markers are stable. -/
lemma displace (h : ‖y - x‖ ≤ Real.exp (-p.B 302))
    (hz : L = K → ‖y 2 - x 2‖ ≤ Real.exp (-p.B 801)) :
    (x ∈ MovingDomain.fibre L.domain t → y ∈ MovingDomain.fibre L.domain t) ∧
    (x ∈ MovingDomain.fibre L.work t → y ∈ MovingDomain.fibre L.work t) := by
  have d : ‖y - x‖ ≤ Real.exp (-p.B 281) := h.trans (by tfast)
  have gap (e : L = K) : ‖y 2 - x 2‖ < ‖kappa‖⁻¹ :=
    (hz e).trans_lt (by rw [GridOK.norm_kappa, Cadence.delta]; tfast)
  constructor
  · intro hx
    obtain ⟨ht, hx, g⟩ := L.dom.mp hx
    refine L.dom.mpr ⟨ht, YardLaws.stable hx d, fun e => (g e).imp_right ?_⟩
    rw [← WindingPlacement.cars_active]
    exact WindingPlacement.cars_local (gap e)
  · intro hx
    obtain ⟨ht, hx, g⟩ := L.wrk.mp hx
    exact L.wrk.mpr ⟨ht, YardLaws.stable hx d,
      fun e => (g e).imp_right (WindingPlacement.cars_local (gap e))⟩

lemma speed_move (h : ‖y - x‖ ≤ L.tier.speed⁻¹) :
    (x ∈ MovingDomain.fibre L.domain t → y ∈ MovingDomain.fibre L.domain t) ∧
    (x ∈ MovingDomain.fibre L.work t → y ∈ MovingDomain.fibre L.work t) :=
  L.displace (h.trans (by cases L <;> tfast)) fun e =>
    (norm_le_pi_norm (y - x) 2).trans (h.trans (by rw [e]; tfast))

lemma cap_move {z} (hz : L.tier.payZ ≤ z) (h : ‖StressInverse.cap L.tier.H z (y - x)‖ ≤ 1) :
    (x ∈ MovingDomain.fibre L.domain t → y ∈ MovingDomain.fibre L.domain t) ∧
    (x ∈ MovingDomain.fibre L.work t → y ∈ MovingDomain.fibre L.work t) := by
  obtain ⟨h₁, h₂⟩ := (StressInverse.cap_le L.tier.H_pos L.tier.H_payZ).mp <|
    (StressInverse.cap_mono L.tier.H_pos L.tier.H_payZ hz _).trans h
  exact L.displace (h₁.trans (by cases L <;> tfast)) fun e =>
    h₂.trans (by rw [e]; tfast)

variable [BufferedCylinder.Dates] [Calendar]

lemma complementary : IsOpen (L.domain \ L.work) := by
  rw [Metric.isOpen_iff]
  rintro ⟨t, x⟩ ⟨h, n⟩
  have ht := (L.dom.mp h).1
  refine ⟨min (L.clock.span t) L.tier.speed⁻¹, lt_min (L.clock_ok.pos ht)
    (inv_pos.mpr (Real.exp_pos _)), ?_⟩
  rintro ⟨s, y⟩ hi
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hi
  have eq := L.same_lot ht (lt_min_iff.mp hi.1).1.le
  have d := (lt_min_iff.mp hi.2).2.le
  exact ⟨eq.1.ge ((L.speed_move d).1 h), fun k =>
    n ((L.speed_move ((norm_sub_rev _ _).trans_le d)).2 (eq.2.le k))⟩

variable [BufferedCylinder.Signal] [BufferedCylinder.Appointment]

lemma book_ok (c) {z : 𝓡 → ℝ}
    (lo : ∀ t, L.tier.payZ ≤ z t) (hi : ∀ t, z t ≤ L.tier.resolution)
    (same : ∀ {t s}, t ∈ L.clock.dom → L.clock.same t s → z s = z t) :
    ((L.desk c).book z).OK := by
  refine StressInverse.ledger_ok L.tier.H_pos (fun t _ => ⟨L.tier.H_payZ.trans (lo t), hi t⟩)
    L.clock_ok (fun h => (L.dom.mp h).1) same ?_
  intro q r h g
  have eq := (L.same_lot (L.dom.mp h).1 g.1).1
  exact eq.ge ((L.cap_move (lo q.1) g.2.le).1 h)

lemma ok (c) : (L.desk c).L.OK :=
  L.book_ok c L.payZ_le L.z_le L.same_z

lemma era_ok (c) : (L.desk c).eraLedger.OK :=
  { L.ok c with
    time := fun h => h.1
    mem := fun {q _} h g =>
      ⟨L.clock_ok.mem h.1 g.1, (L.cap_move (L.payZ_le q.1) g.2.le).1 h.2⟩ }

lemma paid_ok [Routes] [BufferedCylinder.PaidOK] (c) : (L.desk c).paid.OK :=
  have h := L.book_ok c (z := fun _ => L.tier.payZ) (fun _ => le_rfl)
    (fun _ => (L.payZ_le 0).trans (L.z_le _)) (fun _ _ => rfl)
  { h with
    time := fun k => h.time k.1
    mem := fun k g => ⟨h.mem k.1 g,
      ((L.timing c).same_active (h.time k.1) g.1).mpr k.2.1, mem_univ _⟩ }

end Launch

/-! ## Stars and final certification -/

namespace Launch

/-- Expected color stars. -/
def SkyMap (L : Launch) (c : Cargo) : Prop :=
  if L = K then ∃ s m, Era.Sun s ∧ (∀ f ∈ m, Era.Moon f) ∧ c.stars = Era.stars s m
  else c.stars = ∅

variable {L : Launch} {c : Cargo}

lemma SkyMap.empty (h : L.SkyMap c) (e : L ≠ K) : c.stars = ∅ :=
  (ite_eq_right e).mp h

lemma SkyMap.solar (h : K.SkyMap c) :
    ∃ s m, Era.Sun s ∧ (∀ f ∈ m, Era.Moon f) ∧ c.stars = Era.stars s m :=
  (ite_eq_left rfl).mp h

lemma SkyMap.has (h : L.SkyMap c) {k} (hk : k ∈ c.stars) :
    L = K ∧ ((∃ s, Era.Sun s ∧ k = Era.sun s) ∨ (∃ m, Era.Moon m ∧ k = Era.moon m)) := by
  have e : L = K := Classical.byContradiction fun g => ((h.empty g).le hk).elim
  subst e
  obtain ⟨s, m, a, b, u⟩ := h.solar
  rw [u] at hk
  rcases hk with hs | ⟨f, hf, he⟩
  · exact ⟨rfl, .inl ⟨s, a, hs⟩⟩
  · exact ⟨rfl, .inr ⟨f, b f hf, he⟩⟩

abbrev pet (L : Launch) (t : 𝓡) := {v | ‖StressInverse.cap L.tier.H (L.z t) v‖ < 1}

variable [FarApart] [GridOK] [BufferedCylinder.Dates]

-- Keep defeq away from concrete clocks t, u (important for kernel replay).
omit [Material.Farm] [LaunchLabels.Address]
  [FarApart] [GridOK] [BufferedCylinder.Dates] in
private lemma pet_const (h : L ≠ K) (t u : 𝓡) : L.pet t = L.pet u := by
  cases L
  case K => exact (h rfl).elim
  all_goals rfl

lemma SkyMap.width (h : L.SkyMap c) {k} (hk : k ∈ c.stars) (d : 𝓡) (hd : ‖d‖ < k.color.width) :
    d • k.axis ∈ L.pet L.pin := by
  suffices g : ‖d • k.axis‖ < (L.z L.pin)⁻¹ from
    (StressInverse.cap_lt L.tier.H_pos (L.H_le _)).mpr ⟨g.trans_le
      (inv_anti₀ L.tier.H_pos (L.H_le _)),
      (norm_le_pi_norm _ _).trans_lt g⟩
  rcases h.has hk with ⟨rfl, ⟨s, hs, rfl⟩ | ⟨m, _, rfl⟩⟩
  · simpa [Era.sun, z, Era.cap_pin, norm_smul, norm_asymptoticUnitVec, hs.width] using hd
  · simpa [Era.moon] using inv_pos.mpr (K.z_pos K.pin)

lemma SkyMap.jump (h : L.SkyMap c) :
    L.pet L.onset = L.pet L.pin ∨
      ∃ k ∈ c.stars, ∀ v ∈ L.pet L.pin, ∃ d : 𝓡,
        ‖d‖ < k.color.width ∧ v - d • k.axis ∈ L.pet L.onset := by
  by_cases eq : L = K
  · subst L
    right
    obtain ⟨s, m, hs, _, e⟩ := h.solar
    have hk : Era.sun s ∈ c.stars := e.symm ▸ Or.inl rfl
    refine ⟨_, hk, fun v hv => ?_⟩
    obtain ⟨g, d⟩ := (StressInverse.cap_lt K.tier.H_pos (K.H_le K.pin)).mp hv
    have hd : ‖v 2‖ < s.width := by simpa [hs.width, z, Era.cap_pin] using d
    refine ⟨_, hd, (StressInverse.cap_lt K.tier.H_pos (K.H_le _)).mpr ⟨?_, ?_⟩⟩
    · exact um_sub_lt g <|
        ((StressInverse.cap_lt K.tier.H_pos (K.H_le K.pin)).mp (h.width hk _ hd)).1
    · simpa [Era.sun, asymptoticUnitVec] using inv_pos.mpr (K.z_pos K.onset)
  · exact .inl (pet_const eq _ _)

variable [Calendar] [Routes]

lemma era_lot {t} (a : K.onset ≤ t) (b : t ≤ Era.rise) :
    t ∈ K.clock.dom ∧ MovingDomain.fibre K.domain t = Era.yardD ∧
    MovingDomain.fibre K.work t = yard K.edge ∩ WindingPlacement.eraCore :=
  have g := K.connected.out K.onset_mem K.pin_mem ⟨a, b.trans Era.map.pier.1.le⟩
  ⟨g, prefix_lot g b⟩

lemma era_start :
    MovingDomain.fibre K.domain K.onset = Era.yardD :=
  (era_lot le_rfl (Era.map.onset.trans Era.map.rise.1.le)).2.1

lemma SkyMap.day (h : L.SkyMap c) {k} (hk : k ∈ c.stars) :
    k.dom = MovingDomain.fibre L.domain L.onset ∧ k.color.launch = L.onset ∧ k.color.gate ≤ L.pin ∧
    L.pet k.color.gate = L.pet L.pin ∧
    ∀ t ∈ k.color.period, MovingDomain.fibre L.domain t = MovingDomain.fibre L.domain L.onset := by
  obtain ⟨rfl, g⟩ := h.has hk
  rw [era_start]
  have data : k.dom = Era.yardD ∧ k.color.launch = K.onset ∧
      k.color.gate ∈ Icc Era.sunset Era.rise := by
    rcases g with ⟨_, s, rfl⟩ | ⟨_, m, rfl⟩
    · exact ⟨rfl, s.start, s.stop.ge, s.stop.le.trans Era.map.rise.1.le⟩
    · exact ⟨rfl, m.start, Era.map.rise.1.le.trans m.stop.ge, m.stop.le⟩
  obtain ⟨d, a, b, c⟩ := data
  refine ⟨d, a, c.trans Era.map.pier.1.le, ?_, ?_⟩
  · simp only [pet, z, Era.cap_late b, Era.cap_pin]
  · exact fun _ ht => (era_lot (a.ge.trans ht.1) (ht.2.trans c)).2.1

variable [BufferedCylinder.Signal] [BufferedCylinder.Appointment] [YardLaws]

lemma SkyMap.epoch (h : L.SkyMap c) : Epoch (L.desk c).eraLedger L.onset L.pin c.stars := by
  have f : MovingDomain.fibre L.domain L.onset = ((L.desk c).eraLedger.slice L.onset).dom :=
    (MovingDomain.fibre_prod_of_mem L.onset_mem _).symm
  exact {
    ok := L.era_ok c
    start := L.onset_mem
    stop := L.pin_mem
    le := L.onset_pin.1.le
    connected := L.connected
    product := congrArg (L.clock.dom ×ˢ ·) f
    mono := fun _ _ a _ hv => (StressInverse.cap_mono L.tier.H_pos (L.H_le _)
      (L.z_mono (.le a)) _).trans_lt hv
    dichotomy := by
      intro t _
      change L.pet _ = L.pet _ ∨ L.pet _ = L.pet _
      rcases L.z_either t with g | g <;> simp [pet, g]
    dom := fun hk => (h.day hk).1.trans f
    launch := fun hk => (h.day hk).2.1
    gate := fun hk => (h.day hk).2.2.1
    wide := fun hk => (h.day hk).2.2.2.1
    width := fun hk => h.width hk
    jump := h.jump
  }

variable [BufferedCylinder.PaidOK]

lemma SkyMap.layout (h : L.SkyMap c) : (L.desk c).Layout where
  ok := L.ok c
  paidOK := L.paid_ok c
  z_lb t _ := L.payZ_le t
  z_ub t _ := L.z_le t
  epoch := by rw [pier]; exact h.epoch
  sky _ hk := (h.day hk).2.2.2.2
  nonK n := by
    have e : L ≠ K := by rintro rfl; exact n rfl
    obtain ⟨a, b⟩ := L.full_lot L.onset_mem (fun k => (e k).elim)
    exact ⟨h.empty e,
      (show L.domain = _ from (ite_eq_right e).trans (congrArg (_ ×ˢ ·) a.symm)),
      (show L.work = _ from (ite_eq_right e).trans (congrArg (_ ×ˢ ·) b.symm))⟩
  increase _ ht _ := L.increase ht
  omega _ ht := ⟨(L.days ht).1.trans L.activated.1.symm, (L.days ht).2.trans L.activated.2.symm⟩
  sub _ _ _ hx := L.activated.1.ge (L.dom.mp hx).2.1
  inlage := L.inlage
  complement := L.complementary
  stable q hq x hx := (L.speed_move (by rw [add_sub_cancel_left]; exact hx)).2 hq
  closed := (YardLaws.isClopen _).isClosed
  body := fun _ hx => L.activated.2.ge (yard_mono L.belts.2.1.le hx)

end Launch
end PressureFeedback.PortEnvironment

end

end OAI.MathematicalPhysics.NavierStokes

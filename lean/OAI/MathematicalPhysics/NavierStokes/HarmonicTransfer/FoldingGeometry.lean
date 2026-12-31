module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Route
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Statement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Geo.Rack.Walk
import OAI.Analysis.AsymptoticField.Exhaust
import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.Analysis.AsymptoticField.Radial

/-!
# Final assembly of the folding geometry (Paper II)

We assemble unit-disk vehicles (Walk) into a Route.

* Define a smoothed hole-clearance test and an extended unit disk
  placement (`score`, `seat`), regular even where the raw pillow
  projection cannot be used.
* Price changes of layout (`pricing`: from unit sharp cost to a subpower fee).
* Install vehicles (`Kit`). In particular, construct the walk and
  control the whole Lipschitz cost (`tabulate`).
* Assemble the route (`Kit.route`).
-/

open OAI.Analysis AsymptoticField SmoothRepresentative
open StandardScale NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-!
## Unit-placement of pillow points

To facilitate further analytic constructions we need a globally regular placement
of the pillow (correct off the holes). We build the clearance test by periodizing
one rounded distance function, and use the clearance as cutoff to extend the placement.
-/

namespace HarmonicTransfer.FoldingLayer.Geo.Rack

open AsymptoticField Meridian Pricing Long Set Settings
open scoped FastNormed FastCol FastAv Topology

variable [Scale]

namespace Round

def pad (x) := cclip (1 / 128) ((1 / 8) ^ 2) (100 ^ 2) (128 ^ 2) (rsq x)
def probe (x) := csqrt (pad x) - 128

lemma pad_lower (x) : 1 / 128 ≤ pad x :=
  (cclip.mem (by norm_num) (by norm_num) (by norm_num) _).1

lemma pad_pos (x) : 0 < pad x := lt_of_lt_of_le (by norm_num) (pad_lower x)

lemma probe_regular : Regular probe :=
  (((cclip.reg _ _ _ _).after regular_rsq).csqrt (fun x _ => pad_pos x)).sub (.const _)

lemma probe_even (x) : probe (-x) = probe x := by simp [probe, pad]

lemma probe_zero {x} (hx : 128 ≤ rad x) : probe x = 0 := by
  have h : (128 : 𝓡) ^ 2 ≤ rsq x := by rw [← sq_rad]; exact pow_le_pow_left₀ (by norm_num) hx _
  rw [probe, pad, cclip.right (by norm_num) (by norm_num) (by norm_num) h, csqrt_sq_eq_abs]
  norm_num

lemma probe_iff {b} (hb : b ∈ Icc (1 / 8 : 𝓡) 100) (x) :
    b ≤ 128 + probe x ↔ b ≤ rad x := by
  have bp := le_trans (by norm_num : (0 : 𝓡) ≤ 1 / 8) hb.1
  rw [probe, add_sub_cancel, ← sq_le_sq₀ bp (csqrt_nonneg _), sq_csqrt (pad_pos x).le,
    ← sq_le_sq₀ bp (rad_nonneg _), sq_rad]
  exact cclip.le_iff (by norm_num) (by norm_num)
    ⟨pow_le_pow_left₀ (by norm_num) hb.1 _, pow_le_pow_left₀ bp hb.2 _⟩

private lemma toe {a l : 𝓡} (ha : Limited a) (hl : Limited (l - a)⁻¹)
    {x : Plane} {f : Plane → 𝓡} (hf : AvRegAt f x) :
    AvRegAt (fun y => ctoe a l (f y)) x := by
  simp only [ctoe, cramp, div_eq_mul_inv]
  have h := hf.sub (.const ha)
  exact (AvRegAt.const ha).add ((h.mul (.const hl)).cstep.mul h)

lemma probe_bill (x) : JetBill 1 probe x 1 := by
  refine bill_disk (fun _ h => probe_zero h.le) (by ptrop) (fun x hx => ?_) x
  have hp : AvRegAt pad x := by
    refine (toe ?_ ?_ (toe ?_ ?_ (Asymptotic.AvRegAt.rsq (AvRegAt.id hx))).neg).neg
    all_goals norm_num <;> ptrop
  exact ((hp.csqrt (pad_pos x) (by ptrop [pad_lower x])).sub (.const (by ptrop))).vjet

end Round

variable [Settings]

open Round

def sensor (i t) (x) := probe ((e i t)⁻¹ • x)

/-- Smoothed clearance. -/
def score (t) (x) := 128 + pins Finset.univ (fun i => per (sensor i t)) x

variable {t : 𝓡}

lemma sensors (t) : Buttons (fun _ => 1 / 4) (fun i => sensor i t) := by
  refine ⟨fun _ => le_rfl, fun i x hx => ?_⟩
  apply probe_zero
  rw [rad_smul, abs_of_pos (inv_pos.mpr (e_pos i t)), inv_mul_eq_div,
    le_div_iff₀ (e_pos i t)]
  linear_combination hx + 128 * e_small i t

lemma score_program : Program nodes score := by
  unfold score
  refine RegularOn.add (.const _) (program_pins (f := fun t i => per (sensor i t))
    (fun i => ?_))
  have he : Tempo nodes (fun t => (e i t)⁻¹) := (e_tempo i).inv (fun t _ => (e_pos i t).ne')
  have h : Program nodes (sensor i) := probe_regular.after (he.lift.smul RegularOn.id.snd)
  exact h.periodize Band.good (fun t _ => (sensors t).short i)

lemma score_deck (t x) {k} (hk : Deck k) : score t (x + k) = score t x := by
  unfold score
  exact congrArg _ (pins_deck (fun _ => per_periodic) hk)

lemma score_even (t x) : score t (-x) = score t x := by
  unfold score
  have he i (y : Plane) : per (sensor i t) (-y) = per (sensor i t) y :=
    per_even (fun _ => by rw [sensor, smul_neg, probe_even]; rfl) _
  rw [pins_neg (hf := ?_)]
  · simp only [he]
  · exact fun i => per_periodic

section

variable {x : Plane}

lemma score_iff {b} (hb : b ∈ Icc (1 / 8 : 𝓡) 100) :
    b ≤ score t x ↔ Safe t b x := by
  have hs i : b * e i t ≤ 1 / 4 :=
    (mul_le_mul hb.2 (e_small i t) (e_pos i t).le (by norm_num)).trans (by norm_num)
  by_cases h : ∃ i p, Site i p ∧ rad (x - p) < 1 / 4
  · obtain ⟨i, p, hp, hx⟩ := h
    rw [score, (sensors t).near (Finset.mem_univ _) hp hx, sensor, probe_iff hb, rad_smul,
      abs_of_pos (inv_pos.mpr (e_pos i t)), inv_mul_eq_div, le_div_iff₀ (e_pos i t)]
    exact (away_local hs hp hx).symm
  · push Not at h
    rw [score, (sensors t).zero h, add_zero]
    exact iff_of_true (hb.2.trans (by norm_num)) (fun i p hp => (hs i).trans (h i p hp))

end

/-- Unit-disk placement, extended regularly through the holes. -/
def seat (t) (x) := cstep (4 * score t x - 1) • ticket t x

lemma seat_low {x} (hx : score t x < 1 / 4) : seat t x = 0 := by
  rw [seat, cstep_zero_of_nonpos (by linear_combination 4 * hx), zero_smul]

lemma Node.score_pclear (ht : Node t) {x} (hx : 1 / 8 ≤ score t x) : PClear (S t x) :=
  ht.S_pclear (((score_iff (by constructor <;> norm_num)).mp hx).pclear le_rfl)

lemma seat_program : Program nodes seat := by
  let U := nodes ×ˢ univ ∩ (fun p => score p.1 p.2) ⁻¹' Iio (1 / 4)
  let V := nodes ×ˢ univ ∩ (fun p => score p.1 p.2) ⁻¹' Ioi (1 / 8)
  have hU : OpenRep U := (Band.good.prod .univ).inter_preimage score_program.ni (.Iio _)
  have hV : OpenRep V := (Band.good.prod .univ).inter_preimage score_program.ni (.Ioi _)
  have hu : RegularOn (fun p => seat p.1 p.2) U :=
    (RegularOn.const 0).congr (fun _ h => seat_low h.2)
  have hv : RegularOn (fun p => seat p.1 p.2) V := by
    have h := pillow_good.reg.comp (S_program.mono (show V ⊆ _ from inter_subset_left))
      (fun p hp => (Node.score_pclear hp.1.1 (le_of_lt hp.2)).not_center)
    exact ((((RegularOn.const _).mul score_program).sub (.const _)).cstep.mono
      inter_subset_left).smul ((rim_tempo.lift.mono inter_subset_left).smul h)
  refine (hu.union hv hU hV).mono (fun p hp => ?_)
  rcases lt_or_ge (score p.1 p.2) (1 / 4) with h | h
  · exact Or.inl ⟨hp, h⟩
  · exact Or.inr ⟨hp, (show (1 / 8 : 𝓡) < 1 / 4 by norm_num).trans_le h⟩

open Filter

lemma seat_even (t) (x) : seat t (-x) = seat t x := by
  simp only [seat, ticket, score_even, (S_cov t).odd, pillow_good.even]

lemma seat_deck (t) (x) {k} (hk : Deck k) : seat t (x + k) = seat t x := by
  simp only [seat, ticket, score_deck _ _ hk, (S_cov t).deck _ hk,
    expand_one, pillow_good.deck _ hk]

namespace Node

variable {x y : Plane}

lemma seat_sq (ht : Node t) (x) : rsq (seat t x) ≤ R t := by
  rcases lt_or_ge (score t x) (1 / 4) with h | h
  · rw [seat_low h, rsq_zero]
    exact ht.R_pos.le
  · have hp := ht.score_pclear (x := x) (by linear_combination h)
    rw [seat, ticket, rsq_smul, rsq_smul, sq_csqrt ht.R_pos.le]
    have hi := pillow_good.inside (fun h => hp.not_center h.center)
    have hn := pow_le_one₀ (cstep_nonneg (4 * score t x - 1)) (cstep_le_one _) (n := 2)
    exact (mul_le_of_le_one_left (mul_nonneg ht.R_pos.le (rsq_nonneg _)) hn).trans
      (mul_le_of_le_one_right ht.R_pos.le hi.le)

lemma score_cont (ht : Node t) (x) : ContinuousAt (score t) x :=
  (score_program.regSlice ht).atPoint.diff.continuousAt

lemma seat_near (ht : Node t) (hx : Safe t 1 x) : seat t =ᶠ[𝓝 x] ticket t := by
  have hi : 1 / 2 < score t x :=
    lt_of_lt_of_le (by norm_num) ((score_iff (by constructor <;> norm_num)).mpr hx)
  filter_upwards [(ht.score_cont x).eventually (lt_mem_nhds hi)] with y hy
  rw [seat, cstep_one_of_one_le (by linear_combination 4 * hy), one_smul]

lemma seat_eq (ht : Node t) (hx : Safe t 1 x) : seat t x = ticket t x :=
  (ht.seat_near hx).self_of_nhds

lemma seat_inj (ht : Node t) (hx : Safe t 1 x) (hy : Safe t 1 y)
    (he : seat t x = seat t y) : Deck (x - y) ∨ Deck (x + y) := by
  rw [ht.seat_eq hx, ht.seat_eq hy, ticket, ticket] at he
  have hp {z} (hz : Safe t 1 z) : ¬ Deck (S t z) :=
    fun h => (ht.S_pclear (hz.pclear (by norm_num))).not_center h.center
  have hf := (pillow_good.fiber (hp hx) (hp hy)).mp
    (smul_right_injective _ (csqrt_pos.mpr ht.R_pos).ne' he)
  have hc := (S_cov t).inv_one (S_paid.bij ht)
  rw [← S_paid.undo_apply ht x, ← S_paid.undo_apply ht y]
  exact hf.imp hc.sub_deck hc.add_deck

end Node

lemma Node.seat_jac (ht : Node t) {x} (hx : Safe t 1 x) :
    jac (seat t) x = pillow.J * lam t := by
  have hp := ht.S_pclear (hx.pclear (by norm_num))
  have hs := ((S_program.regSlice ht).atPoint (x := x)).diff
  have hd := (pillow_good.jet hp).reg.diff
  rw [jac_congr (ht.seat_near hx)]
  unfold ticket
  have hc : DifferentiableAt 𝓡 (fun y => pillow.proj (S t y)) x := hd.comp x hs
  rw [jac_comp (g := fun y => csqrt (R t) • y) (by fun_prop) hc,
    jac_smul, sq_csqrt ht.R_pos.le, jac_comp hd hs,
    pillow_good.area hp.not_center, mul_left_comm, ht.jacS_out hx]

/-! ### Global jet bounds -/

abbrev stepsOne : Set Plane := {d | ‖d‖ ≤ 1}
abbrev UnitJet (f : Plane → Plane) (x) := PositiveOrderJetBound stepsOne f x stepsOne

omit [Settings] in
lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Pricing.Fare.unit
    {f : Plane → Plane} {x C}
    (hf : Fare C f x) (hb : ‖C‖ ≤ 1) :
    UnitJet f x := by
  have hn : 1 ≤ ‖C⁻¹‖ := by
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr (by ctrop [hf.high]))).mpr hb
  have off := VJetOffset.sharp hf.toll
  rw [norm_one] at off
  exact (off.mono_set (fun _ h => le_trans h hn)).toMap

omit [Settings] in
lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Pricing.Fare.unitPoly
    {f : Plane → Plane} {x C}
    (hf : Fare C f x) (hb : C ≼ₚ 1) :
    UnitJet f x :=
  hf.unit (by ctrop (mode := fine) [hb])

lemma score_jet (t) (x) : JetBound stepsOne (score t) x 1 := by
  unfold score
  refine ((JetBound.const 128).add (JetBound.sum zero_le_one (fun i _ => ?_))).mono ?_
  · have hs (z) : JetBill (e i t) (sensor i t) z 1 := by
      have hm : Toll (e i t) (fun y => (e i t)⁻¹ • y) z 1 :=
        ((VJetOffset.id (Subset.refl _)).const_smul _).mono (by ctrop)
      exact (probe_bill _).comp hm.map
    have h := (((sensors t).short i).per_bill hs _).comp
      ((VJetOffset.id (x := x) (Subset.refl _)).sub (.const (post i))).map
    have w := VJet.sharp h
    rw [norm_one] at w
    have hb : 1 ≤ ‖e i t‖ := by ctrop (mode := fine) [e_poly i t]
    exact w.mono_set (fun _ h => le_trans h hb)
  · exact max_le (by simp) le_rfl

lemma Node.seat_jet (ht : Node t) (x) : UnitJet (seat t) x := by
  suffices JetBound stepsOne (seat t) x 1 from this.map
  rcases lt_or_ge (score t x) (1 / 4) with h | h
  · refine ((JetBound.const 0).mono (by simp)).congr ?_
    filter_upwards [(ht.score_cont x).eventually (gt_mem_nhds h)] with y hy using seat_low hy
  have p := VJet.sharp (pillow_good.jet (ht.score_pclear (le_trans (by norm_num) h)))
  rw [norm_one] at p
  have a : JetBound stepsOne (fun y => 4 * score t y - 1) x 1 :=
    (((JetBound.const _).mul (score_jet _ _)).sub (.const _)).mono
      (max_le (by simp) (by simp))
  exact (((cjet_cstep _).comp a.map).smul ((JetBound.const _).smul
    (p.comp ((S_paid.fare ht x).unitPoly (by ctrop))))).mono
    (by
      simp only [one_mul, mul_one]
      have hb : csqrt (R t) ≼ₐ 1 := by ctrop [ht.R_pos, ht.R_upper]
      ctrop (mode := fine) [hb])

end HarmonicTransfer.FoldingLayer.Geo.Rack

namespace HarmonicTransfer.FoldingLayer.Geo

open AsymptoticField Meridian Pricing Set Rack Filter
open scoped FastNormed FastCol FastAv Topology

variable [Scale]

namespace Finish

variable {f : Plane → Plane}

lemma pricing (h : Finish f) : ∃ C, 1 ≤ C ∧ ‖C‖ ≤ 1 ∧ ∀ x, Fare C f x := by
  let P : Set Plane := {(1, 0), (0, 1)}
  have : Finite P := (Set.finite_singleton _ |>.insert _)
  have sub : P ⊆ stepsOne := by rintro _ (rfl | rfl) <;> simp [stepsOne]
  let bill (w : {w : List P // w ≠ []}) (x) := cmag (cds univ (w.val.map Subtype.val) f x)
  have ni w : NearlyInternal (bill w) := ni_cmag.after (h.reg.cds uniqueDiffOn_univ _).ni
  have fee w x (_ : x ∈ univ) : ‖bill w x‖ ≤ 1 := by
    unfold bill; rw [norm_cmag]
    refine (h.jet x).maps _ (fun _ hv => ?_) (by simpa using w.prop)
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    exact sub p.prop
  obtain ⟨C, hi, hb, all⟩ := SigmaK.ambient.bound ni fee
  refine ⟨C, hi, hb.le, fun x =>
    ⟨by ctrop [hi], ?_, by rw [h.jac_eq]; norm_num, by rw [h.jac_eq]; ctrop [hi]⟩⟩
  have e : PositiveOrderJetBound P f x (coin C) := by
    refine ⟨h.reg.atPoint, fun vs hv ne => ?_⟩
    lift vs to List P using hv
    have m := all ⟨_, by simpa using ne⟩ x trivial
    change cmag _ ≼ₐ _
    unfold bill at m
    ptrop [m]
  have j : Toll 1 f x C := by
    refine (CJetMap.vOffset e).extend_span (fun d hd => ?_)
    change cmag _ ≼ₐ _ at hd
    rw [show d = d.1 • (1, 0) + d.2 • (0, 1) by ext <;> simp]
    exact .add (.smul (by ptrop [hd]) (by simp [P])) (.smul (by ptrop [hd]) (by simp [P]))
  exact Asymptotic.VJetOffset.save j (by ctrop [hi]) (by ctrop)

end Finish

def layout (d : 𝓡) (x : Plane) := (1, 1) + d • x

lemma layout_train {d} (fat : 1 ≼ₐ d) (lim : d ≼ₐ 1) {u} :
    Paid 1 u (fun _ => layout d) := by
  have tr : Paid 1 u (fun _ x => (1, 1) + x) :=
    ⟨(RegularOn.const _).add RegularOn.id.snd, fun _ => Fare.translate _⟩
  exact (tr.chain (Paid.scale (by fun_prop) (fun _ _ => ⟨fat, lim⟩))).change (fun _ _ => by ctrop)

lemma jac_layout (d x) : jac (layout d) x = d ^ 2 := by
  unfold layout jac
  rw [fderiv_const_add]
  exact jac_smul d x

section

open Long

open Classical in
/-- Extend the atlas placement to the whole plane. -/
def extend (a : Atlas) (x : Plane) := if Limited x then a.place x else layout a.scale x

variable {a : Atlas}

lemma extend_outer (h : a.Good) {x} (hx : 4 ≤ rsq x) : extend a x = layout a.scale x := by
  rw [extend]
  split
  · exact h.outside ‹_› hx
  · rfl

lemma regular_extend (h : a.Good) : Regular (extend a) := by
  have small {x} (hx : rsq x < 5) : Limited x := by ptrop [hx]
  have h₁ : RegularOn (extend a) {x | rsq x < 5} :=
    (h.place_avr.regOn.mono (fun _ hx => small hx)).congr (fun _ hx => ite_eq_left (small hx))
  have h₂ : RegularOn (extend a) {x | 4 < rsq x} :=
    ((show RegularOn (layout a.scale) _ by unfold layout; fun_prop)).congr
      (fun _ hx => extend_outer h (le_of_lt hx))
  refine (h₁.union h₂ ((OpenRep.Iio _).preimage regular_rsq.ni)
    ((OpenRep.Ioi _).preimage regular_rsq.ni)).mono (fun x _ => ?_)
  change rsq x < 5 ∨ 4 < rsq x
  grind

lemma fare_extend (h : a.Good) (x) :
    Fare 1 (extend a) x ∧ jac (extend a) x = a.scale ^ 2 := by
  by_cases hx : Limited x
  · have e : extend a =ᶠ[𝓝 x] a.place :=
      (hx.eventually.filter_mono (nhds_le_aNhd _)).mono (fun _ hy => ite_eq_left hy)
    rw [jac_congr e]
    refine ⟨Fare.congr ?_ e, h.jac_place hx⟩
    refine ⟨by ctrop, ?_, (h.jac_place hx).symm ▸ pow_pos h.scale_bounds.1 _,
      by ctrop [h.jac_place hx, h.scale_fat]⟩
    rw [inv_one]
    exact (h.place_avr hx).vjet.offset
  have e : extend a =ᶠ[𝓝 x] layout a.scale := by
    have hi : 4 < rsq x := by ptrop [hx]
    exact (regular_rsq.atPoint.diff.continuousAt.eventually (lt_mem_nhds hi)).mono
      (fun _ hy => extend_outer h hy.le)
  rw [jac_congr e]
  have lim : a.scale ≼ₐ 1 := by ctrop [h.scale_bounds.1, h.scale_bounds.2]
  exact ⟨((layout_train h.scale_fat lim).fare (mem_univ 0) x).congr e, jac_layout ..⟩

end

namespace Rack

/-!
## Installing the unit disk vehicles in the desired layouts

Postcompose the seat at each node with a venue map. At all nonterminal
nodes, this uses the prescribed entry layout. At the terminal node it
uses the prescribed exit layout. The meridian walk incorporates these
choices; only the last step can incur a super-polylog cost.
-/

open Long Settings

variable [Settings]

def caliber (n δ) := δ * (csqrt (R n))⁻¹
def smaller := e (some 0) 0

lemma Run.ready {p : Atlas} {n} (hn : Run n) (hp : p.Good) :
    Ready (caliber n p.scale) (e none 0) smaller where
  d_pos := mul_pos hp.scale_bounds.1 (inv_pos.mpr (csqrt_pos.mpr hn.start.R_pos))
  d_fat := by
    rw [caliber]
    ctrop [hp.scale_fat, hn.start.R_lower, hn.start.R_upper]
  d_small := by
    rw [caliber, ← div_eq_mul_inv, div_le_iff₀ (csqrt_pos.mpr hn.start.R_pos)]
    refine hp.scale_bounds.2.le.trans ?_
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (csqrt_nonneg _))
    rw [mul_pow, sq_csqrt hn.start.R_pos.le]
    linear_combination hn.start.R_lower / 64
  outer_pos := e_pos _ _
  outer_fat := by rw [e, ite_eq_left one_half_pos]; ctrop [large, K_finite]
  outer_small := (e_small _ _).trans (by norm_num)
  inner_pos := e_pos _ _
  inner_poly := e_poly _ _
  inner_small := by rw [smaller, e]; scales [K_finite]

structure Kit where
  p : Atlas
  hp : p.Good
  n : 𝓡
  run : Run n
  final : Plane → Plane
  finish : Finish final
  fee : 𝓡
  fee_one : 1 ≤ fee
  fee_norm : ‖fee‖ ≤ 1
  bill : ∀ x, Fare fee final x

namespace Kit

variable (s : Kit)

abbrev d := caliber s.n s.p.scale
lemma ready : Ready s.d (e none 0) smaller := s.run.ready s.hp
lemma lim : s.d ≼ₐ 1 := by ctrop [s.ready.d_pos, s.ready.d_small]

def first (x) := extend s.p ((csqrt (R s.n))⁻¹ • x)
def last (x) := s.final (layout s.d x)

def venue (t : 𝓡) := if t < 1 / 2 then s.last else s.first
def tag (t : 𝓡) := if t < 1 / 2 then s.fee else 1

lemma start : s.venue s.n = s.first := ite_eq_right s.run.range.1.asymm

lemma stop : s.venue 0 = s.last := ite_eq_left one_half_pos

lemma first_factor : 1 ≼ₐ (csqrt (R s.n))⁻¹ ∧ (csqrt (R s.n))⁻¹ ≼ₐ 1 := by
  constructor <;> ctrop [s.run.start.R_lower, s.run.start.R_upper]

lemma mid_train : Paid 1 nodes (fun _ => layout s.d) := layout_train s.ready.d_fat s.lim

lemma venue_train : Train s.tag nodes s.venue := by
  have hp : Paid 1 nodes (fun _ => extend s.p) :=
    ⟨(regular_extend s.hp).after RegularOn.id.snd, fun _ x => (fare_extend s.hp x).1⟩
  have hf : Paid 1 nodes (fun _ => s.first) := (hp.chain
    (Paid.scale (by fun_prop) (fun _ _ => s.first_factor))).change (fun _ _ => by ctrop)
  have hl : Paid s.fee nodes (fun _ => s.last) :=
    let h : Paid s.fee nodes (fun _ => s.final) :=
      ⟨s.finish.reg.after RegularOn.id.snd, fun _ => s.bill⟩
    (h.chain s.mid_train).change (fun _ _ => by ctrop)
  unfold venue tag
  refine ⟨?_, fun ht => ?_⟩
  · rw [Program, nodes, union_prod]
    refine RegularOn.union
      ((hl.joint.mono (prod_mono subset_union_left (Subset.refl _))).congr (fun x h => ?_))
      ((hf.joint.mono (prod_mono subset_union_right (Subset.refl _))).congr (fun x h => ?_))
      ((OpenRep.Iio _).prod .univ) ((OpenRep.Ioo ..).prod .univ)
    · rw [ite_eq_left (mem_Iio.mp h.1)]
    · rw [ite_eq_right h.1.1.asymm]
  · split
    · exact hl.fare ht
    · exact hf.fare ht

lemma venue_area (t x) : jac (s.venue t) x = s.d ^ 2 := by
  unfold venue last first
  split
  · rw [jac_comp s.finish.reg.atPoint.diff (s.mid_train.diff zero_node _),
      s.finish.jac_eq, jac_layout, one_mul]
  · rw [jac_comp (regular_extend s.hp).atPoint.diff (by fun_prop),
      (fare_extend s.hp _).2, jac_smul, d, caliber, mul_pow]

lemma first_far {x} (hx : 4 ≤ rsq x) : s.first x = layout s.d x := by
  rw [first, extend_outer s.hp, layout, smul_smul]
  · rfl
  · rw [rsq_smul, inv_pow, sq_csqrt s.run.start.R_pos.le]
    exact hx.trans (le_mul_of_one_le_left (rsq_nonneg _)
      (one_le_inv₀ s.run.start.R_pos |>.mpr s.run.start.R_upper))

/-- Region for vehicle support and seat images. -/
def zone (x : Plane) := Limited x ∧ 1 / 2 < x.1

lemma mid_zone {x} (hx : rsq x < 4) :
    zone (layout s.d x) ∧ (layout s.d x).2 ≤ 5 := by
  have hr : rad x ≤ 2 := le_of_sq_le_sq (by rw [sq_rad]; linear_combination hx) (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold layout
    ptrop [hx, s.lim]
  · change 1 / 2 < 1 + s.d * x.1
    have hf := (abs_le.mp ((abs_fst_le_rad x).trans hr)).1
    have hd := s.ready.d_pos
    linear_combination s.d * hf + 2 * s.ready.d_small
  · change 1 + s.d * x.2 ≤ 5
    have hf := (abs_le.mp ((abs_snd_le_rad x).trans hr)).2
    have hd := s.ready.d_pos
    linear_combination s.d * hf + 2 * s.ready.d_small

variable {t : 𝓡} {x : Plane}

lemma off_zone (hx : ¬ (zone (layout s.d x) ∧ (t = s.n → (layout s.d x).2 ≤ 5))) :
    4 ≤ rsq x ∧ s.venue t x = layout s.d x := by
  have hf := le_of_not_gt (fun h => hx ⟨(s.mid_zone h).1, fun _ => (s.mid_zone h).2⟩)
  refine ⟨hf, ?_⟩
  unfold venue; split
  · next h =>
      by_contra e
      refine hx ⟨s.finish.supp e, ?_⟩
      rintro rfl
      exact absurd h s.run.range.1.asymm
  · exact s.first_far hf

lemma venue_zone (ht : Node t) (hx : rsq x ≤ 1) :
    zone (s.venue t x) ∧ (t = s.n → (s.venue t x).2 ≤ 5) := by
  obtain ⟨z, hz⟩ := (s.mid_train.bij ht).2 (s.venue t x)
  rw [← hz]
  by_contra h
  obtain ⟨hf, he⟩ := s.off_zone h
  rw [(s.venue_train.bij ht).1 (he.trans hz)] at hf
  exact (show (1 : 𝓡) < 4 by norm_num).not_ge (hf.trans hx)

omit [Settings] in
lemma tag_clear (ht : Leg t) : s.tag t = 1 := ite_eq_right ht.live

/-- Step map, incorporating both layouts. -/
def walk (t) (x) := s.venue (t - 1) (ride t (undo (s.venue t) x))

def cost (t) := tab rideExponent * s.tag (t - 1)

lemma walking : Train s.cost steps s.walk :=
  ((s.venue_train.reindex (by fun_prop) leg_prev).chain (ride_paid.chain
    (s.venue_train.inv.sub leg_node))).change (fun _ ht => by rw [s.tag_clear ht, cost]; ctrop)

lemma area (ht : Leg t) (x) : jac (s.walk t) x = 1 := by
  have h₁ := ride_paid.diff ht (undo (s.venue t) x)
  have h₂ := s.venue_train.inv.diff ht.node x
  have h := h₁.comp x h₂
  rw [Function.comp_def] at h
  unfold walk
  rw [jac_comp (s.venue_train.diff ht.prev _) h, jac_comp h₁ h₂,
    ht.ride_area, s.venue_train.jac_inv ht.node, s.venue_area, s.venue_area, one_mul,
    mul_inv_cancel₀ (pow_ne_zero _ s.ready.d_pos.ne')]

lemma walk_zone (ht : Leg t) (hx : s.walk t x ≠ x) : zone x := by
  obtain ⟨x, rfl⟩ := (s.mid_train.bij ht.node).2 x
  by_contra h
  have e (u) := s.off_zone (t := u) (fun p => h p.1)
  have hf := (show (1 : 𝓡) ≤ 4 by norm_num).trans (e t).1
  exact hx (by rw [walk, ← (e t).2, s.venue_train.undo_apply ht.node, ht.ride_out hf,
    (e _).2, (e t).2])

/-! ### Whole-route cost

The ordinary comparison factor per step before the final layout
is at most a fixed power of log N. Settle this cost, with a log
factor to spare, by charging a power of the cat expansion to every step.
-/

def fare (t) := s.tag (t - 1) ^ 6 * B ^ rideExponent / clogN

variable {j : 𝓡}

section
omit [Settings]

lemma tag_one (t) : 1 ≤ s.tag t := by
  unfold tag; split
  · exact s.fee_one
  · exact le_rfl

lemma tag_norm (t) : ‖s.tag t‖ ≤ 1 := by
  unfold tag; split
  · exact s.fee_norm
  · exact norm_one.le

lemma cost_norm (t) : ‖s.cost t‖ ≤ 1 := by
  rw [cost]
  have h : tab rideExponent ≼ₚ 1 := by ctrop
  ctrop (mode := fine) [s.tag_norm (t - 1), h]

lemma fare_one (t) : 1 ≤ s.fare t := by rw [fare]; scales [s.tag_one (t - 1)]

lemma fare_norm (t) : ‖s.fare t‖ ≤ 1 := by
  rw [fare]
  ctrop (mode := fine) [s.tag_norm (t - 1), show L ≼ₚ 1 by scales [],
    show clogN⁻¹ ≼ₚ 1 by ctrop]

abbrev grid := irange 0 s.n
abbrev legs := irange 0 (s.n - 1)

def tabulate (j) := s.tag (s.n - j) ^ 6 * q j ^ rideExponent

lemma tabulate_ni : NearlyInternalOn s.tabulate s.grid :=
  have ht : Tempo nodes s.tag := branch (.const _) (.const _)
  ((ht.ni.comp (by fun_prop) (fun _ => s.run.node)).pow _).mul (s.run.q_ni.pow _)

lemma tabulate_pos (hj : j ∈ s.grid) : 0 < s.tabulate j :=
  mul_pos (pow_pos (zero_lt_one.trans_le (s.tag_one _)) _)
    (pow_pos (one_pos.trans_le (s.run.q_lb hj)) _)

lemma tabulate_zero : s.tabulate 0 = 1 := by
  rw [tabulate, sub_zero, q_zero, tag, ite_eq_right s.run.range.1.asymm, one_pow, one_pow, one_mul]

lemma tabulate_step (hj : j ∈ s.legs) :
    clogN * s.fare (s.n - j) = s.tabulate (j + 1) / s.tabulate j := by
  rw [tabulate, tabulate, s.tag_clear (s.run.leg hj),
    one_pow, one_mul, sub_add_eq_sub_sub, mul_div_assoc, ← div_pow, s.run.q_step hj,
    fare, mul_div_cancel₀ _ clogN_pos.ne']

lemma tabulate_norm : ‖s.tabulate s.n‖ ≤ ‖q s.n‖ ^ rideExponent := by
  rw [tabulate, norm_mul, norm_pow, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (s.tag_norm _))

end

lemma walk_fare (ht : Leg t) (x y) :
    cmag (s.walk t x - s.walk t y) ≤ s.fare t * cmag (x - y) ∧
    cmag (undo (s.walk t) x - undo (s.walk t) y) ≤ s.fare t * cmag (x - y) := by
  have h := s.walking.lip ht x y
  have k := s.walking.inv.lip ht x y
  unfold cost at *
  unfold fare
  constructor <;> ptrop [L_pos, L_big, s.tag_one (t - 1), h, k]

/-!
## Obtaining the folding route

With the geometry and disk vehicles constructed in reverse indexing,
and a layout installed at each end, select the suffix by the desired
total expansion. This also gives the uniform power in the cost assertion.
-/

def route : Route where
  N := s.n
  time := time
  q := q
  eo j := e none (s.n - j)
  ei := smaller
  lam j := lam (s.n - j)
  J := s.d ^ 2 * pillow.J
  G j := G (s.n - j)
  Y j x := s.venue (s.n - j) (seat (s.n - j) x)
  walk j := s.walk (s.n - j)
  S := S s.n
  score j := score (s.n - j)

lemma eps (j) {p i} (hp : Site i p) : s.route.eps j p = e i (s.n - j) := by
  cases i with
  | none => rw [Route.eps, ite_eq_left (site_none.mp hp)]; rfl
  | some i => rw [Route.eps, ite_eq_right (by simp [hp.isDeck])]; rfl

lemma clear {j b x} : s.route.clear j b x ↔ Safe (s.n - j) b x := by
  constructor
  · intro h i p hp
    dsimp only
    rw [← s.eps j hp]
    exact h p hp.center
  · intro h p hp
    obtain ⟨i, hi⟩ := center_site hp
    rw [s.eps j hi]
    exact h i p hi

lemma node (hj : j ∈ s.grid) : s.route.At j := by
  have ht := s.run.node hj
  have hp := s.venue_train
  have hz (x) := (s.venue_zone ht ((ht.seat_sq x).trans ht.R_upper)).1
  exact {
    time_int := time_int hj.1
    time_bound := s.run.time_size hj
    q_eq := rfl
    q_lb := s.run.q_lb hj
    eo_poly := e_poly none (s.n - j)
    eo_lb := le_trans
      (mul_le_mul_of_nonneg_left inner_le (pow_nonneg K_pos.le _)) (e_lower none _)
    eo_ub := (e_small none (s.n - j)).trans (by norm_num)
    lam_bounds := ⟨ht.lam_lower, ht.lam_upper.trans (by norm_num)⟩
    Y_regular := (hp.reg ht).after (seat_program.regSlice ht)
    Y_jet x := (((hp.fare ht _).unit (s.tag_norm _)).cjet (hz x).1.norm).comp (ht.seat_jet x)
    Y_even x := congrArg (s.venue _) (seat_even _ x)
    Y_deck x _ hk := congrArg (s.venue _) (seat_deck _ x hk)
    Y_inj hx hy h := ht.seat_inj (s.clear.mp hx) (s.clear.mp hy) ((hp.bij ht).1 h)
    Y_jac {x} hx := (jac_comp (hp.diff ht _) (ht.seat_jet x).reg.diff).trans (by
      rw [s.venue_area, ht.seat_jac (s.clear.mp hx), ← mul_assoc]; rfl)
    Y_small x := (hz x).1
    Y_right x := (hz x).2
    score_regular := score_program.regSlice ht
    score_jet := score_jet _
    score_even := score_even _
    score_deck := score_deck _
    score_iff hb := (score_iff ⟨le_trans (by norm_num) hb.1, hb.2⟩).trans s.clear.symm
  }

lemma leg (hj : j ∈ s.legs) : s.route.Leg j := by
  have ht := s.run.leg hj
  have hw := s.walking
  have hb : s.route.B j = B := s.run.q_step hj
  have hd : s.route.dt j = dt := time_step _
  have hc : s.route.c j = c (s.n - j) := by
    change lam (s.n - j) / lam (s.n - (j + 1)) = _
    rw [sub_add_eq_sub_sub]; rfl
  exact {
    B_lb := by rw [hb]; scales []
    B_poly := by rw [hb]; scales []
    c_bounds := by rw [hc]; exact ⟨ht.c_lower, ht.c_upper⟩
    G_regular := G_paid.reg ht
    Gi_regular := G_paid.inv.reg ht
    G_bij := G_paid.bij ht
    G_deck x _ hk := by rw [hd, cat, dt_spec.2.2]; exact (G_cov _).deck x hk
    G_odd := (G_cov _).odd
    G_jet x := (G_paid.fare ht x).unitPoly (by ctrop)
    Gi_jet x := (G_paid.inv.fare ht x).unitPoly (by ctrop)
    G_lip x y := by rw [hb]; exact ht.lip x y
    Gi_lip x y := by rw [hb]; exact ht.inv_lip x y
    G_tri x := by rw [hb]; exact Rack.G_tri _ x
    G_jac_lb x := by rw [hc]; exact ht.jacG_c x
    G_jac_ub x := by rw [hb]; exact ht.jacG_sq x
    G_skew x := by rw [hb]; exact ht.skew_G x
    G_jac hx := by rw [hc]; exact ht.jacG_out (s.clear.mp hx)
    G_clear hx := by rw [s.clear, sub_add_eq_sub_sub]; exact ht.safe (s.clear.mp hx)
    walk_Y {x} hx := by
      have hi := s.clear.mp hx
      dsimp only [route]
      rw [walk, s.venue_train.undo_apply ht.node, ht.node.seat_eq hi, ht.ride_move hi,
        sub_add_eq_sub_sub, ht.prev.seat_eq ((ht.safe hi).weaken (by norm_num))]
    walk_regular := hw.reg ht
    back_regular := hw.inv.reg ht
    walk_bij := hw.bij ht
    walk_jac := s.area ht
    walk_jet x := (hw.fare ht x).unit (s.cost_norm _)
    back_jet x := (hw.inv.fare ht x).unit (by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (s.cost_norm _))
    walk_small := s.walk_zone ht
  }

omit [Settings] in
lemma reindex_ni {Z : Type} {Z₀ : ℕ → Type} [AsymptoticField.Model Z Z₀]
    {f : 𝓡 × Plane → Z} {a b : Set 𝓡} (hf : NearlyInternalOn f (b ×ˢ univ))
    (h : MapsTo (fun j => s.n - j) a b) :
    NearlyInternalOn (fun z => f (s.n - z.1, z.2)) (a ×ˢ univ) :=
  hf.comp (by fun_prop) (fun _ hz => ⟨h hz.1, trivial⟩)

lemma good : s.route.Good where
  N_pos := s.run.pos
  N_int := s.run.int
  N_size := s.run.low
  N_many := s.run.high
  time_ni := time_ni
  q_ni := s.run.q_ni
  eo_ni := (e_tempo none).ni.comp (f := fun j => s.n - j) (by fun_prop)
    (fun _ => s.run.node)
  lam_ni := lam_tempo.ni.comp (f := fun j => s.n - j) (by fun_prop)
    (fun _ => s.run.node)
  G_ni := s.reindex_ni G_paid.joint.ni (fun _ => s.run.leg)
  Gi_ni := s.reindex_ni G_paid.inv.joint.ni (fun _ => s.run.leg)
  Y_ni := s.reindex_ni (s.venue_train.joint.ni.comp (NearlyInternalOn.id.fst.prod seat_program.ni)
    (fun _ h => ⟨h.1, trivial⟩)) (fun _ => s.run.node)
  walk_ni := s.reindex_ni s.walking.joint.ni (fun _ => s.run.leg)
  back_ni := s.reindex_ni s.walking.inv.joint.ni (fun _ => s.run.leg)
  score_ni := s.reindex_ni score_program.ni (fun _ => s.run.node)
  time_zero := Rack.time_zero
  q_zero := Rack.q_zero
  ei_pos := s.ready.inner_pos
  ei_poly := s.ready.inner_poly
  J_pos := mul_pos (pow_pos s.ready.d_pos _) pillow_good.J_pos
  J_small := by
    change s.d ^ 2 * pillow.J ≼ₐ 1
    ctrop [s.lim, pillow_good.J_bdd]
  J_fat := by
    change 1 ≼ₐ s.d ^ 2 * pillow.J
    ctrop [s.ready.d_fat, pillow_good.J_fat]
  node := s.node
  step := s.leg
  low x := by
    have ht : Node (s.n - 0) := by rw [sub_zero]; exact s.run.start
    exact (s.venue_zone ht ((ht.seat_sq x).trans ht.R_upper)).2 (sub_zero _)

lemma cheap : s.route.Cheap ‖q s.n‖ rideExponent :=
  ⟨s.tabulate, s.tabulate_ni, (fun _ => s.tabulate_pos), s.tabulate_zero, s.tabulate_norm,
    fun _ hj => ⟨_, s.fare_one _, s.fare_norm _, s.tabulate_step hj,
      s.walk_fare (s.run.leg hj)⟩⟩

lemma starts : s.route.Starts clogN⁻¹ (s.p.place ∘ pillow.proj) := by
  have h := s.run.start
  exact {
    eo_initial := by
      change e none (s.n - 0) ≺ₐ clogN⁻¹
      rw [sub_zero, e, ite_eq_right s.run.range.1.asymm]
      ctrop [K_finite, L_pos, L_big]
    close x := by
      change cmag (S s.n x - x) ≺ₐ clogN⁻¹
      ptrop [h.shift x, L_pos, L_big]
    triangle x := (S_tri s.n x).trans (one_mul _)
    odd := (S_cov s.n).odd
    deck x _ hk := by simpa only [expand_one, route] using (S_cov s.n).deck x hk
    inv_regular := S_paid.inv.reg h
    bij := S_paid.bij h
    inv_jet x := (S_paid.inv.fare h x).unitPoly (by ctrop)
    eq {x} hx := by
      rw [s.clear, sub_zero] at hx
      dsimp only [route]
      rw [sub_zero, s.start, first, h.seat_eq hx, ticket,
        inv_smul_smul₀ (csqrt_pos.mpr h.R_pos).ne']
      have hi := pillow_good.inside (fun d => (h.clear_S hx).not_center d.center)
      exact ite_eq_left (show Limited (pillow.proj (S s.n x)) by ptrop [hi])
  }

lemma ends : Ends s.route pillow s.d (e none 0) smaller s.final where
  outer_eq := by
    change e none (s.n - s.n) = _
    rw [sub_self]
  inner_eq := rfl
  eq {x} hx := by
    have hs : Safe 0 1 x := sub_self s.n ▸ s.clear.mp hx
    dsimp only [route]
    rw [sub_self, s.stop, zero_node.seat_eq hs, ticket, S_terminal, R_zero, csqrt_one, one_smul]
    rfl

end Kit
end Rack
end HarmonicTransfer.FoldingLayer.Geo

namespace HarmonicTransfer.FoldingLayer

open Geo Geo.Rack AsymptoticField Meridian Long
open scoped FastNormed FastCol FastAv

/-- Geometry of folding with target total expansion D. -/
public theorem Geo.exists_route : ∃ K : ℕ, ∀ [Scale] (p : Atlas), p.Good →
    ∀ D : ℝ, 1 < D →
    ∃ d outer inner, Ready d outer inner ∧ ∀ M, Finish M →
      ∃ r : Route, r.Good ∧ r.Starts clogN⁻¹ (p.place ∘ p.pillow.proj) ∧
        ‖r.q r.N‖ = D ∧ Ends r p.pillow d outer inner M ∧ r.Cheap D K := by
  refine ⟨rideExponent, ?_⟩
  intro _ p h D hD
  obtain ⟨inst, eq⟩ := settings h.pillow
  rw [← eq]
  obtain ⟨n, hn, hq⟩ := exists_run D hD
  refine ⟨_, _, _, hn.ready h, ?_⟩
  intro M hM
  obtain ⟨fee, hfee, hfee', hbill⟩ := hM.pricing
  let s : Kit := ⟨p, h, n, hn, M, hM, fee, hfee, hfee', hbill⟩
  rw [← hq]
  exact ⟨s.route, s.good, s.starts, rfl, s.ends, s.cheap⟩

end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes

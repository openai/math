module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.ManeuversOfGapAndReserveReturns
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Kick.Statement
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Workshop
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.PacketTravel

open Analysis.AsymptoticField StableCascade TwoRegionControl Set Metric
open scoped FastCol

open Function

namespace Barge

open Workshop

variable [Scale] [Params]

abbrev reach := ‖spanW (-1)‖
abbrev unit := spanW (-5)
abbrev gap := spanW 1

structure Fits (U : Set AsymptoticVector3) (d : AsymptoticVector3) : Prop where
  openU : IsOpen U
  start {x} : x ∈ U → ‖x‖ ≤ reach
  shift : ‖d‖ ≤ reach

/-- Plane starts through a, moves by b. -/
structure Manifest (U L : Set AsymptoticVector3) (u l : AsymptoticVector3)
    (i : Fin 3) (a b : AsymptoticVector3) : Prop where
  high : Fits U u
  low : Fits L l
  plane : ‖a‖ ≤ reach
  move : ‖b‖ ≤ reach
  above {x} : x ∈ U → a i + gap ≤ x i ∧ a i + b i + gap ≤ x i + u i
  below {x} : x ∈ L → x i ≤ a i ∧ x i + l i ≤ a i + b i

/-- Translation in motor units; x and d are in slot units. -/
def trip (d : AsymptoticVector3) (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  unit⁻¹ • x + cstep t • (unit⁻¹ • d)

theorem trip_regular (d : AsymptoticVector3) : Regular (uncurry (trip d)) :=
  ((RegularOn.const _).smul RegularOn.id.snd).add
    ((regular_cstep.after RegularOn.id.fst).smul (.const _))

private theorem trip_one (d x) : Regular (fun t => trip d t x) :=
  (trip_regular d).after (RegularOn.id.prod (.const x))

private abbrev margin := unit⁻¹ * gap

variable [FarApart]

private theorem small {x : AsymptoticVector3} (hx : ‖x‖ ≤ reach) : ‖unit⁻¹ • x‖ ≤ wi 4 := by
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans (by tfast)

private theorem ride {d x : AsymptoticVector3} (hd : ‖d‖ ≤ reach) (hx : ‖x‖ ≤ reach) (t : 𝓡) :
    JetBound (closedBall 0 1) (fun s => trip d s x) t (wi 4) :=
  (((JetBound.const _).mono (small hx)).add
    (((cjet_cstep t).mono_set (fun _ => mem_closedBall_zero_iff.mp)).smul
      ((JetBound.const _).mono (small hd)))).mono (by tfast)

theorem trip_loc {d x : AsymptoticVector3} (hd : ‖d‖ ≤ reach) (hx : ‖x‖ ≤ reach) (t : 𝓡) :
    ‖trip d t x‖ ≤ wi 4 :=
  (ride hd hx t).norm

private theorem separated_trip {i : Fin 3} {x d y f : AsymptoticVector3} {c : 𝓡}
    (h : x i + c ≤ y i) (h' : x i + d i + c ≤ y i + f i) (t : 𝓡) :
    unit⁻¹ * c ≤ (trip f t y - trip d t x) i := by
  have k : c ≤ y i + cstep t * f i - (x i + cstep t * d i) := by
    have pos := cstep_nonneg t
    have neg := sub_nonneg.mpr (cstep_le_one t)
    linear_combination (1 - cstep t) * h + cstep t * h'
  apply (mul_le_mul_of_nonneg_left k (show 0 ≤ unit⁻¹ from inv_nonneg.mpr ?_)).trans_eq
  · simp only [trip, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · tfast

section

variable {U L : Set AsymptoticVector3} {u l : AsymptoticVector3}
  {i : Fin 3} {a b : AsymptoticVector3} (M : Manifest U L u l i a b)
include M

private theorem Manifest.top {x} (hx : x ∈ U) (t : 𝓡) :
    margin ≤ (trip u t x - trip b t a) i :=
  separated_trip (M.above hx).1 (M.above hx).2 t

private theorem Manifest.bottom {x} (hx : x ∈ L) (t : 𝓡) :
    (trip l t x - trip b t a) i ≤ 0 := by
  have e := separated_trip (c := 0)
    ((add_zero _).trans_le (M.below hx).1) ((add_zero _).trans_le (M.below hx).2) t
  rw [mul_zero, Pi.sub_apply] at e
  exact sub_nonpos.mpr (sub_nonneg.mp e)

theorem Manifest.trip_gap {x y} (hx : x ∈ U) (hy : y ∈ L) (t : 𝓡) :
    wi 6 ≤ ‖trip u t x - trip l t y‖ := by
  have m : margin ≤ (trip u t x - trip l t y) i :=
    (M.top hx t).trans (sub_le_sub_left (sub_nonpos.mp (M.bottom hy t)) _)
  calc
    _ ≤ ‖margin‖ := by tfast
    _ ≤ _ := norm_mono (by tfast) m
    _ ≤ _ := norm_le_pi_norm _ _

end

private def drift (d : AsymptoticVector3) : Wind := fun t _ => stepDot t • (unit⁻¹ • d)

omit [FarApart] in
private theorem reg (d) : Regular (uncurry (drift d)) :=
  (regular_stepDot.after RegularOn.id.fst).smul (.const _)

private abbrev R := wi 0.5
private abbrev w := wi 6
private abbrev B := e 183

private theorem masked {d} (hd : ‖d‖ ≤ reach) (m : Mask w)
    (off : ∀ x, R < ‖x‖ → m.off x) :
    Motor (m.cover (drift d)) B B where
  reg := m.cover_regular (reg d)
  jet q := by
    have h (p) : JetBound (closedBall 0 B⁻¹) (uncurry (drift d)) p 1 := by
      have proj := ball_map ((CJetOffset.id_closedBall p (show 0 ≤ B⁻¹ by tfast)).fst.mono
        (show B⁻¹ ≤ 1 by tfast))
      exact (((jetNorm_stepDot _).comp proj).smul
        ((JetBound.const _).mono (small hd))).mono (by tfast)
    exact (m.cover_jet_all (by tfast) (by tfast) (by tfast) off
      (reg d) (fun p _ => h p) q).mono (by tfast)
  div _ := m.cover_div (reg d) (fun _ => cdiv_const ..)
  supp {t x} h := by
    constructor
    · by_contra n
      exact h (m.cover_rest (fun _ => by rw [drift, stepDot_silent n, zero_smul]) _)
    · exact le_of_not_gt (fun n => h ((off x n).cover ..))

private def moving (a b : AsymptoticVector3) (v : Wind) : Wind :=
  fun t x => v t (x - trip b t a)

private theorem move {a b : AsymptoticVector3} (ha : ‖a‖ ≤ reach) (hb : ‖b‖ ≤ reach)
    {v} (h : Motor v B B) : Motor (moving a b v) B B where
  reg := h.reg.after (RegularOn.id.fst.prod (RegularOn.id.snd.sub
    ((trip_one b a).after RegularOn.id.fst)))
  jet q := by
    have plane := CJetOffset.narrow_ball (r := B⁻¹) (B := B⁻¹) (ride hb ha q.1).toOffset
      (by tfast) (by tfast) (by tfast)
    have id := CJetOffset.id_closedBall q (show 0 ≤ B⁻¹ by tfast)
    have rel := id.snd.sub (plane.comp (ball_map id.fst))
    exact (h.jet _).comp (ball_map ((id.fst.prod rel).mono (by tfast)))
  div t x := by
    unfold moving
    simpa only [cdiv, sub_eq_add_neg, dirDerivWithin_comp_add_right] using h.div t (x - trip b t a)
  supp {t x} hn := by
    obtain ⟨ht, hx⟩ := h.supp (t := t) (x := x - trip b t a) hn
    exact ⟨ht, by trop [hx, trip_loc hb ha t]⟩

/-- Cohort motion in motor units. -/
def Carries (v : Wind) (d : AsymptoticVector3) (U : Set AsymptoticVector3) : Prop :=
  ∀ x ∈ U, CTraj v (fun t => trip d t x) (Icc 0 1)

omit [FarApart] in
private theorem carries {v : Wind} {d : AsymptoticVector3} {U : Set AsymptoticVector3}
    (hv : ∀ x ∈ U, ∀ t, v t (trip d t x) = drift d t (trip d t x)) : Carries v d U := by
  intro x hx
  refine ⟨((trip_one d x).mono (subset_univ _)).ni, fun t _ => ?_⟩
  rw [hv x hx]
  exact (((hasDerivAt_cstep t).smul_const _).const_add _).hasDerivWithinAt

private theorem inside {d x a b : AsymptoticVector3} (hd : ‖d‖ ≤ reach) (hx : ‖x‖ ≤ reach)
    (ha : ‖a‖ ≤ reach) (hb : ‖b‖ ≤ reach) (t) : ‖trip d t x - trip b t a‖ < R := by
  trop [trip_loc hd hx t, trip_loc hb ha t]

/-- Localized motor realizing both translations. -/
theorem Manifest.motor {U L u l i a b} (M : Manifest U L u l i a b) :
    ∃ v, Motor v (e 183) (e 183) ∧ Carries v u U ∧ Carries v l L := by
  obtain ⟨k, yes, no⟩ := Mask.ball (r := w) (show 0 < R by tfast) (by tfast)
  obtain ⟨m, high, low⟩ := Mask.above (r := w) i (show 0 < margin by tfast)
    (by rw [sub_zero]; tfast)
  refine ⟨_, Barge.move M.plane M.move ((masked M.high.shift (k * m)
      (fun x h => (no x h).mul_right _)).add (masked M.low.shift (k * m.complement)
      (fun x h => (no x h).mul_right _))),
    carries (fun x hx t => ?_), carries (fun x hx t => ?_)⟩
  · have ib := yes _ (inside M.high.shift (M.high.start hx) M.plane M.move t)
    have top := high _ (M.top hx t)
    rw [moving, Pi.add_apply, Pi.add_apply, (ib.mul top).cover,
      (top.complement.mul_left k).cover, add_zero]
    rfl
  · have ib := yes _ (inside M.low.shift (M.low.start hx) M.plane M.move t)
    have bottom := low _ (M.bottom hx t)
    rw [moving, Pi.add_apply, Pi.add_apply, (bottom.mul_left k).cover,
      (ib.mul bottom.complement).cover, zero_add]
    rfl

end Barge

/-!
## Realization of Dock and Sail

Invoke the §24 CW playback theorem on the entire maneuver
(two relative masks at once). We then have charts literally exact
at both endpoints for placement and protection. Even through the
maneuver the two cohorts stay separated: they share a postmap.

For both maneuvers the two cohorts are Side and a second small
group. For Dock, Side is headed to donor; hold recipient fixed.
For Sail, Side is bound for aperture; the other group is
ToMain (diagonal shift allowed).
-/

open Kick Program
open scoped FastVJet

section
variable [Scale] [Params] [FarApart]

namespace Barge

private abbrev fee := e 171
private abbrev rate := e 181

private abbrev radius := ‖spanW (-7)‖

/-- The physical command is inexpensive even on tubes around passenger motion. -/
private theorem tube_sound [HarmCol] {c : Wave 2} {a b}
    (h : Active a b c (e 175)) {U : Set AsymptoticVector3} {F : Wind}
    (loc : ∀ t ∈ Icc a b, ∀ x ∈ U, ‖F t x‖ ≤ radius) :
    Return.Sound (Icc a b) (fun t => Return.tube U fee⁻¹ (F t)) fee⁻¹ fee
      (fun t => VJet.ceval (c t)) where
  ni := by
    have id : Regular (fun p : 𝓡 × AsymptoticVector3 => p) := RegularOn.id
    have reg := (VJet.regular_ceval 2).after ((h.reg.after id.fst).prod id.snd)
    exact reg.ni.mono (subset_univ _)
  reg t _ := by
    have id : Regular (fun x : AsymptoticVector3 => x) := RegularOn.id
    have reg := (VJet.regular_ceval 2).after ((RegularOn.const (c t)).prod id)
    exact reg.mono (subset_univ _)
  div t _ x _ := VJet.cdiv_ceval (c t) x
  jet t ht x hx := by
    obtain ⟨y, hy, d⟩ := hx
    refine ((VJet.cjet_ceval (c t) x).mono ?_).mono_set
      (fun _ hv => le_max_of_le_left ((mem_closedBall_zero_iff.mp hv).trans (by tfast)))
    trop [mem_closedBall_iff_norm.mp d, loc t ht y hy, (h.jet t).norm]

/-- Follow a passenger: compact trip, then the playback postmap; scale back. -/
private def chart (a b : 𝓡) (P : Wind) (d : AsymptoticVector3) : Wind :=
  fun t x => unit • P (untick a b t) (trip d (untick a b t) x)

private theorem unit_ne : unit ≠ 0 := by tfast

private theorem fits {U d} (f : Fits U d) {x} (hx : x ∈ U) (t) :
    trip d t x ∈ minusBall :=
  mem_closedBall_zero_iff.mpr ((trip_loc f.shift (f.start hx) t).trans (by tfast))

private theorem label_map (d t x) :
    PositiveOrderJetBound (closedBall 0 fee⁻¹) (trip d t) x (closedBall 0 rate⁻¹) := by
  have id := CJetOffset.id_closedBall x (show 0 ≤ fee⁻¹ by tfast)
  have h := (id.const_smul unit⁻¹).add_const (cstep t • (unit⁻¹ • d))
  exact Workshop.ball_map (h.mono (by tfast))

/-- Command in motor units, centered at zero. -/
private def wind (a b : 𝓡) (c : Wave 2) : Wind :=
  fun t x => (b - a) • unit⁻¹ • VJet.ceval (c (tick a b t)) (unit • x)

section

variable {v P : Wind} {a b : 𝓡} {c : Wave 2}
variable (time : a < b) (play : Post v (wind a b c) P minusBall rate)
variable {U d} (f : Fits U d)

include time play f

private theorem location {t x} (ht : t ∈ Icc a b) (hx : x ∈ U) :
    ‖chart a b P d t x‖ ≤ radius := by
  rw [chart, norm_smul]
  exact (mul_le_mul_of_nonneg_left
    (play.jet _ (untick_mem time ht) _ (fits f hx _)).norm (norm_nonneg _)).trans (by tfast)

private theorem traj (high : Carries v d U) {x} (hx : x ∈ U) :
    CTraj (fun t => VJet.ceval (c t)) (fun t => chart a b P d t x) (Icc a b) := by
  have y := play.tracks Subset.rfl ordConnected_Icc _
    (fun t _ => fits f hx t) (high x hx)
  apply (ctraj_tick time).mp
  simp only [chart, untick_tick time]
  refine ⟨(NearlyInternalOn.const _).smul y.ni, fun t ht => ?_⟩
  have k := (y.deriv t ht).const_smul unit
  rwa [wind, smul_comm unit (b - a), smul_inv_smul₀ unit_ne] at k

private theorem co {t x y} (ht : t ∈ Icc a b) (hx : x ∈ U) (hy : y ∈ U) :
    ‖x - y‖ ≤ fee * ‖chart a b P d t x - chart a b P d t y‖ := by
  have k := play.co _ (untick_mem time ht) (fits f hx (untick a b t))
    (fits f hy (untick a b t))
  rw [show trip d (untick a b t) x - trip d (untick a b t) y = unit⁻¹ • (x - y) by
    rw [trip, trip, add_sub_add_right_eq_sub, smul_sub], norm_smul, norm_inv] at k
  rw [chart, chart, ← smul_sub, norm_smul]
  trop [k]

private theorem one [HarmCol] (active : Active a b c (e 175)) (high : Carries v d U) :
    FerriesOne a b U d c (chart a b P d) where
  ni := by
    have id : NearlyInternalOn id (Icc a b ×ˢ U) := NearlyInternalOn.id
    have s := (ni_untick a b).after id.fst
    have z := (trip_regular d).ni.after (s.prod id.snd)
    exact (NearlyInternalOn.const _).smul (play.ni.comp (s.prod z)
      (fun _ h => ⟨untick_mem time h.1, fits f h.2 _⟩))
  reg t ht := by
    have id : RegularOn id U := RegularOn.id
    have z := (trip_regular d).after ((RegularOn.const (untick a b t)).prod id)
    exact (RegularOn.const _).smul
      ((play.reg _ (untick_mem time ht)).comp z (fun _ hx => fits f hx _))
  jet t ht x hx :=
    ((JetBound.const unit).smul
      ((play.jet _ (untick_mem time ht) _ (fits f hx _)).comp
        (label_map d (untick a b t) x))).mono (by tfast)
  sound := tube_sound active (fun _ ht _ hx => location time play f ht hx)
  traj _ hx := traj time play f high hx
  openU := f.openU
  loc := location time play f
  co := co time play f
  start hx := by
    rw [chart, untick_left, play.start (fits f hx 0), id_eq,
      trip, cstep_zero, zero_smul, add_zero, smul_inv_smul₀ unit_ne]
  finish hx := by
    rw [chart, untick_right time, play.finish (fits f hx 1), id_eq,
      trip, cstep_one, one_smul, ← smul_add, smul_inv_smul₀ unit_ne, add_comm]

end

private theorem ferry [HarmCol] [Kick.API] {U L u l i p q} (m : Manifest U L u l i p q)
    {a b} (time : a < b) (size : 1 ≤ ‖b - a‖) :
    ∃ f, Ferries a b U L u l f := by
  obtain ⟨v, h, high, low⟩ := m.motor
  obtain ⟨k⟩ := API.minus (r := unit) (p₀ := 0)
    (Or.inr ⟨rfl, rfl⟩) time ((show (e 184)⁻¹ ≤ 1 by tfast).trans size)
    (by tfast) (by tfast) (norm_zero.trans_le (norm_nonneg _))
  let c := k.control v
  have active := k.active h
  obtain ⟨P, play, -⟩ := k.post h
  unfold minusVel at play
  simp only [zero_add] at play
  change Post v (wind a b c) P minusBall rate at play
  refine ⟨⟨c, chart a b P u, chart a b P l⟩, active,
    one time play m.high active high, one time play m.low active low, ?_⟩
  intro t x y ht hx hy
  change fee⁻¹ ≤ ‖chart a b P u t x - chart a b P l t y‖
  have k := (m.trip_gap hx hy (untick a b t)).trans
    (play.co _ (untick_mem time ht) (fits m.high hx _) (fits m.low hy _))
  rw [chart, chart, ← smul_sub, norm_smul]
  trop [k]

end Barge

open Barge

/-! ## Fitting the placements -/

private theorem seat : ‖recipient‖ ≤ reach := by
  rw [recipient, Pi.norm_single]
  tfast

private theorem shifted (i) {d : 𝓡} (h : ‖d‖ ≤ reach) :
    ‖recipient - Pi.single i d‖ ≤ reach := by
  have k : ‖(Pi.single i d : AsymptoticVector3)‖ ≤ reach := (Pi.norm_single _).trans_le h
  trop [seat, k]

omit [Params] [FarApart] in
private theorem component (i) {x : AsymptoticVector3} {r : 𝓡} (hr : 0 ≤ r) (h : ‖x‖ < ‖r‖) :
    x i ≤ r :=
  (col_lt hr ((norm_le_pi_norm _ _).trans_lt h)).le

/-- There is a common static plane for Dock: from donor move one
eighth of the way toward recipient. -/
private theorem dock_manifest :
    Manifest dockHigh dockLow 0 donor 0
      (recipient - Pi.single 0 (7 * spanW 0.82)) 0 := by
  have zero : ‖(0 : AsymptoticVector3)‖ ≤ reach := norm_zero.trans_le (norm_nonneg _)
  have high {x} (hx : x ∈ dockHigh) :
      clen (x - recipient) ≤ 6 * spanW 0.82 := by
    apply le_trans (le_of_lt hx)
    rw [gift, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by tfast)
  have low {x} (hx : x ∈ dockLow) : ‖x‖ ≤ ‖spanW 0.92‖ := mem_closedBall_zero_iff.mp hx
  refine ⟨⟨?_, fun {x} hx => ?_, zero⟩,
      ⟨?_, fun hx => (low hx).trans (by tfast), ?_⟩,
      shifted _ (by tfast), zero, ?_, ?_⟩
  · exact isOpen_lt (continuous_clen.comp (continuous_id.sub continuous_const))
      continuous_const
  · have k := norm_mono (clen_nonneg _) (high hx)
    rw [norm_clen] at k
    trop [seat, k]
  · exact IsUltrametricDist.isOpen_closedBall _ (by tfast)
  · exact shifted _ (by tfast)
  · intro x hx
    have k := ((neg_le_abs _).trans (abs_le_clen (x - recipient) 0)).trans (high hx)
    simp only [Pi.sub_apply, Pi.single_eq_same, Pi.zero_apply, add_zero] at k ⊢
    have small : gap ≤ spanW 0.82 := by tfast
    constructor <;> linear_combination k + small
  · intro x hx
    have k : x 0 ≤ spanW 0.82 :=
      component _ (by tfast) ((low hx).trans_lt (by tfast))
    have pos : 8 * spanW 0.82 ≤ spanW 0.80 := by tfast
    simp only [donor, recipient, gift, Pi.sub_apply, Pi.single_eq_same, Pi.zero_apply, add_zero]
    constructor
    · linear_combination k + pos
    · linear_combination k

private abbrev seam := spanW 0.915

private theorem sail_upper : Fits sailHigh (pSide - recipient) where
  openU := by
    have h := (IsUltrametricDist.isOpen_closedBall (0 : AsymptoticVector3)
      (show ‖spanW 0.81‖ ≠ 0 by tfast)).preimage (continuous_id.sub
        (continuous_const (y := recipient)))
    have k := (IsUltrametricDist.isOpen_closedBall (0 : 𝓡)
      (show ‖spanW 0.92‖ ≠ 0 by tfast)).preimage
        (show Continuous (fun x : AsymptoticVector3 => x 2) from continuous_apply _)
    simp only [closedBall, dist_zero_right] at h k
    exact h.inter k
  start hx := by trop [hx.1, seat]
  shift := by trop [Assembly.norm_pSide, seat]

private theorem sail_above {x} (hx : x ∈ sailHigh) :
    -seam + gap ≤ x 2 ∧
    -seam + 2 * seam + gap ≤ x 2 + (pSide - recipient) 2 := by
  have k : -(x 2) ≤ 1 / 2 * seam :=
    (col_lt (by tfast) (by trop [hx.2])).le
  have w : gap ≤ 1 / 2 * seam := by tfast
  have y : 2 * seam ≤ rSide := by tfast
  rw [Pi.sub_apply, pSide, Pi.single_eq_same, recipient, Pi.single_eq_of_ne (by decide),
    sub_zero]
  constructor
  · linear_combination k + w
  · linear_combination k + w + y

variable [Offset] [SmallOffset]

private theorem sail_low : Fits sailLow (-cabinShift) := by
  have cabin : ‖cabinShift‖ ≤ reach := by
    rw [cabinShift]
    trop [shifted 2 (d := spanW 0.91) (by tfast), SmallOffset.bound]
  refine ⟨IsUltrametricDist.isOpen_closedBall _ (by tfast), fun hx => ?_,
    (norm_neg _).trans_le cabin⟩
  trop [cabin, mem_closedBall_iff_norm.mp hx]

private theorem sail_below {x} (hx : x ∈ sailLow) :
    x 2 ≤ -seam ∧
    x 2 + (-cabinShift) 2 ≤ -seam + 2 * seam := by
  have k : (x - cabinShift) 2 ≤ seam :=
    component _ (by tfast) (by trop [mem_closedBall_iff_norm.mp hx])
  have z : Offset.vec 2 ≤ seam :=
    component _ (by tfast) (SmallOffset.bound.trans_lt (by tfast))
  have w : 3 * seam ≤ spanW 0.91 := by tfast
  rw [Pi.sub_apply] at k
  constructor
  · rw [cabinShift, recipient, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide)] at k
    linear_combination k + z + w
  · rw [Pi.neg_apply]
    linear_combination k

/-- For Sail pass the plane across zero. -/
private theorem sail_manifest :
    Manifest sailHigh sailLow (pSide - recipient) (-cabinShift) 2
      (Pi.single 2 (-seam)) (Pi.single 2 (2 * seam)) where
  high := sail_upper
  low := sail_low
  plane := by rw [Pi.norm_single, norm_neg]; tfast
  move := by rw [Pi.norm_single]; tfast
  above hx := by rw [Pi.single_eq_same, Pi.single_eq_same]; exact sail_above hx
  below hx := by rw [Pi.single_eq_same, Pi.single_eq_same]; exact sail_below hx

end

open Guard

public theorem passage_step [HarmCol] :
    WStep (FarApart Kick.API SmallOffset) (Passage : GoodPassage) := by
  filter_upwards
  intros
  obtain ⟨d, hd⟩ := Barge.ferry dock_manifest Guard.gap_lt_sStart
    (by rw [show Guard.sStart - tGap = 1 / 200 by norm_num [Guard.sStart, tGap]]; tfast)
  obtain ⟨s, hs⟩ := Barge.ferry sail_manifest Guard.sEnd_lt_load
    (by rw [show tLoad - Guard.sEnd = 3 / 200 by norm_num [tLoad, Guard.sEnd]]; tfast)
  let p : Passage := ⟨d, s⟩
  exact ⟨p, hd, hs⟩

end StableCascade.PacketTravel

end

end OAI.MathematicalPhysics.NavierStokes

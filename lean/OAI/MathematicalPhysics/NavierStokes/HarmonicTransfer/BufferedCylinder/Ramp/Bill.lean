module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Session.Assembly
import OAI.Analysis.AsymptoticField.PlanarIsometry.Symmetry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.LoopProof
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.ParticleEquationsAndPersistence
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Comparison
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Deep.DeepFilm

/-!
# Paying for a string field

Use a dive estimate in each return loan.

* `shorten`: strict shortening across a dive.
* `Account.charge`: the integral budget on two ramps. Think of an
  overdraft limit. The return from the rising ramp, half reserved,
  pays for the falling ramp. The cost comparison here is pointwise;
  we don't need to take a minimum (or to exchange any integrals).
* `timeline`: bookkeep through the entire calendar. Only the first
  pair is needed to fund the reserve. The effect of any number of
  subsequent returns cannot eat into it.
* `payout`: the repayment estimate alongside any charged parcel,
  with starting and stopping times that can extend beyond the calendar.
* `early`: fast running cost until just after the return loan. Pair
  the low vorticity bound with per-leg trajectory costs, not the
  possibly much higher cost across many legs.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.BufferedCylinder.Ramp

open Analysis.AsymptoticField Asymptotic.Wind Session Day Appointment Set Filter
open Program (Percent)
open scoped FastCol Topology

/-!
## Each stroke in a ramp pair

The *relative* playback (starting at the casting map) is a single
dive step. Replayed in this form it has full interior width; thus
a very small perturbation, even along paths not starting on a
load curve, yields good control of the motion and its derivative.

At the two ramp intervals the full playback is at rest.
Compare tangent lengths. First this file analyzes just the nominal
geometry: every horizontal column shrinks strictly. Then we insert
the layer tangent. This is why the drive controls also its vertical
component.
-/

section

open Metric
open scoped Matrix Matrix.Norms.Elementwise

section
variable [Scale]

/-- Coordinate conjugation by a horizontal basis change. -/
def twist (g : O2) (F : AsymptoticVector3 → AsymptoticVector3) (x) := g.act (F (g⁻¹.act x))

theorem conj_f (P : Play) (t : 𝓡) (g : O2) :
    (P.conj g).f t = twist g (P.f t) := funext (P.conj_f g t)

theorem twist_comp (g : O2) (F G : AsymptoticVector3 → AsymptoticVector3) :
    twist g (F ∘ G) = twist g F ∘ twist g G := by
  funext x
  simp [twist]

theorem twist_id (g : O2) : twist g id = id := by funext; simp [twist]

theorem dirDerivWithin_twist (g : O2) (F : AsymptoticVector3 → AsymptoticVector3) (x v) :
    dirDerivWithin univ v (twist g F) x = g.act (dirDerivWithin univ (g⁻¹.act v) F (g⁻¹.act x)) := by
  rw [← g.dirDerivWithin_cov (f := F) (h := twist g F)
    (Eventually.of_forall (by simp [twist])),
      O2.act_inv_cancel, O2.act_inv_cancel]

variable [Day] [Hall]

abbrev core := dive Hall.root deck
def relative (g : O2) (a b : 𝓡) : Play :=
  (core.inTime (-a/(b-a)) (b-a)⁻¹).conj g

def face (g : O2) := twist g (castleMap Hall.root)
def phase (a b t : 𝓡) := -a/(b-a) + (b-a)⁻¹*t
end

section
variable [Scale] [p : Params] [Hall] [Day]

abbrev depthFee := Real.exp (p.S 212)
abbrev pocket := dn (-1e-21)

variable {B : Motif} {a b : 𝓡} {g : O2} {m : Marks}
  (w : Watch kit B a b g m)
include w

theorem active {t} (ht : t ∈ Icc a m.turn) :
    (B.play 0).prog t = (relative g a m.turn).prog t := by
  rw [Play.prog]
  rw [(w.play zero_phase ht).cmd]
  rfl

abbrev casting (u) := kit.step.f u

theorem position {t} (ht : t ∈ Icc a m.turn) :
    (B.play 0).f t = twist g (casting (phase a m.turn t)) := by
  rw [(w.play zero_phase ht).f, conj_f]
  rfl

theorem position_rel {t} (ht : t ∈ Icc a m.turn) :
    (B.play 0).f t = (relative g a m.turn).f t ∘ face g := by
  rw [position w ht, relative, conj_f, face, ← twist_comp]
  rfl

theorem front_id {t} (ht : t ∈ Icc a m.high) :
    (relative g a m.turn).f t = id := by
  rw [relative, conj_f]
  have h' : core.f (phase a m.turn t) = id :=
    (castleMap Hall.root).surjective.injective_comp_right (w.front ht).f
  change twist g (core.f (phase a m.turn t)) = _
  rw [h', twist_id]

variable [Play.API] [DayOK] [HallOK] [FarApart]

theorem relative_good :
    (relative g a m.turn).Good aperture scoreErr depthFee⁻¹ 1 univ := by
  apply Play.Good.conj _ _ norm_one
  refine dayDive_good.inTime _ (inv_pos.mpr (Real.exp_pos _)) (by tfast) ?_
  have lg : schedWidth ≤ ‖m.turn - a‖ := by
    have r := w.ramps
    exact w.front_gap.trans <| norm_mono (sub_nonneg.mpr r.rise.le) <|
      sub_le_sub ((r.high.trans r.fall).trans (r.low.trans r.turn)).le le_rfl
  rw [norm_inv]
  trop [lg]

variable [Flight]

theorem thick (f : Occupied Hall.root Hall.R Flight.base) {t} (ht : t ∈ Icc a m.turn)
    {x} (hx : x ∈ RTtube.space) :
    dn 1e-20 ≤ ‖dirDerivWithin univ (asymptoticUnitVec 2) ((B.play 0).f t) x‖ := by
  have h := (space_act g⁻¹).mpr hx
  rw [position w ht, dirDerivWithin_twist, show g⁻¹.act (asymptoticUnitVec 2) =
    asymptoticUnitVec 2 by simp [asymptoticUnitVec_two], O2.norm_act]
  exact (HallOK.castle.finalFold.high h.1).trans_eq
    ((f.fast dayDive_good).2 _ 0 (x := (0, _)) ⟨zero_phase, h⟩).symm

omit [Play.API] [HallOK] [FarApart] in
theorem shrinks (f : Occupied Hall.root Hall.R Flight.base)
    {t s} (ts : t ∈ Icc a m.high) (ss : s ∈ Icc m.fall m.turn)
    (ht : t ∈ Icc a m.turn) (hs : s ∈ Icc a m.turn)
    {x} (hx : x ∈ RTtube.space) (v) :
    clen (dirDerivWithin univ (inj2 v) ((B.play 0).f s) x) ≤
    clen (dirDerivWithin univ (inj2 v) ((B.play 0).f t) x) / 100 := by
  have h := (space_act g⁻¹).mpr hx
  rw [position w hs, position w ht, dirDerivWithin_twist, dirDerivWithin_twist,
      O2.clen_act, O2.clen_act, O2.act_inj2]
  rw [show casting (phase a m.turn s) = kit.top from (w.back ss).f,
      show casting (phase a m.turn t) = kit.root from (w.front ts).f]
  exact f.shrinks DayOK.law.deck h _
end

open Dynamics

section
variable [Scale] [Params] {f : Frame} {s : Straight} (h : f.Good s)
include h

private theorem thin_error [FarApart] {x} (hx : x ∈ f.tube.space)
    {z : 𝓡} (hz : ‖z‖ ≤ f.tube.radius x * dn (-0.04) / f.tube.depthCost x) :
    ‖z • dirDerivWithin univ (asymptoticUnitVec 2) (Ymap f) x‖ <
      f.tube.radius x / Real.sqrt (f.tube.depth x) := by
  have stretch : ‖dirDerivWithin univ (asymptoticUnitVec 2)
    (Ymap f) x‖ ≤ f.tube.depth x := FG.stretch_le h hx
  trop [levels h.state.ready hx, stretch, hz]

variable [FarApart] [PhysicalTheory]

/-- Pull the active tangent back: the preimage direction is nearly horizontal. -/
private theorem presented {y : AsymptoticVector3} (hy : f.raw.a y ≠ 0) :
    ∃ x ∈ f.tube.space, ∃ v,
      Ymap f x = y ∧ dirDerivWithin univ v (Ymap f) x = f.raw.W y ∧
      ‖v 2‖ ≤ f.tube.radius x * dn (-0.04) / f.tube.depthCost x ∧
      f.tube.radius x / Real.sqrt (f.tube.depth x) ≤ ‖f.raw.W y‖ := by
  have b := bounds h
  have yy : y ∈ Function.support f.raw := fun e ↦ hy (by rw [Raw.a, e]; rfl)
  obtain ⟨x, hx, rfl⟩ := b.support yy
  have xt := f.tube.marked_subset hx
  have xs := b.bij_shiftX.mapsTo xt
  have e (x) : f.shiftX x 2 = x 2 := by simp [Frame.shiftX]
  refine ⟨_, xs, dirDerivWithin univ (f.m x) f.shiftX x, rfl, ?_, ?_, ?_⟩
  · rw [← (FG.at_Y h xs).cdr.dirDerivWithin_after (FG.at_shift h xt).cdr, Raw.W, b.raw_S xt]
    exact (jacobianWithin_mulVec ..).symm
  · rw [FG.shift_dirDerivWithin h xt]
    simpa [Tube.depthCost, Tube.radius, Tube.depth, e] using (FG.strip_m h xt).vert
  · rw [Raw.a, b.raw_S xt] at hy
    rw [b.norm_W_eq xt hy, Tube.radius, Tube.depth, e]
    exact div_le_div_of_nonneg_left (h.state.ready.radius_pos xt).le (FG.width_pos h xt)
      (Real.sqrt_le_sqrt (FG.stretch_le h xt))

end

section
variable [Scale]

private theorem nick {u v base : AsymptoticVector3} (h : ‖u - v‖ < ‖base‖) :
    clen u ≤ clen v + clen base / 100 := by
  rw [← sub_le_iff_le_add']
  refine (col_lt (div_nonneg (clen_nonneg _) (by norm_num)) ?_).le
  rw [norm_div, norm_ofNat_col, div_one, norm_clen]
  exact (norm_clen_sub_le ..).trans_lt h

/-- Transfer the shortening to the tangent. All errors (vertical input,
trajectory, tangent evolution) are negligible on its initial length scale. -/
private theorem beats {f f' : AsymptoticVector3 → AsymptoticVector3}
    {x v start stop} (st : dirDerivWithin univ v f x = start)
    (ed : ‖stop - dirDerivWithin univ v f' x‖ < ‖start‖)
    (thin : ‖(v 2) • dirDerivWithin univ (asymptoticUnitVec 2) f x‖ < ‖start‖)
    (thin' : ‖(v 2) • dirDerivWithin univ (asymptoticUnitVec 2) f' x‖ < ‖start‖)
    (shr : ∀ a, clen (dirDerivWithin univ (inj2 a) f' x) ≤
      clen (dirDerivWithin univ (inj2 a) f x) / 100) :
    clen stop ≤ clen start / 2 := by
  have h : v - inj2 (hor v) = (v 2) • asymptoticUnitVec 2 := by
    ext i; fin_cases i <;> simp [asymptoticUnitVec]
  have e (f : AsymptoticVector3 → AsymptoticVector3) :
      dirDerivWithin univ v f x - dirDerivWithin univ (inj2 (hor v)) f x =
        (v 2) • dirDerivWithin univ (asymptoticUnitVec 2) f x := by
    rw [dirDerivWithin, dirDerivWithin, dirDerivWithin, ← map_sub, h, map_smul]
  rw [← e, st, norm_sub_rev] at thin
  rw [← e] at thin'
  linarith only [nick thin, nick thin', nick ed, shr (hor v), clen_nonneg start]
end

section

wvariable FarApart HallOK DayOK Flight
variable [Play.API] [PhysicalTheory] [HarmCol] [NearlyInternal.ColKernelTheory]

variable {B : Motif} {s : Straight} {d : Dial}
  {a b : 𝓡} {g : O2} {m : Marks} (w : Watch kit B a b g m)
  (f : Occupied Hall.root Hall.R Flight.base)
  (good : ∀ t ∈ Icc a m.turn, (B.frame d RTtube s t).Good s)

include w f good

theorem small {t} (ht : t ∈ Icc a m.turn) (v) (x)
    (eq : v t = (B.raw d RTtube s t).vel ((B.play 0).prog t) 1) :
    (relative g a m.turn).Tiny v t x pocket := by
  rw [active w ht] at eq
  have b := bounds (good _ ht)
  refine Play.Tiny.of_vel eq b.window ?_ ?_ <;> rw [norm_one, one_mul]
  · exact (b.norm_b x).trans (by tfast)
  · have r := b.window
    exact NearlyInternal.jacobianWithin_cBs_le r.reg.fst
      (Raw.Proof.bounded (Raw.Proof.wsupport r.support))
      (fun y => ((good _ ht).small_vort (fun _ => thick w f ht) y).trans (by tfast)) _

/-- Shrinkage of an active tangent across the two ramps.
Here `d₀` is the transported physical tangent `W`. -/
theorem shorten
    {t u} (r : t ∈ Icc a m.high) (bck : u ∈ Icc m.fall m.turn)
    {v y d₀} (hy : CTraj v y (uIcc t u))
    (hd : CTraj (clin v y) d₀ (uIcc t u))
    (stays : ∀ l ∈ uIcc t u, ‖y l‖ ≤ 1)
    (vel : ∀ l ∈ uIcc t u, v l = (B.raw d RTtube s l).vel ((B.play 0).prog l) 1)
    (tan : d₀ t = (B.raw d RTtube s t).W (y t))
    (wt : (B.raw d RTtube s t).a (y t) ≠ 0)
    (short : ‖u - t‖ ≤ 1) :
    clen (d₀ u) ≤ clen (d₀ t) / 2 := by
  have order := r.2.trans (w.ramps.fall.le.trans bck.1)
  have sub : uIcc t u ⊆ Icc a m.turn := by
    rw [uIcc_of_le order]
    exact Icc_subset_Icc r.1 bck.2
  have ht := sub left_mem_uIcc
  have hu := sub right_mem_uIcc
  have p := relative_good w
  have posi : 0 < pocket := Real.exp_pos _
  have drift := p.inner short (front_id w r) hy stays posi.le (by tfast)
    (fun l h => small w f good (sub h) v (y l) (vel l h)) hd
  obtain ⟨x, hx, z, here, col, hz, large⟩ := presented (good t ht) wt
  let F t := (B.play 0).f t
  let G := (relative g a m.turn).f u
  change F t x = _ at here
  have tr : RegularAt (F t) x := FG.at_Y (good t ht) hx
  have e : dirDerivWithin univ z (F t) x = d₀ t := col.trans tan.symm
  have split : F u = fun x => G (F t x) := by
    unfold F; rw [position_rel w hu, position_rel w ht, front_id w r]; rfl
  have gr : RegularAt G (F t x) := p.reg_slice _ _
  have dt : 0 < ‖d₀ t‖ := by
    rw [tan]
    exact lt_of_lt_of_le (by tfast) ((bounds (good t ht)).window.safe (y t) wt)
  apply beats (f' := F u) e _ _ _ (shrinks w f r bck ht hu hx)
  · rw [split, gr.cdr.dirDerivWithin_after tr.cdr, here, e, ← jacobianWithin_mulVec]
    exact drift.trans_lt (mul_lt_of_lt_one_left dt (by tfast))
  · rw [tan]
    exact (thin_error (good t ht) hx hz).trans_le large
  · rw [tan]
    exact (thin_error (good u hu) hx hz).trans_le large
end

end

/-! ## Paying -/

/-! ### Scalar budget on two ramps -/

section
variable [Scale]

theorem nonneg {a b x q} {f : 𝓡 → 𝓡}
    (h : MonotoneOn f (Icc a b)) (d : HasDerivAt f q x) (hx : x ∈ Ioo a b) : 0 ≤ q := by
  apply col_deriv_nonneg d
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2),
    eventually_mem_nhdsWithin] with y hy (l : y < x)
  exact h hy (Ioo_subset_Icc_self hx) l.le

/-- Primitive alongside the length `D`; `f` the dip signal. -/
structure Account (f D G : 𝓡 → 𝓡) : Prop where
  reg : Regular f
  limits : ∀ t, f t ∈ Icc 0 1
  ni : NearlyInternal G
  deriv (t) : HasDerivAt G (dirDerivWithin univ 1 f t * D t) t

namespace Account

variable {f D G : 𝓡 → 𝓡} (p : Account f D G)
include p

lemma fd (t) : HasDerivAt f (dirDerivWithin univ 1 f t) t :=
  hasDerivAt_dirDerivWithin (p.reg.regAt univ_mem).diff

/-- Book at a fixed rate on an interval. Only need the test when the ramp
is strictly between its two limits. -/
theorem pay {s t c}
    (st : s ≤ t)
    (h : ∀ u ∈ Ioo s t, f u ≠ 0 → f u ≠ 1 → 0 ≤ dirDerivWithin univ 1 f u * (D u - c)) :
    (f t - f s) * c ≤ G t - G s := by
  have ni := (p.ni.sub (p.reg.ni.mul (NearlyInternalOn.const c))).mono (subset_univ (Icc s t))
  rw [sub_mul, ← sub_nonneg, sub_sub_sub_comm, sub_nonneg]
  refine ni.le_of_deriv_nonneg st fun u hu => ⟨_, (p.deriv u).sub ((p.fd u).mul_const c), ?_⟩
  rw [← mul_sub]
  by_cases e : dirDerivWithin univ 1 f u = 0
  · simp [e]
  apply h u hu
  · exact fun l => e (neg_eq_zero.mp (col_deriv_at_max (p.fd u).neg
      (Eventually.of_forall fun y => neg_le_neg (l.trans_le (p.limits y).1))))
  · exact fun r => e (col_deriv_at_max (p.fd u)
      (Eventually.of_forall fun y => (p.limits y).2.trans_eq r.symm))

theorem level {a b} (h : ∀ u ∈ Icc a b, f u = 0) ⦃t⦄ (ht : t ∈ Icc a b) : G a ≤ G t := by
  suffices (f t - f a) * 0 ≤ G t - G a by simpa using this
  exact p.pay ht.1 fun _ hu n _ => (n (h _ ⟨hu.1.le, hu.2.le.trans ht.2⟩)).elim

/-- Earn on an up ramp, pay half back on a down ramp. -/
theorem charge {a b m} {C : 𝓡}
    (hc : 0 ≤ C)
    (w : Ramps f a b m)
    (floor : ∀ t ∈ Icc m.rise m.high, C * 2 ≤ D t)
    (comp : ∀ t ∈ Icc m.rise m.high, ∀ u ∈ Icc m.fall m.low, D u ≤ D t / 2)
    {t} (ht : t ∈ Icc a b) :
    G a ≤ G t ∧ (m.low ≤ t → C ≤ G t - G a) := by
  have peak := w.one (left_mem_Icc.mpr w.fall.le)
  -- Charge at any lower bound for length on the rise.
  have rising {c s : 𝓡} (h : ∀ u ∈ Icc m.rise m.high, c ≤ D u)
      (hs : s ∈ Icc a m.high) : f s * c ≤ G s - G a := by
    rw [← sub_zero (f s), ← w.before (left_mem_Icc.mpr w.rise.le)]
    apply p.pay hs.1
    intro u hu pos _
    have v : u ∈ Ioo m.rise m.high :=
      ⟨lt_of_not_ge fun l => pos (w.before ⟨hu.1.le, l⟩), hu.2.trans_le hs.2⟩
    exact mul_nonneg (nonneg w.mono (p.fd u) v) (sub_nonneg.mpr (h u (Ioo_subset_Icc_self v)))
  rcases le_total t m.high with th | ht'
  · exact ⟨sub_nonneg.mp
      ((mul_nonneg (p.limits t).1 (by positivity)).trans (rising floor ⟨ht.1, th⟩)),
      fun l => ((w.fall.trans w.low).not_ge (l.trans th)).elim⟩
  -- Thus we can afford to charge at half of that increase.
  let fee := (G m.high - G a) / 2
  have high {c : 𝓡} (h : ∀ u ∈ Icc m.rise m.high, c * 2 ≤ D u) : c ≤ fee := by
    apply (le_div_iff₀ zero_lt_two).mpr
    simpa only [peak, one_mul] using rising h ⟨(w.rise.trans w.high).le, le_rfl⟩
  have paid := high floor
  have bot : -fee ≤ G t - G m.high := by
    have lhs : -fee ≤ (f t - f m.high) * fee := by
      rw [peak, sub_mul, one_mul, ← zero_sub fee]
      exact sub_le_sub (mul_nonneg (p.limits t).1 (hc.trans paid)) le_rfl
    refine lhs.trans (p.pay ht' ?_)
    intro u hu pos head
    have v : u ∈ Ioo m.fall m.low :=
      ⟨lt_of_not_ge fun l => head (w.one ⟨hu.1.le, l⟩),
       lt_of_not_ge fun l => pos (w.after ⟨l, hu.2.le.trans ht.2⟩)⟩
    have le := high fun x hx => (le_div_iff₀ zero_lt_two).mp (comp x hx u (Ioo_subset_Icc_self v))
    exact mul_nonneg_of_nonpos_of_nonpos
      (neg_nonneg.mp (nonneg w.anti.neg (p.fd u).neg v))
      (sub_nonpos.mpr le)
  have fin : C ≤ G t - G a := by
    refine paid.trans ?_
    rw [← sub_add_sub_cancel (G t) (G m.high) (G a), ← sub_le_iff_le_add]
    rwa [half_sub]
  exact ⟨sub_nonneg.mp (hc.trans fin), fun _ => fin⟩

end Account
end

/-! ### Bookkeeping through the calendar -/

section
wvariable FarApart Dates Tip.Tuned Tip.Marked FlightOK AppointmentOK Percent
variable [DynamicTheory] [DriveTheory]

theorem frameOK {s} (hs : Tip.Season.Valid s) {t} (ht : t ∈ Icc park tEnd) :
    (booking.M.frame (dial 0) RTtube (note s 0) t).Good (note s 0) :=
  (booked.good.output (dial_ok (by tfast)) (note_good hs (by tfast))).frame
    (end_stage_subset (HyperfiniteJoining.Icc_subset_stage ht))

end

section
wvariable Archive

theorem raw_eq {s} (hs : Tip.Season.Valid s) {t} (ht : t ∈ Icc park tEnd) :
    (Tale.layer s).base t = booking.M.raw (dial 0) RTtube (note s 0) t :=
  Archive.late hs (HyperfiniteJoining.zero_mem_scope (HyperfiniteJoining.Icc_subset_stage ht))

wvariable FarApart AppointmentOK

theorem vel_eq {s} (hs : Tip.Season.Valid s) {t} (ht : t ∈ Icc park tEnd) :
    (Tale.layer s).current command t =
      (booking.M.raw (dial 0) RTtube (note s 0) t).vel ((booking.M.play 0).prog t) 1 := by
  rw [← raw_eq hs ht, ← command_eq (HyperfiniteJoining.Icc_subset_stage ht)]
  rfl
end

local notation "I" => Icc park tEnd

abbrev reserve [Scale] [Params] := dscale (-1000)

section
wvariable AppointmentOK FlightOK

/-- Roll any per-watch estimate along the booking timeline… -/
theorem timeline {G D} (p : Account booking.M.dip D G)
    (start : ∀ x, x ≤ park → G x = 0)
    (stroke : ∀ {a b g m}, park ≤ a → b ≤ tEnd →
      Watch kit booking.M a b g m →
      ∀ {t}, t ∈ Icc a b → G a ≤ G t ∧ (m.low ≤ t → reserve ≤ G t - G a)) :
    ∀ t ∈ Icc park tEnd, 0 ≤ G t ∧ (paid ≤ t → reserve ≤ G t) := by
  let A := booking.A
  have on : 1 ≤ A.n := by have hp := A.pos; transfer i [hp]; omega
  have stop : A.t A.n = tEnd := booked.stop
  have before i (h : i ≤ A.n) : A.t i ≤ tEnd :=
    (A.mono h le_rfl).trans_eq stop
  -- The first date is special; its watch is the first one to pay.
  have f := booked.first
  have pt : park < A.t 1 := f.lt
  have first {t} (ht : t ∈ Icc park (A.t 1)) :
      0 ≤ G t ∧ (paid ≤ t → reserve ≤ G t) := by
    simpa only [start park le_rfl, sub_zero] using
      stroke le_rfl (before _ on) f.watch ht
  have plain {i} (hi : i < A.n) (oi : 1 ≤ i) {t} (ht : t ∈ A.seg i) :
      G (A.t i) ≤ G t := by
    have pa := pt.le.trans (A.mono oi hi.le)
    have be := before (i+1) (by transfer j [hi]; exact hi)
    rcases booked.rows i hi with row | ⟨u, g, m, r⟩
    · exact p.level (fun _ => row.dip) ht
    have pre := p.level (fun _ => r.visit.dip)
    rcases le_total t u with tu | ut
    · exact pre ⟨ht.1, tu⟩
    · exact (pre (right_mem_Icc.mpr r.visit.order.le)).trans
        (stroke (pa.trans r.visit.order.le) be r.watch ⟨ut, ht.2⟩).1
  have step i (h : i < A.n) : G (A.t i) ≤ G (A.t (i+1)) := by
    by_cases iz : i = 0
    · subst i
      rw [start (A.t 0) (booked.start.trans_le f.visit.order.le), zero_add]
      exact (first (right_mem_Icc.mpr pt.le)).1
    exact plain h (by transfer j [iz]; omega) (A.right_mem h)
  intro t ht
  rcases le_total t (A.t 1) with h | h
  · exact first ⟨ht.1, h⟩
  have ts : t ∈ A.span :=
    ⟨(A.mono (by transfer j; omega) on).trans h, ht.2.trans_eq stop.symm⟩
  have hi := A.idx_lt t
  by_cases hz : A.idx t = 0
  · exact first ⟨ht.1, by simpa [hz] using (A.seg_idx ts).2⟩
  have oi : 1 ≤ A.idx t := by transfer j [hz]; omega
  have g := (A.step_mono (p.ni.after A.ni) step oi hi.le).trans
    (plain hi oi (A.seg_idx ts))
  have r := first (right_mem_Icc.mpr pt.le)
  exact ⟨r.1.trans g, fun _ => (r.2 (f.watch.ramps.turn.trans f.watch.ramps.lt).le).trans g⟩
end

/-! ### Deposit on string support -/

section
wvariable AppointmentOK SignalOK

lemma outside {x} (h : x ∉ I) : dirDerivWithin univ 1 Signal.dip x = 0 := by
  have n := isClosed_Icc.isOpen_compl.mem_nhds (show x ∈ Iᶜ from h)
  rw [dirDerivWithin_congr_near (g := fun _ => 0) (eventually_of_mem n ?_), dirDerivWithin_const]
  intro s hs
  rcases le_total s park with b | b
  · exact AppointmentOK.dip_front (.le b)
  exact by_contra fun ne => hs ⟨b, ((SignalOK.dip_supp ne).2.trans (sub_lt_self _ gap_pos)).le⟩

/-- We can make the account defined for all times. Only lengths during
the excursion window matter; they have to be near-internal there. -/
lemma global_rate {D} (span : park ≤ tEnd) (dn : NearlyInternalOn D I)
    {u} (hu : u ≤ park) :
    let G x := intervalIntegral u x (fun s => dirDerivWithin univ 1 Signal.dip s * D s)
    Account booking.M.dip D G ∧ (∀ x, x ≤ park → G x = 0) := by
  let rate x := dirDerivWithin univ 1 Signal.dip x * D x
  let G x := intervalIntegral u x rate
  have ni : NearlyInternal rate := by
    -- Replace the length by its flat extension.
    have n : NearlyInternal (peg park tEnd) := (NearlyInternalOn.const _).min
      ((NearlyInternalOn.const _).max NearlyInternalOn.id)
    have m := dn.comp n (fun _ _ => peg_mem span _)
    refine (((SignalOK.dip_regular.cd uniqueDiffOn_univ 1).ni).mul m).congr ?_
    intro x _
    change rate x = _ * D (peg park tEnd x)
    unfold rate
    by_cases h : x ∈ I
    · rw [peg_of_mem h]
    · rw [outside h, zero_mul, zero_mul]
  have begin0 x (h : x ≤ park) : G x = 0 := by
    apply intervalIntegral_eq_zero_of_uIoo (ni.mono (subset_univ _))
    intro r hr
    have notIn : r ∉ I := fun e => hr.2.not_ge ((sup_le hu h).trans e.1)
    unfold rate
    rw [outside notIn, zero_mul]
  have p : Account booking.M.dip D G := by
    rw [← AppointmentOK.dip]
    exact ⟨SignalOK.dip_regular, SignalOK.dip_bound,
      NearlyInternalOn.ci (ni.after NearlyInternalOn.id.snd) (.const _) .id,
      hasDerivAt_intervalIntegral ni u⟩
  exact ⟨p, begin0⟩
end

public theorem payout [PhysicalTheory] [DynamicTheory] [DriveTheory] [HarmCol]
    [Play.API] [NearlyInternal.ColKernelTheory] :
    WStep
      (FarApart HallOK DayOK Dates AppointmentOK Archive Tip.Tuned Tip.Marked
       FlightOK PaidOK SignalOK Pieces)
      (: Payout) := by
  filter_upwards
  intros
  constructor
  intro s hs y D hy wt hD u hu
  let d (x) := ((Tale.layer s).base x).W (y x)
  have trust := Pieces.late hs
  have hd : CTraj (clin ((Tale.layer s).current command) y) d I := by
    have r := trust.evolving.drift HyperfiniteJoining.isOpen_stage
      (ordConnected_thicken ordConnected_Icc)
      (fun _ => HyperfiniteJoining.zero_mem_scope)
    exact r.tangent_traj HyperfiniteJoining.Icc_subset_stage hy
  have le := (PaidOK.cut.trans PaidOK.before).le
  have span := PaidOK.after.le.trans le
  let G x := intervalIntegral u x (fun s => dirDerivWithin univ 1 Signal.dip s * D s)
  obtain ⟨p, begin0⟩ : Account booking.M.dip D G ∧ (∀ x, x ≤ park → G x = 0) :=
    global_rate span (hd.ni.clen.congr hD) hu
  let C := reserve
  have raw t (ht : t ∈ I) :
      (booking.M.raw (dial 0) RTtube (note s 0) t).a (y t) ≠ 0 :=
    raw_eq hs ht ▸ wt t ht
  have start t (ht : t ∈ I) :
      d t = (booking.M.raw (dial 0) RTtube (note s 0) t).W (y t) :=
    by rw [← raw_eq hs ht]
  have floor t (ht : t ∈ I) : C * 2 ≤ D t := by
    rw [hD t ht]
    change C * 2 ≤ clen (d t)
    rw [start t ht]
    apply le_of_lt
    apply col_lt (clen_nonneg _)
    rw [norm_clen]
    exact lt_of_lt_of_le (by unfold C reserve; tfast)
      ((bounds (frameOK hs ht)).window.safe (y t) (raw t ht))
  have stays t (ht : t ∈ I) : ‖y t‖ ≤ 1 := by
    apply mem_closedBall_zero_iff.mp
    apply trust.confined _
      (HyperfiniteJoining.zero_mem_scope (HyperfiniteJoining.Icc_subset_stage ht))
    exact fun e => wt t ht (congrArg (fun z : AsymptoticVector3 × AsymptoticVector3 × 𝓡 => z.2.2) e)
  -- Apply the dive estimate.
  have stroke {a b g m} (pa : park ≤ a) (be : b ≤ tEnd)
      (w : Watch kit booking.M a b g m)
      {t} (ht : t ∈ Icc a b) :
      G a ≤ G t ∧ (m.low ≤ t → C ≤ G t - G a) := by
    have sub := Icc_subset_Icc pa be
    have r := w.ramps
    have lb := r.turn.trans r.lt
    have ff : Icc m.rise m.high ⊆ Icc a b :=
      Icc_subset_Icc r.rise.le ((r.fall.trans r.low).trans lb).le
    refine p.charge (by unfold C reserve; tfast) r
      (fun _ hx => floor _ (sub (ff hx))) ?_ ht
    intro x hx u hu
    have xa := r.rise.le.trans hx.1
    have xu := hx.2.trans (r.fall.le.trans hu.1)
    have uu : uIcc x u ⊆ I := by
      rw [uIcc_of_le xu]
      exact (Icc_subset_Icc xa (hu.2.trans lb.le)).trans sub
    rw [hD x (uu left_mem_uIcc), hD u (uu right_mem_uIcc)]
    change clen (d u) ≤ clen (d x) / 2
    refine shorten w FlightOK.occupied
      (fun _ hl => frameOK hs (sub ⟨hl.1, hl.2.trans r.lt.le⟩))
      ⟨xa, hx.2⟩ ⟨hu.1, hu.2.trans r.turn.le⟩ (hy.mono uu) (hd.mono uu)
      (fun _ hl => stays _ (uu hl))
      (fun _ hl => vel_eq hs (uu hl))
      (start x (sub (ff hx))) (raw x (sub (ff hx))) ?_
    exact (col_span (uu.trans Icc_subset_uIcc)).trans_eq length
  have mid := timeline p begin0 stroke
  intro t
  change 0 ≤ G t ∧ (paid ≤ t → C ≤ G t)
  rcases le_total t park with l | l
  · rw [begin0 _ l]
    exact ⟨le_rfl, fun h => (PaidOK.after.not_ge (h.trans l)).elim⟩
  rcases le_total t tEnd with r | r
  · exact mid t ⟨l, r⟩
  have g := mid tEnd ⟨span, le_rfl⟩
  have fin : G tEnd ≤ G t :=
    p.level (fun x hx => (booked.after (.inl hx.1)).dip) (right_mem_Icc.mpr r)
  exact ⟨g.1.trans fin, fun _ => (g.2 le).trans fin⟩

/-! ### Low costs during the hard part -/

open HyperfiniteJoining

section
variable [Scale] [p : Params] [Day] [FarApart] [Signal]

variable [DayOK]

wvariable Dates

theorem front_curl {L}
    (h : Deep.Whole L command) {t} (ht : t ∈ Icc launch park) (x) :
    ‖(L.base t).ω x‖ ≤ dn (-1e-22) := by
  have lim i : Deep.size i ≤ dn (-1e-22) := (Deep.size_le _).trans (by tfast)
  rcases Deep.cover (Icc_subset_stage ht) with m | ⟨i, hi, m⟩
  · exact (h.first.curl _ m x).trans (lim _)
  · exact ((h.next hi).curl _ m x).trans (lim _)
end

public theorem early [PhysicalTheory] [DynamicTheory] [DriveTheory] [HarmCol]
    [Play.API] [NearlyInternal.ColKernelTheory] :
    WStep (FarApart HallOK DayOK Dates AppointmentOK Archive Tip.Tuned Tip.Marked
        FlightOK PaidOK Pieces)
      (: Early) := by
  filter_upwards with p
  intros
  have sub : Icc park cut ⊆ Icc park tEnd := Icc_subset_Icc le_rfl PaidOK.before.le
  have w : Watch kit booking.M park _ _ _ := booked.first.watch
  constructor
  · intro s hs t ht x
    rcases le_total t park with a | a
    · exact front_curl (Pieces.whole hs) ⟨ht.1, a⟩ x
    · have h : t ∈ Icc park cut := ⟨a, ht.2⟩
      rw [raw_eq hs (sub h)]
      exact ((frameOK hs (sub h)).small_vort (fun _ => thick w FlightOK.occupied h) x).trans
        (by tfast)
  · intro s hs
    let P := relative 1 park cut
    let v := (Tale.layer s).current command
    have g : P.Good workspace scoreErr depthFee⁻¹ 1 univ :=
      (relative_good w).relax (by tfast) (by tfast) le_rfl
    have e : EqOn command P.prog (Icc park cut) := fun t ht =>
      (command_eq (Icc_subset_stage (sub ht))).trans (active w ht)
    have a := Pieces.late hs
    have coarse : Room v P.prog (Icc park cut) workspace 1 budget :=
      (a.room.mono (sub.trans Icc_subset_stage)).congr (fun _ _ => rfl) e.symm
    have short : ∀ x ∈ Icc park cut, ∀ y ∈ Icc park cut, ‖y-x‖ ≤ 1 := by
      intro x hx y hy
      have incl := ordConnected_Icc.uIcc_subset (sub hx) (sub hy)
      exact (col_span (incl.trans Icc_subset_uIcc)).trans_eq length
    have tiny t (ht : t ∈ Icc park cut) (x) : P.Tiny v t x pocket :=
      small w FlightOK.occupied (fun _ h => frameOK hs (sub h)) ht v x (vel_eq hs (sub ht))
    have i := g.inside coarse short (δ := pocket) (by tfast) (by tfast)
      (fun t h x _ => tiny t h x)
    exact (g.shell coarse short (δ := pocket) (by tfast) (by tfast)
      (fun t h x _ _ => tiny t h x)
      (N := Real.exp (p.S 211)) (i.weaken (by tfast)) (by tfast)).congr (fun _ _ => rfl) e

end HarmonicTransfer.BufferedCylinder.Ramp

end

end OAI.MathematicalPhysics.NavierStokes

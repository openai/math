module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Score
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenReprise
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthStd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym

/-!
# Rough contract for a Q-flight

Internal file.

This produces a single continuation (`long_render`, `rough`) from
either launch. It remains to analyze pairs in sharp experiments,
and ultimately to sew.

* `Launch`: wake solution guarantees, including synchrony and
  matching both Cauchy data, via the playback result (`Score`), symbolic
  composition and resetting time on the local film.
* `Twin`, `Active`: both Cauchy matching and the solution property
  are transported between Euler and print.
* `states`: in the tube the end cutoff is never met in the work area.
  Therefore active/sleeping estimates suffice. `light_of_variable_cap`
  summarizes how running frequency bounds, *pointwise* local, suffice
  for uniform derivative norms in the continuation contract.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

set_option autoImplicit false

open scoped Price VDom

open Set PS Packet ER Fifth
open scoped Matrix.Norms.Elementwise
open scoped Accelerate EstAuto MatrixEst MatrixEntries Auto

attribute [-instance] instTopologicalSpaceMatrix

open Filter Topology

variable [Epoch]

class Ready : Prop extends Ground, ScreenKit, RepriseKit where
  rim : Rims
  inkTime : Ev (printTime false ∈ Ioo 0 (Δ - 1))

variable {P : Probe} {prev : Bool} {x : ℋ (X 3)} {w : ℋ Z3}
variable {ι μ : Type} [Fintype ι] [Fintype μ] {m n : ℝ}

/-! ## Calibration seeds and the wake -/

variable {i : ℋ ℤ} {f f' : ℋ LF}

lemma Drive.low {f : ℋ (ℝ → LF)} (hf : Drive f) : Low.Plots .arc (fun r => (f r, 0)) :=
  ⟨hf.plot, fun _ _ _ => fun _ => Scale.Plot.zero⟩

section
variable [Cur] (P : Probe) (prev : Bool) (i : ℤ) (f : LF)

/-- Launch symbol giving branch profiles. -/
abbrev ink := (aimQ P prev).branch (f, 0) (emit prev i)
abbrev inkVal := (aimQ P prev).displacement .Q (f, 0) (emit prev i)
abbrev inkVel := (aimQ P prev).velocity .Q (f, 0) (emit prev i)

end

namespace Launch

variable [Ready] (P : Probe) (prev : Bool)

lemma report : Aim.Report (aimQ P prev) .Q :=
  ScreenKit.report (aims P prev)

variable (i : ℋ ℤ)

lemma val_tab (hf : Good f) : Score.Tab P prev 2000 (inkVal P prev i f) :=
  fun _ hw => (RepriseKit.sym (aims P prev) (low_good hf) _ hw).1

lemma vel_tab (hf : Good f) : Score.Tab P prev 2000 (inkVel P prev i f) :=
  fun _ hw => (RepriseKit.sym (aims P prev) (low_good hf) _ hw).2

variable [Ladder]

lemma stamp (hf : Good f) : Stamp P (timeQ prev) 60 (ink P prev i f) := by
  intro w hw
  have h := (report P prev).branch (low_good hf) (emit prev i) hw.zone
    0 (by norm_num) (.inr ⟨by simp, rfl⟩)
  exact asym_mono h cap_le_costs (by norm_num)

lemma launched_on (hf : Good f) : Y.On budget (launched P prev i f) :=
  ((payload_on P prev).T (stamp P prev i hf) (launch P prev).safe).mono (by price)

/-- Wake solves transport. -/
lemma tracks (hf : Good f) : Tracks P i f (wake P prev i f) :=
  (solve P prev i hf (launched_on P prev i hf)).1

lemma init (hf : Good f) :
    Silent Y (part (wake P prev i f) (timeQ prev) - launched P prev i f) :=
  (solve P prev i hf (launched_on P prev i hf)).2

/-- Wake suitable for making tensor wave: also supported (`Away` silence). -/
lemma travels (hf : Good f) : Travels P i f (wake P prev i f) := by
  have h := tracks P prev i hf
  refine ⟨h, fun ht => h.negl (.launch ht prev) ((init P prev i hf).restrict.strip ?_)⟩
  exact (payload_silent P prev).T (stamp P prev i hf).bound (launch P prev).safe

section
variable {f : ℋ (ℝ → LF)} (hf : Drive f)
include hf

variable {P prev} in
lemma plot (hw : Cell P (timeQ prev) w) : K.Plot .arc (fun r => ink P prev i (f r) w) :=
  (report P prev).branch_plot (fun _ hr => low_good (hf.good _ hr)) hf.low _ hw.zone

/-- Arc plots preserved. -/
lemma family : (region P).Family budget (fun r => wake P prev i (f r)) := by
  have h : Y.Family budget (fun r => launched P prev i (f r)) :=
    ⟨fun _ hr => launched_on P prev i (hf.good _ hr),
      fun y hy => plot_T (launch P prev).safe (fun _ => plot i hf)
        (fun _ hx => .const ((payload_on P prev).sup _ hx).modt) hy⟩
  exact (make_solver i P prev hf h).toFamily

end

omit [Epoch] [Ladder] [Ready] in
lemma emit_add (prev : Bool) (i j : ℤ) : emit prev (i + j) = emit prev i + j := by
  unfold emit; split <;> omega

variable {τ : RefTime} (hf : Good f) (hf' : Good f') (he : τ.Agrees lfView f f')
  (hi : τ.has (mark (emit prev i)))
include hf hf' he hi

lemma blank :
    Blank P (timeQ prev) (ink P prev i f - ink P prev (i + τ.epochs) f') := by
  intro w hw
  simp only [ink, emit_add]
  exact (report P prev).branch_sync (low_good hf) (low_good hf') he
    (by simp) hi hw.zone

lemma match_init :
    Silent Y (part (wake P prev i f) (timeQ prev) -
      part (wake P prev (i + τ.epochs) f') (timeQ prev)) := by
  refine (init P prev i hf).trans (Silent.trans ?_ (init P prev _ hf').symm)
  have e := (blank P prev i hf hf' he hi).T (payload_on P prev).sup (launch P prev).safe
  simpa only [Route.T_sub_left] using! e

end Launch

/-! ## Synchronization with another session -/

variable {τ : RefTime} {t : ℋ ℝ} {ℓ : ℝ}

namespace Station
variable [Ground] [Ladder]
variable (st : Station P t ℓ) (ht : τ.has (t + earlyTime i))
include st ht

lemma has {z : ℋ (X 4)} (hz : st.patch.near z) :
    τ.has (fromPrint false i z 0) := by
  have h : K.Bd (-0.02*q) (z 0 - t) := hz.coord 0
  apply ht.of_le 1
  evt [Photo.data, show Ev (z 0 ≤ t + 1) by vdom [h]] with a b
  rw [a.from_time]; unfold earlyTime
  linarith only [b]

/-- Agreement on the probe patch (even after recentering). -/
lemma agree (he : τ.Agrees lfView f f') (hw : Cell P t w) :
    (st.patch.atBox (st.box hw)).Agrees 0 (current i f).film
      (current (i + τ.epochs) f').film := by
  intro z hz
  rw [Patch.atBox_near] at hz
  have e := he _ ((st.printPatch.inside _ hz).mono (fun h => h i)) (st.has ht hz)
  simp only [add_zero]
  apply FilmKit.shift
  apply e.congr
  evt [Photo.data] with a
  rw [a.from_shift]; rfl

lemma blank {a : ℋ (Glass → ℝ → Symbol ι μ)} (ha : qScope.Regular m a)
    (hf : Good f) (hf' : Good f') (he : τ.Agrees lfView f f') :
    Blank P t (slice (a (current i f) 1) t - slice (a (current (i + τ.epochs) f') 1) t) := by
  intro w hw
  have h := ha.shift ((st.fits i hf).atBox (st.box hw))
    (by rw [Patch.shift_zero]; exact (st.fits _ hf').atBox _)
    one_small (st.agree ht he hw)
  rwa [Patch.shift_zero] at h

end Station

section
variable [Cur] (prev : Bool) (i : ℤ)

lemma slice_time : Del.atSlice .Q (emit prev i) = timeQ prev + earlyTime i := by
  change printTime false + mark (emit prev i) = _
  unfold emit timeQ earlyTime
  split
  · rw [mark_sub, show mark 1 = Δ from by simp [mark]]
    ring
  · simp

end

lemma Leg.past {r : ℋ ℝ} (leg : Leg P r t)
    (ht : τ.has (t + earlyTime i)) : τ.has (r + earlyTime i) := by
  obtain ⟨c, hc⟩ := leg.length
  refine ht.of_le c ?_
  evt [hc]
  rw [abs_one, mul_one, Real.norm_eq_abs, abs_le] at hc
  linarith only [le_max_right 0 (r - t), hc.2]

namespace Launch

variable [Ready] [Ladder]
  (hf : Good f) (hf' : Good f') (he : τ.Agrees lfView f f')
include hf hf' he

/-- Synchronization in past via leg from launch. -/
lemma sync (ht : Safe P t) (hr : τ.has (t + earlyTime i)) :
    Silent Y (part (wake P prev i f) t - part (wake P prev (i + τ.epochs) f') t) := by
  have leg := Leg.launch ht prev
  have hi : τ.has (mark (emit prev i)) := by
    refine (leg.past hr).mono ?_
    evt [Ready.inkTime] with h
    rw [← slice_time]
    exact le_add_of_nonneg_left h.1.le
  apply (tracks P prev i hf).sync (tracks P prev _ hf') leg _
    (match_init P prev i hf hf' he hi)
  intro u hu
  obtain ⟨_, st⟩ := (leg.atSeg hu).station
  exact st.blank ((leg.right hu).past hr) qScope.regular_gen hf hf' he

lemma sync_beam {a : ℋ (X 4)} (pt : Port P a ℓ) (hd : Day P (a 0))
    (hr : τ.has (a 0 + earlyTime i)) :
    K.Negl (beam P i f (wake P prev i f) a -
      beam P (i + τ.epochs) f' (wake P prev (i + τ.epochs) f') a) :=
  pt.beam_sync hd (tracks _ _ _ hf) hf'
    (sync hf hf' he pt.safe hr) (pt.blank hr qScope.regular_lift hf hf' he)

end Launch

/-! ## Returning to the launch slice -/

/- The `Del.Long` contract wants playback at time 0 in print centered at
launch. We use session coordinates, differing just by time translation
(`lag`). At launch the symbols will agree (`line_up`), so the
displacement and velocity profiles really correspond to launch symbols
`inkVal` and `inkVel`. -/

/-- At launch the print time changes origin by this offset (in
the `prev = true` case). -/
def lag (prev : Bool) : X 4 := X.cons (timeQ prev) 0

section
variable [Cur] (prev : Bool) (i : ℤ)

lemma vertex_emit : vertexAt false (emit prev i) = lag prev + vertexAt false i := by
  unfold lag
  rw [vertexAt, vertexAt, ← X.cons_add, zero_add]
  exact congrArg (fun z => X.cons z Cyl.focus) (slice_time prev i)

lemma from_emit : fromPrint false (emit prev i) = fun x => fromPrint false i (x + lag prev) := by
  funext x
  rw [fromPrint, fromPrint, vertex_emit, add_assoc]

lemma to_emit (x : X 4) :
    toPrint false (emit prev i) x = toPrint false i x - lag prev := by
  rw [toPrint, toPrint, vertex_emit]; abel

omit [Epoch] [Cur] in
lemma move_add (g : Glass) (a b : X 4) :
    (g.move b).move a = g.move (a + b) := by
  change Glass.ofFilm (fun x => g.film (x + a + b)) = _
  simp only [add_assoc]
  rfl

lemma move_emit (f : LF) :
    (current (emit prev i) f).move (-lag prev) = current i f := by
  unfold current printGlass
  rw [move_add, vertex_emit, neg_add_cancel_left]

end

variable [Ladder]

lemma blank_prod {ν : Type} [Fintype ν] {a a' : ℋ (Sym3 ι μ)} {b : ℋ (Sym3 μ ν)}
    (ha : Blank P t (a - a')) (hb : Bound P t n b) :
    Blank P t (plan.prod 1 a b - plan.prod 1 a' b) := by
  intro w hw d
  have h := ((ha.bound (m := d - n)).prod hb w hw).mono (show _ ≤ d by linarith only)
  exact h.congr (Ev.all (plan.prod_sub_left _ _ _ _ _))

/-- Given a profile `u` matching application of symbol `b`,
applying `a` to it matches application of the product symbol.
May even replace `a` by an agreeing symbol for that product. -/
lemma Silent.T_step [Ground] {a a' : ℋ (Sym3 ι μ)} {b : ℋ (Sym3 μ (Fin 2))}
    {u : ℋ (PlaneV μ)}
    (h : Silent Y (u - (route P).T (timeQ prev) b (payload P prev)))
    (ha : Stamp P (timeQ prev) m a) (he : Blank P (timeQ prev) (a - a'))
    (hb : Stamp P (timeQ prev) n b) :
    Silent Y ((route P).T (timeQ prev) a u -
      (route P).T (timeQ prev) (plan.prod 1 a' b) (payload P prev)) := by
  have ht := (launch P prev).safe
  have hp := payload_on P prev
  have h₁ := h.T ha.bound ht
  have h₂ := (blank_prod he hb.bound).T hp.sup ht
  simp only [Route.T_sub] at h₁
  simp only [Route.T_sub_left] at h₂
  exact h₁.trans (Silent.trans (fun _ hy => (hp.compose ha hb ht hy).symm) h₂)

namespace Launch

variable [Ready] (P prev i) (hf : Good f)
include hf

/-- At launch session symbols agree with those with launch
time as origin. Exchange by `move_emit`; use covariance. -/
lemma line_up {a : ℋ (Glass → ℝ → Symbol ι μ)} (ha : qScope.Regular m a) :
    Blank P (timeQ prev) (slice (a (current i f) 1) (timeQ prev) -
      slice (a (current (emit prev i) f) 1) 0) := by
  intro w hw
  have st := launch P prev
  let D := st.patch.atBox (st.box hw)
  have h : D.Fits (current i f) := (st.fits i hf).atBox _
  have h' : (D.shift (-lag prev)).Fits (current (emit prev i) f) := by
    apply Patch.Fits.unmove
    simpa only [move_emit] using h
  have he : D.Agrees (-lag prev) (current i f).film (current (emit prev i) f).film := by
    intro x _
    apply Scale.Negl.zero.congr (Ev.all ?_)
    intro _
    dsimp only
    rw [← move_emit prev i]
    exact (sub_self _).symm
  apply (ha.shift h h' one_small he).congr (Ev.all ?_)
  intro _
  have hz : (D.shift (-lag prev)).z = timed 0 w := by
    change (X.cons (timeQ prev) w.1 + -lag prev, w.2) = _
    rw [lag, ← sub_eq_add_neg, ← X.cons_sub, sub_self, sub_zero]
    rfl
  rw [hz]; rfl

/-- Wake started at payload with branch symbol applied. The lift of
this starting profile thus matches applying `inkVal` (lift times
branch, stencil product) to the payload. Similarly for `vel`. -/
lemma val_profile :
    Silent Y (part ((route P).act (lift i f) (wake P prev i f)) (timeQ prev) -
      (route P).T (timeQ prev) (inkVal P prev i f) (payload P prev)) := by
  have h := (init P prev i hf).T_step (b := ink P prev i f)
    ((launch P prev).seal_lift i hf).stamp
    (line_up P prev i hf qScope.regular_lift) (stamp P prev i hf)
  exact h

lemma vel_profile :
    Silent Y (part ((route P).act (vel i f)
        ((route P).act (lift i f) (wake P prev i f))) (timeQ prev) -
      (route P).T (timeQ prev) (inkVel P prev i f) (payload P prev)) := by
  have st := launch P prev
  have h := (val_profile P prev i hf).T_step (st.seal_vel i hf).stamp
    (line_up P prev i hf qScope.regular_vel) (val_tab P prev i hf).stamp
  exact h

omit [Ready] [Ladder] hf in
lemma through {a : ℋ (Sym3 ι (Fin 2))} {u : ℋ (Profile ι)} {d : ℋ (ι → ℝ)}
    (hd : K.Negl (d - twiceL ((route P).field u (X.cons (timeQ prev) x))))
    (h : K.Negl ((route P).out (timeQ prev) (part u (timeQ prev)) x -
      (song P prev).play a x)) :
    K.Negl (d - twiceL ((song P prev).play a x)) := by
  refine hd.trans ?_
  simp only [Route.field, X.cons_zero, X.tail_cons, ← map_sub]
  exact h.fixL twiceL

/-- Thus beam matches both short wave Cauchy data (before fee):
inside tube these profile facts give song playback, outside
everything negligible. -/
theorem matching (hx : K.Bd (-0.8*l) x) :
    K.Negl (beam P i f (wake P prev i f) (X.cons (timeQ prev) x) -
      twiceL ((song P prev).play (inkVal P prev i f) x)) ∧
    K.Negl (pd 0 (beam P i f (wake P prev i f)) (X.cons (timeQ prev) x) -
      twiceL ((song P prev).play (inkVel P prev i f) x)) := by
  have val := val_tab P prev i hf
  have vel := vel_tab P prev i hf
  have st := launch P prev
  by_cases h : Y.has (Score.label P prev x)
  · have pt : Port P (X.cons (timeQ prev) x) q := by
      refine ⟨st, ?_⟩
      simpa only [Route.here, X.cons_zero, X.tail_cons] using h
    have day := (Core.launch prev).day P
    have tr := travels P prev i hf
    exact ⟨through P prev (pt.beam_close day tr) (val.inner hx h (val_profile P prev i hf)),
      through P prev (pt.beam_vel day tr) (vel.inner hx h (vel_profile P prev i hf))⟩
  · have hs : Sleep P (X.cons (timeQ prev) x) := by
      refine (Q.range P (Ev.all ?_)).resolve_right ?_
      · intro
        rw [X.cons_zero]
        linarith only [(timeQ_range prev).1, Δ_pos]
      · rintro ⟨_, pt⟩
        exact h (by simpa only [Route.here, X.cons_zero, X.tail_cons] using pt.label)
    have hz := hs.beam i f (wake P prev i f)
    refine ⟨Scale.Negl.sub ?_ ((val.outer hx h).fixL twiceL),
      Scale.Negl.sub ?_ ((vel.outer hx h).fixL twiceL)⟩
    · exact Scale.Negl.zero.congr (hz.mono (fun e => e.eq_of_nhds.symm))
    · apply Scale.Negl.zero.congr
      evt [hz]
      rw [pd_congr 0 hz]; simp [pd]

end Launch

/-! ## The coordinate changes -/

section
omit [Epoch] [Ladder]
variable {φ ψ : VecF}

/-- A pair of inverse charts at finite regularity. -/
structure Twin (φ ψ : VecF) : Prop where
  left (x : X 4) : ψ (φ x) = x
  right (x : X 4) : φ (ψ x) = x
  reg (x : X 4) : CAt 3 φ x
  back (x : X 4) : CAt 3 ψ x

namespace Twin
variable (h : Twin φ ψ)
include h

lemma symm : Twin ψ φ := ⟨h.right, h.left, h.back, h.reg⟩

lemma comp : ψ ∘ φ = id := funext h.left

lemma diff (x : X 4) : DifferentiableAt ℝ φ x := (h.reg x).diff (by decide)

lemma det (x : X 4) : (jac φ x).det ≠ 0 := by
  have e := congrArg Mat.det (jac_comp (h.symm.diff _) (h.diff x))
  rw [h.comp, jac_id, Mat.det_one, Mat.det_mm] at e
  exact right_ne_zero_of_mul (e.symm ▸ one_ne_zero)

lemma pull (g : TenF) : pullTen φ (pullTen ψ g) = g := by
  funext x
  rw [← pullTen_comp (h.symm.diff _) (h.diff x), h.comp, pullTen_id]

lemma aux (A : AuxF) : pullAux φ (pullAux ψ A) = A := by
  funext x
  change Raw.aux (pullCov φ (pullCov ψ (Raw.z ∘ A)) x)
    (pullConn φ (pullConn ψ (Raw.conn ∘ A)) x)
    (pullVec φ (pullVec ψ (Raw.T ∘ A)) x)
    (pullCov φ (pullCov ψ (Raw.b ∘ A)) x) = A x
  rw [← pullConn_comp ((h.back _).lower (by decide)) ((h.reg x).lower (by decide))
      (h.symm.det _) (h.det x),
    ← pullCov_comp (h.symm.diff _) (h.diff x),
    ← pullCov_comp (h.symm.diff _) (h.diff x),
    ← pullVec_comp (h.symm.diff _) (h.diff x),
    h.comp, pullConn_id, pullCov_id, pullCov_id, pullVec_id]
  funext i
  cases i <;> rfl

lemma static (s : Frozen) : pullFrozen φ (pullFrozen ψ s) = s := by
  change Frozen.mk (pullAux φ (pullAux ψ s.a)) (s.lam ∘ (ψ ∘ φ)) (pullTen φ (pullTen ψ s.f)) = s
  rw [h.comp, h.aux, h.pull]
  rfl

end Twin

lemma jac_time_shift (x : X 4) (hd : DifferentiableAt ℝ φ x)
    (a : ℝ) (ht : ∀ y, φ y 0 = y 0 - a) :
    jac φ x 0 = Pi.single 0 1 := by
  have hg := jac_time (hd.add_const (X.cons a 0)) (by simp [ht])
  funext j
  simpa only [jac, fderiv_add_const] using congrFun hg j

lemma pull_symmetric {A : ℋ (X 4 → Mat 4)} {g : ℋ TenF} {x : ℋ (X 4)}
    (hA : K.Sym m 0 A x) (hg : K.Sym m n g x) :
    K.Sym m n (fun x => pullSym (A x) (g x)) x := by
  simpa only [pullSym_apply, packCLM_apply, unpackCLM_apply, Real.rpow_zero, mul_one, one_mul]
    using ((hg.clm unpackCLM).pull hA).clm packCLM

lemma pull_bd {A : ℋ (Mat 4)} {g : ℋ (Ten ℝ)} (hA : K.Bd 0 A) (hg : K.Bd n g) :
    K.Bd n (pullSym A g) :=
  (pull_symmetric (m := 0) (x := 0) (.kconst hA) (.kconst hg)).kval

lemma pull_negl {A : ℋ (Mat 4)} {g : ℋ (Ten ℝ)} (hA : K.Bd 0 A) (hg : K.Negl g) :
    K.Negl (pullSym A g) := fun _ => pull_bd hA (hg _)

lemma pull_plot {A : ℋ (Mat 4)} {g : ℋ (ℝ → Ten ℝ)} (hA : K.Bd 0 A)
    (hg : K.Plot .arc g) :
    K.Plot .arc (fun r => pullSym A (g r)) := by
  have h : K.Bd 0 (pullSym A).toContinuousLinearMap :=
    Scale.Bd.of_clm (fun _ hz => pull_bd hA hz)
  exact hg.clm h.modt

lemma pull_wave_sym {φ : ℋ VecF} {x : ℋ (X 4)} {g : ℋ TenF}
    (hφ : K.Wander m (-m) φ x) (hg : K.Sym m n g (φ x)) :
    K.Sym m n (pullTen φ g) x := by
  simp only [fun [Cur] => funext (pullTen_eq φ g)]
  exact pull_symmetric hφ.kjac_neg (Zone.comp_sym hφ hg)

end

section
omit [Ladder]
variable [Ground]

lemma twin (i : ℋ ℤ) : Ev (Twin (toPrint false i) (fromPrint false i)) := by
  evt [Photo.data,
    Ev.forall_iff.mpr (fun x => (Photo.to_reg false i x).uc 3 le_top),
    Ev.forall_iff.mpr (fun x => (Photo.from_reg false i x).uc 3 le_top)] with e f g
  exact ⟨e.from_to _ _, e.to_from _ _, f, g⟩

lemma jac_bd (i : ℋ ℤ) (x : ℋ (X 4)) : K.Bd 0 (jac (toPrint false i) x) :=
  (Photo.to_reg ..).kjac_neg.kval

end

/-! ## Transport back to Eulerian coordinates -/

/-- Generalized `render` in Eulerian coordinates (also for sum of two launches). -/
def dressed [Cur] (P : Probe) (i : ℤ) (f : LF) (u : Profile BIndex) : TenF :=
  fee • long P i f u

omit [Ladder] in
lemma dressed_eq [Cur] (P : Probe) (i : ℤ) (f : LF) (u : Profile BIndex) (x : X 4) :
    dressed P i f u x =
      fee • pullSym (jac (toPrint false i) x) (beam P i f u (toPrint false i x)) :=
  congrArg (fee • ·) (pullTen_eq ..)

omit [Ladder] in
lemma dressed_add [Cur] (P : Probe) (i : ℤ) (f : LF) (u v : Profile BIndex) :
    dressed P i f (u + v) = dressed P i f u + dressed P i f v := by
  unfold dressed long
  rw [beam_add, pullTen_add, smul_add]

omit [Ladder] in
lemma fee_mag : K.Mag (-(s * q)) fee := K.pow_mag _

variable {a : ℋ (X 4)} {u : ℋ (Profile BIndex)}

/-- In tube and safely before exit cutoff. -/
structure Active (P : Probe) (i : ℋ ℤ) (a : ℋ (X 4)) (ℓ : ℝ) : Prop
    extends Port P (toPrint false i a) ℓ where
  daylight : Day P (toPrint false i a 0)

namespace Active
variable (pt : Active P i a ℓ)
include pt

section
variable [Ground]

/-- Variable-slope estimate, cost includes `slack` for Jacobian. -/
lemma sym (hf : Good f) (h : Joint Y (toPrint false i a 0) m u) :
    K.Sym ℓ (-(s * ℓ) + slack + m) (dressed P i f u) a := by
  have hφ := Gauge.Drift.kpay (Photo.to_reg false i a)
    (by price [pt.lower] : z ≤ ℓ) (b := -ℓ) (by simp)
  have hs := pull_wave_sym hφ (pt.beam_sym pt.daylight i hf h)
  unfold dressed long
  estonly [fee_mag.1, hs]

/-- Operator on traveling field pulls back from print. Indeed, at
such points we have a patch of metric and field regularity; print
film is from Eulerian by chart change, and the charts are regular. -/
lemma covariance (h : Travels P i f u) :
    Ev ((frozen f).linF (metric f) (long P i f u) a =
      pullSym (jac (toPrint false i) a)
        ((current i f).fr.linF (current i f).g (beam P i f u) (toPrint false i a))) := by
  have hv := pt.fits_lens i h.good
  have hfilm := hv.field _ pt.lensPatch.near_self
  have hs := pt.beam_sym pt.daylight i h.good (h.reg.joint pt.safe)
  evt [twin i, Photo.data, FilmKit.data, hv.reg,
    hfilm.fst.fst.uc 2 le_top, hfilm.snd.fst.uc 1 le_top, hs.uc 2 le_top]
    with tw p e hd hg hu hb
  rw [← pullTen_eq]
  have ht : Temporal (ER.tensor (current i f).g (toPrint false i a)) := hd.metric
  rw [← linF_pull (g := (current i f).g) (s := (current i f).fr)
    (tw.reg a) (tw.det a) hg ht.lorentz.det hb hu
    (jac_time_shift _ (tw.diff _) _ (p.to_time false i)) (normalizer_ne ht)]
  rw [current, e.metric, e.frozen, tw.pull, tw.static]
  rfl

lemma wave (h : Travels P i f u) : K.Negl ((frozen f).linF (metric f) (dressed P i f u) a) := by
  simp only [dressed, Frozen.linF_smul, Pi.smul_apply]
  apply fee_mag.1.modt.smul_negl
  exact (pull_negl (jac_bd i a) (pt.beam_wave pt.daylight h)).congr
    ((pt.covariance h).mono (·.symm))

end

lemma plot [Ready] (prev : Bool) {f : ℋ (ℝ → LF)} (hf : Drive f) :
    K.Plot .arc (fun r => render P prev i (f r) a) := by
  have hb := pt.beam_plot pt.daylight i hf (Launch.family _ prev i hf)
  have h := (Scale.Plot.const fee_mag.1.modt).smul (pull_plot (jac_bd i a) hb)
  exact h.congr (fun _ _ => Ev.all (dressed_eq ..).symm)

end Active

section
omit [Ladder]
variable [Ground]

lemma Sleep.rest (hs : Sleep P (toPrint false i a)) (f : ℋ LF) (u : ℋ (Profile BIndex)) :
    Ev (dressed P i f u =ᶠ[𝓝 a] 0) := by
  evt [hs.beam i f u, twin i] with hb tw
  filter_upwards [(tw.diff a).continuousAt.eventually hb] with x hx
  rw [dressed_eq, hx]; simp

lemma jac_ref (i : ℋ ℤ) (τ : RefTime) (a : ℋ (X 4)) :
    Ev (jac (toPrint false (i + τ.epochs)) (a + τ.offset) = jac (toPrint false i) a) := by
  evt [Photo.data] with p
  rw [show a + τ.offset =
    fromPrint false (i + τ.epochs) (toPrint false i a) by rw [p.from_shift, p.from_to]; rfl]
  rw [p.jac_to, ← p.jac_to _ i, p.from_to]

lemma sync_of_beam {v : ℋ (Profile BIndex)}
    (he : K.Negl (beam P i f u (toPrint false i a) -
      beam P (i + τ.epochs) f' v (toPrint false i a))) :
    K.Negl (dressed P i f u a - dressed P (i + τ.epochs) f' v (a + τ.offset)) := by
  apply (fee_mag.1.modt.smul_negl (pull_negl (jac_bd i a) he)).congr
  evt [Photo.data, jac_ref i τ a] with p j
  rw [map_sub, smul_sub, dressed_eq, dressed_eq, j]
  rw [show toPrint false (i + τ.epochs) (a + τ.offset) = _ from p.to_shift ..]

end

namespace Launch

omit [Epoch] [Ladder] in
lemma pull_translate (φ : VecF) (v : X 4) (g : TenF) :
    pullTen (fun x => φ (x + v)) g = fun x => pullTen φ g (x + v) := by
  funext x
  have hj : jac (fun x => φ (x + v)) x = jac φ (x + v) := by
    funext r c
    simp only [jac, fderiv_comp_add_right]
  simp only [pullTen_eq, hj]

variable (P prev i)

omit [Ladder] in
lemma render_from [Ground] (f : ℋ LF) :
    Ev (pullTen (fromPrint false (emit prev i)) (render P prev i f) =
      fee • (fun x => beam P i f (wake P prev i f) (x + lag prev))) := by
  evt [twin i] with tw
  rw [render, pullTen_smul, from_emit, pull_translate, long, tw.symm.pull]

/-- Actual matching after resetting the time origin (`render_from`). -/
lemma match_render [Ready] (hf : Good f) (hx : K.Bd (-0.8*l) x) :
    K.Negl (pullTen (fromPrint false (emit prev i)) (render P prev i f) (X.cons 0 x) -
      fee • twiceL ((song P prev).play (inkVal P prev i f) x)) ∧
    K.Negl (pd 0 (pullTen (fromPrint false (emit prev i)) (render P prev i f)) (X.cons 0 x) -
      fee • twiceL ((song P prev).play (inkVel P prev i f) x)) := by
  obtain ⟨hval, hvel⟩ := matching P prev i hf hx
  refine ⟨(fee_mag.1.modt.smul_negl_sub hval).congr ?_,
    (fee_mag.1.modt.smul_negl_sub hvel).congr ?_⟩
  · evt [render_from P prev i f] with e
    simp only [e, Pi.smul_apply, lag, ← X.cons_add, add_zero, zero_add]
  · evt [render_from P prev i f] with e
    simp only [e, pd, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_add_right]
    rw [lag, ← X.cons_add, zero_add, add_zero]
    rfl

end Launch

/-! ## Exit control -/

abbrev hub [Cur] (P : Probe) (t : ℝ) := Ray.event t (probeRay P t)

section
omit [Ladder]
variable [Ground] {r : ℋ ℝ}

lemma hub_speed (ht : Ev (t ∈ probeWindow P)) :
    ordinary.Dom (Ray.rhs (print0 false) 0 t (probeRay P t)).1 1 := by
  have px := ((flight P).pixel _ (hub P t) ht (by simpa [hub] using Scale.Bd.zero)).1
  have adm : ordinary.Adm (print0 false (hub P t)) :=
    ⟨px.temporal.mono fun h => h.eventually_temporal.self_of_nhds, px.size⟩
  apply (adm.speed (probeRay P t).2).congr
  evt [ht, (flight P).sol] with ht hs
  exact (hs.good _ ht).rhs_fst.symm

lemma hub_move (ht : Ev (t ∈ probeWindow P)) (hr : Ev (r ∈ probeWindow P))
    (h : K.Bd m (t - r)) : K.Bd m (hub P t - hub P r) := by
  have spatial : K.Bd m ((probeRay P t).1 - (probeRay P r).1) := by
    have e : Ev (∃ u ∈ probeWindow P,
        ‖(probeRay P t).1 - (probeRay P r).1‖ ≤ |t - r| *
          ‖(Ray.rhs (print0 false) 0 u (probeRay P u)).1‖) := by
      evt [hr, ht, (flight P).sol] with hr ht hs
      have sub := ordConnected_Icc.uIcc_subset hr ht
      obtain ⟨u, hu, le⟩ := mvt_uIcc_norm fun u hu => ((hs.deriv u (sub hu)).mono sub).fst
      exact ⟨u, sub hu, le⟩
    simp only [Ev.exists_iff, Ev.and_iff] at e
    obtain ⟨u, hu, le⟩ := e
    vdom [le, h, hub_speed hu]
  simpa only [hub, Ray.event, ← X.cons_sub] using h.cons spatial

end

lemma Port.narrow [Ground] (pt : Port P a ℓ) :
    K.Bd (-0.4*q) (a - hub P (a 0)) := by
  suffices K.Bd (-0.4*q) ((route P).pt ((route P).here a) - hub P (a 0)) from
    this.congr (pt.cancel.mono fun h => by rw [h])
  simp only [Route.pt, Route.here, hub, Ray.event, ← X.cons_sub, sub_self]
  exact Scale.Bd.cons .zero (pt.phase.near.mono (by norm_num))

variable [Ready]

/-- In workspace, if in tube then still day: else ray event at stop would
be nearby, violating exit. -/
lemma activity (pt : Port P (toPrint false i a) ℓ)
    (ha : (workV 35).has a) : Active P i a ℓ := by
  refine ⟨pt, ?_, ?_⟩
  · evt [pt.safe.int] with h
    rw [probeWindow, interior_Icc] at h
    exact h.2
  · intro hd
    let y : ℋ (X 4) := hub P (probeStop P)
    have hm : Ev (probeStop P ∈ probeWindow P) := pt.safe.mem.mono fun h =>
      ⟨h.1.trans h.2, le_rfl⟩
    have he : K.Bd (-0.02*q) (y - toPrint false i a) := by
      unfold y
      vdom [hub_move hm pt.safe.mem hd, pt.narrow]
    have hf : K.Bd (-0.02*q) (fromPrint false i y - a) :=
      ((he.wander_lip fun b _ => Photo.from_reg false i b).mono (by price)).congr
        (Photo.data.mono fun h => by rw [h.from_to])
    have hw : Ev (fromPrint false i y ∈ work 49) := Ready.rim.work_near
      (by norm_num [levels]) (by norm_num [levels]) (by norm_num) ha hf (by price)
    exact Ev.not_iff.mp ((flight P).exit.mono fun h => h i) hw

/-- Thus in workspace, active/sleeping cases suffice (times bounded
below). -/
lemma states (P : Probe) (ha : (workV 35).has a)
    (ht : Ev (-1.1*Δ ≤ toPrint false i a 0)) :
    Sleep P (toPrint false i a) ∨ ∃ ℓ, Active P i a ℓ :=
  (range P ht).imp_right fun ⟨ℓ, pt⟩ => ⟨ℓ, activity pt ha⟩

/-! ## Locus in `Del.Long` and results there -/

abbrev After (prev : Bool) (i : ℋ ℤ) (a : ℋ (X 4)) :=
  (Del.after .Q (emit prev i)).has a

omit [Ladder] in
lemma relative (prev : Bool) (i : ℋ ℤ) (a : ℋ (X 4)) :
    Ev (toPrint false i a 0 =
      a 0 - Del.atSlice .Q (emit prev i) + timeQ prev) := by
  evt [Photo.data] with h
  rw [slice_time, h.to_time]
  unfold earlyTime
  ring

lemma cases_after (P : Probe) (ha : After prev i a) :
    Sleep P (toPrint false i a) ∨ ∃ ℓ, Active P i a ℓ := by
  refine states P ha.1 ?_
  have e : Ev (K.val ^ (-0.9 : ℝ) ≤ 0.1) := by vdom
  evt [ha.2, relative prev i a, e] with ha hr e
  linarith only [ha, hr, e, one_le_Δ, (timeQ_range prev).1]

omit [Ladder] in
lemma time_rel (i : ℋ ℤ) (a : ℋ (X 4)) :
    Ev (toPrint false i a 0 = clock i (a 0)) :=
  Photo.data.mono fun h => h.to_time ..

omit [Ladder] in
lemma sleep_render (hs : Sleep P (toPrint false i a)) (prev : Bool) (f : ℋ LF) :
    Ev (render P prev i f =ᶠ[𝓝 a] 0) :=
  hs.rest f _

lemma lit (ha : After prev i a) (hn : ¬ K.Negl (render P prev i f a)) :
    ∃ ℓ, Active P i a ℓ :=
  (cases_after P ha).resolve_left fun hs =>
    hn (Scale.Negl.zero.congr ((sleep_render hs prev f).mono fun h => h.eq_of_nhds.symm))

lemma tube_render (ha : After prev i a) (hn : ¬ K.Negl (render P prev i f a)) :
    Ev (clock i (a 0) ∈ probeWindow P) ∧
      K.Bd (-0.4*q) (toPrint false i a - hub P (clock i (a 0))) := by
  obtain ⟨ℓ, pt⟩ := lit ha hn
  refine ⟨?_, pt.narrow.congr ?_⟩
  · evt [time_rel i a, pt.safe.mem] with e h
    rwa [← e]
  · evt [time_rel i a] with e
    rw [← e]

/-- In the thin strip just before launch the ray is still in the launch patch. -/
lemma near_render (ha : After prev i a)
    (ht : Ev (a 0 ≤ Del.atSlice .Q (emit prev i)))
    (hn : ¬ K.Negl (render P prev i f a)) :
    K.Bd (-0.8*l) (toPrint false (emit prev i) a) := by
  obtain ⟨ℓ, pt⟩ := lit ha hn
  have hd : K.Bd (-0.9) (toPrint false i a 0 - timeQ prev) := by
    have h : Ev (‖toPrint false i a 0 - timeQ prev‖ ≤ K.val ^ (-0.9 : ℝ)) := by
      evt [ha.2, ht, relative prev i a] with ha ht hr
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith only [ha, hr, ht]
    vdom [h]
  have hm := hub_move pt.safe.mem (launch P prev).safe.mem hd
  have hc : K.Bd (-0.8*l) (hub P (timeQ prev) - lag prev) := by
    simp only [hub, Ray.event, lag, ← X.cons_sub, sub_self, sub_zero]
    exact Scale.Bd.cons .zero ((center_small P prev).mono (by price))
  simp only [to_emit]
  vdom [pt.narrow, hm, hc]

/-- Support in a log-length time window from epoch mark. -/
lemma by_epoch_render (P : Probe) (prev : Bool) (i : ℋ ℤ) (f : ℋ LF) :
    ByEpoch (Del.after .Q (emit prev i)) (emit prev i) (render P prev i f) := by
  intro a ha hn
  by_contra hl
  obtain ⟨ℓ, pt⟩ := lit ha hl
  apply hn
  have ht : Ev (1 ≤ Real.log K.val) := K.log_tendsto.eventually (eventually_ge_atTop 1)
  have hr : Ev (toPrint false i a 0 = a 0 -
      (printTime false + mark (emit prev i)) + timeQ prev) := relative prev i a
  suffices ordinary.Dom (toPrint false i a 0 + printTime false - timeQ prev)
      (Real.log K.val) from this.congr (by evt [hr]; linarith only [hr])
  refine Gauge.Dom.sub (Gauge.Dom.add ?_ ?_) ?_
  · have h := (K.mag_exp_cv_iff.mp pt.exp).dom.mul_right (Real.log K.val)
    simpa only [one_mul, fun [Cur] x => div_mul_cancel₀ x (Real.log_pos K.one_lt).ne'] using h
  · vdom [Ready.inkTime, ht]
  · vdom [ht]

lemma plot_render (P : Probe) (prev : Bool) (i : ℋ ℤ)
    {f : ℋ (ℝ → LF)} (hf : Drive f) :
    (Del.after .Q (emit prev i)).Plot .arc (fun r => render P prev i (f r)) := by
  intro a ha
  rcases cases_after P ha with hs | ⟨ℓ, pt⟩
  · exact Scale.Plot.zero.congr fun r _ =>
      (sleep_render hs prev (f r)).mono fun h => h.eq_of_nhds.symm
  · exact pt.plot prev hf

lemma sync_render (P : Probe) (prev : Bool) (i : ℋ ℤ)
    (hf : Good f) (hf' : Good f') (he : τ.Agrees lfView f f') :
    τ.Agrees (Del.after .Q (emit prev i)) (render P prev i f)
      (render P prev (i + τ.epochs) f') := by
  intro a ha ht
  apply sync_of_beam
  rcases cases_after P ha with hs | ⟨ℓ, pt⟩
  · apply Scale.Negl.zero.congr
    evt [hs.beam i f (wake P prev i f),
      hs.beam (i + τ.epochs) f' (wake P prev (i + τ.epochs) f')] with h h'
    rw [h.eq_of_nhds, h'.eq_of_nhds, sub_self]
  · refine Launch.sync_beam hf hf' he pt.toPort pt.daylight (ht.congr ?_)
    evt [Photo.data] with p
    rw [p.to_time, earlyTime, sub_add_cancel]

/-! ## Cost of rendering -/

omit [Ready] in
lemma light_of_variable_cap {d : View K (X 4)} {r : ℝ} {g : ℋ TenF}
    (h : ∀ a : ℋ (X 4), d.has a → ∃ ℓ, q - j ≤ ℓ ∧ ℓ ≤ q ∧
      K.Sym ℓ (-(s * ℓ) + r - 1) g a) :
    Del.Light d.bare r g := by
  let pt (a : ℋ (X 4)) : View K (X 4) := ⟨fun b => Ev (a = b), 0⟩
  suffices hh : ∀ a : ℋ (X 4), d.has a → Del.Light (pt a).bare r g from
    ⟨fun m a ha => (hh a ha).band m a (Ev.all rfl),
      fun m a ha => (hh a ha).sup m a (Ev.all rfl)⟩
  intro a ha
  obtain ⟨ℓ, h₁, h₂, hs⟩ := h a ha
  have hl : 0 ≤ ℓ := by price
  have hb : (pt a).bare.Band 0 ℓ (-(s * ℓ) + r - 1) g :=
    (View.band_zero_bare hl).mpr fun _ he => asym_base hs he
  refine ⟨(hb.trade root).mono le_rfl (by price) ?_, hb.mono le_rfl (by price) (by price)⟩
  rw [Nat.sub_zero, max_eq_left hl]
  price [s_close]

lemma light_render (P : Probe) (prev : Bool) (i : ℋ ℤ) (hf : Good f) :
    Del.Light (Del.after .Q (emit prev i)) 200000 (render P prev i f) := by
  refine light_of_variable_cap (d := Del.after .Q (emit prev i)) ?_
  intro a ha
  rcases cases_after P ha with hs | ⟨ℓ, pt⟩
  · exact ⟨q, by price, le_rfl, Gauge.Sym.zero.congr (sleep_render hs prev f)⟩
  · exact ⟨ℓ, pt.lower, pt.upper,
      (pt.sym hf ((Launch.tracks P prev i hf).reg.joint pt.safe)).kmono (by price)⟩

/-- Rough contract for one launch, as needed to assemble waves. -/
theorem long_render (P : Probe) (prev : Bool) (i : ℋ ℤ) (hf : Good f) :
    Del.Long 200000 (aimQ P prev) .Q (song P prev) (f, 0)
      (emit prev i) (render P prev i f) 0 where
  light := light_render P prev i hf
  by_epoch := by_epoch_render P prev i f
  near _ := near_render
  val _ hx := (Launch.match_render P prev i hf hx).1
  vel _ hx := (Launch.match_render P prev i hf hx).2
  mail_past _ _ _ _ := Scale.Bd.zero
  eqn a ha := by
    simp only [Pi.zero_apply, add_zero]
    rcases cases_after P ha with hs | ⟨ℓ, pt⟩
    · exact Scale.Negl.zero.congr ((sleep_render hs prev f).mono fun h =>
        (Frozen.linF_zero_here _ _ h).symm)
    · exact pt.wave (Launch.travels P prev i hf)

theorem rough : FlightOK where
  static := Score.valid
  long P prev i := long_render P prev i
  tube _ _ _ _ _ _ := tube_render
  plot P prev i _ hg hp := plot_render P prev i ⟨hg, hp⟩
  sync P prev i := sync_render P prev i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

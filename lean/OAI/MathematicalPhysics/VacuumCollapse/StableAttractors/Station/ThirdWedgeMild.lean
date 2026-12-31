module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeWindState
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSoft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Chord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Hamilton
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SkewAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology

/-!
# Soft comparisons

One phase derivative of the comoving field from weak-Hessian convergence
(`Mild.ending` + `Ending.field`, used for `Winds.field_soft`).
Compare with a regular replacement and use the aligned chord argument for it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

public section

open scoped Accelerate

noncomputable section

open Wedge Cyl Ray Gauge Source Wedge.Chord Set Filter Topology

variable {c : Config} {S : Station c} {T : ℋ (Station c)}

structure Mild (T : ℋ (Station c)) (S : Station c) : Prop where
  winds : S.Winds
  ev : Ev T.Winds
  close : ∀ ε > 0, Ev (soft ε S T)

/-! ## Shifted convergence through low derivatives -/

namespace Wrap

variable {k : ℕ∞} {a : ℋ ℝ} {x : ℋ (X 4)} {y : X 4}
  (cx : Cv (x - X.cons a 0) y)
  {p : ℋ (ℝ → Pose c)} {p₀}
  (cp : CvJet k p (x 0) p₀ (y 0))
include cx

private theorem shifted : CvJet k (fun z => z 0 - a) x (fun z => z 0) y := by
  simpa using (CvJet.sub_id (k := k) cx).apply 0

include cp

theorem joint :
    CvJet k (fun z => (p (z 0), X.tail z)) x (fun z => (p₀ (z 0), X.tail z)) y :=
  (cp.comp_shift (f := fun z : X 4 => z 0) (shifted cx)).prodMk (by
    simpa [Function.comp_def] using (CvJet.sub_id (k := k) cx).xtail)

theorem charts (v : (p₀ (y 0)).Valid) :
    CvJet k (fun z => chart p z-X.cons a 0) x (chart p₀) y ∧
    CvJet k (fun z => unchart p z-X.cons a 0) x (unchart p₀) y := by
  simp only [chart, unchart, ← X.cons_sub, sub_zero]
  exact ⟨(shifted cx).xcons ((joint cx cp).smooth ((v.smooth_fwd _).lower le_top)),
    (shifted cx).xcons ((joint cx cp).smooth ((v.smooth_back _).lower le_top))⟩

end Wrap

namespace Mild

section

variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : ℋ E} {y : E} {u v : ℋ (E → F)} {g : E → F} {k : ℕ}

private theorem cv_of_close {A : Type} [MetricSpace A] {a b : ℋ A} {y : A}
    (ha : Cv a y) (he : ∀ ε > 0, Ev (dist a b ≤ ε)) : Cv b y := by
  refine ha.congr_dist (Metric.tendsto_nhds.mpr fun ε p => ?_)
  evt [he (ε/2) (by positivity)] with h
  simpa using h.trans_lt (half_lt_self p)

theorem approx (hu : CvJet k u x g y) (hv : Ev (CAt k v x))
    (he : ∀ ε > 0, Ev (dist (tape k u x) (tape k v x) ≤ ε)) :
    CvJet k v x g y := by
  refine ⟨.of_ev hv, hu.reg, fun w hw => ?_⟩
  exact tendsto_pi_nhds.mp (cv_of_close hu.tape_lim he) ⟨w, by exact_mod_cast hw⟩

end

variable (m : Mild T S) {n : ℋ ℤ}
include m

theorem same : Ev (T.v = S.v) := (m.close _ one_pos).mono fun e => e.v.symm

theorem frame {t : ℋ ℝ} {s : ℝ} (ht : Cv (t-n*S.L) s) :
    CvJet 5 T.frame t S.frame s := by
  have k : 5 ≤ 10*(c.N : ℕ∞) := by have := m.winds.rates.many; norm_cast; omega
  have ct := CvJet.fixed (m.winds.frame s trivial) ht
  have ct' : CvJet 5 S.frame t S.frame s :=
    (ct.lower k).roll_period (Ev.all (by intro; simpa using m.winds.periodic.zsmul n))
  exact approx (k := 5) ct' (m.ev.mono fun a => (a.frame t trivial).lower k)
    (fun ε p => (m.close ε p).mono fun e => e.frame _)

theorem charts {x : ℋ (X 4)} {y} (cx : Cv (x-X.cons (n*S.L) 0) y) :
    CvJet 5 (fun z => T.orbit.phi z-X.cons (n*S.L) 0) x S.orbit.phi y ∧
    CvJet 5 (fun z => T.orbit.psi z-X.cons (n*S.L) 0) x S.orbit.psi y :=
  Wrap.charts cx (m.frame cx.shift_time).fst (m.winds.valid _)

theorem metric {x : ℋ (X 4)} {y} (cx : Cv (x-X.cons (n*S.L) 0) y) (hx : Ev (x ∈ tube 1)) :
    CvJet 1 (T.G .inner) x (S.G .inner) y := by
  have k : 1 ≤ 10*(c.N : ℕ∞) := by have := m.winds.rates.many; norm_cast; omega
  have g : TubeCv 1 (S.G .inner) (S.G .inner) := fun _ _ c h =>
    (CvJet.fixed (m.winds.reg _ (c.mem_closed (tube_closed _) h)) c).lower k
  refine approx (k := 1) (Wrap.cv g (Ev.all (m.winds.opt.periodic _)) hx cx).2 ?_ ?_
  · evt [m.ev, hx] with a h
    exact (a.reg _ h).lower k
  · intro ε p
    evt [m.close ε p, hx] with e h
    exact e.metric _ _ h

theorem aligned {x : ℋ (X 4)} {y} (cx : Cv (x-X.cons (n*S.L) 0) y) (hx : Ev (x ∈ tube 1)) :
    CvJet 1 T.orbit.aligned x S.orbit.aligned y := by
  have p := (m.charts cx).1
  have g := m.metric p.val (by evt [m.ev, hx] with a h; exact a.phi_tube.mpr h)
  refine (g.comp_shift (p.lower (by decide))).pull_mat ?_
  refine (p.lower (by decide : (1 : ℕ∞)+1 ≤ 5)).jacobian.congr ?_ .rfl
  exact Ev.all (Eventually.of_forall fun z => by ext; simp [jac, fderiv_sub_const])

end Mild

/-! ## Soft-field estimate -/

section

variable {E F H ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Smooth postcomposition with only one potentially large derivative.
The second derivative enters linearly with bounded coefficient. -/
theorem mild_post {φ : F → H} {u v : ℋ (E → F)} {x : ℋ E} {e : ℋ ℝ}
    (pu : Poised φ (u x)) (pv : Poised φ (v x))
    (hu : ordinary.Sym 1 u x 1 1) (hv : ordinary.Sym 2 v x 1 1)
    (hd : ordinary.Sym 2 (u-v) x 1 e) :
    ordinary.Sym 2 (fun z => φ (u z) - φ (v z)) x 1 e := by
  let M : Meter E ι := ⟨ordinary, 2, x, 1, ⊤⟩
  rcases Dom.total (G := ordinary) e 1 with he|he
  · have b : ordinary.Sym 2 u x 1 1 := by simpa using (hd.mono he).add hv
    have g : M.Duo e (fun i => if i then v else u) 1 :=
      ⟨Bool.rec b hv, by simpa using! hd⟩
    simpa using! (g.smooth (φ := φ) (Bool.rec pu pv)).diff
  have high : ordinary.Sym 2 u x 1 e := by simpa using hd.add (hv.mono he)
  refine Sym.sub ?_ ((pv.smooth (M := M) hv).mono he)
  let := Axes.ofBasis (Module.finBasis ℝ F)
  obtain ⟨a, c, r⟩ := pu
  have j := CvJet.fixed (r.lower (show 2 ≤ _ from le_top)) c
  have fit := hu.drift.fits_one
  refine ⟨j.uc.comp high.uc, fun w hw _ => ?_⟩
  rcases (show w.length ≤ 2 by exact_mod_cast hw).eq_or_lt with h|h
  · have p := j.sym.drift.comp_tail (n := 1) high.uc fit w h
    have d := (j.fderiv_cv (by decide)).dom.bilinear (high.bound w hw)
      (ContinuousLinearMap.apply ℝ H |>.flip)
    simp only [one_mul] at d
    simpa using! (p.trans (he.mul_right _)).add d
  · exact (((j.sym.lower (by decide)).comp fit).mono he).bound w
      (by exact_mod_cast Nat.le_of_lt_succ h)

end

namespace Scan
open scoped Dominance

variable {b : Rates} (v : Scan c b)

abbrev depthHere : ℋ ℝ := depth b v.r v.u
abbrev costHere : ℋ ℝ := v.depthHere * v.depthHere ^ shellGain b
abbrev stageHere : ℋ (Phase 3 → Stage) := stage b v.depthHere
abbrev point : ℋ (X 3) := (v.stageHere v.q).1
abbrev meter : Meter (Phase 3) (Fin 3 ⊕ Fin 3) := ⟨ordinary, 2, v.q, 1, ⊤⟩

theorem band : Band c b ordinary v.depthHere :=
  ⟨v.good, Ev.all (depth_pos ..).le, v.cold.dom⟩

theorem id_sym : ordinary.Sym 2 (fun z => z) v.q 1 1 :=
  (CvJet.id v.cv).sym

theorem range : phaseRange v.meter c b v.depthHere v.stageHere := by
  have hp (a : ℝ) : ordinary.Sym 2 (fun _ => v.depthHere ^ a) v.q 1 (v.depthHere ^ a) :=
    Sym.const Dom.refl
  refine Band.phase v.band (fun i => ?_) (fun i => ?_)
  · simpa [stageHere, stage, Wedge.dil] using! (hp (wt b i)).mul (v.id_sym.fst.apply i)
  · have d : ordinary.Sym 2 (fun z => (z.2 0)⁻¹) v.q 1 1 :=
      (((CvJet.id v.cv).snd.apply 0).smooth (contDiffAt_inv ℝ v.neg.ne)).sym
    simpa using! ((hp (1 - αs b i)).mul d).mul (v.id_sym.snd.apply i.succ)

theorem bounded : ordinary.Sym 2 v.stageHere v.q 1 1 := v.range.bounded

theorem dist : ordinary.Dom (v.point-focus) (v.depthHere ^ αs b 0) :=
  v.range.sym.fst.val

theorem point_cv : Cv v.point focus := by
  simpa [Shell.y, Shell.map, sh, com, event] using! v.close (v.sh 2).on_y

theorem dist_high : ordinary.Dom (‖v.point-focus‖ ^ (3*c.N)) v.costHere := by
  unfold costHere shellGain
  dominance! only [v.band.basic, v.band.order, v.dist]

/-- Slice hypotheses: one regular model on the chord and an aligned
metric ending at a bounded first jet with possibly large Hessian. -/
structure Ending (m g : ℋ Slice) (w : ℋ ℝ) : Prop where
  pos : Ev (0 ≤ w)
  model (x : ℋ (X 3)) (cx : Cv x focus) :
    ordinary.Sym (2 + ↑(c.N+2 : ℕ)) g x 1 1 ∧ AtTemp (g x)
  skew : Ev (Wedge.skew c b g = 0)
  low : ordinary.Sym 1 m v.point 1 1
  actual : AtTemp (m v.point)
  temporal : Ev (∀ᶠ x in 𝓝 v.point, Temporal (m x))
  error : ordinary.Sym 2 (m-g) v.point 1 (w * v.costHere)

namespace Ending

variable {v} {m g : ℋ Slice} {w : ℋ ℝ} (a : v.Ending m g w)
include a

theorem base : ordinary.Sym 2 (fun z => res b g (v.stageHere z)) v.q 1 v.costHere := by
  have p := once_profile v.range (by
    intro _ _
    evt [(v.mom 2).neg] with h
    exact (stage_reg _ _ h.ne).lower le_top)
    (fun x hx => a.model _ (cv_segment cv_const v.point_cv hx)) a.skew
  exact p.val.single false

theorem diff : ordinary.Sym 2 (fun z => res b m (v.stageHere z) - res b g (v.stageHere z))
    v.q 1 (w*v.costHere) := by
  simp only [res, sub_sub_sub_cancel_right]
  obtain ⟨good, temp⟩ := a.model _ v.point_cv
  have poised (f : ℋ Slice) (hf : AtTemp (f v.point)) :
      Poised (Function.uncurry contact) (f v.point, (v.stageHere v.q).2) := by
    obtain ⟨p, hp⟩ := v.bounded.snd.val.exists_cv
    obtain ⟨u, hu, t⟩ := hf
    exact ⟨_, hu.prodMk_nhds hp, contact_reg t p⟩
  let x : ℋ (Phase 3 → X 3) := fun z => (v.stageHere z).1
  have fit := v.bounded.fst.drift.fits_one
  refine mild_post (φ := Function.uncurry contact)
    (u := fun z => (m (x z), (v.stageHere z).2)) (v := fun z => (g (x z), (v.stageHere z).2))
    (poised _ a.actual) (poised _ temp)
    ((a.low.comp (f := x) (fit.lower (by decide))).prodMk (v.bounded.snd.lower (by decide)))
    (((good.lower le_self_add).comp (f := x) fit).prodMk v.bounded.snd) ?_
  refine ((a.error.comp (f := x) fit).prodMk (Sym.zero (F := X 2))).congr ?_
  exact Ev.all (Eventually.of_forall fun z => by simp)

theorem bound : ordinary.Sym 2 (fun z => res b m (v.stageHere z))
    v.q 1 ((1+w)*v.costHere) := by
  have d₁ : ordinary.Dom (1 : ℋ ℝ) (1+w) :=
    Dom.of_le (by evt [a.pos] with p; simpa using (le_add_of_nonneg_right p).trans (le_abs_self _))
  have d₂ : ordinary.Dom w (1+w) :=
    Dom.of_le (by evt [a.pos] with p; simpa [abs_of_nonneg p] using
      (le_add_of_nonneg_left zero_le_one).trans (le_abs_self (1+w)))
  have r := a.base.mono (by simpa using d₁.mul_right v.costHere)
  simpa using (a.diff.mono (d₂.mul_right _)).add r

omit a in
theorem field {Z : ℋ Zoom} (a : v.Ending (Z.metric ∘ X.cons v.u) g w)
    (hb : Ev (Z.b = b)) :
    ordinary.Sym 1 (rhs (Z.moving v.r) 0 v.u) v.q 1 ((1+w)*v.depthHere ^ shellGain b) := by
  have c : ordinary.Sym 2 (fun _ => v.depthHere⁻¹) v.q 1 (v.depthHere⁻¹) := Sym.const Dom.refl
  have h : ordinary.Sym 2 (H (Z.moving v.r) 0 v.u) v.q 1
      ((1+w)*v.depthHere ^ shellGain b) := by
    refine (((c.mul (v.id_sym.snd.apply 0)).mul a.bound).congr ?_).mono (Dom.refl.congr_right ?_)
    · evt [a.temporal, (v.mom 2).neg, hb] with ht n eb
      have p : ContinuousAt (fun z => (v.stageHere z).1) v.q :=
        (stage_reg _ _ n.ne).continuousAt.fst
      have j : ContinuousAt (fun z : Phase 3 => z.2 0) v.q := by fun_prop
      filter_upwards [p.eventually ht, j.eventually (gt_mem_nhds n)] with z hz nz
      rw [Zoom.moving, eb, ham_res v.good.pos.ne' _ _ _ nz]
      simpa [com, event] using! hz
    · evt []
      have p : 0 < v.depthHere := depth_pos ..
      unfold costHere
      field_simp
  have j i := h.pd i (show 1+1 ≤ _ by decide)
  simp only [Pi.one_apply, mul_one] at j
  exact (Sym.pi fun i => j (.inr i)).prodMk (Sym.pi fun i => (j (.inl i)).neg)

end Ending
end Scan

/-! ## Replacement metric on an aligned slice

Take base slice and replace its soft jet at focus by that of the current slice.
This preserves alignment, has high regularity, and the required precision even
for large comparison weight. -/

namespace Mild

abbrev K (c : Config) := 4*c.N+2
abbrev sl (S : Station c) (t : ℝ) : Slice := S.orbit.aligned ∘ X.cons t
abbrev poly (S : Station c) (t : ℝ) : Slice := (S.softJet t).evalAt focus
abbrev rem (S : Station c) (t : ℝ) : Slice := fun x => sl S t x - poly S t x

abbrev replacement (S T : Station c) (t : ℝ) : Slice := fun x => rem S t x + poly T t x

section

variable (h : S.Winds) (t : ℝ)

/-- Working in absolute rather than focus-relative coordinates. -/
private theorem translate (k : ℕ) (f : Slice) (x : X 3) :
    tape k (fun y => f (focus+y)) x = tape k f (focus+x) := by
  simp only [add_comm focus]
  exact tape_eq_iff.mpr fun w _ => congrFun (pds_comp_add_right w f focus) _

private theorem jet : S.softJet t = tape (K c) (sl S t) focus := by
  simpa only [add_zero] using! translate (K c) (sl S t) 0

private theorem rem_tape (x : X 3) :
    tape 2 (S.softRem t) (x-focus) = tape 2 (rem S t) x := by
  have e : S.softRem t = fun y => rem S t (focus+y) := by
    funext y
    change _ = _ - (S.softJet t).eval (focus+y-focus)
    rw [add_sub_cancel_left]
    rfl
  rw [e, translate, add_sub_cancel]

include h

private theorem regular {x : X 3} (hx : ‖x-focus‖ ≤ 0.01) : CAt (K c) (sl S t) x := by
  have := h.rates.many
  have room : X.cons t x ∈ tube 1 := (near_focus (by simpa)).le
  exact ((h.aligned_reg _ room).lower (by unfold K; norm_cast; omega)).comp x
    (by unfold CAt; fun_prop : CAt (K c) (X.cons t) x)

private theorem realizes :
    tape (K c) (poly S t) focus = tape (K c) (sl S t) focus := by
  rw [poly, jet]
  exact Tape.tape_evalAt (tape_symm (regular h t (by norm_num))) focus

variable {B : Station c} (h' : B.Winds)
include h'

private theorem zero_skew : skew c B.v (replacement S B t) = 0 := by
  have k : c.N+1 ≤ K c := by unfold K; omega
  have l : (c.N : ℕ∞)+1 ≤ K c := by exact_mod_cast k
  have a := regular h t (by norm_num : ‖focus-focus‖ ≤ 0.01)
  have ps : CAt (K c) (poly S t) focus := Tape.cAt_evalAt _ _ _
  have pb : CAt (K c) (poly B t) focus := Tape.cAt_evalAt _ _ _
  have b : CAt (K c) (rem S t) focus := a.sub ps
  have e : tape (K c) (replacement S B t) focus = tape (K c) (sl B t) focus := by
    unfold replacement
    rw [tape_add b pb]
    unfold rem
    rw [tape_sub a ps,
      realizes h t, sub_self, zero_add, realizes h' t]
  rw [← h'.skew_zero t]
  exact (skew_eq_tape ((regular h' t (by norm_num)).lower l)
    (CAt.lower (b.add pb) l)
    (congrArg (fun u => Tape.trunc u k) e.symm)
    (h'.aligned_temporal _ (Drum.rad_focus_lt_one _).le).temporal).symm

private theorem error {w} (hw : HessNear w S B) {x : X 3} (hx : ‖x-focus‖ ≤ 0.01) :
    let e := sl B t - replacement S B t
    CAt 2 e x ∧ ‖tape 2 e x‖ ≤ w t * ‖x-focus‖ ^ (3*c.N) := by
  rw [show sl B t - replacement S B t = fun x => rem B t x - rem S t x by
    funext; simp [replacement, rem]; abel]
  have l : (2 : ℕ∞) ≤ K c := by unfold K; norm_cast; omega
  have a : CAt 2 (rem S t) x := ((regular h t hx).lower l).sub (Tape.cAt_evalAt _ _ _)
  have b : CAt 2 (rem B t) x := ((regular h' t hx).lower l).sub (Tape.cAt_evalAt _ _ _)
  refine ⟨b.sub a, ?_⟩
  rw [tape_sub b a, ← dist_eq_norm, dist_comm, ← rem_tape, ← rem_tape]
  exact hw.rem t _ hx

end

section

variable (m : Mild T S) {u : ℋ ℝ} {t : ℝ} {n : ℋ ℤ} (ct : Cv (u-n*S.L) t)
  {x : ℋ (X 3)} (cx : Cv x focus)

include cx in
private theorem inside (u : ℋ ℝ) : Ev (X.cons u x ∈ tube 1) :=
  (cv_focus (by simpa)).mono fun h => h.le

include m ct cx

private theorem actual_slice :
    CvJet 1 (sl T u) x (sl S t) focus := by
  simpa using (m.aligned (ct.cons_shift cx) (inside cx u)).slice

private theorem base_slice :
    CvJet (K c) (sl S u) x (sl S t) focus := by
  have := m.winds.rates.many
  have j := (m.winds.uniform.wrap (inside cx u) (ct.cons_shift cx)).2.slice
  simpa using j.lower (show (K c : ℕ∞) ≤ _ by unfold K; norm_cast; omega)

private theorem model_slice :
    CvJet (K c) (replacement S T u) x (sl S t) focus := by
  have cj : Cv (S.softJet u) (S.softJet t) := by
    simp only [jet]
    exact (m.base_slice ct cv_const).tape_lim
  have cj' : Cv (T.softJet u) (S.softJet t) :=
    cv_of_close cj fun ε p => (m.close ε p).mono fun e => e.jet u
  have ci := (CvJet.id (k := K c) cx).sub (CvJet.const (cv_const (a := focus)))
  have a := ((CvJet.const cj).prodMk ci).smooth (Tape.cAt_eval_joint _)
  have b := ((CvJet.const cj').prodMk ci).smooth (Tape.cAt_eval_joint _)
  exact (((m.base_slice ct cx).sub a).add b).congr (Ev.all .rfl)
    (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

end

theorem ending (m : Mild T S) (v : Scan c S.v) {w : ℋ (ℝ → ℝ)}
    (hw : Ev (HessNear w S T ∧ ∀ t, 0 ≤ w t)) :
    v.Ending (sl T v.u) (replacement S T v.u) (w v.u) := by
  obtain ⟨n, t, ct⟩ := exists_cv_mod v.u m.winds.opt.pos
  have g := m.actual_slice ct v.point_cv
  have temp := (m.winds.aligned_temporal _ (Drum.rad_focus_lt_one t).le).temporal
  refine ⟨hw.mono (fun e => e.2 _), fun x cx => ?_, ?_, g.sym, ⟨_, g.val, temp⟩, ?_, ?_⟩
  · have := m.winds.rates.many
    have j := m.model_slice ct cx
    exact ⟨(j.lower (by unfold K; norm_cast; omega)).sym, _, j.val, temp⟩
  · evt [m.ev, m.same] with h r
    nth_rw 1 [← r]
    exact zero_skew m.winds _ h
  · evt [m.ev, inside v.point_cv v.u] with h i
    exact (show ContinuousAt (X.cons v.u) v.point by fun_prop).eventually
      ((h.aligned_temporal _ i).eventually_temporal)
  · let e : ℋ Slice := sl T v.u - replacement S T v.u
    have he : Ev (CAt 2 e v.point ∧
        ‖tape 2 e v.point‖ ≤ w v.u * ‖v.point-focus‖ ^ (3*c.N)) := by
      evt [m.ev, hw, v.point_cv.ev (Metric.closedBall_mem_nhds focus
        (by norm_num : (0 : ℝ) < 0.01))] with h s p
      exact error m.winds _ h s.1 (by simpa [Metric.mem_closedBall, dist_eq_norm] using p)
    refine Sym.of_tape_dom (n := 2) (he.mono fun h => h.1)
      ((Dom.refl.mul v.dist_high).mono_left ?_)
    evt [he]
    exact he.2.trans (le_abs_self _)

end Mild

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

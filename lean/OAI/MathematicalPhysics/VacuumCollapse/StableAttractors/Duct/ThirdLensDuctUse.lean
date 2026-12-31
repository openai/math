module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensDuct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

-- internal

/-!
# Using duct estimates

Calculus consequences of the Duct estimates. At a Sound point, sharp
caps through arbitrary world derivatives of observed quantities
(`Sound.pds_pull`). Between points in a Clear duct with same labels,
all intermediate cylinder times are realized (`Clear.between`).
Also lemmas on shifting the duct by a time translation.

See also DuctGood for estimates of installed ducts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct

set_option autoImplicit false

public section
noncomputable section

open Extensions
open scoped EvRW VDom

open Ep _root_.Filter Topology
open scoped Accelerate -- internal

open Gauge

section
variable {d : Duct} {g : X 4 → Mat 4} {q : X 4}

lemma pd_phase (x : X 4) (hb : DifferentiableAt ℝ d.back x) (i : Fin 4) :
    pd i d.phase x = d.cov x i := /-impl-/
  pd_apply i hb 3

lemma jac_labels {x : X 4} (hb : DifferentiableAt ℝ d.back x) :
    DifferentiableAt ℝ d.labels x ∧ jac d.labels x = fun j => jac d.back x j.succ := /-impl-/
  ⟨hb.xtail, funext fun j => funext fun i => congrFun (X.fderiv_tail hb (axis (X 4) i)) j⟩

lemma Works.back_eq (h : d.Works g q) : d.back (d.emb q) = q := /-impl-/
  h.back.self_of_nhds

lemma Works.flow_event (h : d.Works g q) :
    Ray.event (d.cyl q) (Ray.flow g 0 d.birth (d.cyl q) (d.launch (X.tail q))) =
      d.emb q := /-impl-/ by
  rw [← h.pose]
  exact X.cons_tail _

lemma Works.temporal (h : d.Works g q) : Temporal (g (d.emb q)) := /-impl-/ by
  rw [← h.flow_event]
  exact h.flows.good.metric.eventually_temporal.self_of_nhds

/-- In duct coordinates the raised momentum is purely along the time axis. -/
lemma Works.k_back (h : d.Works g q) (he : DifferentiableAt ℝ d.emb q)
    (hb : DifferentiableAt ℝ d.back (d.emb q)) :
    (jac d.back (d.emb q)).mv (d.k g (d.emb q)) =
      (d.k g (d.emb q) 0 / d.speed q) • axis (X 4) 0 := /-impl-/ by
  have e : pd 0 d.emb q = (jac d.emb q).mv (axis (X 4) 0) := (jac_mv ..).symm
  nth_rw 1 [h.tangent]
  rw [Mat.mv_smul, e, ← Mat.mm_mv, ← jac_comp hb he, jac_congr h.back, jac_id, Mat.one_mv]

lemma Works.k_labels (h : d.Works g q) (he : DifferentiableAt ℝ d.emb q)
    (hb : DifferentiableAt ℝ d.back (d.emb q)) :
    (jac d.labels (d.emb q)).mv (d.k g (d.emb q)) = 0 := /-impl-/ by
  rw [(jac_labels hb).2]
  funext j
  change (jac d.back _).mv _ j.succ = 0
  rw [h.k_back he hb]
  simp

lemma Works.ray {r : X 4} (h : d.Works g q) (h' : d.Works g r)
    (he : X.tail q = X.tail r) :
    Ray.Flows g 0 (d.cyl q) (d.cyl r) (d.pose (d.emb q)) ∧
    Ray.flow g 0 (d.cyl q) (d.cyl r) (d.pose (d.emb q)) = d.pose (d.emb r) := /-impl-/ by
  have b := h'.flows
  rw [h.pose, h'.pose, ← he]
  rw [← he] at b
  exact ⟨h.flows.change b, h.flows.flow_change b⟩

lemma Works.transport {r : X 4} (h : d.Works g q) (h' : d.Works g r)
    (he : X.tail q = X.tail r) :
    Ray.transport g 0 (d.cyl q) (d.cyl r) (d.pose (d.emb q)) =
      (d.par g r).mm (d.par g q).inv := /-impl-/ by
  have b := h'.flows
  rw [← he] at b
  rw [h.pose, par, par, ← he, ← h.flows.transport_change b, Mat.mm_assoc,
    Mat.mm_inv h.flows.transport_det_pos.ne', Mat.mm_one]

end

variable {d : ℋ Duct} {g : ℋ (X 4 → Mat 4)} {q : ℋ (X 4)} {t y : ℝ}

namespace Here

lemma congr (h : Here d q) {q' : ℋ (X 4)} (hq : Ev (q = q')) : Here d q' := /-impl-/ by
  evrw [← hq]
  exact h

lemma add (h : Here d q) {r : ℋ (X 4)} (hr : K.g.Dom (r - q) d.radius) : Here d r := /-impl-/ by
  constructor
  · have i := h.time
    have j : K.g.Dom (r 0-q 0) d.radius := hr.clm (Axes.coord 0)
    unfold over at i ⊢
    vdom [i, j]
  · have b : K.g.Dom (X.tail r - X.tail q) d.radius := hr.clm (X.tailL _)
    vdom [b, h.labels]

lemma time_between (h : Here d q) {r : ℋ (X 4)} (hr : Here d r)
    {t : ℋ ℝ} (ht : Ev (t ∈ Set.uIcc (q 0) (r 0))) :
    Here d (X.cons t (X.tail q)) := /-impl-/ by
  refine ⟨?_, by simpa using h.labels⟩
  have i := h.time
  have j := hr.time
  simp only [X.cons_zero, over] at i j ⊢
  have e : Ev (min (q 0) (r 0) ≤ t ∧ t ≤ max (q 0) (r 0)) := ht
  vdom [i, j, e.mono And.left, e.mono And.right]

lemma onnhds {P : ℋ (X 4 → Prop)} (h : Here d q) (hp : Ev (0 < d.radius))
    (hP : ∀ x : ℋ (X 4), Here d x → Ev (P x)) :
    Ev (∀ᶠ x in 𝓝 q, P x) := /-impl-/ by
  have a : Ev (∀ x, ‖x-q‖ < d.radius → P x) := by
    rw [Ev.forall_iff]; intro x; rw [Ev.imp_iff]; intro e
    exact hP x (h.add (by vdom [e]))
  evt [a, hp]
  filter_upwards [Metric.ball_mem_nhds q hp] with x e
  exact a x (by rwa [← dist_eq_norm])

end Here

namespace Sound
open scoped Dominance

variable (h : Sound d g q t y)
include h

lemma cost {T Y : ℝ} (ht : t ≤ T) (hy : y ≤ Y) : Sound d g q T Y := /-impl-/ by
  have p (i) : K.g.Dom (cap t y i) (cap T Y i) := by unfold cap; split <;> vdom [ht, hy]
  exact {
    h with
    jac_emb := h.jac_emb.cost p
    jac_back := h.jac_back.cost fun _ => by vdom [ht]
    jac_pull := h.jac_pull.cost p
    metric := h.metric.cost p
    par := h.par.cost p
    par_inv := h.par_inv.cost p }

lemma back_eq : Ev (d.back (d.emb q) = q) := /-impl-/
  h.works.mono fun a => a.back_eq

lemma pd_phase :
    Ev (∀ᶠ x in 𝓝 (d.emb q), ∀ i, pd i d.phase x = d.cov x i) := /-impl-/
  (h.back.ev_one le_top).mono fun a =>
    a.ev_nat.mono fun x b => Duct.pd_phase x (b.diff le_rfl)

lemma metric_inv : K.g.Sym ⊤ (fun p => (g (d.emb p)).inv) q (cap t y) 1 := /-impl-/ by
  have a : K.g.Adm (g (d.emb q)) :=
    ⟨h.works.mono fun b => b.temporal, by vdom [h.temporal]⟩
  exact h.metric.mat_inv (a.temporal.mono fun b => b.lorentz.det) a.inv

lemma cov_pull : K.g.Sym ⊤ (d.cov ∘ d.emb) q (cap t y) 1 := /-impl-/
  h.jac_pull.apply 3

lemma k_pull : K.g.Sym ⊤ (d.k g ∘ d.emb) q (cap t y) 1 := /-impl-/
  (h.metric_inv.mv h.cov_pull).mono (by vdom)

lemma speed_sym : K.g.Sym ⊤ d.speed q (cap t y) 1 := /-impl-/
  (h.jac_emb.apply 0).apply 0

lemma det_emb : K.Mag 0 (jac d.emb q).det := /-impl-/ by
  have e : Ev ((jac d.back (d.emb q)).det * (jac d.emb q).det = 1) := by
    evt [h.works, h.back.ev_one le_top, h.emb.ev_one le_top] with w a b
    rw [← Mat.det_mm, ← jac_comp (a.diff le_rfl) (b.diff le_rfl), jac_congr w.back,
      jac_id, Mat.det_one]
  dominance only [e, h.jac_emb.det.val, h.jac_back.det.val]

lemma freq : K.Mag 0 (Ray.freq (d.pose (d.emb q))) := /-impl-/ by
  have a : K.g.Adm (g (d.emb q)) :=
    ⟨h.works.mono fun b => b.temporal, by vdom [h.temporal]⟩
  let p : ℋ (X 3) := (d.pose (d.emb q)).2
  have e := h.k
  evrw [show Ev (d.k g (d.emb q) = Ray.vel (g (d.emb q)) 0 p) by
    evt [h.works] with b
    rw [Duct.k, b.cov, Ray.momentum, pose, Ray.event]
    simp [cyl]; rfl] at e
  change K.Mag 0 (len p)
  have i : K.g.Dom (Ray.vel (g (d.emb q)) 0 p 0) ‖p‖ := (a.vel p).clm (Axes.coord 0)
  apply Scale.Mag.len
  have j : K.g.Dom p (Ray.vel (g (d.emb q)) 0 p 0) := a.lo_vel p
  dominance! only [e, i, j]

lemma emb_drift (hc : y ≤ t) :
    K.g.Drift ⊤ d.emb q (cap t y) (K.val ^ (-y)) := /-impl-/
  .of_pd_top h.emb fun i => Sym.pi fun j =>
    ((h.jac_emb.apply j).apply i).mono (by unfold cap; split <;> vdom [hc])

lemma back_drift :
    K.g.Drift ⊤ d.back (d.emb q) (fun _ => K.val ^ t) (K.val ^ (-t)) := /-impl-/
  .of_pd_top h.back fun i => Sym.pi fun j =>
    ((h.jac_back.apply j).apply i).mono (by vdom)

lemma phase_drift :
    K.g.Drift ⊤ d.phase (d.emb q) (fun _ => K.val ^ t) (K.val ^ (-t)) := /-impl-/
  h.back_drift.apply 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {s : ℋ ℝ}

/-- From tube to world estimates. -/
lemma world (hc : y ≤ t) (hf : K.g.Sym ⊤ (f ∘ d.emb) q (cap t y) s) :
    K.g.Sym ⊤ f (d.emb q) (fun _ => K.val ^ t) s := /-impl-/ by
  have fg : K.g.Sym ⊤ (f ∘ d.emb) (d.back (d.emb q)) (cap t y) s := by
    evrw [h.back_eq]; exact hf
  refine (fg.comp (h.back_drift.fits fun i => ?_)).congr ?_
  · unfold cap; split <;> vdom [hc]
  · evt [h.works] with a
    exact (a.fwd.symm).mono fun _ e => congrArg _ e

/-- A world derivative costs at most the highest rate.
This can also be used at higher caps via `Sound.cost`. -/
lemma pd_pull (hc : y ≤ t) (hf : K.g.Sym ⊤ (f ∘ d.emb) q (cap t y) s)
    (i : Fin 4) :
    K.g.Sym ⊤ (pd i f ∘ d.emb) q (cap t y) (s * K.val ^ t) := /-impl-/ by
  have u : K.g.Sym ⊤
      (fun x => ∑ j, jac d.back (d.emb x) j i • pd j (f ∘ d.emb) x)
      q (cap t y) (s*K.val ^ t) :=
    Sym.sum _ fun j _ => (((h.jac_pull.apply j).apply i).smul (hf.pd j le_top)).mono (by
      unfold cap; split <;> vdom [hc])
  apply u.congr
  evt [h.works, hf.uc.ev_one le_top, h.emb.ev_one le_top, h.back.ev_one le_top] with w a c b
  filter_upwards [w.back, a.ev_nat, c.continuousAt.eventually b.ev_nat,
    c.continuousAt.eventually w.fwd.eventuallyEq_nhds] with x e dx db g
  change d.back (d.emb x) = x at e
  exact ((pd_congr i (g.symm.mono (fun _ e => congrArg f e))).trans
    (pd_comp i (g := f ∘ d.emb) (by rw [e]; exact dx.diff le_rfl) (db.diff le_rfl))).trans
    (by rw [e]; rfl)

lemma pds_pull (hc : y ≤ t) (hf : K.g.Sym ⊤ (f ∘ d.emb) q (cap t y) s)
    (w : List (Fin 4)) :
    K.g.Sym ⊤ (pds w f ∘ d.emb) q (cap t y) (s * K.val ^ (w.length * t)) := /-impl-/ by
  induction w with
  | nil => simpa using hf
  | cons i w m =>
    refine (h.pd_pull hc m i).mono ?_
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    vdom

lemma inside (hq : Here d q) : Inside d (d.emb q) := /-impl-/
  ⟨hq.congr (h.back_eq.mono Eq.symm),
    h.back_eq.mono (fun e => congrArg _ e)⟩

end Sound

namespace Clear

variable (h : Clear d g t y)
include h

lemma cost {T Y : ℝ} (ht : t ≤ T) (hy : y ≤ Y) : Clear d g T Y := /-impl-/
  { h with sound := fun a => (h.sound a).cost ht hy }

-- h for dot notation (select duct)

set_option linter.unusedSectionVars false in
lemma here {s : ℋ ℝ} {v : ℋ (X 3)} (hs : Ev (s ∈ Set.Icc d.birth d.stop))
    (hv : K.g.Dom v d.radius) : Here d (X.cons s v) := /-impl-/ by
  refine ⟨?_, by simpa using hv⟩
  simp only [X.cons_zero, over]
  vdom [hs.mono And.left, hs.mono And.right]

lemma inside (hq : Here d q) : Inside d (d.emb q) := /-impl-/
  (h.sound hq).inside hq

lemma clock {x : ℋ (X 4)} (hx : Inside d x) : ¬ K.Lo 0 (x 0 - d.time x) := /-impl-/ by
  have c := (h.sound hx.here).clock
  unfold Duct.cyl at c
  evrw [hx.eq] at c
  exact c

lemma inside_add {x y' : ℋ (X 4)} (hx : Inside d x) (hy : K.g.Dom (y' - x) d.radius) :
    Inside d y' := /-impl-/
  (h.halo hx.here (by evrw [hx.eq]; exact hy)).1

lemma works (hq : Here d q) : Ev (∀ᶠ p in 𝓝 q, d.Works g p) := /-impl-/
  hq.onnhds h.pos (fun _ hq => (h.sound hq).works)

lemma works_back {x : ℋ (X 4)} (hx : Inside d x) :
    Ev (∀ᶠ x' in 𝓝 x, d.emb (d.back x') = x' ∧ d.Works g (d.back x')) := /-impl-/ by
  have a := h.sound hx.here
  evt [a.works, h.works hx.here, hx.eq, a.back.ev_one le_top] with a b e c
  have f := a.fwd
  rw [e] at f c
  filter_upwards [f, c.continuousAt.eventually b] with _ he hb using ⟨he, hb⟩

lemma between {r : ℋ (X 4)} {s : ℋ ℝ}
    (hq : Here d q) (hr : Here d r) (he : Ev (X.tail q = X.tail r))
    (hs : Ev (s ∈ Set.uIcc (d.cyl q) (d.cyl r))) :
    ∃ p : ℋ (X 4), Here d p ∧ Ev (X.tail p = X.tail q) ∧
      Ev (p 0 ∈ Set.uIcc (q 0) (r 0)) ∧ Ev (d.cyl p = s) := /-impl-/ by
  have c : Ev (ContinuousOn (fun u => d.cyl (X.cons u (X.tail q))) (Set.uIcc (q 0) (r 0))) := by
    unfold ContinuousOn; rw [Ev.forall_iff]
    intro u; rw [Ev.imp_iff]; intro hu
    evt [(h.sound (hq.time_between hr hu)).emb.ev_one le_top] with a
    unfold cyl
    have f := a.continuousAt.comp (f := fun t => X.cons t (X.tail q))
      (continuousAt_id.xcons continuousAt_const)
    exact ((continuous_apply _).continuousAt.comp f).continuousWithinAt
  have e : Ev (∃ u ∈ Set.uIcc (q 0) (r 0), d.cyl (X.cons u (X.tail q)) = s) := by
    evt [c, he, hs]
    exact intermediate_value_uIcc c (by rw [X.cons_tail, he, X.cons_tail]; exact hs)
  obtain ⟨u, a⟩ := Ev.exists_iff.mp e
  exact ⟨_, hq.time_between hr (a.mono And.left), .all (by simp), a.mono And.left, a.mono And.right⟩

lemma segment {r : ℋ (X 4)} {U : ℋ (Set (X 4))}
    (hq : Here d q) (hr : Here d r) (he : Ev (X.tail q = X.tail r))
    (hu : ∀ p : ℋ (X 4), Here d p → Ev (d.emb p ∈ U)) :
    Ev (Ray.Segment g (d.cyl q) (d.cyl r) (d.pose (d.emb q)) U) := /-impl-/ by
  have a : Ev (∀ s ∈ Set.uIcc (d.cyl q) (d.cyl r),
      Ray.event s (Ray.flow g 0 (d.cyl q) s (d.pose (d.emb q))) ∈ U) := by
    rw [Ev.forall_iff]; intro s; rw [Ev.imp_iff]; intro hs
    obtain ⟨p, hp, e, _, m⟩ := h.between hq hr he hs
    evt [m, e, (h.sound hq).works, (h.sound hp).works, hu p hp] with m e a b u
    rw [← m, (a.ray b e.symm).2, b.pose, b.flow_event]
    exact u
  evt [a, (h.sound hq).works, (h.sound hr).works, he] with a b c he
  exact ⟨(b.ray c he).1, a⟩

end Clear

section

-- Shifting by periods

variable (d₀ : Duct) (s : ℝ) (p x : X 4)

lemma shift_zero : d₀.shift 0 = d₀ := /-impl-/ by simp [shift]

lemma shift_shift (t' : ℝ) : (d₀.shift s).shift t' = d₀.shift (s+t') := /-impl-/ by
  simp only [shift, add_assoc]
  rw [show (X.cons (s+t') 0 : X 4) = X.cons s 0 + X.cons t' 0 by simp [← X.cons_add]]
  simp only [sub_add_eq_sub_sub_swap]

lemma shift_emb :
    (d₀.shift s).emb (p + X.cons s 0) = d₀.emb p + X.cons s 0 := /-impl-/ by simp [shift]

lemma shift_back :
    (d₀.shift s).back (x + X.cons s 0) = d₀.back x + X.cons s 0 := /-impl-/ by simp [shift]

lemma shift_time :
    (d₀.shift s).time (x + X.cons s 0) = d₀.time x + s := /-impl-/ by
  rw [time, shift_back]; rfl

lemma shift_labels :
    (d₀.shift s).labels (x + X.cons s 0) = d₀.labels x := /-impl-/ by
  simp [labels, shift_back]

lemma shift_phase :
    (d₀.shift s).phase (x + X.cons s 0) = d₀.phase x := /-impl-/ by
  rw [phase, shift_labels]; rfl

lemma shift_jac_emb :
    jac (d₀.shift s).emb (p + X.cons s 0) = jac d₀.emb p := /-impl-/ by
  simp [jac_eq, shift, fderiv_add_const, fderiv_comp_sub]

lemma shift_jac_back :
    jac (d₀.shift s).back (x + X.cons s 0) = jac d₀.back x := /-impl-/ by
  simp [jac_eq, shift, fderiv_add_const, fderiv_comp_sub]

lemma shift_cov :
    (d₀.shift s).cov (x + X.cons s 0) = d₀.cov x := /-impl-/ by
  rw [cov, shift_jac_back]; rfl

lemma shift_speed :
    (d₀.shift s).speed (p + X.cons s 0) = d₀.speed p := /-impl-/ by
  rw [speed, shift_jac_emb]; rfl

lemma shift_cyl :
    (d₀.shift s).cyl (p + X.cons s 0) = d₀.cyl p + s := /-impl-/ by
  rw [cyl, shift_emb]; rfl

lemma shift_pose :
    (d₀.shift s).pose (x + X.cons s 0) = d₀.pose x := /-impl-/ by
  simp [pose, shift_cov]

variable {G : X 4 → Mat 4}

lemma shift_k (h : Function.Periodic G (X.cons s 0)) :
    (d₀.shift s).k G (x + X.cons s 0) = d₀.k G x := /-impl-/ by
  rw [k, shift_cov, h]; rfl

lemma shift_par (h : Function.Periodic G (X.cons s 0)) :
    (d₀.shift s).par G (p + X.cons s 0) = d₀.par G p := /-impl-/ by
  rw [par, shift_cyl]
  simp [par, shift, Ray.transport_periodic h]

end

lemma Here.shift (h : Here d q) (s : ℋ ℝ) :
    Here (d.shift s) (q + X.cons s 0) := /-impl-/ by
  refine ⟨?_, ?_⟩
  · simpa [over, Duct.shift] using h.time
  · simpa [Duct.shift] using h.labels

lemma Inside.shift (h : Inside d q) (s : ℋ ℝ) :
    Inside (d.shift s) (q + X.cons s 0) := /-impl-/ by
  refine ⟨by simpa only [shift_back] using h.here.shift s, ?_⟩
  evt [h.eq] with e
  rw [shift_back, shift_emb, e]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct

module

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Flying.Net
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeNominal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Pose estimates and the master (macroscopic) part of Flights

In the Wheel environment hidden behind Steering.

* `Poised`: the axial chart data at station, at ordinary scale
  through `level`, and subpower through all orders.
* `Rig`: posed plot. Twin bounds in either direction of the chart;
  Jacobian bounds and transfer through exact inverse.
* `harbor`: warm inputs in a dry halo pay for exterior estimates
  (Sail), via mixing twins (chart inverse + aligned field).
* The `deck`: warm estimates on fields, using Sail and interpolating.
* `Track`: through Reach the stationary master position moves at
  ordinary-bounded speed; through finite intervals momenta have bounded
  growth. Thus also clocks and rail prices transfer through halos.
* `Ticket`: taking advantage of this for queries against Host.
  This sets up mastery of the macroscopic part, given the relevant
  estimates on the early part.
* `Dive`: early estimates are next; here's their setup,
  incl price conversions.
-/
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Flying

set_option autoImplicit false
open scoped Accelerate
open Set Function Filter Topology

open scoped Dominance Est EvRW Price

open Ribbon Ribbon.Launch Gauge Wedge Cyl

variable [Epoch]

attribute [local instance] Wheel.sb Wheel.ready' Wheel.ladder

variable {n : ℕ} {B : Ledger n}
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma pin_small {a : ℝ} (ha : 0 < a) :
    ¬ K.g.Dom (1 : ℋ ℝ) (pinch a) := by
  dominance only [ha, salt_pos, Fleck.zero_iff.mp Tariff.small_salt]

section shift
variable {ι : Type} [Axes E ι] {x : ℋ E} {s : ℋ ℝ}

lemma Ledger.shift (x a : ℋ E) {c : ℋ (ι → ℝ)} {f : ℋ (X n → E → F)}
    (h : B.J c (x + a) f s) :
    B.J c x (fun q y => f q (y + a)) s := by
  have h' : K.g.Sym ⊤ (uncurry f) ((B.p, x) + (0, a)) (Sum.elim B.pc c) s Mask.simple.left := by
    simpa
  refine Sym.congr h'.translate (.all (Eventually.of_forall fun z => ?_))
  simp [uncurry]

lemma Ledger.entry (B : Ledger n) {pc : ℋ (X n)} {c : ℋ (ι → ℝ)} {f : ℋ (X n → E → F)}
    (hn : n ≤ 2) (hp : ∀ i, K.g.Dom (pinch 0.01 * pc i) (B.pc i))
    (h : K.g.Sym ⊤ (uncurry f) (B.p, x) (Sum.elim pc c) salt Mask.simple.left) :
    B.J c x f (pinch 0.8) := by
  simpa using B.enter (s := 1) hn hp (by simpa) (c := c) (d := c) (f := f) (x := x) fun _ => .refl
end shift

variable {x y : ℋ (X 4)}

abbrev Tight (x : ℋ (X 4)) := ordinary.Dom (X.tail x) 1

omit [Epoch] in
lemma tight_near (h : Fleck y x) (hx : Tight x) : Tight y :=
  h.tail.bounded hx

omit [Epoch] in
lemma tight_rad {r : ℝ} (h : Ev (rad x ≤ r)) : Tight x := by
  exact ⟨r, by evt [h] with h; simpa using (norm_le_len _).trans h⟩

abbrev level := Station.nearLevel cfg

structure Poised (L : ℋ Loom) : Prop where
  reg (t : ℋ ℝ) : ordinary.Sym level L.pose t 1 1
  high (t : ℋ ℝ) : K.g.Sym ⊤ L.pose t 1 1
  range (t : ℋ ℝ) : ∃ z, Source.Pose.Valid z ∧ Cv (L.pose t) z

lemma poised [Wheel] : Poised baseLoom where
  reg := StationBounds.pose
  high t := (Wheel.forward.tiny.frame t).fst
  range t := (StationBounds.pose_safe t).exists_cv

lemma level_ge [Wheel] : cfg.N + 1000 ≤ level := by
  unfold level Station.nearLevel
  have r := @Source.Config.EReady.late cfg _
  have := @Source.Config.EReady.small cfg _
  have := @Source.Config.EReady.large cfg _
  price

def glue := (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

section
variable {ι κ : Type} [Axes E ι] [Axes F κ] [Fintype κ]
  {P : Gauge} {k : ℕ∞} {f : ℋ (E → F)} {g : ℋ (F → G)} {x : ℋ E}
  {c : ℋ (ι → ℝ)} {s : ℋ ℝ} {m : Mask ι}
omit [Epoch]
@[elab_without_expected_type]
lemma pass (hf : P.Drift k f x c 1 m) (hg : P.Sym k g (f x) 1 s) :
    P.Sym k (fun y => g (f y)) x c s m :=
  hg.comp hf.fits_one

@[elab_without_expected_type]
lemma passing (hf : P.Drift k f x c 1 m) (hg : P.Drift k g (f x) 1 s) :
    P.Drift k (fun y => g (f y)) x c s m :=
  hg.comp hf.fits_one
end

namespace Poised
variable {L : ℋ Loom} (h : Poised L)
include h

lemma center (c : ℋ ℝ) : Poised (L.center c) :=
  ⟨fun t => (h.reg (t + c)).translate,
    fun t => (h.high (t + c)).translate,
    fun t => h.range (t + c)⟩

lemma valid (t : ℋ ℝ) : Ev ((L.pose t).Valid) := by
  obtain ⟨_, v, cv⟩ := h.range t
  exact cv.ev v.eventually

lemma safe (t : ℋ ℝ) {P : Gauge} : P.Safe Source.ChartWay.site (L.pose t) := by
  obtain ⟨_, v, cv⟩ := h.range t
  exact cv.safe v.eventually

lemma fw (x : ℋ (X 4)) : ordinary.Drift level L.chart x 1 1 :=
  Source.ChartWay.fwd.unit_drift (h.reg _) (h.safe _)

lemma back (x : ℋ (X 4)) : ordinary.Drift level L.back x 1 1 :=
  Source.ChartWay.back.unit_drift (h.reg _) (h.safe _)

lemma undo (x : ℋ (X 4)) : Ev (L.back (L.chart x) = x) :=
  (h.valid _).mono fun v => Source.unchart_chart v
lemma redo (x : ℋ (X 4)) : Ev (L.chart (L.back x) = x) :=
  (h.valid _).mono fun v => Source.chart_unchart v

end Poised

omit [Epoch] in
lemma dom_seg {ι : Type} [Axes E ι] [Fintype ι] {P : Gauge} {x y : ℋ E} {f : ℋ (E → F)}
    (h : ∀ z : ℋ E, Ev (z ∈ segment ℝ y x) → P.Drift 1 f z 1 1) :
    P.Dom (f x - f y) ‖x - y‖ := by
  simpa using drift_segment (r := ‖x - y‖) h fun i => by
    simp only [Pi.one_apply, one_mul]
    exact Dom.self_norm.clm (Axes.coord i)

omit [Epoch] in
lemma fleck_move {ι : Type} [Axes E ι] [Fintype ι] {x y : ℋ E} {f : ℋ (E → F)}
    (h : Fleck x y)
    (d : ∀ z : ℋ E, Fleck z y → ordinary.Drift 1 f z 1 1) :
    Fleck (f x) (f y) :=
  h.dom (dom_seg (fun z hz => d z (h.symm.seg hz))).of_ordinary

lemma lev4 [Wheel] : (4 : ℕ∞) ≤ level := by exact_mod_cast (show 4 ≤ level by price only [level_ge])
lemma lev1 [Wheel] : (1 : ℕ∞) ≤ level := le_trans (by decide) lev4

lemma Poised.halo [Wheel] {L : ℋ Loom} (h : Poised L) (f : Fleck y x) :
    Fleck (L.chart y) (L.chart x) :=
  fleck_move f fun z _ => (h.fw z).lower lev1

/-- A Twin Pose. -/
structure Rig (B : Ledger n) (L : ℋ Loom) (M : ℋ (X n → Loom)) (t : ℋ ℝ) : Prop
    extends Poised L where
  posed : B.Twin t L.pose (fun q => (M q).pose) (pinch 0.8)

namespace Rig
variable {L : ℋ Loom} {M : ℋ (X n → Loom)} {t c : ℋ ℝ}

lemma center (h : Rig B L M (t + c)) :
    Rig B (L.center c) (fun q => (M q).center c) t :=
  ⟨h.toPoised.center _, h.posed.tame.translate, Ledger.shift _ _ h.posed.diff⟩

variable (h : Rig B L M (x 0))
include h

lemma range_poses :
    ∃ a, Source.Pose.Valid a ∧ Cv (L.pose (x 0)) a ∧ Cv ((M B.p).pose (x 0)) a := by
  obtain ⟨_, v, c⟩ := h.range (x 0)
  exact ⟨_, v, c, (h.posed.halo (pin_small (by norm_num))).cv_of c⟩

lemma twins (σ : Source.ChartWay) :
    B.Twin x (σ.map L.pose) (fun q => σ.map (M q).pose) (pinch 0.8) := by
  refine ⟨σ.unit_drift (h.high _) (h.safe _), ?_⟩
  have p := Ledger.Twin.pull (y := x) (fun y => y 0) h.posed (Drift.id.apply 0)
  obtain ⟨_, v, c, d⟩ := h.range_poses
  have cost (i : Fin 4) : K.g.Dom (1 : ℋ ℝ) (B.Cap i) := B.spend.unit
  exact (σ.pair (y := Prod.snd)
    ((Drift.id.cost cost).comp Shell.fits_snd)
    (fun z => (M z.1).pose) (fun _ => L.pose)
    (p.plotted c.dom.of_ordinary (by dominance only [salt_pos, salt_lt]))
    (d.safe v.eventually)
    ((p.base.mono (by dominance only [B.spend.unit])).sym c.dom.of_ordinary)
    (c.safe v.eventually) p.diff).2

lemma fw : B.Twin x L.chart (fun q => (M q).chart) (pinch 0.8) :=
  h.twins .fwd

lemma back : B.Twin x L.back (fun q => (M q).back) (pinch 0.8) :=
  h.twins .back

lemma germ :
    Ev (∀ᶠ z in 𝓝 (B.p, x), ((M z.1).pose (z.2 0)).Valid) := by
  obtain ⟨a, v, _, c⟩ := h.range_poses
  evt [h.posed.uc 0 le_top, c.ev v.eventually] with u w
  have e : Continuous (fun z : X n × X 4 => (z.1, z.2 0)) := by fun_prop
  exact (e.continuousAt (x := (B.p, x))).eventually (u.continuousAt.eventually w.eventually)

lemma flip : Flip B.p x (fun q => (M q).chart) (fun q => (M q).back) := by
  have h' : Rig B L M (((M B.p).chart x) 0) := h
  exact ⟨h.fw.uc, h'.back.uc,
    h.germ.mono fun e => e.mono fun _ v => Source.unchart_chart v,
    h'.germ.mono fun e => e.mono fun _ v => Source.chart_unchart v⟩
end Rig

lemma Poised.rig {L : ℋ Loom} (h : Poised L) (B : Ledger n) (t : ℋ ℝ) :
    Rig B L (fun _ => L) t :=
  ⟨h, .id (h.high t).drift⟩

omit [Epoch] in
lemma drift_jac {P : Gauge} {k l : ℕ∞} {f : ℋ (X 4 → X 4)}
    (h : P.Drift k f x 1 1) (hl : l + 1 ≤ k) :
    P.Sym l (jac f) x 1 1 := by
  apply Sym.pi; intro i
  apply Sym.pi; intro j
  simpa using! (h.pd j hl).apply i

lemma Spend.spare {R : ℋ ℝ} (h : Spend R) :
    K.g.Dom (pinch 0.8 * R) (pinch 0.75) := by
  simpa using h.get 1 (by omega) (a := 0.75) (b := 0.8) (by norm_num)

lemma Spend.pays {R : ℋ ℝ} (h : Spend R) {a : ℝ} (ha : 0.0001 ≤ a) :
    K.g.Dom (pinch a) R⁻¹ := by
  have e := h.get 1 (by omega) (a := 0) (b := a) (by linarith)
  dominance only [e, h.unit, salt_pos]

namespace Rig
variable {L : ℋ Loom} {M : ℋ (X n → Loom)} (h : Rig B L M (x 0))
include h

lemma jac_twin :
    B.Twin x (jac L.chart) (fun q => jac (M q).chart) (pinch 0.75) := by
  apply Ledger.Twin.pi; intro i
  apply Ledger.Twin.pi; intro j
  exact ((h.fw.pd j).clm (ContinuousLinearMap.proj i)).mono B.spend.spare

lemma inverse_pd (i : Fin 4) :
    B.Twin x (fun y => pd i L.back (L.chart y))
      (fun q y => pd i (M q).back ((M q).chart y)) (pinch 0.75) := by
  have hw : Rig B L M ((M B.p).chart x 0) := h
  have cmp : K.g.Dom (pinch 0.8) (pinch 0.75) := by dominance only [salt_pos, salt_lt]
  refine (h.fw.mono cmp).join (B.spend.pays (by norm_num))
    (a := pd i L.back) (b := fun q => pd i (M q).back) ?_
    ((hw.back.pd i).mono B.spend.spare).diff
  intro y _
  have d := Source.ChartWay.back.unit_drift (x := y) (h.high _) (h.safe _)
  simpa using! d.pd i (l := ⊤) le_top

end Rig

variable [Wheel]

-- Here and downstream work systematically under the steering
-- environment, including many small internal steps.

set_option linter.unusedSectionVars false

lemma Poised.jac_range {L : ℋ Loom} (h : Poised L) (x : ℋ (X 4)) :
    ∃ J : Mat 4, J.det ≠ 0 ∧ J.tp.mv dtCov = dtCov ∧ Cv (jac L.chart x) J := by
  have f := h.fw x
  have g := h.back (L.chart x)
  obtain ⟨J, c⟩ := (drift_jac (l := 0) f lev1).val.exists_cv
  obtain ⟨A, d⟩ := (drift_jac (l := 0) g lev1).val.exists_cv
  have idn : Ev (∀ x, L.back (L.chart x) = x) := Ev.forall_iff.mpr h.undo
  have e : A.mm J = Mat.one _ := by
    have cv : Cv (jac L.back (L.chart x), jac L.chart x) (A, J) := d.prodMk_nhds c
    refine cv.mem_closed (s := {z | z.1.mm z.2 = Mat.one _})
      (isClosed_eq Mat.smooth_mm.continuous continuous_const) ?_
    evt [f.uc 1 lev1, g.uc 1 lev1, idn] with p q i
    exact jac_left_inv q.diff1 p.diff1 (Eventually.of_forall i)
  refine ⟨_, Mat.det_ne_of_left_inv e, ?_, c⟩
  rw [Mat.tp_mv_dtCov]
  refine c.mem_closed (s := {J | J 0 = dtCov})
    (isClosed_eq (continuous_apply 0) continuous_const) ?_
  evt [f.uc 1 lev1] with p
  exact jac_time_row p.diff1 (Eventually.of_forall fun _ => rfl)

variable {D : Reed n} {t r : ℋ ℝ}

structure Fund (D : Reed n) extends D.Valid where
  pc : ℋ (X n)

namespace Fund
variable (Fnd : Fund D)

def book : Ledger n := ⟨D.p, D.R, Fnd.pc, spend Fnd.toValid⟩

def rich (t : ℋ ℝ) : Prop :=
  ∀ i, K.g.Dom (pinch 0.01 * D.pc t i) (Fnd.pc i)

lemma enter (p : Fnd.rich (x 0)) {f : ℋ (X n → X 4 → E)}
    (h : D.J f x salt) :
    Fnd.book.J Fnd.book.Cap x f (pinch 0.8) :=
  Fnd.book.entry Fnd.count p h

lemma rig (p : Fnd.rich t) (h : D.Pose t) :
    Rig Fnd.book baseLoom D.L t :=
  ⟨poised, (poised.high t).drift, Fnd.book.entry Fnd.count p h⟩

def reduced (h : D.Valid) (t : ℋ ℝ) : Fund D :=
  ⟨h, D.reserve.pc t⟩
lemma reduced_rich (h : D.Valid) (t : ℋ ℝ) : (reduced h t).rich t :=
  fun _ => Dom.refl

def standard (h : D.Valid) (t : ℋ ℝ) : Fund D :=
  ⟨h, (toll h t).pc⟩
lemma standard_rich (h : D.Valid) (p : Pays D r t) :
    (standard h t).rich r := p.deposit (dv := h)
end Fund

lemma still_aligned : Ev (still.host = baseLoom.aligned) := by
  have e : Ev (∀ x, baseLoom.back (baseLoom.chart x) = x) :=
    Ev.forall_iff.mpr poised.undo
  evt [Wheel.forward.lab, e] with h i
  funext x
  change still.host x = station.g .inner (baseLoom.chart x)
  rw [← h]
  change _ = still.host (baseLoom.back (baseLoom.chart x))
  rw [i]

lemma dry_high (dry : Rail.Dry (baseLoom.chart y)) :
    K.g.Sym ⊤ baseLoom.aligned y 1 1 := by
  obtain ⟨-, w, r⟩ := dry
  have j := poised.undo y
  evrw [j] at w
  evrw [j] at r
  have h := Wheel.forward.host.split.sym_far Wheel.slow w r
  exact h.congr (still_aligned.mono fun i => i.symm ▸ EventuallyEq.refl _ _)

lemma dry_halo (hd : ∀ z : ℋ (X 4), Fleck z x → Rail.Dry z)
    (e : Fleck y (baseLoom.back x)) :
    K.g.Sym ⊤ baseLoom.aligned y 1 1 :=
  dry_high (hd _ ((poised.halo e).trans (.of_eq (poised.redo x))))

namespace Fund

lemma harbor (Fnd : Fund D) (p : Fnd.rich (x 0)) (h : D.Warm x)
    (hd : ∀ z : ℋ (X 4), Fleck z x → Rail.Dry z) :
    Fnd.book.Twin x baseLoom.G (fun q => (D.L q).G) (pinch 0.8) := by
  have rig := Fnd.rig p h.pose
  have back := rig.back (x := x)
  have near := back.halo (pin_small (by norm_num))
  have pair := back.join (a := baseLoom.aligned) (b := fun q => (D.L q).aligned)
    (Fnd.book.spend.pays (by norm_num))
    (fun y m => dry_halo hd (near.symm.seg m)) (Fnd.enter (x := (D.L D.p).back x) p h.metric)
  have redo : Ev (∀ x, baseLoom.aligned (baseLoom.back x) = baseLoom.G x) := by
    apply Ev.forall_iff.mpr
    exact fun y => (poised.redo y).mono fun e => congrArg _ e
  refine ⟨pair.tame.congr (redo.mono fun i => Eventually.of_forall fun _ => (i _).symm),
    pair.diff.congr ?_⟩
  evt [redo, rig.germ] with i g
  filter_upwards [g] with z v
  simp only [uncurry, i]
  exact congrArg (fun y => (D.L z.1).G y - baseLoom.G z.2) (Source.chart_unchart v).symm

end Fund

lemma base_germ [Cur] {x : X 4} (hx : rad x < 0.75) :
    baseMaster =ᶠ[𝓝 x] baseLoom.G :=
  ((continuous_rad.continuousAt).eventually (gt_mem_nhds hx)).mono fun _ h =>
    ite_eq_left h.le

lemma base_aux (hx : Ev (x ∈ tube 1)) : ordinary.Sym ⊤ baseLoom.a x 1 1 :=
  StationBounds.aux _ _ hx

lemma Fund.config (Fnd : Fund D) (p : Fnd.rich (x 0)) (h : D.Fixed x)
    (hx : Ev (x ∈ tube 1)) :
    Fnd.book.Twin x baseLoom.a (fun q => (D.L q).a) (pinch 0.8) :=
  ⟨(base_aux hx).of_ordinary.drift, Fnd.enter p h.small⟩

lemma harbor (hv : D.Valid) (h : D.Warm x)
    (hd : ∀ z : ℋ (X 4), Fleck z x → Rail.Dry z) :
    D.Sail x := by
  have hx := (hd _ (.refl x)).1
  have xt : Ev (x ∈ tube 1) := hx.mono fun i => i.trans (by norm_num)
  have g : ordinary.Dom (baseLoom.G x) 1 := (StationBounds.g _ _ xt).val
  let F := Fund.reduced hv (x 0)
  have p : F.rich (x 0) := Fund.reduced_rich _ _
  have m := F.harbor p h hd
  have a := F.config p h.fixed xt
  have pc : K.g.Dom (pinch 0.8) 1 := by dominance only [salt_pos, salt_lt]
  refine ⟨?_, m.plotted g.of_ordinary pc,
    ((base_aux xt).congr h.fixed.base).lower le_top,
    a.plotted (base_aux xt).val.of_ordinary pc, h.fixed.pot⟩
  refine ((Shell.sym_freeze m.diff).decost (n := 300) le_top (fun j hj =>
    F.book.spend.get j (by omega) (a := 0.01) (by norm_num))).congr ?_
  evt [hx] with x
  exact EventuallyEq.sub (EventuallyEq.refl ..) (base_germ (x.trans_lt (by norm_num)))

/-! ## Warm estimates in centered master -/

def SafePair (g : ℋ (Mat 4)) (v : ℋ (X 4)) :=
  ∃ g₀ v₀, Oriented g₀ v₀ ∧ Cv g g₀ ∧ Cv v v₀

namespace SafePair
variable {g : ℋ (Mat 4)} {v : ℋ (X 4)} (h : SafePair g v)
include h

lemma margin : ordinary.Dom (1 : ℋ ℝ) g.det ∧
    ordinary.Dom (1 : ℋ ℝ) (g.inv.bil v v) := by
  obtain ⟨a, b, o, c, d⟩ := h
  have n := o.isMetric.det
  have t : Cv (g.inv, v, v) (a.inv, b, b) :=
    (c.post (Mat.continuousAt_inv n)).prodMk_nhds (d.prodMk_nhds d)
  exact ⟨Cv.lower_dom (c.post Mat.continuous_det.continuousAt) n,
    (t.post Mat.smooth_bil.continuous.continuousAt).lower_dom o.neg.ne⟩

lemma near {f : ℋ (Mat 4)} (d : Fleck f g) : SafePair f v := by
  obtain ⟨a, b, o, c, j⟩ := h
  exact ⟨_, _, o, d.cv_of c, j⟩

lemma oriented (hs : Ev g.Symm) : Ev (Oriented g v) := by
  obtain ⟨a, b, o, c, d⟩ := h
  evt [(c.prodMk_nhds d).eventually o.eventually, hs] with e s
  exact e s

end SafePair

variable {A : ℋ Rail}

def Inland (x : ℋ (X 4)) :=
  ∃ r : ℝ, r < 1.5 ∧ Ev (rad x ≤ r)

lemma rad_lt {r s : ℝ} (hx : Ev (rad x ≤ r)) (e : Cv (y - x) 0) (hrs : r < s) :
    Ev (rad y < s) := by
  obtain ⟨z, hz, c⟩ := exists_cv_mem (ball_compact r) (show Ev (X.tail x ∈ ball r) from hx)
  have d : Cv (X.tail y) z := by
    simpa using (e.post (X.tailL 3).continuous.continuousAt).add c
  exact (d.post continuous_len.continuousAt).ev (gt_mem_nhds (lt_of_le_of_lt hz hrs))

lemma rad_near {r s : ℝ} (hx : Ev (rad x ≤ r)) (e : Fleck y x) (hrs : r < s) :
    Ev (rad y ≤ s) :=
  (rad_lt hx e.cv hrs).mono fun h => h.le

namespace Inland
variable (hx : Inland x)
include hx

lemma near (e : Fleck y x) : Inland y := by
  obtain ⟨r, hr, x⟩ := hx
  obtain ⟨s, h, j⟩ := exists_between hr
  exact ⟨s, j, rad_near x e h⟩

lemma compact : Master.Compact x :=
  hx.elim fun _ h => Master.compact h.1 h.2

lemma abs (A : ℋ Rail) : Inland (x + A.c.offset) := by
  obtain ⟨r, hr, x⟩ := hx
  refine ⟨r, hr, ?_⟩
  evt [x]
  change rad (echo .inner A.c.center _) ≤ _
  rw [rad_echo]; assumption

lemma safe (A : ℋ Rail) : SafePair (A.nominal.G x) (A.nominal.T x) := by
  simp only [Master.shifted_T]
  exact (hx.abs A).compact.range

lemma metric (A : ℋ Rail) : ordinary.Sym 400 A.nominal.G x 1 1 :=
  (hx.abs A).compact.metric.translate

end Inland

open ER

abbrev metric (D : Reed n) (A : ℋ Rail) : ℋ (X n → X 4 → Mat 4) :=
  fun q => (D.base A q).metric
abbrev clock (D : Reed n) (A : ℋ Rail) : ℋ (X n → X 4 → X 4) :=
  fun q => (D.base A q).clock
abbrev settings (D : Reed n) (A : ℋ Rail) : ℋ (X n → AuxF) :=
  fun q => (D.base A q).a

def Pot (D : Reed n) (A : ℋ Rail) (x : ℋ (X 4)) :=
  Ev (∀ᶠ z in 𝓝 (D.p, x), Reed.PotentialAt (settings D A z.1) z.2)

lemma pot (h : D.LocalPotential (x + A.c.offset)) : Pot D A x := by
  unfold Pot
  evt [h] with h
  have c : ContinuousAt (fun z => (z.1, z.2 + A.c.offset)) (D.p, x) := by fun_prop
  filter_upwards [c.eventually h] with z hz
  obtain ⟨l, d, e⟩ := hz
  have d' : CAt 4 (fun y => y + A.c.offset) z.2 :=
    contDiffAt_id.add contDiffAt_const
  refine ⟨_, d.chain (f := fun y => y + A.c.offset) d', ?_⟩
  filter_upwards [d'.continuousAt.eventually e] with y i
  refine i.trans ?_
  funext j
  simp only [grad4, pd, fderiv_comp_add_right]

def Clear (D : Reed n) (A : ℋ Rail) (x : ℋ (X 4)) :=
  SafePair (metric D A D.p x) (clock D A D.p x) ∧
    Ev (∀ᶠ z in 𝓝 (D.p, x),
      Oriented (metric D A z.1 z.2) (clock D A z.1 z.2) ∧
      Reed.PotentialAt (settings D A z.1) z.2)

lemma mk_clear (m : SafePair (metric D A D.p x) (clock D A D.p x))
    (g : UCAt ⊤ (uncurry (metric D A)) (D.p, x))
    (v : UCAt ⊤ (uncurry (clock D A)) (D.p, x)) (p : Pot D A x) :
    Clear D A x := by
  refine ⟨m, ?_⟩
  have e := m.oriented (.all (unpack_symm _))
  evt [e, g 0 le_top, v 0 le_top, p] with i a b c
  exact ((a.continuousAt.prodMk_nhds b.continuousAt).eventually i.eventually).and c |>.mono
    fun _ h => ⟨h.1 (unpack_symm _), h.2⟩

lemma warm_diff (h : D.Sail (x + A.c.offset)) :
    K.g.Sym 300 (fun y => metric D A D.p y - A.nominal.G y) x 1 mist :=
  (h.low.translate.clm unpackCLM).mono (by unfold mist; dominance only [salt_pos, salt_lt])

namespace Fund

structure Bare (A : ℋ Rail) (D : Reed n) (k : ℕ) (x : ℋ (X 4))
    (f : ℋ (X n → X 4 → E)) : Prop where
  low : ordinary.Sym k (f D.p) x 1 1
  high : K.g.Sym ⊤ (uncurry f) (D.p, x)
    (Sum.elim (D.reserve.pc (x 0 + A.c.center)) (fun _ => D.R)) 1 Mask.simple.left

lemma bare (hx : Inland x) (h : D.Sail (x + A.c.offset)) (v : D.Valid) :
    Bare A D 300 x (metric D A) ∧ Bare A D 60 x (settings D A) := by
  let B := (reduced v (x 0 + A.c.center)).book
  refine ⟨⟨?_, ?_⟩, ⟨h.coarse.translate, ?_⟩⟩
  · have d := mist_real (s := 1) ((warm_diff h).mono (by dominance only))
    refine (d.add ((hx.metric A).lower (by decide))).congr ?_
    exact .all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)
  · exact (Ledger.shift (B := B) (c := B.Cap) x _ h.high).clm unpackCLM
  · exact Ledger.shift (B := B) (c := B.Cap) x _ h.aux

lemma modt (h : D.Valid) : ∃ a : ℝ, K.g.Dom D.R (K.val ^ a) :=
  ⟨a * σX, Dom.of_le (by
    evt [h.cap, (spend h).pos] with p q
    rw [Real.rpow_mul (by price only [K.one_lt])]
    change ‖D.R‖ ≤ |RX|
    price only [p, q])⟩

lemma near_R (v : D.Valid) (h : K.g.Dom (y - x) D.R⁻¹) : Fleck y x := by
  intro e
  have k := e.trans h.norm
  refine Tariff.width (k.trans (Dom.of_le ?_))
  evt [v.cap, Tariff.caps] with c a
  have helper {a b : ℝ} (p : 1 < a) (q : a < b) : ‖b⁻¹‖ ≤ |‖a ^ (-0.1 : ℝ) - 0‖| := by
    simp only [sub_zero]
    price +logs only [p, q]
  exact helper a.1 (a.2.1.trans_le c.1)

variable {k : ℕ} {f : ℋ (X n → X 4 → E)}

lemma lace (v : D.Valid) (p : Pays D (x 0 + A.c.center) t)
    (hk : k ≤ 500) (h : ∀ z : ℋ (X 4), Fleck z x → Bare A D k z f) :
    (toll v t).Lace k x (fun _ => D.R) f 1 := by
  refine (toll v t).lace_of_reserve (modt v) (h x (.refl x)).high (p.extra _ hk) ?_
  intro z hz
  have m := h z (near_R v hz)
  exact ⟨Shell.sym_freeze m.high, m.low.of_ordinary⟩

lemma bareClock (hx : Inland x) (v : D.Valid) :
    Bare A D 300 x (clock D A) := by
  have m := hx.compact.clock
  refine ⟨m.lower le_top, ?_⟩
  have m' := m.of_ordinary (P := K.g)
  refine Sym.comp (g := mix .inner) (f := Prod.snd)
    (m'.cost (fun _ => (spend v).unit)) Shell.fits_snd

end Fund

lemma Ledger.Lace.layer {f : ℋ (X n → X 4 → E)} {v : D.Valid} {k : ℕ} {l : ℕ∞}
    (h : (toll v (t + A.c.center)).Lace k x (fun _ => D.R) f 1)
    (lo : ordinary.Sym l (f D.p) x 1 1) (hk : 20 ≤ k) :
    D.Layer A t x (fun _ => D.R) (fun _ => id) f l where
  uc := h.root.uc
  low := lo
  high w hw := (h.shift (l := 13) w (by omega)).coat
    Pays.refl (fun _ => .refl) (fun _ => .refl) le_rfl

structure Deck (D : Reed n) (A : ℋ Rail) (t : ℋ ℝ) (x : ℋ (X 4)) : Prop extends D.Valid where
  gear : D.Gear A t x (fun _ => D.R) (fun _ => id)
  cloth : (toll toValid (t + A.c.center)).Lace 300 x (fun _ => D.R) (metric D A) 1
  time : (toll toValid (t + A.c.center)).Lace 300 x (fun _ => D.R) (clock D A) 1
  diff : K.g.Sym 300 (fun y => metric D A D.p y - A.nominal.G y) x 1 mist

lemma deck (hx : Inland x) (v : D.Valid)
    (p : Pays D (x 0 + A.c.center) (t + A.c.center))
    (q : Pays D (t + A.c.center) (x 0 + A.c.center))
    (h : ∀ z : ℋ (X 4), Fleck z x → D.Sail (z + A.c.offset)) :
    Deck D A t x := by
  have fields (z : ℋ (X 4)) (e : Fleck z x) := Fund.bare (hx.near e) (h z e) v
  have m := Fund.lace (A := A) (x := x) v p (by decide) (fun z e => (fields z e).1)
  have a := Fund.lace (A := A) (x := x) v p (by decide) (fun z e => (fields z e).2)
  have b := Fund.lace (A := A) (x := x) v p (by decide) (fun z e => Fund.bareClock (hx.near e) v)
  have difference := warm_diff (h _ (.refl x))
  have c := mk_clear (D := D) (A := A) ((hx.safe A).near (fleck_mist difference.val))
    m.root.uc b.root.uc (pot (h _ (.refl x)).pot)
  exact
    { toValid := v
      gear := {
        metric := m.layer ((fields _ (.refl x)).1.low.lower (by decide)) (by decide)
        clock := b.layer (hx.compact.clock.lower le_top) (by decide)
        settings := a.layer (fields _ (.refl x)).2.low (by decide)
        regular := c.2
        compact := c.1.margin
        price := fun i => ⟨p i, q i⟩ }
      cloth := m
      time := b
      diff := difference }

lemma Ledger.Lace.meters {v : D.Valid} {k : ℕ} {f : ℋ (X n → X 4 → E)}
    (h : (toll v r).Lace k x (fun _ => D.R) f 1)
    (p : Pays D r (t + A.c.center)) (hk : 201 ≤ k) :
    (D.high A t).OneMore K D.p f x ∧ (D.low A t).OneMore K D.p f x := by
  have d (i) : (toll v r).Lace 200 x (fun _ => D.R) (fun q => pd i (f q)) 1 :=
    h.shift [i] hk
  exact ⟨⟨h.high_out p (fun _ => .refl) (fun _ => .refl) (by omega),
      fun i => (d i).high_out p (fun _ => .refl) (fun _ => .refl) (by omega)⟩,
    ⟨h.low_out p (fun _ => .refl) (by omega), fun i => (d i).low_out p (fun _ => .refl) le_rfl⟩⟩

/-! ## The nominal arc -/

variable {s u : ℋ ℝ}

omit [Epoch] [Wheel] in
lemma delta_of_deriv {f : ℋ (ℝ → E)} (f' : ℋ (ℝ → E)) {P : Gauge} {c : ℋ ℝ}
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      Ev (HasDerivAt f (f' r) r) ∧ P.Dom (f' r) c) :
    P.Dom (f t - f s) (c * ‖t - s‖) := by
  refine dom_segment fun r hr => ?_
  obtain ⟨d, m⟩ := h r (by simpa only [segment_eq_uIcc] using hr)
  exact ⟨d.mono fun e => e.differentiableAt, fun _ => m.congr (d.mono fun e => e.deriv.symm)⟩

open Rail

abbrev point (A : ℋ Rail) (t : ℋ ℝ) : ℋ (X 4) := A.nominal.E t A.key
abbrev stateAt (A : ℋ Rail) (t : ℋ ℝ) : ℋ (Ray.Phase 4) := A.nominal.state t A.key
abbrev covector (A : ℋ Rail) (t : ℋ ℝ) : ℋ (X 4) := A.nominal.N t A.key

lemma reach_at (h : At A t) : Rail.Reach A t := ⟨_, h, .refl t⟩

lemma reach_more (h : Rail.Reach A t) (e : Fleck s t) : Rail.Reach A s := by
  obtain ⟨u, a, b⟩ := h
  exact ⟨_, a, e.trans b⟩

lemma reach_range (ht : Rail.Reach A t) : Ev (A.c.s.lo - 1 ≤ t ∧ t ≤ A.c.hi + 1) := by
  obtain ⟨u, a, b⟩ := ht
  evt [a, b.ev one_pos]
  price

lemma reach_between (hs : Rail.Reach A s) (ht : Rail.Reach A t)
    (hr : Ev (r ∈ uIcc s t)) : Rail.Reach A r := by
  obtain ⟨a, ha, i⟩ := hs
  obtain ⟨b, hb, j⟩ := ht
  let z : ℋ ℝ := min (max a b) (max (min a b) r)
  have m : At A z := by evt [ha, hb]; unfold z; price
  refine ⟨_, m, ?_⟩
  apply (i.pair j).of_le
  evt [hr] with e
  rw [mem_uIcc] at e
  simp only [Prod.mk_sub_mk, Prod.norm_def, z]
  price only [e]

namespace Track
variable (h : Pilot A)
include h

lemma kappa : ordinary.Dom A.c.s.κ 1 :=
  (Dom.const rates.κ).congr (h.rates.mono fun e => e.1.symm)

lemma pos : Ev (0 ≤ A.c.s.κ) :=
  h.rates.mono fun e => e.1.symm ▸ Wheel.rg.pos.le

lemma lo : Rail.Reach A A.c.s.lo := reach_at (by evt [h.order]; price)

lemma mast : Rail.Reach A A.mast := reach_at (by evt [h.order]; price)

lemma past (ht : Rail.Reach A t) (hr : Ev (r ∈ uIcc A.c.s.lo t)) : Rail.Reach A r :=
  reach_between (lo h) ht hr

lemma velocity (ht : Rail.Reach A t) :
    ordinary.Dom (A.nominal.vel (stateAt A t)) 1 := by
  have hx : Inland (point A t) := h.radius t ht
  obtain ⟨a, b, o, c, d⟩ := hx.safe A
  obtain ⟨B, _, m⟩ := o.norm_le
  refine ⟨B, ?_⟩
  evt [h.runs t ht, (c.prodMk_nhds d).eventually m] with i j
  simpa only [i.clock, abs_one] using! j _ i.light.future

lemma point_delta (ht : Rail.Reach A t) (hs : Rail.Reach A s) :
    ordinary.Dom (point A t - point A s) ‖t - s‖ := by
  simpa only [one_mul] using! delta_of_deriv (P := ordinary) (c := 1)
    (s := s) (t := t) (f := fun r => A.nominal.E r A.key)
    (fun r => A.nominal.vel (A.nominal.state r A.key)) fun r hr =>
      have rr := reach_between hs ht hr
      ⟨(h.runs r rr).mono (fun i =>
        (ContinuousLinearMap.fst ℝ (X 4) (X 4)).hasFDerivAt.comp_hasDerivAt _ i.deriv),
        velocity h rr⟩

lemma slip (hs : Rail.Reach A s) (e : Fleck t s) : Fleck (point A t) (point A s) :=
  e.dom (point_delta h (reach_more hs e) hs).of_ordinary

lemma halo (hs : At A s) (e : Fleck t s) :
    Fleck (point A t + A.c.offset) (A.line s) :=
  ((slip h (reach_at hs) e).add (.refl _)).trans (.of_eq (h.line s hs))

lemma time (ht : Rail.Reach A t) (hx : ∀ r : ℋ ℝ, Ev (r ∈ uIcc A.c.s.lo t) →
    Ev (rad (point A r) ≤ 0.6)) :
    Ev (point A t 0 = t) := by
  have m : Ev (∀ r ∈ uIcc A.c.s.lo t, A.nominal.T (A.nominal.E r A.key) = dtCov) :=
    Ev.forall_imp.mpr fun r hr => (hx r hr).mono fun e => mix_inner (e.trans (by norm_num))
  evt [h.runs t ht, m] with i j
  exact i.time j

lemma early (ht : Rail.Reach A t) (he : Ev (t ≤ 0)) : Ev (point A t 0 = t) :=
  time h ht fun r hr =>
    h.inner r (past h ht hr) (by evt [h.order, he, hr]; rw [mem_uIcc] at hr; price)

omit h in
lemma all_time (i : InnerPilot A) (ht : At A t) :
    Ev (A.line t 0 = t + A.c.center) := by
  have hx (r : ℋ ℝ) (hr : Ev (r ∈ uIcc A.c.s.lo t)) :
      Ev (rad (point A r) ≤ 0.6) := by
    have a : At A r := by evt [hr, ht]; rw [mem_uIcc] at hr; price
    by_cases f : Frost A r
    · refine i.inner r (reach_at a) ?_
      exact (f.lt (pos i.toPilot) (kappa i.toPilot) (Dom.const 0)).mono fun h => h.le
    · exact (((i.pins r a).warm f _ (.of_eq (i.line r a))).1.mono
        fun p => (rad_echo .inner A.c.center (point A r)).symm.trans_le p)
  evt [time i.toPilot (reach_at ht) hx, i.line t ht] with e j
  rw [← j, Pi.add_apply]; exact congrArg (· + A.c.center) e
end Track

open scoped EstAuto in
lemma conn_small {g : ℋ GField} {v : ℋ (X 4)}
    (p : ∀ i, ordinary.Dom (pd i g x) 1) (m : ordinary.Dom (g x).inv 1)
    (b : ordinary.Dom v 1) :
    ordinary.Dom (conn g x v) 1 := by
  have k (i j l : Fin 4) : ordinary.Dom (christ g x i j l) 1 := by
    unfold christ
    simp only [div_eq_mul_inv]
    est
  unfold conn
  est

namespace Track
variable (h : Pilot A)
include h

lemma rate (ht : Rail.Reach A t) :
    ordinary.Dom (covector A t) (A.nominal.rate (stateAt A t)) := by
  have hx : Inland (point A t) := h.radius t ht
  have m := (hx.metric A).val.mv (velocity h ht)
  have d := (Dom.refl (a := A.nominal.rate (stateAt A t))).smul m
  simp only [mul_one] at d
  refine d.congr ?_
  evt [h.runs t ht] with i
  unfold point vel stateAt E covector N
  rw [Mat.mv_smul, Mat.mv_inv_mv i.endReady.oriented.isMetric.det,
    smul_smul, mul_inv_cancel₀ i.endReady.rate.ne', one_smul]

lemma propagate (hs : Rail.Reach A s) (ht : Rail.Reach A t) (dt : ordinary.Dom (t - s) 1) :
    ordinary.Dom (covector A t) ‖covector A s‖ := by
  refine Ode.growth (f := fun r => A.nominal.N r A.key)
    (fun r => (A.nominal.vf (A.nominal.state r A.key)).2) dt ?_
  intro r hr
  have e := reach_between hs ht hr
  constructor
  · evt [h.runs r e] with i
    exact (ContinuousLinearMap.snd ℝ (X 4) (X 4)).hasFDerivAt.comp_hasDerivAt _ i.deriv
  · have x : Inland (point A r) := h.radius r e
    obtain ⟨_, _, o, c, _⟩ := x.safe A
    have k := conn_small (fun j => by simpa using ((x.metric A).pd j (l := 0) (by decide)).val)
      (c.post (Mat.continuousAt_inv o.isMetric.det)).dom (velocity h e)
    simpa only [one_mul] using! k.tp.mv Dom.self_norm

lemma finite (ht : Rail.Reach A t) (late : Ev (A.mast ≤ t)) : ordinary.Dom t 1 := by
  refine ((h.mast.norm.add h.hi.norm).add (Dom.const 1)).mono_left ?_
  evt [reach_range ht, late]
  price

lemma warm (ht : Rail.Reach A t) (late : Ev (A.mast ≤ t)) : ¬ Frost A t :=
  Frost.not_of_finite (kappa h) (finite h ht late)

lemma place (ht : Rail.Reach A t) (ht' : ordinary.Dom t 1) :
    ordinary.Dom (point A t) 1 := by
  have z : Rail.Reach A 0 := reach_at (by evt [h.order]; price)
  have base : ordinary.Dom (point A 0) 1 := by
    obtain ⟨_, _, m⟩ := h.radius 0 z
    have d : ordinary.Dom (point A 0 0) 1 :=
      (Dom.const 0).congr ((early h z (.all le_rfl)).mono Eq.symm)
    have a := (d.prodMk (tight_rad m)).clm glue
    exact a.congr (.all (X.cons_tail _))
  simpa using ((point_delta h ht z).trans (by simpa using ht'.norm)).add base

lemma between_mast (ht : Rail.Reach A t) (hr : Ev (r ∈ Icc A.nominal.mid t)) :
    Rail.Reach A r :=
  reach_between (mast h) ht (hr.mono fun e => Icc_subset_uIcc e)

lemma arc_ref (ht : Rail.Reach A t) (late : Ev (A.mast ≤ t))
    (deep : DeepRef K A.nominal A.mast A.key)
    (up : ordinary.Dom (covector A A.mast) 1)
    (low : ordinary.Dom (1 : ℋ ℝ) ‖covector A A.mast‖)
    (seam : SeamTest K A.nominal A.key fun x =>
      ordinary.Sym 4 A.nominal.C x 1 1 ∧ ordinary.Dom (1 : ℋ ℝ) (jac A.nominal.C x).det) :
    ArcRef K A.nominal t A.key where
  deep := deep
  time := (h.order.and late).mono fun e => ⟨e.1.1, e.2⟩
  duration := ⟨h.mast, finite h ht late⟩
  runs := h.runs t ht
  compact r hr := by
    have j := between_mast h ht hr
    have i := finite h j (hr.mono And.left)
    exact ⟨(place h j i).prodMk ((propagate h (mast h) j (i.sub h.mast)).trans up.norm),
      (low.trans (propagate h j (mast h) (h.mast.sub i)).norm).trans (rate h j).norm⟩
  seam := seam
  field r hr x e := by
    have m := Inland.near (h.radius r (between_mast h ht hr)) e
    have z := m.safe A
    refine ⟨?_, (m.metric A).lower (by decide), m.compact.clock.lower le_top, z.margin⟩
    evt [z.oriented (.all (unpack_symm _)), (m.metric A).uc 3 (by decide)] with o d
    exact ⟨⟨d, Eventually.of_forall fun _ => unpack_symm _, o.isMetric.det⟩, o⟩

lemma frost_transfer (e : Fleck t s) : Frost A t ↔ Frost A s :=
  ⟨fun f => f.near (kappa h) e.symm.cv.dom, fun f => f.near (kappa h) e.cv.dom⟩
end Track

/-! ## Querying around a certified pilot -/

abbrev encounter (A : ℋ Rail) (t : ℋ ℝ) : ℋ (X 4) := point A t + A.c.offset

namespace Ticket
variable (h : D.Eligible A)
include h

lemma valid : D.Valid := h.elim (fun i => i.2.toValid) (fun i => i.2.toValid)
lemma pilot : Pilot A := h.elim (fun i => i.1.toPilot) (fun i => i.1.toPilot)

lemma pays (ht : Rail.Reach A t) (fx : Fleck x (point A t)) :
    Pays D (x 0 + A.c.center) (t + A.c.center) ∧ Pays D (t + A.c.center) (x 0 + A.c.center) := by
  obtain i | i := h
  · obtain ⟨s, a, e⟩ := ht
    have j := ((Track.halo i.1.toPilot a e).coord 0).trans (.of_eq (Track.all_time i.1 a))
    have f : Fleck (x 0 + A.c.center) (t + A.c.center) :=
      (((fx.coord 0).add (.refl _)).trans j).trans (e.symm.add (.refl _))
    exact ⟨.near i.2.toValid f, .near i.2.toValid f.symm⟩
  · exact ⟨.uniform i.2.uniform, .uniform i.2.uniform⟩

lemma query (ha : At A s) :
    (D.Reads A s ∧ Pins A s) ∨
      (Ev (0 ≤ s) ∧ ∀ x : ℋ (X 4), Fleck x (A.line s) → D.Sail x) := by
  obtain i | i := h
  · exact .inl ⟨i.2.reads s ha, i.1.pins s ha⟩
  · by_cases k : Ev (0 ≤ s)
    · exact .inr ⟨k, i.2.sail s (by evt [k, ha]; price)⟩
    · have j : Ev (s ∈ Icc A.c.s.lo 0) := by evt [Ev.not_iff.mpr k, ha]; price
      exact .inl ⟨i.2.reads s j, i.1.pins s j⟩

lemma warm_up (ht : Rail.Reach A t) (w : ¬ Frost A t) (fx : Fleck x (point A t)) :
    Deck D A t x := by
  have price_pair := pays h ht fx
  refine deck (Inland.near ((pilot h).radius t ht) fx) (valid h) price_pair.1 price_pair.2 ?_
  intro z e
  obtain ⟨s, a, f⟩ := ht
  have j := ((e.trans fx).add (.refl _)).trans (Track.halo (pilot h) a f)
  obtain i | i := query h a
  · have ws := mt (Track.frost_transfer (pilot h) f).mpr w
    exact harbor (valid h) (i.1.2 ws _ j) fun _ g => i.2.warm ws _ (g.trans j)
  · exact i.2 _ j

lemma early_query (he : Ev (t ≤ A.mast + 2)) (ha : At A s) (f : Fleck t s) :
    D.Reads A s ∧ Pins A s := by
  refine (query h ha).resolve_right fun i => ?_
  have e : Ev (s < 0) := by evt [he, (pilot h).order, f.ev one_pos]; price
  exact Ev.not_iff.mp (e.mono not_le.mpr) i.1

lemma warm (ht : Rail.Reach A t) (he : Ev (t ≤ A.mast + 2)) (w : ¬ Frost A t)
    (fx : Fleck x (encounter A t)) : D.Warm x ∧ Dry x := by
  obtain ⟨s, a, f⟩ := ht
  have i := early_query h he a f
  have ws := mt (Track.frost_transfer (pilot h) f).mpr w
  have j := fx.trans (Track.halo (pilot h) a f)
  exact ⟨i.1.2 ws _ j, i.2.warm ws _ j⟩

lemma cold (ht : Rail.Reach A t) (he : Ev (t ≤ A.mast + 2)) (w : Frost A t)
    (fx : Fleck x (X.cons (t + A.c.center) A.key.1)) : D.Cold A x ∧ Iced A x := by
  obtain ⟨s, a, f⟩ := ht
  have i := early_query h he a f
  have cs := (Track.frost_transfer (pilot h) f).mp w
  have j := fx.trans ((f.add (.refl _)).cons (.refl _))
  exact ⟨i.1.1 cs _ j, i.2.cold cs _ j⟩

lemma pose (ht : Rail.Reach A t) (he : Ev (t ≤ A.mast + 2)) (f : Fleck r t) :
    D.Pose (r + A.c.center) := by
  by_cases w : Frost A t
  · exact (cold h ht he w ((f.add (.refl _)).cons (.refl _))).1.pose
  · have j := Track.early (pilot h) ht (by evt [he, (pilot h).order]; price)
    have i : Fleck (X.cons r (point A t).tail) (point A t) :=
      ((f.trans (.of_eq (j.mono Eq.symm))).cons (.refl _)).trans (.of_eq (.all (X.cons_tail _)))
    exact (warm h ht he w (i.add (.refl _))).1.pose

abbrev SeamStitch (ev : D.Valid) (A : ℋ Rail) :=
  SeamTest K A.nominal A.key fun x =>
    (toll ev (A.mast + A.c.center)).Stitch 300 x (fun _ => D.R)
      (fun _ => A.nominal.C) (fun q => (D.plot A q).C) 1

lemma later (ht : Rail.Reach A t) (hr : Ev (r ∈ Icc A.nominal.mid t))
    (fx : Fleck x (point A r)) : Deck D A r x :=
  let e := Track.between_mast (pilot h) ht hr
  warm_up h e (Track.warm (pilot h) e (hr.mono And.left)) fx

lemma near_arc (ht : Rail.Reach A t)
    (ref : ArcRef K A.nominal t A.key)
    (deep : NearDeep K A.nominal A.mast A.key (D.plot A D.p) mist)
    (stitch : SeamStitch (valid h) A) :
    NearArc K A.nominal t A.key (D.plot A D.p) mist where
  toArcRef := ref
  nearDeep := deep
  same := .all rfl
  nearSeam z e := by simpa only [mul_one] using! (stitch z e).low.lower (show 4 ≤ _ by decide)
  geomet r hr x e := by
    refine ⟨.all (Eventually.of_forall fun _ => unpack_symm _),
      (later h ht hr e).diff.lower (by decide), ?_⟩
    change K.g.Sym _ (fun y => mix .inner y - mix .inner y) _ _ _
    simp only [sub_self]
    exact Sym.zero

lemma jets_arc (ht : Rail.Reach A t) (he : Ev (A.mast ≤ t))
    (deep : DeepJets K A.nominal A.mast A.key (D.plot A) D.p (D.high A t) ∧
      DeepJets K A.nominal A.mast A.key (D.plot A) D.p (D.low A t))
    (stitch : SeamStitch (valid h) A) :
    ArcJets K A.nominal t A.key (D.plot A) D.p (D.high A t) ∧
      ArcJets K A.nominal t A.key (D.plot A) D.p (D.low A t) := by
  have p {r : ℋ ℝ} (hr : Ev (r ≤ t)) : Pays D (r + A.c.center) (t + A.c.center) :=
    .past (valid h) (hr.mono (add_le_add_left · _))
  have sm (z) (e) := (stitch z e).lace.meters (A := A) (p he) (by decide)
  refine ⟨⟨deep.1, .all (Eventually.of_forall fun _ => rfl), fun z e => (sm z e).1, ?_⟩,
    ⟨deep.2, .all (Eventually.of_forall fun _ => rfl), fun z e => (sm z e).2, ?_⟩⟩
  all_goals
    intro r hr x e
    have i := later h ht hr e
    have m := i.cloth.meters (A := A) (p (hr.mono And.right)) (by decide)
    have c := i.time.meters (A := A) (p (hr.mono And.right)) (by decide)
  · exact ⟨m.1, c.1.1, i.cloth.root.uc, i.time.root.uc,
      .all (Eventually.of_forall fun _ => unpack_symm _)⟩
  · exact ⟨m.2, c.2.1, i.cloth.root.uc, i.time.root.uc,
      .all (Eventually.of_forall fun _ => unpack_symm _)⟩

end Ticket

/-! ## A dive and its prices

`Dive A t x`: an early test near the nominal ray. Comoving event x,
halo-close to the nominal event at time t. Use the exact depth at x
in estimates, comparable with that at t. -/

lemma gains : 0 < liftGain ∧ liftGain < shellGain rates ∧ shellGain rates ≤ 0.1 := by
  unfold liftGain shellGain
  have a := Wheel.rg.weights 0
  constructor
  · linarith only [a.1]
  constructor <;> linarith only [a.1, a.2]

abbrev dep (x : ℋ (X 4)) : ℋ ℝ := depth rates 0 (x 0)

structure Dive (A : ℋ Rail) (t : ℋ ℝ) (x : ℋ (X 4)) : Prop extends Pilot A where
  reach : Rail.Reach A t
  early : Ev (t ≤ A.mast + 2)
  fleck : Fleck x (Ray.event t (A.zed t))

namespace Track
variable (h : Pilot A)
include h

lemma depth (t : ℋ ℝ) : Ev (Wedge.depth rates 0 t = A.c.s.d t) := by
  evt [h.rates] with i
  simp [Wedge.depth, Span.d, i.1]

lemma dive (ht : Rail.Reach A t) (he : Ev (t ≤ A.mast + 2)) :
    Dive A t (Ray.event t (A.zed t)) :=
  ⟨h, ht, he, .refl _⟩

lemma phase_dive (ht : Rail.Reach A t) (he : Ev (t ≤ A.mast + 2))
    {z : ℋ (Ray.Phase 3)} (f : Fleck z (A.zed t)) :
    Dive A t (Ray.event t z) :=
  ⟨h, ht, he, (Fleck.refl t).cons f.fst⟩

lemma duration (ht : Rail.Reach A t) : K.g.Dom t 1 := by
  refine ((h.lo.norm.add h.hi.norm.of_ordinary).add (Dom.const 1)).mono_left ?_
  evt [reach_range ht]; price
end Track

namespace Dive
variable (h : Dive A t x)
include h

lemma near (e : Fleck y x) : Dive A t y := { h with fleck := e.trans h.fleck }
lemma time : Fleck (x 0) t := h.fleck.coord 0

lemma negative : Ev (x 0 < 0) := by evt [h.order, h.early, h.time.ev one_pos]; price

lemma inner : Ev (rad (point A t) ≤ 0.6) :=
  h.toPilot.inner _ h.reach (by evt [h.order, h.early]; price)

lemma tight : Tight x := by
  apply tight_near h.fleck
  unfold Tight
  simp only [Ray.event, X.tail_cons]
  exact (h.deep _ h.reach h.early).2.1.fst

lemma dep_small : Ev (dep x ∈ Ioc 0 1) := by
  evt [h.negative] with e; unfold dep depth
  constructor
  · exact Real.exp_pos _
  · rw [Real.exp_le_one_iff]
    rw [sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos Wheel.rg.pos.le e.le

lemma dpos : Ev (0 < dep x) := h.dep_small.mono fun i => i.1
lemma dle : Ev (dep x ≤ 1) := h.dep_small.mono fun i => i.2

lemma depth_comparable :
    ordinary.Dom (dep x) (A.c.s.d t) ∧ ordinary.Dom (A.c.s.d t) (dep x) := by
  constructor <;> refine ⟨Real.exp rates.κ, ?_⟩
  all_goals
    evt [Track.depth h.toPilot t, h.time.ev one_pos] with e f
    rw [← e]
    unfold dep depth
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
      ← Real.exp_add, Real.exp_le_exp]
    rw [Real.norm_eq_abs, abs_lt] at f
    nlinarith only [Wheel.rg.pos, f.1, f.2]

lemma gain_pay {a : ℝ} (ha : 0 ≤ a) :
    ordinary.Dom (dep x ^ a) (A.c.s.d t ^ a) := by
  have d : Ev (0 < A.c.s.d t) := .all (Real.exp_pos _)
  dominance only [h.depth_comparable.1, h.dpos, d, ha]

lemma frost_iff : Frost A t ↔ ¬ K.g.Dom (1 : ℋ ℝ) (dep x) :=
  ⟨fun f g => f (g.trans h.depth_comparable.1.of_ordinary),
   fun f g => f (g.trans h.depth_comparable.2.of_ordinary)⟩

lemma short : K.g.Dom (x 0) 1 := by
  have d : K.g.Dom (x 0 - t) 1 := h.time.cv.dom.of_ordinary
  simpa using d.add (Track.duration h.toPilot h.reach)

lemma past (hr : Ev (r ∈ uIcc A.nominal.lo t)) :
    Rail.Reach A r ∧ Ev (r ≤ A.mast + 2) := by
  change Ev (r ∈ uIcc A.c.s.lo t) at hr
  exact ⟨Track.past h.toPilot h.reach hr, by evt [h.order, h.early, hr]; rw [mem_uIcc] at hr; price⟩

lemma pays_past (v : D.Valid) (hr : Ev (r ∈ uIcc A.nominal.lo t)) :
    Pays D (r + A.c.center) (t + A.c.center) := by
  by_cases e : Ev (r ≤ t)
  · exact .past v (e.mono (add_le_add_left · _))
  · change Ev (r ∈ uIcc A.c.s.lo t) at hr
    obtain ⟨u, a, f⟩ := h.reach
    have g : Fleck r t := by
      apply f.of_le
      evt [Ev.not_iff.mpr e, hr, a]
      rw [mem_uIcc] at hr
      price
    exact .near v (g.add (.refl _))

end Dive

structure Flight (D : Reed n) (A : ℋ Rail) (t : ℋ ℝ) (x : ℋ (X 4)) : Prop
    extends Dive A t x where
  eligible : D.Eligible A

namespace Flight
variable (h : Flight D A t x)

include h
lemma valid : D.Valid := Ticket.valid h.eligible

abbrev ledger : Ledger n := toll h.valid (t + A.c.center)

lemma price_in : Pays D (x 0 + A.c.center) (t + A.c.center) :=
  .near h.valid (h.time.add (.refl _))

lemma bounds : Ev (1 ≤ D.R ∧ D.R ≤ A.c.s.ℓ⁻¹) := by
  evt [(spend h.valid).one_le, h.valid.cap, h.width] with i j k
  exact ⟨i, j.2.trans k.2⟩

def cap : ℋ (X 4) :=
  let _ := h.valid
  twoCap rates (dep x) D.R A.c.s.ℓ

omit h in
lemma twocmp (d R l : ℝ) (m : d ∈ Ioc 0 1) (p : 1 ≤ R) (e : R ≤ l⁻¹)
    (i : Fin 4) :
    R ≤ twoCap rates d R l i ∧
    twoCap rates d R l i ≤ min (R / d ^ (0.5 : ℝ)) l⁻¹ := by
  have k : R ≤ min (R / d ^ (0.5 : ℝ)) l⁻¹ := by price +logs
  unfold twoCap
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [X.cons_zero]; exact ⟨le_rfl, k⟩
  rw [X.cons_succ]
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [X.cons_zero]; exact ⟨le_rfl, k⟩
  rw [X.cons_succ]
  unfold tVec
  have a := Wheel.rg.weights j
  price +logs

lemma cap_lo (i) : K.g.Dom D.R (h.cap i) := by
  refine Dom.of_le ?_
  evt [h.bounds, h.dep_small] with p m
  have : D.R ≤ h.cap i := (twocmp _ _ _ m p.1 p.2 _).1
  price

lemma cap_hi (i) : K.g.Dom (h.cap i) (D.R / dep x ^ (0.5 : ℝ)) := by
  refine Dom.of_le ?_
  evt [h.bounds, h.dep_small] with p m
  have k := twocmp _ _ _ m p.1 p.2 i
  unfold cap; price

lemma cap_nu (i) :
    K.g.Dom (h.cap i) ((D.high A s).ν (x 0)) := by
  refine Dom.of_le ?_
  evt [h.bounds, h.dep_small] with p m
  have k := twocmp _ _ _ m p.1 p.2 i
  have d : (D.high A s).d (x 0) = dep x := by simp [Meter.d, Reed.high, dep, depth]
  rw [Meter.ν, d]
  unfold cap; simp only [Reed.high]; price

lemma cap_tail (i) : K.g.Dom (h.cap i) ((D.tailCap A t) i) := by
  unfold cap Reed.tailCap twoCap
  dsimp only
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [X.cons_zero]; exact Dom.refl
  simp only [X.cons_succ]
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [X.cons_zero]; exact Dom.refl
  simp only [X.cons_succ]
  let p := 1 / 2 - αs rates j
  have hp : 0 ≤ p :=
    sub_nonneg.mpr ((Wheel.rg.weights j).2.le.trans (by norm_num))
  have pos : Ev (0 < A.c.s.d t) := .all (Real.exp_pos _)
  change K.g.Dom (min (D.R / dep x ^ p) _) (min (D.R / (A.c.s.d t) ^ p) _)
  have r := (spend h.valid).pos
  have l := (h.bounds.mono fun b => zero_lt_one.trans_le (b.1.trans b.2))
  dominance only [h.depth_comparable.2, hp, pos, h.dpos, r, l]

def meshFor {ι : Type} (c : ℋ (ι → ℝ)) (p : ∀ i, K.g.Dom D.R (c i)) :
    Mesh h.ledger ι where
  cap := c
  a := pinch 0.3
  b := pinch 0.3 * dep x ^ (1024 : ℝ)
  ge := p
  small := by dominance only [salt_pos, salt_lt]
  tiny := by dominance only [salt_pos, salt_lt, h.dpos, h.dle]

def mesh := h.meshFor h.cap h.cap_lo

lemma reserveFor {ι : Type} {c : ℋ (ι → ℝ)} {p : ∀ i, K.g.Dom D.R (c i)}
    (u : ∀ i, K.g.Dom (c i) (D.R / dep x ^ (0.5 : ℝ))) :
    (h.meshFor c p).Reserve 300 := by
  have e (k : ℕ) (hk : k ≤ 300) : K.g.Dom (pinch 0.3 * D.R ^ k) mist :=
    (spend h.valid).get _ (by omega) (a := 0.001) (b := 0.3) (by norm_num)
  refine ⟨fun w => e _, ?_⟩
  intro w hw
  simp only [meshFor]
  have d := Dom.list_prod (c' := fun _ => D.R / dep x ^ (0.5 : ℝ)) w (fun i _ => u i)
  simp only [cost_const] at d
  dominance only [d, e w.length hw, hw, h.dpos, h.dle]

lemma reserve : h.mesh.Reserve 300 := h.reserveFor h.cap_hi

lemma high (s : ℋ ℝ) : (D.high A s).Valid where
  bounds := by
    evt [h.bounds] with i
    exact ⟨i.1, i.2, gains.1, gains.2.1.le.trans (gains.2.2.trans (by norm_num)), Wheel.rg.pos⟩
  rate := Dom.const _
  order := le_top

omit h in
lemma low (s : ℋ ℝ) : (D.low A s).Valid where
  bounds := .all ⟨le_rfl, show (1 : ℝ) ≤ 1⁻¹ by norm_num, gains.1,
    gains.2.1.le.trans (gains.2.2.trans (by norm_num)), Wheel.rg.pos⟩
  rate := Dom.const _
  order := show (1 : ℕ∞) ≤ 200 by decide
end Flight

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Flying

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BoothBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# Echo sweeps and estimates over unbounded time

Symbol estimates used to control readings in plots and on evaluation.

* `Sweep`: by echo translation a point, possibly at infinite
  time, has a standard part in the region of interest.
* `SlotJoint`: for fine parameters the charts preserve sweeps
  (transforming the finite representative via the base chart).
  Chart displacement derivatives have symbol estimates; we get
  the limit Jacobian via comparison with the plot center.
* `Meter`: propagating estimates through metric and constraint
  channels.
* `Rig`: estimates for packing at the pulled-back chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open ER Veil Gauge
open Source (Config Slots)
open scoped Accelerate FastAdditive

/-! ## Sweep to a bounded region -/

namespace Focus.Booth

open Aug

variable {c : Config} {j : Job c} {v : j.Venue}
variable {n : ℋ ℤ} {x : ℋ Pt} {p : Pt}

/-- Sweeping by echo n, x goes to limit p. -/
def Sweep (j : Job c) (n : ℋ ℤ) (x : ℋ Pt) (p : Pt) : Prop :=
  Cv (j.echo n x) p

variable {r : ℝ} {P : Gauge}

namespace Sweep

lemma cv (h : Sweep j n x p) : Cv (j.echo n x) p := h

lemma time (h : Sweep j n x p) : Cv (x 0 + n * j.base.L) (p 0) :=
  (h.cv.post (continuous_apply 0).continuousAt).congr_ev (Ev.all (j.echo_time _ _))

lemma tube (h : Sweep j n x p) (hx : Ev (x ∈ Cyl.tube r)) : p ∈ Cyl.tube r :=
  h.cv.mem_closed (Cyl.tube_closed _) (hx.mono fun hx => (echo_tube _).mpr hx)

lemma periodic_cv {F : Type} [TopologicalSpace F] (h : Sweep j n x p)
    {f : Pt → F} (hr : ContinuousAt f p) (hf : Cyl.Periodic f j.base.L) :
    Cv (f x) (f p) :=
  (h.cv.post hr).congr_ev (Ev.all (hf.int_mul n x))

lemma periodic {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Sweep j n x p)
    {f : Pt → F} (hr : CAt ⊤ f p) (hf : Cyl.Periodic f j.base.L) :
    P.Sym ⊤ f x (fun _ => 1) 1 :=
  ((CvJet.fixed hr h.cv).of_slip (Ev.all hf)).sym.of_ordinary

lemma interior (h : Sweep j n x p) {s : Set Pt}
    (hs : ∀ m y, j.echo m y ∈ s ↔ y ∈ s) (hp : p ∈ interior s) : Ev (x ∈ interior s) := by
  evt [h.cv.ev (isOpen_interior.mem_nhds hp)] with hh
  exact mem_interior_iff_mem_nhds.mpr
    (((j.echo_reg n x).continuousAt.eventually (mem_interior_iff_mem_nhds.mp hh)).mono
      fun _ => (hs n _).mp)

end Sweep

namespace Base
variable [c.Ready] (hj : Base j)
include hj

lemma sweep (hx : Ev (x ∈ Cyl.tube 1)) : ∃ n p, Sweep j n x p := by
  obtain ⟨n, -, p, -, h⟩ := (Cyl.PeriodCompact.tube hj.valid.pos 1).slip_cv hx
  exact ⟨n, p, h⟩

lemma sweep_time (u : ℋ ℝ) : ∃ (n : ℋ ℤ) (t : ℝ), Cv (u + n * j.base.L) t :=
  Cyl.slip_time_cv hj.valid.pos u

lemma sweep_patch (hx : Ev (x ∈ patch j)) : ∃ n, ∃ p ∈ patch j, Sweep j n x p := by
  have : Ev (∃ n : ℤ, j.echo n x ∈ pad j) := by
    evt [hx]
    obtain ⟨n, y, hy, e⟩ := hx
    exact ⟨-n, by rwa [e, j.echo_neg_echo]⟩
  obtain ⟨n, hn⟩ := Ev.exists_iff.mp this
  obtain ⟨p, hp, h⟩ := exists_cv_mem hj.pad_compact hn
  exact ⟨n, p, ⟨0, p, hp, (j.echo_zero p).symm⟩, h⟩

lemma sweep_wedge (hx : Ev (x ∈ j.base.D)) : ∃ n, ∃ p ∈ j.base.D, Sweep j n x p := by
  obtain ⟨n, p, h⟩ := hj.sweep (hx.mono fun hx => hj.valid.small hx)
  exact ⟨n, p, h.cv.mem_closed hj.valid.closed (hx.mono fun hx =>
    (j.D.wedge_echo x (hj.deck.nest.echo.int_mul n)).mpr hx), h⟩

omit [c.Ready] in section

lemma exterior (h : Sweep j n x p) (hp : p ∈ interior v.exterior) :
    Ev (x ∈ interior v.exterior) :=
  h.interior (fun m _ => v.echo_exterior hj.deck m) hp

lemma sound : j.D.Sound := hj.deck.sound

lemma rho_pos (hp : p ∈ j.D.punct) : 0 < j.ρ p :=
  (j.ρ_mem hj.sound hp).1

lemma rho_le (p : Pt) : j.ρ p ≤ 1 := (j.ρ_bound hj.sound p).2

lemma cost_spec (hp : p ∈ j.D.punct) (i : Fin 4) :
    1 ≤ j.cost p i ∧ j.cost p i ≤ (j.ρ p)⁻¹ :=
  j.cost_mem hj.sound hp i

lemma rho_unit (x : ℋ Pt) : P.Dom (j.ρ x) 1 :=
  Dom.of_le (Ev.all fun [_] => by
    rw [Real.norm_of_nonneg (j.ρ_bound hj.sound x).1, abs_one]
    exact hj.rho_le x)

lemma unit_cost (hx : Ev (x ∈ j.D.punct)) (i : Fin 4) :
    P.Dom (1 : ℋ ℝ) (j.cost x i) := by
  apply Dom.of_le
  evt [hx]
  rw [norm_one]
  exact (hj.cost_spec hx i).1.trans (le_abs_self _)

lemma cost_cap (hx : Ev (x ∈ j.D.punct)) (i : Fin 4) :
    P.Dom (j.cost x i) (j.ρ x)⁻¹ := by
  apply Dom.of_le
  evt [hx]
  obtain ⟨lo, hi⟩ := hj.cost_spec hx i
  rw [Real.norm_of_nonneg (zero_le_one.trans lo)]
  exact hi.trans (le_abs_self _)

lemma rho_finite (h : Sweep j n x p) (hp : p ∈ j.D.punct) (a : ℝ) :
    P.Dom (j.ρ x ^ a) 1 :=
  (j.ρ_local hj.sound hp h.cv a).congr
    (Ev.all (congrArg (· ^ a) (j.echo_ρ n x)))

lemma cost_finite (h : Sweep j n x p) (hp : p ∈ j.D.punct) (i) :
    P.Dom (j.cost x i) 1 := by
  simp only [j.cost_rpow]
  exact hj.rho_finite h hp _

end
end Base
end Focus.Booth

/-! ## Symbol tools for joint fields -/

namespace Gauge

variable {E F R I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E I] [Axes F J]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  {P : Gauge} {x : ℋ E} {y : ℋ F} {b : ℋ ℝ}

omit [Axes F J] in
lemma Sym.eval_unit {f : ℋ (E → F →L[ℝ] R)} {g : ℋ (E → F)}
    {k : ℕ∞} {m : Mask I} {c : ℋ (I → ℝ)}
    (hf : P.Sym k f x c 1 m) (hg : P.Sym k g x c b m) :
    P.Sym k (fun y => f y (g y)) x c b m := by
  simpa using hf.eval hg

section Bin
variable {g : ℋ (E × F → R)} {c : ℋ (I ⊕ J → ℝ)}

lemma Drift.binPdL (h : P.Drift ⊤ g (x, y) c b) (i : I) :
    P.Sym ⊤ (fun z => StableAttractors.pd i (fun s => g (s, z.2)) z.1) (x, y) c (b * c (.inl i)) := by
  refine (h.pd (.inl i) le_top).congr ?_
  evt [h.uc.ev_one le_top] with hg
  exact hg.ev_nat.mono fun _ hz => (pd_inl i hz.diff1).symm

lemma Drift.binPdR (h : P.Drift ⊤ g (x, y) c b) (i : J) :
    P.Sym ⊤ (fun z => StableAttractors.pd i (fun t => g (z.1, t)) z.2) (x, y) c (b * c (.inr i)) := by
  refine (h.pd (.inr i) le_top).congr ?_
  evt [h.uc.ev_one le_top] with hg
  exact hg.ev_nat.mono fun _ hz => (pd_inr i hz.diff1).symm

end Bin

section
variable {p : ℋ Pt} {g : ℋ (E × Pt → R)} {c : ℋ (I ⊕ Fin 4 → ℝ)} {m : ℋ ℝ}

lemma Drift.binGrad (h : P.Drift ⊤ g (x, p) c b) (hm : ∀ i, P.Dom (c (.inr i)) m) :
    P.Sym ⊤ (fun z => grad4 (fun y => g (z.1, y)) z.2) (x, p) c (b*m) :=
  .pi fun i => (h.binPdR i).mono ((hm i).mul_left _)

lemma Drift.binHes (h : P.Drift ⊤ g (x, p) c b) (hm : ∀ i, P.Dom (c (.inr i)) m) :
    P.Sym ⊤ (fun z => hes4 (fun y => g (z.1, y)) z.2) (x, p) c (b*m*m) :=
  .pi fun i => .pi fun j => ((h.binPdR j).drift.binPdR i).mono (((hm j).mul_left _).mul_real (hm i))

lemma Drift.binJac {f : ℋ (E × Pt → Pt)} (h : P.Drift ⊤ f (x, p) c b)
    (hm : ∀ i, P.Dom (c (.inr i)) m) :
    P.Sym ⊤ (fun z => jac (fun y => f (z.1, y)) z.2) (x, p) c (b*m) :=
  .pi fun i => .pi fun j => ((h.binGrad hm).apply j).apply i

lemma Drift.binGrad_unit (h : P.Drift ⊤ g (x, p) (fun _ => 1) b) :
    P.Sym ⊤ (fun z => grad4 (fun y => g (z.1, y)) z.2) (x, p) (fun _ => 1) b := by
  simpa using h.binGrad (m := 1) (fun _ => Dom.refl)

end

end Gauge

namespace Focus.Booth
open scoped Est

/-! ## Fine parameter fields -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x : ℋ E} {y : ℋ F} {P : Gauge}

/-- Parameters small for gauge (power small for k). -/
def Fine (P : Gauge) (x : ℋ E) : Prop := ¬ P.Dom (1 : ℋ ℝ) ‖x‖

namespace Fine
open scoped Dominance

lemma cv (h : Fine P x) : Cv x 0 := cv_zero_iff.mpr fun t => h t.of_ordinary
lemma dom (h : Fine P x) : P.Dom x 1 := h.cv.dom.of_ordinary
lemma unit (h : Fine P x) : Ev (‖x‖ ≤ 1) :=
  h.cv.ev (continuous_norm.continuousAt.eventually (ge_mem_nhds (by simp)))

lemma mono (h : Fine P x) (hy : P.Dom y ‖x‖) : Fine P y :=
  fun g => h (g.trans hy.norm)

lemma zero : Fine P (0 : ℋ E) := by
  intro h
  exact Ev.not_iff.mp (h.ne_of_ne (Ev.all one_ne_zero)) (Ev.all norm_zero)

variable {K : Scale}

lemma of_lo (h : ¬ K.Lo 0 x) : Fine K.g x := by
  intro g
  apply h
  dominance only [g]

lemma a_fine : Fine K.g (a K.val) := by
  apply of_lo
  unfold a
  dominance

lemma of_a (h : Ev (‖x‖ ≤ a K.val)) : Fine K.g x :=
  a_fine.mono (Dom.self_norm.mono_left (h.mono fun h => h.trans (le_abs_self _)))

lemma prod (hx : Fine P x) (hy : Fine P y) : Fine P (x, y) := by
  rcases Dom.total (G := P) ‖x‖ ‖y‖ with h | h
  · exact hy.mono (.prodMk (Dom.self_norm.trans h) .self_norm)
  · exact hx.mono (.prodMk .self_norm (Dom.self_norm.trans h))

variable [NormedSpace ℝ E]

lemma seg (hx : Fine P x) {z : ℋ E} (hz : Ev (z ∈ segment ℝ 0 x)) : Fine P z :=
  hx.mono (Dom.self_norm.mono_left (hz.mono fun hz => by simpa using norm_sub_le_of_mem_segment hz))

lemma shift [NormedSpace ℝ F] {I : Type} [Axes E I] [Fintype I]
    (hx : Fine P x) {f : ℋ (E → F)}
    (h : ∀ (z : ℋ E), Fine P z → P.Drift ⊤ f z (fun _ => 1) 1) :
    Fine P (f x - f 0) := by
  apply hx.mono
  have : P.Dom (f x - f 0) (1 * ‖x - 0‖) := dom_segment fun z hz => by
    have hh := h z (hx.seg hz)
    exact ⟨hh.uc.diff le_top, fun i => by simpa using (hh.pd (l := ⊤) i le_top).val⟩
  simpa using this

lemma shift_cv [NormedSpace ℝ F] {I : Type} [Axes E I] [Fintype I]
    (hx : Fine P x) {f : ℋ (E → F)}
    (h : ∀ (z : ℋ E), Fine P z → P.Drift ⊤ f z (fun _ => 1) 1)
    {a : F} (h0 : Cv (f 0) a) : Cv (f x) a := by
  simpa using ((hx.shift h).cv.add h0 : Cv ((f x - f 0) + f 0) (0+a))

end Fine

end

/-! ## Chart sweep -/

open scoped EstAuto SymbolEst.Linear

section

variable {c : Config} [c.Ready] {j : Job c}

/-- Plotted slots centered with symbol bounds at fine parameters. -/
structure SlotJoint (j : Job c) (P : Gauge) (z : ℋ (Plane → SlotPath c)) : Prop where
  base : Base j
  center : Ev (z 0 = j.base.slots)
  sym {e : ℋ Plane} (_ : Fine P e) (t : ℋ ℝ) :
    P.Sym ⊤ (Function.uncurry z) (e, t) (fun _ => 1) 1

variable {P : Gauge} {e : ℋ Plane} {z : ℋ (Plane → SlotPath c)}
variable {n : ℋ ℤ} {x : ℋ Pt} {p : Pt} {t : ℋ ℝ} {u : ℝ}

namespace Base
variable (hj : Base j)
include hj

lemma path_cat (b : Bool) (p : Pt) :
    CAt ⊤ (path b j.base.slots) p :=
  Booth.path_cat b (hj.slots _ trivial) (hj.charts.pose_valid _)

lemma path_det (b : Bool) (p : Pt) :
    (jac (path b j.base.slots) p).det ≠ 0 :=
  Booth.path_det b ((hj.slots _ trivial).of_le (by simp)) (hj.charts.pose_valid _)

lemma psi_grad (p : Pt) {f : Pt → ℝ}
    (hf : CAt ⊤ f (j.base.psi p)) (hne : grad4 f (j.base.psi p) ≠ 0) :
    grad4 (f ∘ j.base.psi) p ≠ 0 := by
  rw [pull_cov_grad ((hj.charts.psi_reg p).diff le_top) (hf.diff le_top), pullCov]
  have hd : (jac j.base.psi p).tp.det ≠ 0 := by
    rw [Mat.det_tp]
    exact hj.path_det false p
  exact fun e => hne (Mat.mv_injective hd (e.trans (Mat.mv_zero _).symm))

lemma slot_echo (n : ℤ) (t : ℝ) :
    j.base.slots (t + n * j.base.L) = j.base.slots t :=
  hj.solves.periodic.slots.int_mul n t

lemma path_echo (b : Bool) (n : ℤ) (p : Pt) :
    j.echo n (path b j.base.slots p) = path b j.base.slots (j.echo n p) := by
  rw [path, path, j.echo_time, show j.root.L = j.base.L from rfl, hj.slot_echo, move_echo]

lemma path_sweep (b : Bool) (h : Sweep j n x p) :
    Sweep j n (path b j.base.slots x) (path b j.base.slots p) :=
  (h.cv.post (hj.path_cat b p).continuousAt).congr_ev (Ev.all (hj.path_echo b n _).symm)

lemma jac_cv (b : Bool) (h : Sweep j n x p) :
    Cv (jac (path b j.base.slots) x) (jac (path b j.base.slots) p) :=
  (h.cv.post (jac_reg (k := ⊤) (hj.path_cat b p)).continuousAt).congr_ev
    (Ev.all (Sample.jac_echo (hj.path_echo b n) _).symm)

lemma constant : SlotJoint j P (fun _ => j.base.slots) := by
  refine ⟨hj, Ev.all rfl, fun {e} _ t => ?_⟩
  obtain ⟨_, h⟩ := Cyl.time_jet_limit hj.valid.pos (Ev.all hj.solves.periodic.slots)
    (fun _ u => CvJet.fixed (hj.slots u trivial)) t
  exact h.sym.of_ordinary.comp (f := Prod.snd) (by est)

end Base

namespace SlotJoint
variable (hz : SlotJoint j P z)
include hz

lemma slot_cv (he : Fine P e) (ht : Cv (t + n * j.base.L) u) :
    Cv (z e t) (j.base.slots u) := by
  refine he.shift_cv (f := fun d => z d t) (fun _ hd => (hz.sym hd t).curryL.drift) ?_
  refine (ht.post (hz.base.slots u trivial).continuousAt).congr_ev ?_
  evt [hz.center] with h
  rw [hz.base.slot_echo n, h]

lemma valid (he : Fine P e) :
    Ev (∀ t, (z e t).pose.Valid) := by
  apply Ev.forall_iff.mpr
  intro t
  obtain ⟨n, u, ht⟩ := hz.base.sweep_time t
  exact (hz.slot_cv he ht).ev (valid_near (hz.base.charts.pose_valid _))

lemma path_sweep (b : Bool) (he : Fine P e) (h : Sweep j n x p) :
    Sweep j n (path b (z e) x) (path b j.base.slots p) :=
  (Cv.post ((hz.slot_cv he h.time).prodMk_nhds h.cv)
    (move_cat b (hz.base.charts.pose_valid _) p).continuousAt).congr_ev
      (Ev.all (move_echo b _ x n))

lemma drift (b : Bool) (he : Fine P e) (h : Sweep j n x p) :
    P.Drift ⊤ (fun v => path b (z v.1) v.2) (e, x) (fun _ => 1) 1 := by
  have hin : P.Sym ⊤ (fun v => (z v.1 (v.2 0), j.echo n v.2)) (e, x) (fun _ => 1) 1 := by
    apply Sym.prodMk
    · refine (hz.sym he (x 0)).comp (x := (e, x)) (f := fun v : Plane × Pt => (v.1, v.2 0)) (by est)
    · refine Drift.sym ?_ h.cv.dom.of_ordinary
      unfold Job.echo
      est
  have hmove := hin.drift.post_smooth_cv ((hz.slot_cv he h.time).prodMk_nhds h.cv)
    (move_cat b (hz.base.charts.pose_valid _) p)
  -- To echo back just adds a constant.
  refine (hmove.drift.sub (.const (X.cons (n * j.root.L) 0))).congr ?_
  exact Ev.all (Eventually.of_forall fun v =>
    eq_sub_of_add_eq (move_echo b _ v.2 n).symm)

lemma jac_sym (b : Bool) (he : Fine P e) (h : Sweep j n x p) :
    P.Sym ⊤ (fun v => jac (path b (z v.1)) v.2) (e, x) (fun _ => 1) 1 := by
  simpa using (hz.drift b he h).binJac (m := 1) (fun _ => Dom.refl)

lemma jac_cv (b : Bool) (he : Fine P e) (h : Sweep j n x p) :
    Cv (jac (path b (z e)) x) (jac (path b j.base.slots) p) := by
  refine he.shift_cv (f := fun d => jac (path b (z d)) x)
    (fun _ hd => (hz.jac_sym b hd h).curryL.drift) ?_
  refine (hz.base.jac_cv b h).congr_ev ?_
  evt [hz.center] with h0
  rw [h0]

end SlotJoint
end

/-! ## Channel and packing estimates -/

variable {c : Config} {j : Job c} {P : Gauge} {K : Scale}
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
variable {e : ℋ E} {x : ℋ Pt} {κ b : ℋ ℝ}

def Nondegenerate (g : ℋ T2) : Prop :=
  ∃ v, Cv g v ∧ Mat.det (unpack v) ≠ 0

lemma sym_con {g : ℋ (E → T2)} {v : ℋ (E → CP)} {d : ℋ (I → ℝ)}
    (hg : P.Sym ⊤ g e d 1) (hd : Nondegenerate (g e))
    (hv : P.Sym ⊤ v e d b) :
    P.Sym ⊤ (fun x => conL (g x) (v x)) e d b := by
  obtain ⟨_, hc, hd'⟩ := hd
  exact (hg.drift.post_smooth_cv hc (conL_cat hd')).eval_unit hv

variable [Fintype I]

lemma Reads.sym {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : (Pt → ι → ℝ) → Pt → F} (hl : Reads j L) {f : ℋ (E → Pt → ι → ℝ)}
    (hk : K.g.Dom (1 : ℋ ℝ) κ)
    (hf : ∀ y : ℋ Pt, Ev (y ∈ patch j) →
      K.g.Sym ⊤ (fun v => f v.1 v.2) (e, y) (fun _ => κ) b) :
    K.g.Sym ⊤ (fun v => L (f v.1) v.2) (e, x) (fun _ => κ) b := by
  refine ((hl.reader K).param (pc := fun _ => κ) ?_).cost ?_
  · intro y hy
    exact ⟨fun _ => κ, (hf y (hy.mono fun h => h.1)).cost
      (fun i => by cases i <;> exact Dom.refl)⟩
  · exact Sum.rec (fun _ => Dom.refl) (fun _ => hk)

/-- Lab metric input estimates at sensors. Here κ is a derivative
cost (e.g., unit for plots vs frequency for evaluation), and e
the parameter (e.g., dials or variation). -/
structure Meter (j : Job c) (K : Scale) (κ : ℋ ℝ) (e : ℋ E) (g : ℋ (E → TenF)) : Prop where
  base : Base j
  cost : K.g.Dom (1 : ℋ ℝ) κ
  sym (x : ℋ Pt) (_ : Ev (x ∈ patch j)) :
    K.g.Sym ⊤ (fun v => g v.1 v.2) (e, x) (fun _ => κ) 1
  good (x : ℋ Pt) (_ : Ev (x ∈ patch j)) : Nondegenerate (g e x)

variable [c.Ready]

lemma Base.patch_tube (hj : Base j) (hx : Ev (x ∈ patch j)) : Ev (x ∈ Cyl.tube 1) :=
  hx.mono fun hx => (tube_germ (hj.patch_small hx) (by norm_num)).self_of_nhds

namespace Meter
variable {g : ℋ (E → TenF)} (h : Meter j K κ e g)
include h

omit [Fintype I] in
lemma fixed_sym (hx : Ev (x ∈ Cyl.tube 1)) :
    K.g.Sym ⊤ (fun v => fixed j v.2) (e, x) (fun _ => κ) 1 := by
  obtain ⟨_, p, hs⟩ := h.base.sweep hx
  refine ((hs.periodic (h.base.fixed_smooth p (hs.tube hx)) h.base.fixed_periodic).comp
    (f := Prod.snd) (c := fun _ => 1) (by est)).cost (fun _ => h.cost)

lemma gauge_sym (hx : Ev (x ∈ Cyl.tube 1)) :
    K.g.Sym ⊤ (fun v => gauge j (g v.1) v.2) (e, x) (fun _ => κ) 1 :=
  (h.fixed_sym hx).fst.add (h.base.ia.sym h.cost h.sym)

lemma C_sym (hx : Ev (x ∈ patch j)) :
    K.g.Sym ⊤ (fun v => j.base.law.C (g v.1) v.2) (e, x) (fun _ => κ) κ := by
  have hg := h.sym x hx
  simp only [law_C]
  refine sym_con hg (h.good x hx) (.prodMk ?_ ((h.gauge_sym (h.base.patch_tube hx)).mono h.cost))
  simpa using hg.drift.binGrad (m := κ) (fun _ => Dom.refl)

lemma feedback_sym {s : ℋ (E → VecF)}
    (hs : ∀ y : ℋ Pt, Ev (y ∈ patch j) →
      K.g.Sym ⊤ (fun v => s v.1 v.2) (e, y) (fun _ => κ) κ)
    (hx : Ev (x ∈ Cyl.tube 1)) :
    K.g.Sym ⊤ (fun v => feedback j (g v.1) (s v.1) v.2) (e, x) (fun _ => κ) κ :=
  .prodMk ((h.gauge_sym hx).mono h.cost) (.prodMk ((h.fixed_sym hx).snd.fst.mono h.cost)
    (.sub (((h.fixed_sym hx).snd.snd.add (h.base.cap.sym h.cost h.sym)).mono h.cost)
      (h.base.ic.sym h.cost hs)))

lemma freeze_sym (hx : Ev (x ∈ Cyl.tube 1)) :
    K.g.Sym ⊤ (fun v => lab (j.base.law.freeze (g v.1)) v.2) (e, x) (fun _ => κ) κ := by
  simp only [lab_freeze]
  exact h.feedback_sym (s := fun d => j.base.law.C (g d)) (fun _ => h.C_sym) hx

end Meter

/-- Controlled chart for port pullback. -/
structure Rig (P : Gauge) (e : ℋ E) (x : ℋ Pt) (φ : ℋ (E → VecF)) : Prop where
  drift : P.Drift ⊤ (fun v => φ v.1 v.2) (e, x) (fun _ => 1) 1
  cv : ∃ A, Cv (jac (φ e) x) A ∧ A.det ≠ 0

lemma SlotJoint.rig {z : ℋ (Plane → SlotPath c)} (hz : SlotJoint j P z)
    (s : Bool) {e : ℋ Plane} (he : Fine P e) {n : ℋ ℤ} {p : Pt} (h : Sweep j n x p) :
    Rig P e x (fun d => path s (z d)) :=
  ⟨hz.drift s he h, _, hz.jac_cv s he h, hz.base.path_det s p⟩

namespace Rig
variable {φ : ℋ (E → VecF)} (h : Rig P e x φ)

lemma reparam {F J : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F J] [Fintype J]
    {σ : ℋ (F → E)} {d : ℋ F} (h : Rig P (σ d) x φ)
    (hs : P.Sym ⊤ σ d (fun _ => 1) 1) :
    Rig P d x (fun y => φ (σ y)) := by
  refine ⟨h.drift.comp (x := (d, x)) (f := fun v : F × Pt => (σ v.1, v.2)) ?_, h.cv⟩
  est [hs]

include h

omit [Fintype I] in section

lemma jac_sym :
    P.Sym ⊤ (fun v => jac (φ v.1) v.2) (e, x) (fun _ => 1) 1 := by
  simpa using h.drift.binJac (m := 1) (fun _ => Dom.refl)

lemma carry_sym :
    P.Sym ⊤ (fun v => carry (jac (φ v.1) v.2)) (e, x) (fun _ => 1) 1 := by
  obtain ⟨_, ha, hb⟩ := h.cv
  exact h.jac_sym.drift.post_smooth_cv ha (carry_cat hb)

lemma tensor_sym :
    P.Sym ⊤ (fun v => carryTensor (jac (φ v.1) v.2)) (e, x) (fun _ => 1) 1 := by
  obtain ⟨_, ha, -⟩ := h.cv
  exact h.jac_sym.drift.post_smooth_cv ha (carryTensor_cat _)

end

lemma comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (E × Pt → F)} (hf : P.Sym ⊤ f (e, φ e x) (fun _ => 1) b) :
    P.Sym ⊤ (fun v => f (v.1, φ v.1 v.2)) (e, x) (fun _ => 1) b := by
  refine hf.comp (x := (e, x)) (f := fun v => (v.1, φ v.1 v.2)) ?_
  est [h.drift]

lemma pull_sym {g : ℋ (E → TenF)}
    (hg : P.Sym ⊤ (fun v => g v.1 v.2) (e, φ e x) (fun _ => 1) b) :
    P.Sym ⊤ (fun v => pullTen (φ v.1) (g v.1) v.2) (e, x) (fun _ => 1) b := by
  simp only [carryTensor_eq]
  exact h.tensor_sym.eval_unit (h.comp hg)

variable {u v : ℋ (E → Pt → Lab)} {r : ℋ (E → Pt → Stack)}

lemma aligned_sym
    (hu : P.Sym ⊤ (fun z => u z.1 z.2) (e, φ e x) (fun _ => 1) 1)
    (hr : P.Sym ⊤ (fun z => r z.1 z.2) (e, φ e x) (fun _ => 1) 1) :
    P.Sym ⊤ (fun z => aligned (φ z.1) (fun y => mixTarget (u z.1 y) (r z.1 y)) z.2)
      (e, x) (fun _ => 1) 1 := by
  unfold aligned
  refine h.carry_sym.eval_unit ?_
  apply Sym.prodMk
  · simpa using h.drift.binHes (m := 1) (fun _ => Dom.refl)
  · exact h.comp (f := fun z => mixTarget (u z.1 z.2) (r z.1 z.2))
      (hr.fst.prodMk (hu.sub hr.snd))

omit h [Fintype I] in
private lemma tx {w : ℋ (E → Pt → Stack)}
    (hw : P.Sym ⊤ (fun z => w z.1 z.2) (e, x) (fun _ => 1) b) :
    P.Sym ⊤ (fun z => transmit (w z.1) z.2) (e, x) (fun _ => 1) b := by
  unfold transmit
  exact (hw.prodMk hw.snd.fst.drift.binGrad_unit).clm encode

lemma send_sym
    (hu : P.Sym ⊤ (fun z => u z.1 z.2) (e, φ e x) (fun _ => 1) 1)
    (hr : P.Sym ⊤ (fun z => r z.1 z.2) (e, φ e x) (fun _ => 1) 1) :
    P.Sym ⊤ (fun z => send (φ z.1) (u z.1) (r z.1) z.2) (e, x) (fun _ => 1) 1 := by
  unfold send
  exact tx (w := fun d => aligned (φ d) (fun y => mixTarget (u d y) (r d y)))
    (h.aligned_sym hu hr)

omit h [Fintype I] in
private lemma tx_sub {w w' : ℋ (E → Pt → Stack)}
    (hw : P.Sym ⊤ (fun z => w z.1 z.2) (e, x) (fun _ => 1) 1)
    (hd : P.Sym ⊤ (fun z => w' z.1 z.2 - w z.1 z.2) (e, x) (fun _ => 1) b) :
    P.Sym ⊤ (fun z => transmit (w' z.1) z.2 - transmit (w z.1) z.2)
      (e, x) (fun _ => 1) b := by
  refine (tx (w := fun d y => w' d y - w d y) hd).congr ?_
  evt [hw.snd.fst.uc.ev_one le_top, hd.snd.fst.uc.ev_one le_top] with hw hd
  filter_upwards [hw.ev_nat, hd.ev_nat] with z hw hd
  rw [transmit, transmit, transmit, ← map_sub]
  refine congrArg _ (Prod.ext rfl ?_)
  let a := fun y => (w z.1 y).2.1
  let b := fun y => (w' z.1 y).2.1
  change grad4 b _ - grad4 a _ = grad4 (b - a) _
  rw [sub_eq_iff_eq_add, ← grad4_add (f := b-a) (g := a) (CAt.right hd) (CAt.right hw),
    sub_add_cancel]

lemma send_diff
    (hu : P.Sym ⊤ (fun z => u z.1 z.2) (e, φ e x) (fun _ => 1) 1)
    (hr : P.Sym ⊤ (fun z => r z.1 z.2) (e, φ e x) (fun _ => 1) 1)
    (hd : P.Sym ⊤ (fun z => v z.1 z.2 - u z.1 z.2) (e, φ e x) (fun _ => 1) b) :
    P.Sym ⊤ (fun z => send (φ z.1) (v z.1) (r z.1) z.2 - send (φ z.1) (u z.1) (r z.1) z.2)
      (e, x) (fun _ => 1) b := by
  unfold send
  refine tx_sub (w := fun d => aligned (φ d) (fun y => mixTarget (u d y) (r d y)))
    (w' := fun d => aligned (φ d) (fun y => mixTarget (v d y) (r d y)))
    (h.aligned_sym hu hr) ?_
  unfold aligned
  simp only [← map_sub, mixTarget, Prod.mk_sub_mk, sub_self, sub_sub_sub_cancel_right]
  exact h.carry_sym.eval_unit (.prodMk .zero (.prodMk .zero (h.comp hd)))

end Rig
end Focus.Booth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

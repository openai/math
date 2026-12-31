module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.Secant
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.Compactness
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.CtrlLow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.System
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Local.Restore
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.FeedLow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Regular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateProofs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Secant uniqueness in the exterior solver

Let the secant defect measure the discrepancy of the two slopes in
the limit. This file shows that the defect vanishes if it vanishes
initially, finishing the solver theorem.

* We already have compactness of all secants and their derivatives
  through the corner.
* View the threading driver as external. Then a symmetric system
  implies linearized uniqueness: in particular if the driver has
  zero defect (up to some time) then so do the fields. Here we use the
  closed safety certificate to retain strict spacelikeness and outflow
  in the limit.
* The actual driver is prescribed by a smooth law with delay. Thus
  vanishing defect propagates from one period to the next. At the
  beginning of each period we pass the zero defect through the
  (spatially nonlocal) measurement operations by continuity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Kerr.Outer
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.CEFE SmoothBranching.Ultra _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open scoped SmoothBranching.FastCLM

open Quad Outer.System

variable {θ : Quad} {z : V 4}

lemma mild (hz : z ∈ full) : x z < 2 :=
  hz.2.2.trans_lt (by norm_num)

/-! ## Slabs -/

def slab (T : ℝ) := {z ∈ full | z 0 ≤ T}

variable {T : ℝ}

lemma hud_slab (ht : 0 < T) : UniqueDiffOn ℝ (slab T) := by
  intro z hz
  obtain ⟨a, fit, ha⟩ := Local.exists_fits wall_ok zero_lt_one (z := z)
    ⟨hz.1.1, hz.2⟩ hz.1.2
  exact (fit.good.unique ht _ ha).mono (fun _ h => ⟨dom_full fit h, h.1.2⟩)

lemma hud : UniqueDiffOn ℝ full := by
  intro z hz
  obtain ⟨T, ht⟩ := exists_gt (z 0)
  exact (hud_slab (hz.1.trans_lt ht) _ ⟨hz, ht.le⟩).mono (fun _ h => h.1)

lemma depends {F : V 4 → Mat 4 4} {b} (hb : 0 < b)
    (hs : ∀ z ∈ full, Local.Safe 0.50001 b z (F z)) :
    PDE.Depends (fun z => pull (eta 4) (F z)) (slab T) base := by
  intro z hz
  obtain ⟨a, fit, ha⟩ := Local.exists_fits wall_ok hb (z := z)
    ⟨hz.1.1, hz.2⟩ hz.1.2
  refine ⟨_, a.isCompact_dom, ha, fun _ h => ⟨dom_full fit h, h.1.2⟩, 0, fun q h => ?_⟩
  have hf := dom_full fit h
  exact h.1.1.lt_or_eq.imp (fun lt => .inl ⟨lt, fit.step h (hs _ hf) lt⟩)
    (fun e => ⟨e.symm, hf.2⟩)

/-! ## Compactness and safety -/

open Far.Backend (Conn legsOf)
open Local.Problem (recover recover_cd recover_eq)

def background (y : V 4 × V 4) : Conn := (Model.raw y.2 y.1).A

lemma fiber {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Hy (Four → E)} (h : θ.Smooth g)
    {R : V 4 × E → F} (hd : ContDiffAt ℝ ∞ R (z, limit g)) :
    θ.Smooth (fun a => R (z, g a)) :=
  h.post ((hd.comp (limit g) (contDiffAt_const.prodMk contDiffAt_id)).of_le (by decide))

lemma cd_rec (hz : z ∈ full) (d) : ContDiffAt ℝ ∞ (recover Model.I) (z, d) :=
  recover_cd _ ⟨Model.contDiffAt_I (mild hz), hz.2.1.ne'⟩

namespace Family

variable [Gauge.Ctrl] (r : Family θ)

def raw : Hy (Four → V 4 → Raw) := fun a => (r.h a).u
def conn : Hy (Four → V 4 → Conn) := fun a z => (r.raw a z).A
def state : Hy (Four → V 4 → State) := fun a => encode ∘ r.raw a
def k : Hy (Four → V 4 → TAlg) := fun a z => driver z (r.conn a z)
def q : Hy (Four → V 4 → V 4) := fun a z => (r.h a).p (z 0)

lemma cd_background (hz : z ∈ full) :
    ContDiffAt ℝ ∞ background (z, limit (fun a => r.q a z)) := by
  have hl := (r.param.loose hz).near (false, false)
  have small : ‖limit (fun a => r.q a z)‖ ≤ 1/1000 :=
    le_of_tendsto hl.tendsto.norm ((r.good _).mono fun h => (h.cert hz).1)
  have band : x z ∈ Model.band :=
    ⟨lt_trans (by norm_num) hz.2.1, hz.2.2.trans_lt (by norm_num)⟩
  exact ((Model.contDiffAt_raw_joint (small.trans_lt (by norm_num)) band).comp
    (z, _) (contDiffAt_snd.prodMk contDiffAt_fst)).snd.fst

lemma compact_conn : θ.CompactOn full 2 r.conn := by
  have c := r.param.fiber (fun _ hz => r.cd_background hz)
  have h := (r.errors.prodMk c).post (S := fun w => w.1 + w.2)
    (fun _ _ => contDiffAt_fst.add contDiffAt_snd)
  apply h.congr
  intro a
  exact (r.good a).mono fun h z hz =>
    ⟨sub_add_cancel .., (h.valid.cd hz).snd.fst.of_le (by decide)⟩

lemma compact_k : θ.CompactOn full 1 r.k :=
  (r.compact_conn.of_le (by decide)).fiber (fun _ hz => cd_driver (mild hz) _)

lemma restore (a) : Ev (∀ z ∈ full,
    recover Model.I (z, r.conn a z, fderiv ℝ (r.conn a) z) = r.raw a z ∧
      ContDiffAt ℝ (1:ℕ) (r.raw a) z) :=
  (r.good a).mono fun h z hz =>
    ⟨recover_eq (h.valid.vac hz).eqn (h.valid.I hz) hz.2.1.ne',
      (h.valid.cd hz).of_le (by decide)⟩

lemma compact_raw : θ.CompactOn full 1 r.raw := by
  have d := r.compact_conn.fderiv_right (j := 1) hud le_rfl
  exact (((r.compact_conn.of_le (by decide)).prodMk d).fiber (fun _ hz =>
    cd_rec hz _)).congr r.restore

lemma calm_raw (h : θ.Calm full r.conn) : θ.Calm full r.raw := fun z hz =>
  (fiber ((h z hz).prod (r.compact_conn.deriv_calm hud (by decide) h z hz))
    (cd_rec hz _)).congr fun a => (r.restore a).mono fun h => (h z hz).1

lemma safe {u : Conn} (hz : z ∈ full)
    (hu : Near (𝓝 u) (r.conn (false, false) z)) :
    Local.Safe 0.50001 r.c.d z (legsOf u) :=
  r.c.safe hz (r.c.closed.mem_of_tendsto ((Near.const z).prodMk hu)
    ((r.good _).mono fun h => (h.cert hz).2))

lemma cd_encode (hz : z ∈ full) :
    ContDiffAt ℝ ∞ encode (limit (fun a => r.raw a z)) :=
  System.cd_encode (r.safe hz (((r.compact_raw.loose hz).near _).map_nhds continuousAt_snd.fst)).thread.det

lemma compact_state : θ.CompactOn full 1 r.state :=
  r.compact_raw.post fun _ hz => r.cd_encode hz

lemma base_state : θ.Calm base r.state :=
  fun _ hz => (r.initial _ hz).post ((r.cd_encode ⟨hz.1.ge, hz.2⟩).of_le (by decide))

end Family

/-! ## Linearized equation -/

namespace Linearized

abbrev Grad := V 4 →L[ℝ] State
abbrev Inp := V 4 × State × Grad × (V 4 →L[ℝ] TAlg)

def principal (z : V 4) (u : State) (B : Grad) : Dual :=
  ∑ i, sym i z u (B (Pi.single i 1))

def R (p : Inp) : Dual :=
  principal p.1 p.2.1 p.2.2.1 - source p.1 p.2.1 (fun i => p.2.2.2 (Pi.single i 1))

variable {p : Inp}

lemma cd (hz : p.1 ∈ full) (hd : (legsOf p.2.1.1).det ≠ 0) :
    ContDiffAt ℝ ∞ R p := by
  unfold R principal
  have h : ContDiffAt ℝ ∞ (fun w : Inp => (w.1, w.2.1)) p :=
    contDiffAt_fst.prodMk contDiffAt_snd.fst
  refine (ContDiffAt.sum fun i _ =>
    ((cd_sym (mild hz) hd i).comp p h).clm_apply
      (contDiffAt_snd.snd.fst.clm_apply contDiffAt_const)).sub ?_
  exact (cd_source (mild hz) hd _).comp p (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    (contDiffAt_pi.mpr fun i => contDiffAt_snd.snd.snd.clm_apply contDiffAt_const)))

lemma linear (B : Grad) (t : ℝ) :
    R (p + t • ((0, 0, B, 0) : Inp)) = R p + t • principal p.1 p.2.1 B := by
  simp only [R, principal, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero, add_apply, smul_apply,
    map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]
  exact add_sub_right_comm ..

lemma linear_aux {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x v} {w : F} (h : DifferentiableAt ℝ g x)
    (he : ∀ t : ℝ, g (x + t • v) = g x + t • w) : fderiv ℝ g x v = w := by
  have d : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have f : HasFDerivAt g (fderiv ℝ g x) (x + (0:ℝ) • v) := by simpa using h.hasFDerivAt
  refine (f.comp_hasDerivAt _ d).unique ?_
  simpa [Function.comp_def, he] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (g x)

lemma bound (h : ContDiffAt ℝ ∞ R p) {d : State} {B : Grad}
    (he : fderiv ℝ R p (0, d, B, 0) = 0) :
    ‖principal p.1 p.2.1 B‖ ≤ ‖fderiv ℝ R p‖ * ‖d‖ := by
  have l := linear_aux (h.differentiableAt (by decide)) (linear B)
  have e : ((0, d, 0, 0) : Inp) + (0, 0, B, 0) = (0, d, B, 0) := by simp
  rw [← e, map_add, l] at he
  rw [eq_neg_of_add_eq_zero_right he, norm_neg]
  refine ((fderiv ℝ R p).le_opNorm _).trans_eq ?_
  simp [Prod.norm_def]

end Linearized

namespace Family

open Linearized

variable [Gauge.Ctrl] [CartanAPI] (r : Family θ)

lemma residual (hz : z ∈ full) :
    θ.Smooth (fun a => R (z, r.state a z, fderiv ℝ (r.state a) z, fderiv ℝ (r.k a) z)) :=
  (Smooth.const 0).congr fun a =>
    (r.good a).mono fun h => (sub_eq_zero.mpr
      (equation (fun _ => h.valid.vac) hz (hud z hz) (mild hz) (h.valid.I hz))).symm

/-- Conditional secant uniqueness, with homogeneous driver. -/
lemma unique (ht : 0 < T) (hc : θ.Calm (slab T) r.k) :
    θ.Calm (slab T) r.conn := by
  obtain ⟨u, d, v⟩ := r.compact_state
  obtain ⟨k, w, h⟩ := r.compact_k
  have safe {z} (hz : z ∈ full) : Local.Safe 0.50001 r.c.d z (legsOf (u z).1) :=
    r.safe hz ((v.near hz _).map_nhds continuousAt_fst)
  have th {z} (hz : z ∈ full) := (safe hz).thread
  let p (z : V 4) := (z, u z, fderiv ℝ u z, fderiv ℝ k z)
  have cv := ConvergesOn.id.prodMk ((v.of_le (Nat.zero_le _)).prodMk
    ((v.fderiv_right hud le_rfl).prodMk (h.fderiv_right hud le_rfl)))
  have cr (z) (hz : z ∈ full) : ContDiffAt ℝ ∞ R (p z) :=
    cd hz (th hz).det
  have lin (z) (hz : z ∈ full) :
      fderiv ℝ R (p z) (0, d z, fderiv ℝ d z, fderiv ℝ w z) = 0 :=
    ((cv.post cr).smooth_iff hz).mp (r.residual hz)
  suffices ∀ z ∈ slab T, d z = 0 from
    fun z hz => ((v.smooth_iff hz.1).mpr (this z hz)).fst
  refine (depends r.c.pos (fun _ => safe)).sym_zero_flux
    (A := fun i z => sym i z (u z)) (c := fun z => ‖fderiv ℝ R (p z)‖)
    (fun _ hz => (th hz.1).sliced)
    (fun _ hz => v.cd_defect hz.1)
    ?_ (fun _ hz => time_pos (th hz.1))
    (fun _ _ i => System.symm i _ _)
    (fun _ hz => causal (th hz.1) _) ?_ ?_
    (fun _ hz => (v.smooth_iff hz.1.1).mp (r.base_state _ hz.2))
  · intro i z hz
    have cs := cd_sym (mild hz.1) (th hz.1).det i
    exact (cs.of_le (by decide)).comp z (contDiffAt_id.prodMk (v.cd hz.1))
  · intro z hz
    have cf := (cr z hz.1).continuousAt_fderiv (by decide)
    have cp : ContinuousAt p z := (cv.cd hz.1).continuousAt
    exact (cf.comp cp).norm.continuousWithinAt
  · intro z hz
    apply bound (cr z hz.1)
    rw [← h.defect_deriv_zero (hud_slab ht) (fun _ h => h.1) le_rfl hc hz]
    exact lin z hz.1

end Family

/-! ## Feedback -/

open Kerr.Gauge SmoothBranching.CEFE.Gauge

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Readable (K : Set X) (n : ℕ) (L : (X → F) →ₗ[ℝ] E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a : X → F) (b : ℝ),
    (∀ y ∈ K, ContDiffAt ℝ n a y) →
    (∀ y ∈ K, jnorm n a y ≤ b) →
    ‖L a‖ ≤ C*b

variable {K : Set X} {n : ℕ} {L : (X → F) →ₗ[ℝ] E}

lemma Readable.near (h : Readable K n L) (hcpt : IsCompact K) {f : Hy (X → F)} {g : X → F}
    (hf : TendsCOn n uf @f g K) :
    Near (𝓝 (L g)) (L f) := by
  obtain ⟨C, hc, h⟩ := h
  refine Metric.tendsto_nhds.mpr fun ε hp => ?_
  have hj := hf.tendsto_jnorm_sub hcpt le_rfl
  have cd : ∀ᶠ p in uf ×ˢ 𝓝ˢ K, ContDiffAt ℝ n (@f p.1) p.2 :=
    hcpt.mem_prod_nhdsSet_of_forall
      (fun _ hy => (hf _ hy).eventually_contDiffAt le_rfl (by simp))
  have ev : ∀ᶠ i in uf, ∀ y ∈ K, jnorm n (@f i - g) y ≤ ε/2/C :=
    (hj.eventually (ge_mem_nhds (div_pos (half_pos hp) hc))).all_of_nhdsSet
  refine (cd.all_of_nhdsSet.and ev).mono ?_
  rintro i ⟨cd, hj⟩
  rw [dist_eq_norm, ← map_sub]
  refine (h (@f i - g) (ε/2/C) (fun y hy => (cd y hy).sub (hf y hy).contDiffAt) hj).trans_lt ?_
  rw [mul_div_cancel₀ _ hc.ne']
  exact half_lt_self hp

lemma Readable.smooth (h : Readable K n L) (hcpt : IsCompact K) {f : Hy (Four → X → F)} {g}
    (hf : ∀ y ∈ K, θ.SmoothAt n f g y) :
    θ.Smooth (fun a => L (f a)) := by
  refine .of_near (fun a => h.near hcpt fun y hy => (hf y hy).base a)
    (v := L (θ.secFn f true)) (fun i => ?_)
  have t : TendsCOn n uf (fun j => @θ.slope _ _ _ f i j) (θ.secFn f true) K :=
    fun y hy => (((hf y hy).secant i).congr_lim .rfl
      ((hf y hy).eventually.mono fun _ h => h.smooth.sec_const i true)).slope
  refine (h.near hcpt t).congr ?_
  exact .of_forall ((map_smul L _ _).trans (congrArg (_ • ·) (map_sub L _ _)))

end

variable {i : ℕ}

lemma reset (hz : z ∈ full) (ht : 0 ≤ T) : tx T (sp z) ∈ full :=
  ⟨ht, by rw [x_tx]; exact hz.2⟩

lemma inside {y : V 3} (hy : y ∈ belt 0.01) :
    ∀ᶠ v in 𝓝 y, tx (tick i) v ∈ slab (tick i) := by
  rw [belt, mem_ofPred] at hy
  obtain ⟨l, u⟩ := abs_le.mp hy
  have hc : Continuous (fun v : V 3 => 2 - rad v) := continuous_const.sub continuous_rad
  have h : 2 - rad y ∈ Ioo 0 0.50001 := ⟨by linarith, by linarith⟩
  filter_upwards [hc.continuousAt.eventually (isOpen_Ioo.mem_nhds h)] with v hv
  exact ⟨⟨tick_nonneg i, by rw [x_tx]; exact ⟨hv.1, hv.2.le⟩⟩, le_rfl⟩

lemma driver_add (a b : Conn) : driver z (a - b) + driver z b = driver z a := by
  simp only [driver, Far.Backend.eval, Pi.sub_apply, smul_sub,
    Finset.sum_sub_distrib, sub_add_cancel]

variable [Gauge.Ctrl]

namespace Family

variable (r : Family θ)

def sample (i : ℕ) : Hy (Four → Snapshot) := fun a => snapshot (r.h a).errA (tick i)

structure Progress (i : ℕ) : Prop where
  conn : θ.Calm (slab (tick i)) r.conn
  q : θ.Calm (slab (tick i)) r.q

lemma start : r.Progress 0 := by
  constructor <;> rw [tick_zero] <;> intro z hz
  · exact (r.initial z ⟨le_antisymm hz.2 hz.1.1, hz.1.2⟩).snd.fst
  · exact (Smooth.const r.p).congr fun a => (r.good a).mono fun h =>
      ((h.valid.start hz.1 (hz.2.trans zero_le_one)).trans h.ref).symm

variable {r}

lemma Progress.read (p : r.Progress i) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Snapshot →ₗ[ℝ] E) (h : Readable (belt 0.01) 2 L) :
    θ.Smooth (fun a => L (r.sample i a)) := by
  obtain ⟨u, d, c⟩ := r.errors
  let proj : Conn →L[ℝ] (Fin 3 → TAlg) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ
  refine h.smooth (isCompact_belt _) (g := fun y => proj (u (tx (tick i) y))) fun y hy => ?_
  have e := inside (i := i) hy
  have s := c.slice (S := tx (tick i)) (contDiffAt_const.tx contDiffAt_id)
    (e.mono fun _ h => h.1)
  refine (s.smoothAt ?_).clm proj
  exact e.mono fun _ h =>
    ((p.conn _ h).prod (fiber (p.q _ h) (r.cd_background h.1))).post
      (contDiffAt_fst.sub contDiffAt_snd)

variable [CtrlLow]

lemma Progress.update (p : r.Progress i) (hz : z ∈ full) (ht : z 0 ∈ Icc (tick i) (tick i+32)) :
    θ.Smooth (fun a => r.q a z) := by
  obtain ⟨C, c, h⟩ := CtrlLow.bound
  have m := p.read Ctrl.measure ⟨C, c, fun _ _ ha hb => (h _ _ ha hb).1⟩
  have base := p.q _ ⟨reset hz (tick_nonneg i), le_rfl⟩
  have w := (base.prod m).post (contDiffAt_fst.add
    ((contDiffAt_const (c := ramp (z 0 - tick i))).smul contDiffAt_snd))
  refine w.congr fun a => (r.good a).mono fun h => (step_eq ht.1 (fun t h' => ?_)).symm
  have hs := reset hz ((tick_nonneg i).trans h'.1)
  have e := (h.driven.onBeat i _ hs ⟨h'.1, h'.2.trans ht.2⟩).1
  exact ((h.valid.cd_p hs).differentiableAt (by decide)).hasDerivAt.congr_deriv e

lemma Progress.beat (p : r.Progress i) (hz : z ∈ slab (tick (i+1))) :
    θ.Smooth (fun a => r.q a z) ∧ θ.Smooth (fun a => r.k a z) := by
  have cd := cd_driver (mild hz.1)
  rcases le_total (z 0) (tick i) with earlier|later
  · exact ⟨p.q z ⟨hz.1, earlier⟩, fiber (p.conn z ⟨hz.1, earlier⟩) (cd _)⟩
  rw [tick_succ] at hz
  have ht : z 0 ∈ Icc (tick i) (tick i+32) := ⟨later, hz.2⟩
  have q := p.update hz.1 ht
  have b := fiber (fiber q (r.cd_background hz.1)) (cd _)
  have f := p.read _ (feed_bound (z 0 - tick i) z)
  refine ⟨q, ((f.prod b).post (contDiffAt_fst.add contDiffAt_snd)).congr ?_⟩
  exact fun a => (r.good a).mono fun h =>
    (congrArg (· + _) (h.driven.onBeat i z hz.1 ht).2.symm).trans (driver_add _ _)

lemma progress [CartanAPI] (r : Family θ) (i : ℕ) : r.Progress i := by
  induction i with
  | zero => exact r.start
  | succ i p =>
    have ht : 0 < tick (i+1) := tick_zero ▸ tick_strictMono (Nat.succ_pos _)
    exact ⟨r.unique ht (fun _ h => (p.beat h).2), fun _ h => (p.beat h).1⟩

end Family

theorem propagates [CtrlLow] [CartanAPI] : Propagates :=
  fun _ r => r.calm_raw fun z hz => (r.progress (current (z 0)+1)).conn z
    ⟨hz, by rw [tick_succ]; exact (lt_tick_current_succ _).le⟩

public theorem solver [CtrlLow] [CartanAPI] [Seeley.Theory] [Model.Solution]
    [DriverAPI] [Local.API] [EstimatesAPI] : GermAPI where
  solve k := by
    obtain ⟨w⟩ := window (max k 19)
    obtain ⟨c, dr, sol⟩ := install (le_max_right ..) w
    have le : k ≤ max k 19 := le_max_left ..
    refine ⟨w.N, w.C, c.d, le.trans w.le, w.pos, c.pos, ?_⟩
    intro p hp
    have : Nonempty Hist := ⟨Hist.stationary p⟩
    choose! f out using sol hp
    refine ⟨f, ?_, ?_, ?_⟩
    · intro u gu su
      exact ⟨(out u gu su).solves, fun _ hb data =>
        (w.bound dr hp (out u gu su) su hb data).lower le⟩
    · intro u v gu gv su sv b hb data
      exact (w.lip dr hp (out u gu su) (out v gv sv) su sv hb data).lower le
    · intro θ u e tame calm
      exact propagates.secant (by omega) dr hp
        (e.mono fun h a => ⟨(h a).2, out _ (h a).1 (h a).2⟩) tame calm

end Kerr.Outer
end

public section
namespace Assembly.Main

attribute [scoped instance] BlackHoleFormation.Kerr.Outer.solver

end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Race
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Pane
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FrameAnalysis
import OAI.Analysis.VectorCalculus.RayIntegrals


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set
open scoped ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys
open LP Chamber Variation VortexLayer

/-! ## Longitude secants -/

namespace Race
variable {d : Rigging} {k : ℕ} (r : Race d k) {u t : ℝ}

abbrev pane (d : Rigging) := Pane.central d false

/-- Longitude corrector and its source. -/
def meridian := (pane d).change d.s r.pool

def plot := (pane d).plot d.s r.pool

lemma start (u) : r.meridian.ℓ u d.s = 0 := passive_initial

lemma src (u t x) :
    r.meridian.src u t x = -dot ((pane d).stem t x) (r.pool.v u t x - d.H t x) := by
  change (0 : ℝ) • _ - _ = _
  rw [zero_smul, zero_sub]
  rfl

lemma tower (r : Race d k) : (pane d).Tower ⟨d.s, d.f⟩ :=
  Pane.tower_central (r.runway r.last) r.ok.gs

/-- Fees on chart estimates. -/
class Screen (p : TierBudgets) (k : ℕ) : Prop where
  flat : Voucher p 125000 (Frame.readState_slopes (tier k 140)).choose
  slide : Voucher p 126000 (Vertical.slopes GS (tier k 130 + 1)).choose

lemma Screen.eventually (k : ℕ) : ∀ᶠ p in funded, Screen p k :=
  ((Voucher.eventually _ _).and (Voucher.eventually _ _)).mono (fun _ h => ⟨h.1, h.2⟩)

variable [KernelTheory] [Chamber.RealTheory] [Fall.Tax d.p] [Keys d.p k]

lemma src_band (hu : |u| ≤ 1) :
    Band false d.L d.plan.deep (tier k 157) (r.meridian.src u) (d.p.bond 120000) :=
  (r.tower.source_level (r.weight.down (tier k 157)) r.tower.sub (0 : ℝ)
    ((r.ready hu).v.down _)).weaken (by payfund [])

lemma src_slopes (ht : t ∈ d.plan.deep) :
    Slopes (tier k 170) (fun u => r.meridian.src u t) univ (d.p.bond 119000) := by
  simp_rw [funext (r.src _ t)]
  have w := r.weight.down (tier k 170)
  have v := (r.fluid_slopes ht).1.sub (.fixed ((w.H r.ok _ isCompact_Icc).jet ht))
  refine ((Slopes.fixed ((r.tower.stem_level w).jet (r.tower.sub ht))).bilin
    (dotCLM ℝ) v).neg.weaken ?_
  payfund [norm_dotCLM_le (d := 3) (𝕜 := ℝ)]

lemma longitude (hu : |u| ≤ 1) :
    Band true d.L d.plan.deep (tier k 156) (r.meridian.ℓ u) (d.p.bond 120001) ∧
      Passive 0 (r.pool.v u) (r.meridian.src u) (r.meridian.ℓ u) d.plan.deep :=
  r.scalar u hu (r.src_band hu)

lemma attaches (hu : |u| ≤ 1) :
    (pane d).Attaches r.meridian r.pool u d.plan.deep :=
  r.tower.attaches (r.ready hu).span.reach.flow.wind ((r.ready hu).v.down 2).reg
    ((r.src_band hu).trim (by payfund []))
    ((r.longitude hu).1.trim (by payfund [])) (r.longitude hu).2

/-- Last step in the triangle of high estimates: secants of the passive longitude. -/
lemma lon_slopes (ht : t ∈ d.plan.deep) :
    Slopes (tier k 150) (fun u => r.meridian.ℓ u t) univ (d.p.bond 121001) :=
  (r.dispatch scalar_stable (Keys.scalar (k := k)) ht _ _ (hi := by decide)
    ⟨fun _ hu => (r.ready hu).drift _ _, fun _ hu => ((r.src_band hu).down _).reg,
      fun _ hu => (r.longitude hu).1.background (fun _ _ => trivial),
      fun _ hu => (r.longitude hu).2,
      Slopes.congr flat (fun u _ _ _ => Filter.EventuallyEq.of_eq (r.start u)),
      fun _ hz => trim (r.src_slopes hz), fun _ hz => trim (r.fluid_slopes hz).1⟩).2

abbrev lane (d : Rigging) (k : ℕ) := arid (tier k 149) (d.p.bond 122000)

lemma lon : Line d.L (lane d k) d.plan.deep true r.meridian.ℓ :=
  arid_line (fun _ hu => (r.longitude hu).1) (fun _ => r.lon_slopes)

lemma src_line : Line d.L (lane d k) d.plan.deep false r.meridian.src :=
  arid_line (fun _ => r.src_band) (fun _ => r.src_slopes)

/-- Masked total longitude covector, at parameter zero. -/
def pole (r : Race d k) (t : ℝ) := (pane d).stem t + grad (r.meridian.ℓ 0 t)

/-- The tangent longitude equation. -/
lemma response : Passive 0 (r.pool.v 0)
    (fun t x => -dot (r.current.v' t x) (r.pole t x)) (dParam r.meridian.ℓ 0) d.plan.deep := by
  have v := r.ledger.v.echo arid_zero
  have b : (lane d k).bend 0 := arid_zero
  have s := r.src_line.echo b
  refine (Echo.response .advect (v.order r.ledger.order)
    ((r.lon.echo b).order (show 2 ≤ tier k 149 by tierfee))
    (hasDerivAt_const _ (0 : ℝ)) (s.order (Nat.zero_le _))
    (b.nh.mono (fun _ hu => (r.longitude hu).2))).congr_F ?_
  intro t ht
  funext x
  have e : dParam r.meridian.src 0 t x =
      -dot ((pane d).stem t x) (dParam r.pool.v 0 t x) := by
    refine ((s.eval x).deriv t ht).unique ?_
    simp_rw [r.src]
    exact (((dotCLM ℝ _).hasFDerivAt).comp_hasDerivAt _ (((v.eval x).deriv t ht).sub_const _)).neg
  simp only [pole, Pi.add_apply, Pi.sub_apply, zero_smul, Pi.zero_apply, advect_eq_dot, e]
  rw [dot_comm ((pane d).stem t x), show r.current.v' = dParam r.pool.v 0 from rfl, dot_add_right]
  abel

/-! ## Through the Euler chart -/

variable [Screen d.p k]

/-- Price secants after frame change, then vertical shear. -/
lemma view_slopes (ht : t ∈ d.plan.deep) :
    Slopes (tier k 130 + 1) (fun u => r.plot.gs u t) univ (d.p.bond 126001) := by
  have w := r.weight.down (tier k 140)
  have h := r.tower.sub ht
  have R := r.tower.range h
  have c : d.p.tierBudget 252000 ≤ d.p.bond 125000 := by payfund []
  have F := (r.tower.high_F w h).weaken c
  have L := r.tower.high_L w h
  have lon := trim (r.lon_slopes ht) (B := d.p.bond 125000) (n := tier k 140 + 1)
  have flat := ((Frame.readState_slopes _).choose_spec rfl (by pay []) (by payfund [R])
    (by payfund [R]) F (L.1.weaken c) (L.2.weaken c)
    (trim (r.m_slopes ht)) (trim (r.fluid_slopes ht).2) lon).weaken (Screen.flat (k := k))
  have slip := ((lon.order (Nat.le_succ _)).pull F (mapsTo_univ ..)).weaken
    (show _ ≤ d.p.bond 125100 by
      rw [max_eq_right (by pay [])]
      payfund [show d.p.bond 125000 ^ _ ≤ _ from w.lift 425000 425001 (by decide)])
  exact ((Vertical.slopes GS _).choose_spec (by pay [])
    (fun _ hu => ((r.attaches hu).snug ht).vertical)
    (trim (r.tower.masked_slopes w slip (by pay [])))
    (trim (r.tower.masked_slopes w flat (by pay [])))).weaken (Screen.slide (k := k))

lemma works : r.plot.Works d.slowT r.pool (euler d.p k) d.L d.H d.plan.deep d.litT :=
  r.tower.works r.flows Subset.rfl (show 3 ≤ tier k 130 by tierfee)
    (fun _ hu => r.attaches hu)
    (r.lon.rounds (arid_zoom (by unfold crudeOrder; tierfee) (by payfund [])))
    (fun _ ht => shot ((r.view_slopes ht).weaken (by payfund [])))

omit [Screen d.p k] in
lemma size : r.plot.Small (euler d.p k) d.plan.deep d.litT (d.p.tierBudget 176000) := by
  intro u hu t ht x hx
  have a := (r.ready hu).span.exit _ ht
  exact (((r.attaches hu).snug ht).slow (f := r.pool) (A := d.p.tierBudget 175030) (by pay [])
    (fun _ _ => Pool.base (a.active _)) x hx).trans (by payfund [])

end Race

/-!
## One-sided transport calculus

Differentiation along the straight line tangent to a velocity, to
check vanishing transports for products.
-/

/-- Test one-sided derivatives at a spacetime point. -/
structure Probe (I : Set ℝ) where
  t : ℝ
  x : R3
  mem : t ∈ I

namespace Probe

open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ}

abbrev future (p : Probe I) := I ∩ Ici p.t

variable (p : Probe I) (v : LP.Field R3)

def ray (s : ℝ) := p.x + (s - p.t) • v p.t p.x

@[simp] lemma here : p.ray v p.t = p.x := by simp [ray]

lemma path : HasDerivWithinAt (p.ray v) (v p.t p.x) p.future p.t :=
  ((hasDerivAt_add_smul _ _ _).comp_sub_const p.t p.t).hasDerivWithinAt

/-- Material derivative. -/
def Rate (f : LP.Field E) (w : E) :=
  HasDerivWithinAt (fun s => f s (p.ray v s)) w p.future p.t

lemma rate {f : LP.Field E} (h : SpatialContDiffOn 1 f (I ×ˢ univ)) {w : E} :
    p.Rate v f w ↔
      HasDerivWithinAt (fun s => f s p.x) (w - advect (v p.t) (f p.t) p.x) p.future p.t := by
  simpa only [Rate, here, advect_eq_fderiv, sub_add_cancel] using
    h.chain_iff p.mem univ_mem (mem_of_superset self_mem_nhdsWithin inter_subset_left)
      (p.path v) (w - advect (v p.t) (f p.t) p.x)

def pull (a : R3) := transp (jacobian (v p.t) p.x) a

/-- Covector transport with source at the probe. -/
def Co (m : LP.Field R3) (b : R3) := p.Rate v m (b - p.pull v (m p.t p.x))

/-- Homogeneous two-form transport at the probe. -/
def Axial (a : LP.Field R3) :=
  p.Rate v a (jacobian (v p.t) p.x (a p.t p.x) - coordDivergence (v p.t) p.x • a p.t p.x)

variable {m b : LP.Field R3} {v}

lemma co (hm : SpatialContDiffOn 1 m (I ×ˢ univ)) {a : R3} :
    p.Co v m a ↔
      HasDerivWithinAt (fun s => m s p.x) (a - lieOne (v p.t) (m p.t) p.x) p.future p.t := by
  rw [Co, p.rate v hm, sub_sub, add_comm (p.pull ..)]
  rfl

private lemma ct {f : LP.Field E} (h : SpatialContDiffOn 1 f (I ×ˢ univ)) (x) :
    ContinuousOn (fun t => f t x) I :=
  h.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht => ⟨ht, trivial⟩

lemma one (hm : SpatialContDiffOn 1 m (I ×ˢ univ)) :
    Impulses 0 v b m I ↔ ∀ p : Probe I, p.Co v m (b p.t p.x) := by
  constructor
  · exact fun e p => (p.co hm).mpr (by simpa [sub_eq_add_neg, add_comm] using (e _).deriv p.t p.mem)
  · intro e x
    refine ⟨ct hm x, fun t ht => ?_⟩
    simpa [sub_eq_add_neg, add_comm] using (co _ hm).mp (e ⟨t, x, ht⟩)

lemma scalar {f g : LP.Field ℝ} (h : SpatialContDiffOn 1 f (I ×ˢ univ)) (e : Passive 0 v g f I) :
    p.Rate v f (g p.t p.x) :=
  (p.rate v h).mpr (by simpa [sub_eq_add_neg, add_comm] using (e _).deriv p.t p.mem)

lemma two (hm : SpatialContDiffOn 1 m (I ×ˢ univ)) (e : ∀ p : Probe I, p.Axial v m) :
    VorticityEquation 0 v 0 m I := by
  intro x
  refine ⟨ct hm x, fun t ht => ?_⟩
  refine ((rate _ v hm).mp (e ⟨t, x, ht⟩)).congr_deriv ?_
  simp only [lieTwo, lieBracket, Pi.zero_apply, zero_smul, advect_eq_jacobian]
  abel

lemma Co.add {p : Probe I} {m n : LP.Field R3} {a b}
    (h : p.Co v m a) (g : p.Co v n b) :
    p.Co v (m + n) (a + b) :=
  (HasDerivWithinAt.add h g).congr_deriv (by simp [pull]; abel)

lemma Co.smul {p : Probe I} {f : LP.Field ℝ} {a b} (h : p.Co v m b) (g : p.Rate v f a)
    (he : f p.t p.x • b = 0) :
    p.Co v (fun t x => f t x • m t x) (a • m p.t p.x) := by
  refine (HasDerivWithinAt.smul g h).congr_deriv ?_
  rw [pull, pull, p.here, map_smul, smul_sub, he]
  abel

/-! ### Cross products -/

private lemma transfer (A : Mat 3 3) (x y : R3) :
    cross (-transp A x) y + cross x (-transp A y) =
      A (cross x y) - mtrace A • cross x y := by
  have e := cross_trace (transp A) x y
  rw [mtrace_transp, transp_transp] at e
  rw [← e, cross_neg_left, cross_neg_right]
  abel

lemma Co.wedge {p : Probe I} {m n : LP.Field R3} {b} (h : p.Co v m 0) (g : p.Co v n b)
    (he : cross (m p.t p.x) b = 0) :
    p.Axial v (fun t x => cross (m t x) (n t x)) := by
  unfold Axial Rate
  refine (ContinuousLinearMap.hasDerivWithinAt_of_bilinear (B := crossCLM ℝ) h g).congr_deriv ?_
  rw [here, pull, pull, crossCLM_apply, crossCLM_apply, zero_sub, add_comm,
    sub_eq_add_neg b, cross_add_right, he, zero_add, transfer, mtrace_jacobian]

end Probe

/-! ## Transport of the reference longitude -/

namespace Pane.Good

variable {d : Rigging} {p : Pane d false} (h : p.Good)
variable {x y : R3} {t : ℝ}
include h

/-- Masked reference longitude gradient equals pushed masked vertical covector. -/
lemma stem_row (ht : t ∈ p.I) (hx : p.q.LabelAt d.L t y x) :
    p.stem t y = transp (fderiv ℝ (p.q.F t) x).inverse (p.mask x • ez) := by
  rw [stem, table, block, LonCoeff.field, h.deck.fits.push_labelAt ht (h.geo.desc ht) hx,
    smul_comm _ (p.mask x), LonCoeff.flat, Prod.smul_fst, Prod.smul_fst,
    map_smul, h.deck.chart.seed_inv ht hx.1, transp_smul, transp_smul]
  rfl

lemma stem_label (ht : t ∈ p.I)
    (hx : p.q.LabelAt d.L t y x) (hb : 0.06 ≤ p.flat.hot x) :
    p.stem t y = transp (fderiv ℝ (p.q.F t) x).inverse ez := by
  rw [h.stem_row ht hx, bright hb, one_smul]

lemma stem_lit (ht : t ∈ p.I) (hx : x ∈ p.S) :
    p.stem t (p.q.F t x) = transp (fderiv ℝ (p.q.F t) x).inverse ez :=
  h.stem_label ht (Chart.labelAt_self _ _ (h.inside hx)) (warmup hx)

lemma label (ht : t ∈ p.I) (hb : 0.9 < p.fire t y) :
    ∃ x, p.q.LabelAt d.L t y x ∧ 0.06 < p.flat.hot x := by
  obtain ⟨x, hx⟩ := h.deck.fire_label ((by norm_num : (0 : ℝ) < 0.9).trans hb)
  exact ⟨x, hx, (by norm_num : (0.06 : ℝ) < 0.9).trans (hb.trans_eq (h.deck.fire_eq ht hx))⟩

variable (reg : CxPer 1 d.L p.stem p.I)
include reg

/-- Curl-free where hot. -/
lemma closed (ht : t ∈ p.I) (hb : 0.9 < p.fire t y) :
    curl (p.stem t) y = 0 := by
  obtain ⟨x, ⟨hx, k, rfl⟩, hot⟩ := h.label ht hb
  have c := h.deck.chart
  rw [(reg.per _ ht).curl.perShift, ← map_zero (fderiv ℝ (p.q.F t) x),
    ← (c.inv_fderiv ht hx).inverse_apply_eq,
    ← Blueprint.curl_pull (c.smooth.smooth ⟨ht, hx⟩) (c.vol _ ht _ hx) (reg.contDiff ht),
    ← curl_op.const ez x]
  apply curl_op.congr
  filter_upwards [c.dom_open.eventually_mem hx,
    h.hot_cont.continuousAt.eventually (lt_mem_nhds hot)] with z hz hzz
  rw [h.stem_label ht (Chart.labelAt_self _ _ hz) hzz.le, ← ContinuousLinearMap.comp_apply,
    ← transp_comp, show (fderiv ℝ (p.q.F t) z).inverse.comp _ = 1 from
      (c.inv_fderiv ht hz).inverse_comp_self, transp_one]
  rfl

lemma drift : Impulses 0 d.H 0 p.stem p.I :=
  h.dry.drifts _ reg.toSpatialContDiffOn (fun _ ht => h.stem_row ht) fun _ _ _ e => by
    rw [stem, table, block, LonCoeff.field, Chart.push, dite_eq_right e, smul_zero, Prod.fst_zero,
      ← transpCLM_apply, map_zero]
    rfl

end Pane.Good

/-! ## Impulse identity -/

namespace Race
variable {d : Rigging} {k : ℕ} (r : Race d k) {u t : ℝ}

/-- Correction to reference transport upon changing velocity. -/
private lemma move {I : Set ℝ} (p : Probe I) {s v H : LP.Field R3}
    (hs : SpatialContDiffOn 1 s (I ×ˢ univ)) (hsH : p.Co H s 0)
    (hh : DifferentiableAt ℝ (H p.t) p.x)
    (hv : DifferentiableAt ℝ (v p.t) p.x)
    {src : R3 → ℝ} (he : ∀ x, src x = -dot (s p.t x) (v p.t x - H p.t x)) :
    p.Co v s (cross (curl (s p.t) p.x) ((v p.t - H p.t) p.x) - grad src p.x) := by
  have hd := hs.diff le_rfl ⟨p.mem, trivial⟩ (x := p.x)
  have e : src = fun x => -dot ((v p.t - H p.t) x) (s p.t x) :=
    funext fun x => (he x).trans (congrArg _ (dot_comm ..))
  rw [p.co hs] at hsH ⊢
  apply hsH.congr_deriv
  rw [e, grad_op.neg, sub_neg_eq_add, ← lieOne_eq (hv.sub hh) hd,
    lieOne_op.sub_left_pi hv hh]
  abel

def W (r : Race d k) (t : ℝ) (x : R3) :=
  cross (r.pool.m 0 t x) (r.pole t x)

def Z (r : Race d k) : LP.Field R3 :=
  dParam r.meridian.ℓ 0 • r.pool.m 0 + r.gauge • r.pole

lemma W_init : r.W d.s = 0 := by
  funext y
  rw [W, r.init, Pi.zero_apply]
  rcases le_or_gt ((pane d).fire d.s y) 0.9 with e | e
  · rw [r.launch.support _ zero_ok _ (e.trans_lt (by norm_num)), cross_zero_left]
  have ht := r.tower.sub (show d.s ∈ d.plan.deep from ⟨le_rfl, r.ok.sf⟩)
  obtain ⟨x, hx, hb⟩ := r.tower.label ht e
  rw [pole, r.start, Pi.add_apply, r.tower.stem_label ht hx hb.le,
    grad_op.zero, Pi.zero_apply, add_zero]
  obtain ⟨hd, j, rfl⟩ := hx
  rw [(r.launch.reg _ zero_ok).perShift, Plane.atParam, zero_smul, add_zero]
  obtain ⟨z, he⟩ := r.launch.plane _ hd
  let A := fderiv ℝ (d.T.F d.s) x
  have hi : A.comp A.inverse = 1 := (r.tower.deck.chart.inv_fderiv ht hd).self_comp_inverse
  have hm := congrArg (transp A.inverse) he
  rw [← ContinuousLinearMap.comp_apply, ← transp_comp, hi, transp_one,
    one_apply_eq_self, map_smul] at hm
  change cross (r.q.m (d.T.F d.s x)) (transp A.inverse ez) = 0
  rw [hm, cross_smul_left, cross_self_eq_zero, smul_zero]

lemma Z_init : r.Z d.s = 0 := by
  have h : dParam r.meridian.ℓ 0 d.s = 0 := by ext; simp [dParam, r.start]
  funext y
  change dParam r.meridian.ℓ 0 d.s y • _ + r.gauge d.s y • r.pole d.s y = 0
  simp [h, gauge, Pair.gauge_init]

variable [KernelTheory] [Chamber.RealTheory] [Fall.Tax d.p] [Keys d.p k]

lemma velocity_reg :
    CxRPer 2 d.L (r.pool.v 0) d.plan.deep :=
  ((r.ready zero_ok).v.down 2).reg

lemma regular :
    CxPer 2 d.L r.W d.plan.deep ∧ CxPer 2 d.L r.Z d.plan.deep := by
  have stem := (r.tower.stem_level (r.weight.down 2)).mono r.tower.sub
  have pole := stem.add ((r.longitude zero_ok).1.grad)
  have m := (r.ready zero_ok).m
  have θ := r.lon.tangent arid_zero
  exact ⟨((m.cross pole).down 2).cont,
    (((θ.smul m).add (r.gauge_ok.1.smul pole)).down 2).cont⟩

lemma support (hu : |u| ≤ 1) (ht : t ∈ d.plan.deep) {x} (hx : d.tfire t x ≤ 0.995) :
    r.pool.m u t x = 0 ∧ pot (r.tangent.m' t) (r.gauge t) x = 0 ∧ r.gauge t x = 0 := by
  have h := (r.tangent_span.exit _ ht).support _ hx
  exact ⟨norm_le_zero_iff.mp (((r.ready hu).span.exit _ ht).support _ hx).m,
    norm_le_zero_iff.mp h.g, abs_nonpos_iff.mp h.B⟩

/-- Two homogeneous transports; the second uses vanishing from the first. -/
lemma along (p : Probe d.plan.deep) :
    p.Axial (r.pool.v 0) r.W ∧
      (r.W p.t p.x = 0 → p.Co (r.pool.v 0) r.Z 0) := by
  let v := r.pool.v 0
  have base := r.ready zero_ok
  have m : p.Co v (r.pool.m 0) 0 :=
    (Probe.one ((base.m.down 1).cont.toSpatialContDiffOn)).mp base.lie.m p
  have reg : CxPer 1 d.L (pane d).stem (pane d).I :=
    (r.tower.stem_level (r.weight.down 1)).cont
  have hs := (reg.mono r.tower.sub).toSpatialContDiffOn
  have stem := move p hs ((Probe.one hs).mp ((r.tower.drift reg).mono r.tower.sub) p)
    ((r.ok.cx_H d.plan.deep).diff (by decide) ⟨p.mem, trivial⟩)
    ((r.velocity_reg.slice _ p.mem).smooth.differentiable (by decide) _) (r.src _ _)
  have dg := ((r.longitude zero_ok).1.grad).down 1
  have grad := (Probe.one dg.cont.toSpatialContDiffOn).mp (r.attaches zero_ok).gradient p
  -- Thus pole transport, with error q irrelevant due to support separation.
  let q := cross (curl ((pane d).stem p.t) p.x) ((v p.t - d.H p.t) p.x)
  have pole : p.Co v r.pole q := by simpa only [sub_add_cancel] using! stem.add grad
  obtain ⟨hm, hb⟩ : cross (r.pool.m 0 p.t p.x) q = 0 ∧ r.gauge p.t p.x • q = 0 := by
    rcases le_or_gt (d.tfire p.t p.x) 0.9 with cold | hot
    · obtain ⟨m, _, b⟩ := r.support zero_ok p.mem (cold.trans (by norm_num))
      simp [m, b]
    · simp [q, r.tower.closed reg (r.tower.sub p.mem) hot]
  refine ⟨m.wedge pole hm, fun e => ?_⟩
  -- Now also Z, since its source is a contraction with the vanishing wedge.
  have θ := p.scalar (((r.lon.tangent arid_zero).down 1).cont.toSpatialContDiffOn) r.response
  have b := p.scalar ((r.gauge_ok.1.down 1).cont.toSpatialContDiffOn) r.gauge_ok.2
  have h : -dot (r.current.v' p.t p.x) (r.pole p.t p.x) • r.pool.m 0 p.t p.x +
      dot (r.current.v' p.t p.x) (r.pool.m 0 p.t p.x) • r.pole p.t p.x = 0 := by
    unfold W at e
    rw [neg_smul, add_comm, ← sub_eq_add_neg, ← neg_sub, ← cross_cross_right,
      e, cross_zero_right, neg_zero]
  exact h ▸ (m.smul θ (smul_zero _)).add (pole.smul b hb)

lemma identity : EqOn r.Z 0 d.plan.deep := by
  obtain ⟨w, z⟩ := r.regular
  have len := r.ok.length_pos
  have v := r.velocity_reg
  have vanish : EqOn r.W 0 d.plan.deep :=
    (Chamber.eq_vorts_real len r.ok.sf le_rfl v .zero w
      (Probe.two (w.toSpatialContDiffOn.of_le (by decide)) (fun p => (r.along p).1)) r.W_init).trans
    (Chamber.eq_vorts_real len r.ok.sf le_rfl v .zero .zero .zero rfl).symm
  have carry : Impulses 0 (r.pool.v 0) 0 r.Z d.plan.deep :=
    (Probe.one (z.toSpatialContDiffOn.of_le
      (by decide))).mpr fun p => (r.along p).2 (congrFun (vanish p.mem) _)
  exact (Chamber.eq_impulse_real len r.ok.sf le_rfl v .zero z carry r.Z_init).trans
    (Chamber.eq_impulse_real len r.ok.sf le_rfl v .zero .zero
      (TransportEquation.zero .lieOne) rfl).symm

/-! ## Arriving at the Euler rival -/

def rival : Rival := ⟨r.pool, r.plot, r.gauge⟩

lemma good [Screen d.p k] : r.rival.Good r.q d r.s k where
  viscosity := rfl
  velocity _ := rfl
  flows := r.flows
  initial := r.init
  lon_start := r.start
  works := r.works
  size := r.size
  light := by
    refine Pool.light (s := ⟨d.s, d.f⟩) (σ := 0) fun u hu => ?_
    rcases eq_or_ne u 0 with rfl | ne
    · exact ⟨true, _, fun _ => rfl, r.tangent_span.reach⟩
    exact ⟨false, _, fun h => (ne (h.2 rfl)).elim, (r.ready hu).span.reach⟩
  support _ hu _ ht _ hx := r.support hu ht hx
  passenger := Descent.passenger r.ok r.tangent_span.flow.wind
  spool _ ht := Fall.Stage.spool r.tangent_span.stage ht
  prices t ht x := by
    refine asPrices ?_
    have p := r.ok.r_deep ht
    have b := (r.tangent_span.exit t ht).active x
    refine ⟨b.m.trans ?_, b.g.trans ?_, b.w.trans ?_, b.B.trans ?_⟩ <;> payfund [p]
  lon_eq := by
    refine ⟨_, (r.longitude zero_ok).2, fun t ht x hx => ?_⟩
    change r.meridian.src 0 t ((pane d).q.F t x) = _
    rw [r.src, r.tower.stem_lit (r.tower.sub ht) hx, dot_transp, ez, dot_unitVec_left]
    rfl
  reg := ((r.high_pair.g r.gauge_ok.1 (by tierfee)).down (k + 3)).cont
  start := by
    change pot (r.tangent.m' d.s) (r.gauge d.s) = _
    rw [gauge, Pair.gauge_init, pot, grad_op.zero, add_zero, r.deriv_init]
  eqn := by
    refine r.tangent_span.eqn.impulse.congr_F fun t ht => funext fun x => ?_
    dsimp only
    rw [r.dry, zero_smul, add_zero]
    rw [r.velocity ht]
    rfl
  identity t ht x hx := by
    have e := congrFun (r.identity ht) (d.T.F t x)
    erw [rod, ← r.tower.stem_lit (r.tower.sub ht) hx]
    exact e

end Race
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes

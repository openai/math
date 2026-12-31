module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Local.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.EvolutionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Local.Continue
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Local.Restart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Propagation.PropagateGeometry

/-!
# Restart near an endpoint and restore constraints
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Kerr.Local
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.PolyFamily

open _root_.Filter _root_.Set SmoothBranching.PDE
open scoped Topology _root_.ContDiff
open scoped _root_.Matrix Matrix.Norms.Elementwise
open SmoothBranching.CEFE
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Tight: Endpoint: raw slice compactness
-/

namespace Problem

/-! ### Recover raw fields from the connection and its first derivatives -/

public abbrev A := Frm TAlg
public abbrev J := A × (V 4 →L[ℝ] A)
public abbrev Z := V 4 × J

def field (f : V 4 → Raw) (z : V 4) := (f z).A

def jet (f : V 4 → Raw) (z : V 4) : J :=
  (field f z, fderiv ℝ (field f) z)

def readR (b : (Tcr × A) × Frm A) :=
  b.1.1.Ω⁻¹ • map₂ TAlg.γ (curv b.1.2 (d₁ b.2))

public def recover (I : V 4 → Tcr) (p : Z) : Raw :=
  (I p.1, p.2.1, readR ((I p.1, p.2.1), fun i => p.2.2 (Pi.single i 1)))

lemma read_cd (b : (Tcr × A) × Frm A) (h : b.1.1.Ω ≠ 0) :
    ContDiffAt ℝ ∞ readR b := by poly_fam; exact h

variable {I : V 4 → Tcr}

public lemma recover_cd (p : Z) (h : ContDiffAt ℝ ∞ I p.1 ∧ (I p.1).Ω ≠ 0) :
    ContDiffAt ℝ ∞ (recover I) p := by
  have a := h.1.comp p contDiffAt_fst
  refine a.prodMk (contDiffAt_snd.fst.prodMk
    (ContDiffAt.comp (g := readR) p ?_ ((a.prodMk contDiffAt_snd.fst).prodMk
      (contDiffAt_pi.mpr fun i => contDiffAt_snd.snd.clm_apply contDiffAt_const))))
  exact read_cd _ h.2

lemma read_eq (I : Tcr) (a : A) (da : Frm A) (r : Two LorAlg)
    (h : I.Ω ≠ 0) (hf : resF I a r (d₁ da) = 0) :
    readR ((I, a), da) = r := by
  rw [readR, sub_eq_zero.mp hf]
  exact inv_smul_smul₀ h r

public lemma recover_eq {f : V 4 → Raw} {z} (he : unsplitAt f z 0 = 0)
    (hi : (f z).I = I z) (hn : (I z).Ω ≠ 0) :
    recover I (z, (f z).A, fderiv ℝ (fun y => (f y).A) z) = f z := by
  rw [recover, ← hi]
  rw [← hi] at hn
  exact Prod.ext rfl (Prod.ext rfl (read_eq _ _ _ _ hn (congrArg Res.F he)))

variable {P : Problem} {z : V 4} {d : V 4 → TAlg}

lemma recover_bound {K} (hK : IsCompact K)
    (scale : ∀ᶠ z in 𝓝ˢ K, ContDiffAt ℝ ∞ P.I z ∧ (P.I z).Ω ≠ 0)
    (d : V 4 → TAlg) (C : ℝ) :
    ∃ D, ∀ z ∈ K, ∀ f, (∀ᶠ y in 𝓝 z, P.Good d f y) →
      jnorm 19 (field f) z ≤ C → jnorm 18 f z ≤ D := by
  let k := 18
  have fin : (k : ℕ∞ω) ≤ ∞ := by decide +revert
  have cd p (hp : p ∈ K ×ˢ Metric.closedBall (0:J) C) :=
    (recover_cd p (scale.self_of_nhdsSet _ hp.1)).of_le fin
  obtain ⟨B, -, b⟩ := jnorm_bound (hK.prod (isCompact_closedBall _ _)) cd
  obtain ⟨L, -, l⟩ := jnorm_bound (k := k) hK (fun _ _ => contDiffAt_id)
  refine ⟨jetFactor k (max L C) * B, fun z hz f hf hC => ?_⟩
  have c : ContDiffAt ℝ ∞ (field f) z := hf.self_of_nhds.smooth.snd.fst
  have cj : ContDiffAt ℝ k (jet f) z :=
    (c.of_le fin).prodMk ((c.fderiv_right (by simp)).of_le fin)
  have hj : jnorm k (jet f) z ≤ C :=
    (jnorm_prod cj).le.trans (max_le
      ((jnorm_mono (show k ≤ 19 by decide)).trans hC) (jnorm_fderiv_le.trans hC))
  let g y : Z := (y, jet f y)
  have mem : g z ∈ K ×ˢ Metric.closedBall (0:J) C :=
    ⟨hz, mem_closedBall_zero_iff.mpr ((norm_le_jnorm k (jet f) z).trans hj)⟩
  have bg : jnorm k g z ≤ max L C :=
    (jnorm_prodMk contDiffAt_id cj).le.trans (_root_.max_le_max (l z hz) hj)
  have e : recover P.I ∘ g =ᶠ[𝓝 z] f := by
    filter_upwards [hf, scale.filter_mono (nhds_le_nhdsSet hz)] with y h s
    exact recover_eq h.equation h.fixed s.2
  rw [← jnorm_congr e]
  exact (jnorm_comp_bound (cd _ mem) (contDiffAt_id.prodMk cj) bg).trans
    (mul_le_mul_of_nonneg_left (b _ mem) (jetFactor_pos ..).le)

/-! ### Compactness -/

namespace Setup

variable {u : Tube} {T : ℝ} {s : ℕ → ℝ} {f : ℕ → V 4 → Raw}
  (w : Setup P u T d s f)
include w

lemma sub (i) : u.dom (s i) ⊆ u.dom T :=
  u.dom_mono (w.below i).2.le

lemma top (x : V 3) (hx : x ∈ u.shell T) : tx T x ∈ u.dom T :=
  u.tx_dom.mpr ⟨w.fits.good.top_mem, hx⟩

lemma slice (i) (x : V 3) (hx : x ∈ u.shell (s i)) :
    tx (s i) x ∈ u.dom (s i) :=
  u.tx_dom.mpr ⟨⟨(w.below i).1.le, le_rfl⟩, hx⟩

omit w in
lemma gauge_limit {l : Filter ℕ} [l.NeBot]
    (hz : x z < 2) (hd : ContinuousAt d z)
    {y : ℕ → V 4} {a : ℕ → A} {b : A}
    (ty : Tendsto y l (𝓝 z)) (ta : Tendsto a l (𝓝 b))
    (gauge : ∀ i, applyT (vel (y i)) (a i) = d (y i)) :
    applyT (vel z) b = d z := by
  have c : Continuous (fun p : V 3 × A => applyT p.1 p.2) := by poly_fam
  exact tendsto_nhds_unique_of_eventuallyEq
    ((c.tendsto _).comp (((cd_vel hz).continuousAt.tendsto.comp ty).prodMk_nhds ta))
    (hd.tendsto.comp ty) (.of_forall gauge)

/-- Precompact raw germ extensions with a safe limiting configuration. -/
theorem tight [Seeley.Theory] {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop) :
    ∃ g G, (∀ x ∈ u.shell T, StrongAt True 17 l g G x) ∧
      (∀ᶠ i in (l : Filter ℕ), ∀ x ∈ u.shell (s i),
        g i =ᶠ[𝓝 x] (fun y => f i (tx (s i) y))) ∧
      ∀ x ∈ u.shell T, Safe P.a P.r (tx T x) (G x).cof ∧
        applyT (vel (tx T x)) (G x).A = d (tx T x) := by
  obtain ⟨S, closed, safe, C, b⟩ := w.bound
  have bound i := b (s i) ⟨(w.below i).1, (w.below i).2.le⟩ _ (w.cand i)
  obtain ⟨D, r⟩ := recover_bound u.isCompact_dom w.scale d C
  have hu := w.fits.good
  have ha := sub_pos.mpr hu.a_lt
  have t := w.tends.mono_left hl
  obtain ⟨g, G, cv, eq⟩ := Annulus.precompact (t := s) (u := f) tendsto_const_nhds
    (tendsto_const_nhds.sub ((u.continuous_b.tendsto T).comp t))
    ha (sub_lt_sub_left hu.gap 2) 17 D (.of_forall fun i x hx => by
      have m := w.slice i x hx
      have n := (w.fixed i).filter_mono (nhds_le_nhdsSet m)
      exact ⟨n.mono fun _ g => g.smooth, r _ (w.sub i m) _ n (bound i _ m).2⟩)
  have conv x (hx : x ∈ u.shell T) := cv x (by
    rintro rfl
    simpa using ha.trans_le hx.1)
  refine ⟨g, G, conv, eq, fun x hx => ?_⟩
  have h i := hu.shell_anti (w.below i).2.le hx
  have m i := w.slice i x (h i)
  have mz := w.top x hx
  let y i := tx (s i) x
  have ty : Tendsto y l (𝓝 (tx T x)) := (txCLE 3).continuous.continuousAt.tendsto.comp
    (t.prodMk_nhds tendsto_const_nhds)
  have tc : Tendsto (fun i => f i (y i)) l (𝓝 (G x)) :=
    ((conv x hx).tends.tendsto_apply tendsto_const_nhds).congr'
      (eq.mono fun i e => (e _ (h i)).self_of_nhds)
  have ta := (show Continuous Raw.A from continuous_snd.fst).continuousAt.tendsto.comp tc
  constructor
  · exact safe _ mz _ (closed.mem_of_tendsto (ty.prodMk_nhds ta)
      (.of_forall fun i => (bound i _ (m i)).1))
  · exact gauge_limit (hu.x_lt mz) (w.driver.self_of_nhdsSet _ mz).1.continuousAt ty ta
      (fun i => ((w.fixed i).self_of_nhdsSet _ (m i)).gauge)

end Setup

end Problem

/-!
## Solve: Endpoint: solve reduced system through the tail
-/

namespace Problem
open scoped SmoothBranching.VRing

def rest (u : Tube) (s T : ℝ) := u.dom T ∩ {z | s ≤ z 0}

/-- Pointwise conditions on a reduced solution. -/
structure Reduced (P : Problem) (d : V 4 → TAlg) (v : V 4 → Split) (z : V 4) :
    Prop where
  smooth : ContDiffAt ℝ ∞ v z
  small : x z < 2
  safe : Safe P.a P.r z (v z).cof
  gauge : applyT (vel z) (v z).A = d z
  red : redAt v z (vel z) 0 = 0

def dr (d : V 4 → TAlg) (z : V 4) : Driver := (vel z, d z, 0, 0)
def pm (d : V 4 → TAlg) := eparam (dr d) (fun _ => 0)
def data (a : Raw) := a.spatial.toSplit

variable {P : Problem} {d : V 4 → TAlg} {z : V 4}

lemma cd_dr (hd : ContDiffAt ℝ ∞ d z) (hx : x z < 2) :
    ContDiffAt ℝ ∞ (dr d) z :=
  (cd_vel hx).prodMk (hd.prodMk (contDiffAt_const.prodMk contDiffAt_const))

lemma cd_pm (h : ContDiffAt ℝ ∞ (dr d) z) : ContDiffAt ℝ ∞ (pm d) z :=
  h.prodMk ((cd_parts h).prodMk contDiffAt_const)

lemma cd_data : ContDiff ℝ ∞ data :=
  RawSp.toSplitCL.contDiff.comp rawSpCL.contDiff

lemma gauge_decode (v : V 3) (a : TAlg) (b : SplitSp) :
    applyT v (b.decode (v, a, 0, 0)).A = a := by vring

lemma cof_decode (v : V 3) (a : Raw) :
    ((data a).decode (v, applyT v a.A, 0, 0)).cof = a.cof := by vring

def ok (P : Problem) (d : V 4 → TAlg) (z : V 4) (b : SplitSp) :=
  Safe P.a P.r z (b.decode (dr d z)).cof

lemma ok_data {a : Raw} (h : Safe P.a P.r z a.cof ∧ applyT (vel z) a.A = d z) :
    ok P d z (data a) := by
  rw [ok, dr, ← h.2, cof_decode]
  exact h.1

lemma ok_nhds [EvolutionAPI] {b} (h : ok P d z b)
    (hx : x z < 2) (hd : ContDiffAt ℝ ∞ (dr d) z) :
    ∀ᶠ p in 𝓝 (z,b), ok P d p.1 p.2 := by
  have c : Continuous Split.cof := by poly_fam
  let p := (z,b)
  let f (q : V 4 × SplitSp) := (q.2, dr d q.1)
  have hj : ContinuousAt f p :=
    continuousAt_snd.prodMk (hd.continuousAt.comp (x := p) (f := Prod.fst) continuousAt_fst)
  have dec := (EvolutionAPI.cd_decode 1).continuous
  have cc := continuousAt_fst.prodMk ((c.comp dec).continuousAt (x := f p) |>.comp hj)
  exact cc.eventually (Safe.eventually h hx)

lemma reduced [EvolutionAPI]
    {S : VarSymSystem EParam SplitSp} (sys : IsReduction S)
    {u : V 4 → SplitSp} (hu : ContDiffAt ℝ ∞ u z)
    (h : S.resid (pm d) u z = 0) (ho : ok P d z (u z))
    (hx : x z < 2) (hd : ContDiffAt ℝ ∞ (dr d) z) :
    P.Reduced d (decode u (dr d)) z where
  smooth := (EvolutionAPI.cd_decode ∞).comp_contDiffAt z (hu.prodMk hd)
  small := hx
  safe := ho
  gauge := gauge_decode ..
  red := (sys.resid (hu.differentiableAt (by simp)) (hd.differentiableAt (by simp))
    (Safe.thread ho) (fun _ => 0)).symm.trans h

namespace Setup

variable {u : Tube} {T : ℝ} {s : ℕ → ℝ} {f : ℕ → V 4 → Raw}
    (w : Setup P u T d s f)
include w

lemma tail_small {U} (hU : U ∈ 𝓝ˢ (u.shell T)) :
    ∀ᶠ i in atTop, ∀ z ∈ rest u (s i) T, sp z ∈ U := by
  suffices ∀ᶠ i in atTop, ∀ z ∈ u.dom T, s i ≤ z 0 → sp z ∈ U from
    this.mono fun i h z hz => h z hz.1 hz.2
  refine u.isCompact_dom.eventually_all fun z hz => ?_
  rcases hz.1.2.eq_or_lt with e|e
  · have m : sp z ∈ u.shell T := e ▸ u.mem_shell'.mpr hz.2
    filter_upwards [((continuous_sp.tendsto z).comp tendsto_snd)
      (mem_nhdsSet_iff_forall.mp hU _ m)] with p h _ using h
  · exact ((((continuous_apply 0).tendsto z).comp tendsto_snd).eventually_lt
      (w.tends.comp tendsto_fst) e).mono fun _ g h => (g.not_ge h).elim

lemma coeff (hz : z ∈ u.dom T) :
    ∀ᶠ y in 𝓝 z, x y < 2 ∧ ContDiffAt ℝ ∞ (dr d) y := by
  filter_upwards [w.driver.filter_mono (nhds_le_nhdsSet hz),
    continuous_x.continuousAt.eventually_lt_const (w.fits.good.x_lt hz)]
    with y h hx using ⟨hx, cd_dr h.1 hx⟩

lemma enter (i) (x : V 3) (hx : x ∈ u.shell (s i)) :
    tx (s i) x ∈ rest u (s i) T :=
  ⟨w.sub i (w.slice i x hx), (tx_zero ..).ge⟩

/-- Solve reduced system through the rest of the slab, matching
spatial split data on the interface. -/
theorem solve [VarSymAPI] [EvolutionAPI] [Seeley.Theory] :
    ∃ i v, (∀ z ∈ rest u (s i) T, ∀ᶠ y in 𝓝 z, P.Reduced d v y) ∧
      ∀ x ∈ u.shell (s i), ∀ᶠ y in 𝓝 x,
        (v (tx (s i) y)).spatial = (f i (tx (s i) y)).spatial.toSplit := by
  obtain ⟨S, sys⟩ := EvolutionAPI.reduction
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨g, G, cv, eq, safe⟩ := w.tight hl
  have good x (hx : x ∈ u.shell T) := ok_data (safe x hx)
  have reg x (hx : x ∈ u.shell T) := w.coeff (w.top x hx)
  obtain ⟨U, hU, sol⟩ := Short.solve S ⟨id, tendsto_id.mono_left hl⟩
    (w.tends.mono_left hl) tendsto_const_nhds (.of_forall fun i => (w.below i).2)
    u.isCompact_shell
    (fun x hx => (reg x hx).mono fun _ h => cd_pm h.2)
    (fun x hx => (cv x hx).post cd_data)
    (fun x hx => (sys.dom ..).mpr (Safe.thread (good x hx)))
    (fun x hx => ok_nhds (good x hx) (reg x hx).self_of_nhds.1 (reg x hx).self_of_nhds.2)
  obtain ⟨i, eq, sub, a, ha⟩ := (eq.and (((w.tail_small hU).filter_mono hl).and sol)).exists
  have on z (hz : z ∈ rest u (s i) T) := ha z ⟨hz.2, hz.1.1.2⟩ (sub z hz)
  refine ⟨i, decode a (dr d), fun z hz => ?_, fun x hx => ?_⟩
  · filter_upwards [w.coeff hz.1, on z hz] with y c h using
      reduced sys h.1 h.2.1 h.2.2.1 c.1 c.2
  · filter_upwards [eq x hx,
      ((continuous_const.tx continuous_id).tendsto x).eventually (on _ (w.enter i x hx))]
      with y e h
    rw [decode, decode_spatial, ← e]
    simpa only [id_eq, sp_tx, data] using h.2.2.2 (tx_zero ..)

end Setup

end Problem

/-!
## Transport: Transport uniqueness on domains of dependence

Maximum principle for an exponentially weighted norm. The timelike
transport direction can depend arbitrarily on the point.
-/

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma contact {f : ℝ → E} {g : ℝ → ℝ} {a b}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (h : g 0 = ‖f 0‖) (le : ∀ᶠ t in 𝓝[>] 0, ‖f t‖ ≤ g t) :
    -b ≤ ‖a‖ := by
  refine le_of_tendsto_of_tendsto
    (hg.tendsto_slope.neg.mono_left (nhdsGT_le_nhdsNE _))
    (hf.tendsto_slope.norm.mono_left (nhdsGT_le_nhdsNE _)) ?_
  filter_upwards [le, eventually_mem_nhdsWithin] with t ht hp
  rw [slope_def_field, slope_def_module, sub_zero, ← neg_div, neg_sub, h, norm_smul,
    norm_inv, Real.norm_of_nonneg (le_of_lt hp), ← div_eq_inv_mul]
  gcongr
  · exact le_of_lt hp
  · rw [norm_sub_rev]
    exact (sub_le_sub_left ht _).trans (norm_sub_norm_le ..)

theorem transport_zero {g : V 4 → Mat 4 4} {K B} (h : Depends g K B)
    {f : V 4 → E} {c : V 4 → ℝ} (hc : ContinuousOn c K)
    (hf : ∀ z ∈ K, DifferentiableAt ℝ f z)
    (bound : ∀ z ∈ K, ∃ v, (Cone.ofSlice (g z)).time v ∧ v 0 = 1 ∧
      ‖fderiv ℝ f z v‖ ≤ c z * ‖f z‖)
    (zero : ∀ z ∈ K ∩ B, f z = 0) :
    ∀ z ∈ K, f z = 0 := by
  intro z hz
  by_contra ne
  obtain ⟨L, hL, hz, sub, s, hs, step⟩ := Propagation.oriented_piece h hz
  obtain ⟨a, ha⟩ := hL.bddAbove_image (hc.mono sub)
  obtain ⟨b, hb⟩ := exists_gt a
  let w (y : V 4) := Real.exp (-b * s * y 0)
  have pos y : 0 < w y := Real.exp_pos _
  let F y := ‖f y‖ / w y
  have cF : ContinuousOn F L := ContinuousOn.div
    (fun y hy => (hf y (sub hy)).continuousAt.norm.continuousWithinAt)
    ((continuous_const.mul (continuous_apply 0)).rexp.continuousOn)
    (fun y _ => (pos y).ne')
  obtain ⟨y, hy, mx⟩ := hL.exists_isMaxOn ⟨z, hz⟩ cF
  have yp : 0 < ‖f y‖ := (div_pos_iff_of_pos_right (pos y)).mp
    ((div_pos (norm_pos_iff.mpr ne) (pos z)).trans_le (mx hz))
  have st := (step y hy).resolve_right fun hy' =>
    norm_pos_iff.mp yp (zero y ⟨sub hy, hy'⟩)
  obtain ⟨v, hv, vt, bd⟩ := bound y (sub hy)
  let r (t : ℝ) := y + t • s • v
  have rz : r 0 = y := by simp [r]
  have dr : HasDerivAt r (s • v) 0 := by
    simpa only [one_smul, r] using ((hasDerivAt_id' (0:ℝ)).smul_const (s • v)).const_add y
  have df := (hf (r 0) (rz.symm ▸ sub hy)).hasFDerivAt.comp_hasDerivAt _ dr
  have dw : HasDerivAt (fun t => w (r t)) (w (r 0) * (-b*s*(s*v 0))) 0 :=
    ((hasDerivAt_pi.mp dr 0).const_mul _).exp
  have e : F y * w y = ‖f y‖ := div_mul_cancel₀ _ (pos y).ne'
  have k := contact df (dw.const_mul (F y)) (by simpa [rz] using e)
    ((st v hv).mono fun t ht => (div_le_iff₀ (pos (r t))).mp (mx ht))
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  rw [rz, map_smul, norm_smul, Real.norm_eq_abs, hs, one_mul, vt, mul_one,
    mul_assoc (-b), ss, mul_one, ← mul_assoc, e, mul_neg, neg_neg, mul_comm] at k
  exact ((ha ⟨y, hy, rfl⟩).trans_lt hb).not_ge ((mul_le_mul_iff_left₀ yp).mp (k.trans bd))

end Transport

/-!
## Restore: Endpoint: restoration through a slab

This completes the continuation proof and registers its provider.
-/

namespace Problem

/-! ### Transport of the scale -/

variable {z : V 4}

lemma apply_sum {E : Type} [AddCommGroup E] [Module ℝ E] (A : Frm E) :
    applyT (vel z) A = ∑ i, Thread.X z i • A i := by
  rw [applyT, Fin.sum_univ_succ, sum3_eq, show Thread.X z 0 = 1 from rfl, one_smul]
  rfl

def act : TAlg →L[ℝ] Tcr →L[ℝ] Tcr :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (show IsBilinearMap ℝ TAlg.act from by poly_fam).toLinearMap)

lemma parallel {f : V 4 → Raw} (h : unsplitAt f z 0 = 0) :
    fderiv ℝ (fun y => (f y).I) z (Thread.X z) +
    act (applyT (vel z) (f z).A) (f z).I = 0 := by
  rw [fderiv_apply_eq_sum_pd, apply_sum]
  change _ + act.flip (f z).I (∑ i, Thread.X z i • (f z).A i) = _
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, ← smul_add]
  exact (congrArg (fun r => Thread.X z i • r.E i) h).trans (smul_zero _)

/-! ### Restoration predicates -/

/-- Conditions in the bulk. -/
structure Bulk (P : Problem) (d : V 4 → TAlg) (v : V 4 → Split) (z : V 4) :
    Prop extends Reduced P d v z where
  driver : ContDiffAt ℝ ∞ d z
  scale : ContDiffAt ℝ ∞ P.I z
  compat : fderiv ℝ P.I z (Thread.X z) + (d z).act (P.I z) = 0

/-- Constraints. -/
structure Cons (P : Problem) (v : V 4 → Split) (z : V 4) : Prop where
  spatial : (resAt v z 0).spatial = 0
  fixed : (v z).I = P.I z

def mtr (v : V 4 → Split) (z : V 4) := (v z).metric

variable {P : Problem} {d : V 4 → TAlg} {v : V 4 → Split}

namespace Bulk

variable (h : P.Bulk d v z)
include h

lemma cd₂ : ContDiffAt ℝ 2 v z := h.smooth.of_le (by decide)

lemma cd_mtr : ContDiffAt ℝ 1 (mtr v) z :=
  contDiffAt_const.pull ((show ContDiff ℝ 1 Split.cof from by poly_fam).comp_contDiffAt z
    (h.smooth.of_le (by decide)))

lemma sliced : Sliced (mtr v z) := h.safe.thread.toTimeFrame.sliced

lemma time : (Cone.ofSlice (mtr v z)).time (Thread.X z) :=
  (h.safe.thread.toTimeFrame.time_iff _).mpr (by rw [← join_vel]; exact h.safe.thread.time)

lemma diff : DifferentiableAt ℝ (fun y => (v y).I) z :=
  h.cd₂.fst.differentiableAt (by decide)

lemma diff_scale : DifferentiableAt ℝ P.I z := h.scale.differentiableAt (by simp)

lemma bound (hu : unsplitAt (raw v) z 0 = 0) :
    ‖fderiv ℝ (fun y => (v y).I - P.I y) z (Thread.X z)‖ ≤
      ‖act (d z)‖ * ‖(v z).I - P.I z‖ := by
  have e : fderiv ℝ (fun y => (v y).I) z (Thread.X z) + act (d z) (v z).I = 0 := by
    rw [← h.gauge]; exact parallel hu
  have b := h.compat
  change _ + act (d z) (P.I z) = _ at b
  rw [fderiv_fun_sub h.diff h.diff_scale, sub_apply,
    (eq_neg_of_add_eq_zero_left e), (eq_neg_of_add_eq_zero_left b),
    ← neg_sub', ← map_sub, norm_neg]
  exact (act (d z)).le_opNorm _

end Bulk

variable [EvolutionAPI] [DivAPI]

/-- Propagate constraints and obtain a raw solution on a domain of
dependence. -/
lemma restore {K B} (dep : Depends (mtr v) K B)
    (near : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, P.Bulk d v y)
    (cons : ∀ z ∈ K ∩ B, P.Cons v z) :
    ∀ z ∈ K, P.Cons v z ∧ P.Good d (raw v) z := by
  have h z hz := (near z hz).self_of_nhds
  have eq : ∀ z ∈ K, resAt v z 0 = 0 :=
    EvolutionAPI.restore (Y := fun _ => 0) dep (fun z hz => (h z hz).cd₂)
      (fun z hz => (cd_vel (h z hz).small).of_le (by decide))
      (fun _ _ => contDiffAt_const)
      (fun z hz => (h z hz).safe.thread)
      (fun z hz => (near z hz).mono fun _ h => h.red)
      (fun _ _ => Eventually.of_forall fun _ => ⟨_, srcErrAt_zero ..⟩)
      (fun z hz => (cons z hz).spatial)
  have u z hz := (unsplit_zero ((h z hz).smooth.of_le (by decide))
    (h z hz).cd₂.snd.snd.snd _).mpr (eq z hz)
  have fixed : ∀ z ∈ K, (v z).I - P.I z = 0 := by
    refine transport_zero dep (c := fun z => ‖act (d z)‖) ?_
      (fun z hz => (h z hz).diff.sub (h z hz).diff_scale)
      (fun z hz => ⟨_, (h z hz).time, rfl, (h z hz).bound (u z hz)⟩)
      (fun z hz => sub_eq_zero.mpr (cons z hz).fixed)
    exact (act.continuous.comp_continuousOn
      (fun z hz => (h z hz).driver.continuousAt.continuousWithinAt)).norm
  intro z hz
  have g := h z hz
  have e := sub_eq_zero.mp (fixed z hz)
  exact ⟨⟨congrArg Res.spatial (eq z hz), e⟩, {
    smooth := EvolutionAPI.cd_raw g.smooth
    equation := u z hz
    gauge := g.gauge
    fixed := e
    small := g.small
    safe := by rw [raw, Split.raw_cof]; exact g.safe }⟩

/-! ### Germ version with horizontal data -/

lemma germ (near : ∀ᶠ y in 𝓝 z, P.Bulk d v y)
    (cons : ∀ᶠ y in 𝓝 z, y 0 = z 0 → P.Cons v y) :
    ∀ᶠ y in 𝓝 z, P.Cons v y := by
  have h := near.self_of_nhds
  obtain ⟨L, hl, sub, dep⟩ := Propagation.germ h.cd_mtr.continuousAt h.sliced
    ((eventually_eventually_nhds.mpr near).and cons)
  have r := restore dep (fun _ hy => (sub hy).1)
    (fun _ hy => (sub hy.1).2 hy.2)
  filter_upwards [hl] with y hy using (r y hy).1

lemma restore_nhds {K} {s : ℝ} (dep : Depends (mtr v) K {z | z 0 = s})
    (near : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, P.Bulk d v y)
    (cons : ∀ x, tx s x ∈ K → ∀ᶠ y in 𝓝 x, P.Cons v (tx s y)) :
    ∀ z ∈ K, ∀ᶠ y in 𝓝 z, P.Good d (raw v) y := by
  have h z hz := (near z hz).self_of_nhds
  have init z (hz : z ∈ K ∩ {z | z 0 = s}) :
      ∀ᶠ y in 𝓝 z, P.Cons v y := by
    obtain ⟨hk, rfl⟩ := hz
    refine germ (near z hk) ?_
    filter_upwards [(continuous_sp.tendsto z).eventually (cons _ (by rwa [tx_sp]))]
      with y h e
    rwa [← e, tx_sp] at h
  obtain ⟨L, hl, sub, dep⟩ := Propagation.depends_nhds dep
    (isClosed_eq (continuous_apply 0) continuous_const)
    (fun z hz => (h z hz).cd_mtr)
    (fun z hz => (h z hz).sliced)
    (fun z hz => eventually_eventually_nhds.mpr (near z hz)) init
  have r := restore dep sub (fun _ h => h.2)
  intro z hz
  filter_upwards [hl z hz] with y hy using (r y hy).2

/-! ### Match interface data -/

lemma cons_from_solution {s : ℝ} {x : V 3} {f : V 4 → Raw}
    (hv : P.Bulk d v (tx s x)) (hf : P.Good d f (tx s x))
    (e : ∀ᶠ y in 𝓝 x, (f (tx s y)).spatial = (raw v (tx s y)).spatial) :
    P.Cons v (tx s x) where
  spatial := (res_sp_zero_iff hv.cd₂ 0).mpr
    ((sliceCons_of_unsplit (hf.smooth.differentiableAt (by simp)) hf.equation).congr e)
  fixed := (congrArg RawSp.I e.self_of_nhds.symm).trans hf.fixed

omit [EvolutionAPI] [DivAPI] in
lemma trace {s : ℝ} {x : V 3} {f : V 4 → Raw}
    (near : ∀ᶠ y in 𝓝 (tx s x), P.Bulk d v y)
    (e : ∀ᶠ y in 𝓝 x, (v (tx s y)).spatial = (f (tx s y)).spatial.toSplit) :
    ∀ᶠ y in 𝓝 x, (f (tx s y)).spatial = (raw v (tx s y)).spatial := by
  filter_upwards [eventually_eventually_nhds.mpr e,
    ((continuous_const.tx continuous_id).tendsto x).eventually near] with y ey hv
  exact ((raw_spatial (hv.smooth.differentiableAt (by simp))).trans
    ((rawSpAt_congr ey).trans (rawSpAt_toSplit y (fun y => (f (tx s y)).spatial)))).symm

omit [EvolutionAPI] [DivAPI] in
lemma splice_unique [CoreAPI] {s : ℝ} {x : V 3} {f g : V 4 → Raw}
    (hf : ∀ᶠ y in 𝓝 (tx s x), P.Good d f y)
    (hg : ∀ᶠ y in 𝓝 (tx s x), P.Good d g y)
    (e : ∀ᶠ y in 𝓝 x, (f (tx s y)).spatial = (g (tx s y)).spatial) :
    f =ᶠ[𝓝 (tx s x)] g :=
  CoreAPI.unique (hf.self_of_nhds.smooth.of_le (by decide))
    (hg.self_of_nhds.smooth.of_le (by decide))
    ((cd_vel hf.self_of_nhds.small).of_le (by decide))
    hf.self_of_nhds.safe.thread
    (hf.mono fun _ h => h.equation) (hg.mono fun _ h => h.equation)
    ((hf.and hg).mono fun _ h => h.1.gauge.trans h.2.gauge.symm) e

/-! ### Application to the tail -/

namespace Setup

variable {u : Tube} {T : ℝ} {s : ℕ → ℝ} {f : ℕ → V 4 → Raw}
  (w : Setup P u T d s f)
include w

omit [EvolutionAPI] [DivAPI] in
lemma dependency {i} (h : ∀ z ∈ rest u (s i) T, P.Bulk d v z) :
    Depends (mtr v) (rest u (s i) T) {z | z 0 = s i} := by
  refine .forward (u.isCompact_dom.inter_right
    (isClosed_le continuous_const (continuous_apply 0))) ?_
  intro z hz
  rcases (show s i ≤ z 0 from hz.2).eq_or_lt with e|e
  · exact .inr e.symm
  · exact .inl ((w.fits.step (M := fun y => (v y).cof) hz.1 (h z hz).safe
      ((w.below i).1.trans e)).inter
        (.of_mem_nhds ((continuous_apply 0).continuousAt (le_mem_nhds e))))

lemma tail [VarSymAPI] [Seeley.Theory] [CoreAPI] :
    ∃ i g, (∀ z ∈ rest u (s i) T, ∀ᶠ y in 𝓝 z, P.Good d g y) ∧
      ∀ x ∈ u.shell (s i), f i =ᶠ[𝓝 (tx (s i) x)] g := by
  obtain ⟨i, v, red, e⟩ := w.solve
  have near z (hz : z ∈ rest u (s i) T) : ∀ᶠ y in 𝓝 z, P.Bulk d v y := by
    filter_upwards [red z hz, w.driver.filter_mono (nhds_le_nhdsSet hz.1),
      w.scale.filter_mono (nhds_le_nhdsSet hz.1)]
      with y r a b using ⟨r, a.1, b.1, a.2⟩
  have old x hx := (w.fixed i).filter_mono (nhds_le_nhdsSet (w.slice i x hx))
  have tr x hx := trace (near _ (w.enter i x hx)) (e x hx)
  have dep := w.dependency (fun z hz => (near z hz).self_of_nhds)
  have cons x (h : tx (s i) x ∈ rest u (s i) T) :
      ∀ᶠ y in 𝓝 x, P.Cons v (tx (s i) y) := by
    have hx := (u.tx_dom.mp h.1).2
    filter_upwards [eventually_eventually_nhds.mpr (tr x hx),
      ((continuous_const.tx continuous_id).tendsto x).eventually ((near _ h).and (old x hx))]
      with y eq g using cons_from_solution g.1 g.2 eq
  have new := restore_nhds dep near cons
  exact ⟨i, raw v, new, fun x hx =>
    splice_unique (old x hx) (new _ (w.enter i x hx)) (tr x hx)⟩

end Setup

omit [EvolutionAPI] [DivAPI] in
lemma replace {f g : V 4 → Raw}
    (hf : ∀ᶠ y in 𝓝 z, P.Good d f y) (e : f =ᶠ[𝓝 z] g) :
    ∀ᶠ y in 𝓝 z, P.Good d g y := by
  filter_upwards [hf, e.eventuallyEq_nhds] with y h e using h.congr rfl e

theorem endpoint [VarSymAPI] [Seeley.Theory] [CoreAPI] : Endpoint := by
  intro P u T d s f w
  obtain ⟨i, g, new, eq⟩ := w.tail
  let F z := if z 0 ≤ s i then f i z else g z
  have old z (hz : z ∈ u.dom (s i)) : f i =ᶠ[𝓝 z] F := by
    rcases hz.1.2.eq_or_lt with e|e
    · have h := eq _ (e ▸ u.mem_shell'.mpr hz.2)
      rw [← e, tx_sp] at h
      filter_upwards [h] with y h using (ite_eq_left_iff.mpr (fun _ => h.symm)).symm
    · filter_upwards [(continuous_apply 0).continuousAt.eventually_le_const e]
        with y hy using (ite_eq_left hy).symm
  refine ⟨i, F, eventually_nhdsSet_iff_forall.mpr (fun z hz => ?_),
    eventually_nhdsSet_iff_forall.mpr old⟩
  rcases le_or_gt (z 0) (s i) with e|e
  · have h : z ∈ u.dom (s i) := ⟨⟨hz.1.1, e⟩, hz.2⟩
    exact replace ((w.fixed i).filter_mono (nhds_le_nhdsSet h)) (old z h)
  · refine replace (new z ⟨hz, e.le⟩) ?_
    filter_upwards [(continuous_apply 0).continuousAt.eventually_const_lt e]
      with y hy using (ite_eq_right hy.not_ge).symm

end Problem

/-- Continuation provider. -/
public theorem continuation [EvolutionAPI] [CoreAPI] [DivAPI]
    [VarSymAPI] [Seeley.Theory] : API :=
  Problem.from_endpoint Problem.endpoint

end Kerr.Local
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.Local.continuation
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

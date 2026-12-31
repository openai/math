module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.CoreDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.CoreShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Ext -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDomain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Recenter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHigh -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighDomain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Cv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Projected wave block estimates

* `Domain.extend`, `build`: extend fields and set up torus.
* Short-block bounds: see `CoreShort`.
* `Ready.block_hi` (end of file): long-block bound.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax

set_option autoImplicit false

open Wave Set
open Filter Topology

variable {ι : Type}

/-- Torus extension of fields. -/
public theorem Domain.extend {D : Set (X 4)} (hd : Domain D)
    {I : Set ℝ} (hc : IsClosed I) (hl : IsLowerSet I)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ∞} {f : X 4 → E} (hf : COn n f (through D I)) :
    ∃ u : X 4 → E, COn n u univ ∧ (∀ t, Torus.Per (slice u t)) ∧
      EqOn u f (through D I) := /-impl-/ by
  obtain ⟨u, hu, hp, he, -⟩ := Ext.periodic hd hc hl hf
  exact ⟨u, hu, hp, he⟩

variable [Fintype ι]

section
variable {D : ℋ (Set (X 4))} {I : ℋ (Set ℝ)} {A : ℋ (LinearEq ι)}

/-- Build torus setup from domain bounds. -/
public theorem build {δ : ℝ} (hδ : 0 < δ) (hc : Ev (Aug.HCones D δ))
    {M : ℝ} (hb : Ev (BareAt D I A M)) :
    ∃ (c : Cover) (A' : ℋ (LinearEq ι)), Ready c D I A' ∧
      Ev (EqOn A' A (through D I)) ∧
      (∀ R : LinearEq ι, TracksThrough D I A R → TracksThrough D I A' R) := /-impl-/ by
  obtain ⟨c, F, hF, he⟩ := Ext.ready hδ hc hb
  refine ⟨c, F, hF, he, fun R h τ hτ => ?_⟩
  obtain ⟨M, hF⟩ := hF
  obtain ⟨r, hr⟩ := h τ hτ
  refine ⟨r, fun x y hx hy => ?_⟩
  have hh := hr x y hx hy
  refine ⟨fun n hn => ?_, hh.reg, fun w hw => ?_⟩
  · evt [hF]; exact (hF.smooth x trivial).lower (hn.trans (by decide))
  · apply (hh.cv w hw).congr'
    change Ev (pds w A x = pds w F x)
    evt [hb, hF, he, hx]
    have hw' : (w.length : ℕ∞) ≤ 100 := hw.trans (by decide)
    exact pds_eq_boundary (Ext.dense hb.domain hb.lower hx)
      he.symm.eventuallyEq_nhdsWithin w
      ((hb.smooth x hx).lower hw') ((hF.smooth x trivial).lower hw')

end

/-!
## High-pass contraction of long para blocks

The slabs and domains are recentered to match the reference phase.
Use qualitative HF propagation for the limit on the full torus.
Actual rays converging to a limit ray, run backward from approximants
of its terminal point, let us apply reference tracking throughout:
up to a fixed period shift this is a reference ray with the same transport.
-/

-- begin internal

namespace Core
open HScale
open scoped Matrix.Norms.Elementwise
open scoped Accelerate FastAdditive

/-! ### Time translation -/

open Wave.Recenter

section

def dShift (a : ℝ) (D : Set (X 4)) := plusT a ⁻¹' D

lemma cross_shift (a : ℝ) (D : Set (X 4)) (t) : cross (dShift a D) t = cross D (t+a) := by
  ext; simp [cross, dShift, plus_cons]

variable {D : Set (X 4)} {I : Set ℝ} {A : LinearEq ι} {c : Cover} {M : ℝ} (a : ℝ)

lemma domain_shift (h : Domain D) : Domain (dShift a D) := by
  obtain ⟨δ, hδ, hc⟩ := h.cones
  have ct : Continuous (plusT a) := continuous_id.add continuous_const
  refine ⟨h.closed.preimage ct, fun _ hx => ?_, δ, hδ, fun x => ?_⟩
  · simpa [Cyl.tube, Cyl.rad, tail_plus] using h.sub (show plusT a _ ∈ D from hx)
  obtain ⟨v, hv, g⟩ := hc x
  refine ⟨v, hv, fun t y hy hd w hw r hr => preimage_interior_subset_interior_preimage ct ?_⟩
  change plusT a (y + r • w) ∈ interior D
  rw [show plusT a (y + r • w) = plusT a y + r • w from add_right_comm ..]
  have m : MapsTo (plusT a) (dShift a D) D := fun _ h => h
  exact g (t+a) _ (m.closure ct hy)
    (by rw [← plus_cons]; simpa [plusT] using hd) w hw r hr

lemma ready_shift {J : Set ℝ} (h : ReadyAt c D I A M) (hj : MapsTo (·+a) J I) :
    ReadyAt c (dShift a D) J (eqShift a A) M := by
  refine ⟨domain_shift a h.domain, fun t => by rw [cross_shift]; exact h.valid _,
    out_shift hj (fun _ => (cross_shift ..).symm) h.out,
    low_shift (by simp) h.low, fun _ _ => cAt_shift (h.smooth _ trivial), fun x w hw => ?_⟩
  rw [eqShift, pds_shift]
  exact h.bd _ w hw

lemma block_shift {s t j : ℝ} {x : State ι} (h : ReadyAt c D I A M)
    (hj : MapsTo (·+a) (uIcc s t) I) (hx : (Y ι).Has j x) :
    block c (dShift a D) (eqShift a A) t s x = block c D A (t+a) (s+a) x := by
  have m : MapsTo (·+a) (uIcc s t) (uIcc (s+a) (t+a)) :=
    (monotone_id.add_const a).mapsTo_uIcc
  have v := h.validPara (s+a) (t+a) j
  have w := (ready_shift a h hj).validPara s t j
  unfold block projects
  rw [cross_shift, U_shift m v w left_mem_uIcc right_mem_uIcc hx]

end

variable {c : Cover} {D : ℋ (Set (X 4))} {I : ℋ (Set ℝ)} {A : ℋ (LinearEq ι)} {M : ℝ}
variable {R : LinearEq ι}

/-- Tracking of reference coefficients on a slab, after recentering. -/
def Following (D : ℋ (Set (X 4))) (s t : ℝ) (A : ℋ (LinearEq ι)) (R : LinearEq ι) : Prop :=
  ∀ (x : ℋ (X 4)) y, Ev (x ∈ through D (Icc s t)) → Cv x y → CvJet 2 A x R y

lemma jet_shift {a : ℋ ℝ} {x : ℋ (X 4)} {y}
    (g : CvJet 2 A (plusT a x) R y) : CvJet 2 (eqShift a A) x R y := by
  exact ⟨fun n hn => (g.uc n hn).mono fun h => cAt_shift h,
    g.reg, fun w hw => Cv.congr_ev (g.cv w hw) (Ev.all (pds_shift _ _ _).symm)⟩

/-- Represent a block on an arbitrary slab of length B as a block
on a fixed slab with reference tracking. Note that we can keep `c`
and the bounds unchanged. -/
lemma recenter (h : Ev (ReadyAt c D I A M)) (ht : TracksThrough D I A R) (j : ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    {u v : ℋ ℝ} (he : Ev (v-u = B)) (hi : Ev (Icc u v ⊆ I)) :
    ∃ (s : ℝ) (D' : ℋ (Set (X 4))) (A' : ℋ (LinearEq ι)),
      Ev (ReadyAt c D' (Icc s (s+B)) A' M) ∧ Following D' s (s+B) A' R ∧
      Ev (∀ x, (Y ι).Has j x → block c D' A' (s+B) s x = block c D A v u x) := by
  obtain ⟨s, p⟩ := ht u (by
    evt [he, hi] with he hi
    exact hi ⟨le_rfl, by linarith only [he, hB]⟩)
  let a : ℋ ℝ := u-s
  have map : Ev (MapsTo (·+a) (Icc s (s+B)) I) := by
    evt [he, hi] with he hi
    rintro r ⟨h₁, h₂⟩
    unfold a
    exact hi ⟨by linarith only [h₁], by linarith only [h₂, he]⟩
  refine ⟨s, dShift a D, eqShift a A, ?_, ?_, ?_⟩
  · evt [h, map] with h m; exact ready_shift _ h m
  · intro x y hx hc
    refine jet_shift (p _ _ ?_ (hc.congr_ev ?_))
    · evt [map, hx] with m hx; exact ⟨hx.1, m hx.2⟩
    · exact Ev.all (by simp [a, plusT, add_assoc, ← X.cons_add])
  · evt [h, map, he] with h m he
    rw [← uIcc_of_le (le_add_of_nonneg_right hB)] at m
    intro x hx
    have d := block_shift _ h m hx
    rwa [show s+B+a = v by unfold a; linarith only [he], show s+a = u by unfold a; ring] at d

/-! ### Coefficient limits -/

open Torus

lemma backdrop {D : Set (X 4)} {I : Set ℝ} {A : LinearEq ι} {c} {M} (h : ReadyAt c D I A M) :
    A.Backdrop 25 univ :=
  ⟨h.smooth.lower (by decide), fun t ht => (h.low.bd t ht).1.per, h.low.good⟩

/-- One compact hyperbolic range common to all limits and all time translates. -/
def RangeOK (ι : Type) [Fintype ι] (c : Cover) (M : ℝ) (S : Set WP) : Prop :=
  IsCompact S ∧ (∀ p ∈ S, p.Good) ∧ ∀ {D I} {A : LinearEq ι}, ReadyAt c D I A M →
    ∀ x, A.prin x ∈ S

lemma rangeOK (ι : Type) [Fintype ι] (c : Cover) (M : ℝ) : ∃ S, RangeOK ι c M S := by
  obtain ⟨f, hf, hg, e⟩ := Ext.clip_bound M
  refine ⟨f '' Metric.closedBall 0 M, (isCompact_closedBall ..).image hf.continuous,
    by rintro _ ⟨p, -, rfl⟩; exact hg p, fun {D I A} h x =>
      ⟨A.prin x, ?_, e _ (h.low.good x trivial) (h.low.quad x trivial)⟩⟩
  simpa using! (norm_fst_le (A x)).trans (h.bd x [] (by decide))

def Limit (A : ℋ (LinearEq ι)) (L : LinearEq ι) : Prop :=
  L.Backdrop 25 univ ∧ ∀ (x : ℋ (X 4)) y, Cv x y → CvJet 2 A x L y

lemma global (h : Ev (ReadyAt c D I A M)) : Ext.Global 100 A :=
  Ext.Global.of_cbd (M := M) <| h.mono (by
    intro _ h
    exact ⟨contDiff_iff_contDiffAt.mpr fun x => h.smooth x trivial, fun w hw x => h.bd x w hw⟩)

lemma limit {S} (hr : RangeOK ι c M S) (h : Ev (ReadyAt c D I A M)) :
    ∃ L, Limit A L ∧ ∀ x, L.prin x ∈ S := by
  obtain ⟨L, g⟩ := exists_cvJet (k := 99) (f := A) isOpen_univ
    (fun _ _ x _ => global h x)
  have point y : CvJet 99 A y L y := g y trivial y cv_const
  have mem (x) : (L x).1 ∈ S := Cv.mem_closed
    ((point x).val.fst_nhds) hr.1.isClosed (by evt [h] with h; exact hr.2.2 h x)
  refine ⟨L, ⟨⟨fun x _ => (point x).reg.lower (by decide), ?_,
      fun x _ => hr.2.1 _ (mem x)⟩,
    fun x y hx => (g y trivial x hx).lower (by decide)⟩, mem⟩
  intro t ht x k
  exact tendsto_nhds_unique_of_eventuallyEq (point _).val (point _).val
    (by
      change Ev (slice A t (x + step k) = slice A t x)
      evt [h] with h
      exact (backdrop h).per _ ht x k)

lemma approximate {L} (hl : Limit A L) (h : Ev (ReadyAt c D I A M)) (s t : ℝ) :
    HF.Approx A s t L s t := by
  refine ⟨cv_const, cv_const, fun x y hx _ =>
    ⟨?_, ?_, (hl.2 _ _ hx).lower (by decide)⟩⟩
  · evt [h] with h; exact h.smooth x trivial
  · intro w hw
    simpa using (global h x).bound w (by exact_mod_cast hw)

/-! ### Convergence of rays -/

open Ray (Phase event)

open Function (uncurry)

lemma jet_hamil {f : ℋ (ℝ → Phase 3 → ℝ)} {g : ℝ → Phase 3 → ℝ}
    {x : ℋ (ℝ × Phase 3)} {y} (h : CvJet 2 (uncurry f) x (uncurry g) y) :
    CvJet 1 (uncurry fun t => Ray.hamil (f t)) x (uncurry fun t => Ray.hamil (g t)) y := by
  have slot (i : Fin 3 ⊕ Fin 3) : CvJet 1
      (fun z : ℝ × Phase 3 => pd i (f z.1) z.2) x (fun z => pd i (g z.1) z.2) y := by
    apply (h.pd (.inr i) (by decide)).congr
    · evt [h.uc 2 le_rfl] with hf
      filter_upwards [hf.ev (by decide)] with z hz
      exact (pd_inr i (hz.diff (by decide))).symm
    · filter_upwards [h.reg.ev (by decide)] with z hz
      exact (pd_inr i (hz.diff (by decide))).symm
  unfold uncurry Ray.hamil
  refine CvJet.prodMk (.pi fun i => slot _) (.pi fun i => (slot _).neg)

variable {L : LinearEq ι}

lemma jet_ham (hl : Limit A L) {x : ℋ (ℝ × Phase 3)} {y} (hx : Cv x y) (hy : y.2.2 ≠ 0) :
    CvJet 2 (uncurry (ham A.prin true)) x (uncurry (ham L.prin true)) y := by
  have ev : CvJet 2 (uncurry event) x (uncurry event) y :=
    .fixed (by unfold CAt uncurry event; fun_prop) hx
  exact (((hl.2 _ _ ev.val).comp ev).fst.prodMk (CvJet.id hx).snd.snd).smooth
    ((cAt_root ((hl.1.good _ trivial).2 _ hy) true).lower le_top)

lemma track {L : LinearEq ι} (h : L.Backdrop 25 univ) (s t : ℝ) {z : Phase 3} (hz : z.2 ≠ 0) :
    Track L true s t z :=
  h.track (by decide) (subset_univ _) hz _

lemma traj_cv (hl : Limit A L) (s t : ℝ) {Z : ℋ (Phase 3)} {z} (hc : Cv Z z) (hz : z.2 ≠ 0) :
    Cv (traj A.prin true s t Z) (traj L.prin true s t z) := by
  have p := track hl.1 s t hz
  exact (Ode.cvJet_flow_of_family
    (v := fun r => Ray.hamil (ham A.prin true r))
    le_rfl p.flows cv_const cv_const hc
    (fun _ _ u hu hr _ hx => jet_hamil (jet_ham hl (hr.prodMk_nhds hx) (p.ne u hu)))).2.val

/-! ### Limit gain -/

lemma hf_ready (h : L.Backdrop 25 univ) (J : Set ℝ) : HF.Ready L J :=
  ⟨univ, isOpen_univ, subset_univ _, h⟩

open scoped Real

variable {s t : ℝ}

/-- Run backward from an actual terminal point in the closed slice. -/
lemma in_domain {D : Set (X 4)} {A : LinearEq ι} (h : ReadyAt c D (Icc s t) A M)
    (hst : s ≤ t) {y : Phase 3} (hy : y.1 ∈ closure (cell (cross D t)))
    (hn : y.2 ≠ 0) {k : Z 3} (hk : ‖y.1 + step k‖ ≤ π + 1/2) (r) (hr : r ∈ Icc s t) :
    X.cons r ((traj A.prin true t r y).1 + step k) ∈ D := by
  have p (u) := (track (backdrop h) t u hn).toRayPath
  have staying := (hf_ready (backdrop h) _).ray_back hst h.out true
    (p s).end_ne (by rwa [(p s).traj_symm])
  refine Aug.path_copy h.domain.closed h.domain.sub ordConnected_Icc
    (y := fun u => (traj A.prin true t u y).1)
    (fun u _ => (p u).deriv.continuousAt.fst.continuousWithinAt)
    ?_ (right_mem_Icc.mpr hst) (by rwa [traj_self]) r hr
  intro u hu
  rw [← (p s).traj_change (p u)]
  exact staying u hu

section
open StableAttractors.Extensions
variable [DecidableEq ι]

/-- For some periodic copy of the limit ray, each point comes from actual domains. -/
lemma limit_copy (hl : Limit A L) (h : Ev (ReadyAt c D (Icc s t) A M)) (hst : s ≤ t)
    {z : Phase 3} (hz : z.2 ≠ 0) (he : (traj L.prin true s t z).1 ∈ HF.cluster (cross D t)) :
    ∃ k : Z 3, ∀ r ∈ Icc s t, ∃ x : ℋ (X 4), Ev (x ∈ through D (Icc s t)) ∧
      Cv x (event r (traj L.prin true s r (z.1+step k, z.2))) := by
  let y := traj L.prin true s t z
  obtain ⟨k, hk⟩ := (existsUnique_cube y.1).exists
  obtain ⟨p, hp, hc⟩ := he
  have bd : Ev (‖p + step k‖ ≤ π + 1/2) :=
    Cv.ev (hc.add (cv_const (a := step k)) |>.norm)
      (ge_mem_nhds (lt_of_le_of_lt (norm_le_of_mem_cube hk) (by linarith only)))
  let Y : ℋ (Phase 3) := (p, y.2)
  have cv : Cv Y y := hc.prodMk_nhds cv_const
  have path := (track hl.1 s t hz).toRayPath
  refine ⟨k, fun r hr => ⟨(X.cons r ((traj A.prin true t r Y).1 + step k)), ?_, ?_⟩⟩
  · evt [h, hp, bd] with h hp bd
    exact ⟨in_domain (y := Y) h hst (subset_closure hp) path.end_ne bd r hr, by simpa⟩
  · have c := (traj_cv hl t r cv path.end_ne).fst_nhds.add (cv_const (a := step k))
    rw [show traj L.prin true t r y = _ from path.traj_change (track hl.1 s r hz).toRayPath] at c
    rewrite [(hl.1.periodic (by decide) (subset_univ (uIcc s r)) hz true k).1]
    exact cv_const.xcons c

/-- Rays of the limit equation ending in the cluster slice are (up to
translation) reference rays, with the same transport. -/
lemma to_reference (hl : Limit A L) (h : Ev (ReadyAt c D (Icc s t) A M))
    (hr : Following D s t A R) (hst : s ≤ t)
    {z : Phase 3} (hz : z.2 ≠ 0) (he : (traj L.prin true s t z).1 ∈ HF.cluster (cross D t)) :
    ∃ w, RayStays R.prin (Cyl.ball 1) s t true w ∧
      ∀ j, weightedTransport R true j s t w = weightedTransport L true j s t z := by
  obtain ⟨k, hk⟩ := limit_copy hl h hst hz he
  let w := (z.1+step k, z.2)
  have g := track hl.1 s t (z := w) hz
  obtain ⟨p, e⟩ := g.congr (M := R) (by
    intro r hr'
    rw [uIcc_of_le hst] at hr'
    obtain ⟨x, hx, hc⟩ := hk r hr'
    have a := hr _ _ hx hc
    have b := hl.2 _ _ hc
    exact ⟨a.reg.lower (by decide), a.fst.reg, tendsto_nhds_unique a.fst.val b.fst.val,
      tendsto_nhds_unique (a.fst.fderiv_cv (by decide)) (b.fst.fderiv_cv (by decide)),
      congrArg _ (tendsto_nhds_unique a.val b.val)⟩)
  refine ⟨w, ⟨hz, p.flows, fun r hr => ?_⟩, fun j =>
    ((e t right_mem_uIcc).2.2 j).trans
      ((hl.1.periodic (by decide) (subset_univ (uIcc s t)) hz true k).2.2 j)⟩
  obtain ⟨x, hx, hc⟩ := hk r hr
  have hm := hc.mem_closed (s := Cyl.tube 1)
    (isClosed_le (continuous_len.comp X.continuous_tail) continuous_const)
    (by evt [h, hx] with h hx; exact h.domain.sub hx.1)
  rw [(e r (Icc_subset_uIcc hr)).1]
  simpa [w, Cyl.tube, Cyl.rad, event, Cyl.ball] using hm

/-! ### Estimating weakly null inputs -/

/-- Estimate on fixed slabs with reference tracking. Any uniform bound
for reference-ray transport yields a block bound on weakly null unit
inputs, up to a penalty independent of slab length and phase. -/
lemma estimate (R : LinearEq ι) (c : Cover) (M j : ℝ) :
    ∃ P > (0 : ℝ), ∀ {s t : ℝ}, s ≤ t → ∀ {b b' : ℝ}, 0 ≤ b → P*b < b' →
      (∀ z, RayStays R.prin (Cyl.ball 1) s t true z → ‖weightedTransport R true j s t z‖ ≤ b) →
      ∀ {D : ℋ (Set (X 4))} {A : ℋ (LinearEq ι)}, Ev (ReadyAt c D (Icc s t) A M) →
      Following D s t A R →
      ∀ x : ℋ (State ι), HF.Weak (Y ι) j x → Ev ((Y ι).Bd j x 1) →
      Ev ((Y ι).Bd j (block c D A t s x) b') := by
  obtain ⟨S, hs⟩ := rangeOK ι c M
  obtain ⟨H, hH, g⟩ := HF.penalty_bound (ι := ι) S hs.1 hs.2.1
  obtain ⟨n, C, _, p⟩ := Boundary.op_proj ι j
  let K := max 1 (C * c.cost n ^ n)
  have hK := one_pos.trans_le (le_max_left 1 (C * c.cost n ^ n))
  refine ⟨K * (H*H), mul_pos hK (by positivity), ?_⟩
  intro s t hst b b' hb hb' ref' D A h hr x hx h1
  obtain ⟨L, hl, mem⟩ := limit hs h
  -- HF propagation by the limit L, projected at the terminal time t.
  have ready := hf_ready hl.1 (uIcc s t)
  have hf := HF.evolve (M := M) (N := 0) (m := .para c 0) ready (approximate hl h s t)
    (by
      evt [h] with h
      exact (h.low.subset (subset_univ _)).bounds_para ordConnected_uIcc isCompact_uIcc ..)
    (fun _ => Cv.dom cv_const) (by simp) hx
  have ep (r) : HF.Endpoint L r H := fun _ => g _ (mem _)
  let N : ℋ ℝ := (Y ι).norm j (block c D A t s x)
  have low : HF.std N ≤ K * (H*H*b) * HF.std ((Y ι).norm j x) := by
    refine HF.proj_out (c := c) (d := cross D t) hf (by positivity) ?_
      (by evt [h] with h; exact h.valid _) hK.le (by
        evt [h] with h
        exact (p _ (h.valid _)).mono (le_max_right ..))
    intro z hz he
    obtain ⟨w, hw, e⟩ := to_reference hl h hr hst hz he
    exact ready.gain_le (ep s) (ep t) hz (by rw [← e j]; exact ref' w hw)
  have one : HF.std ((Y ι).norm j x) ≤ 1 :=
    le_of_tendsto hx.cv_norm (by change Ev _; evt [h1] with h1; exact h1.norm_le)
  have lt : HF.std N < b' := by
    rw [mul_assoc] at hb'
    exact lt_of_le_of_lt (low.trans (mul_le_of_le_one_right
      (mul_nonneg hK.le (by positivity)) one)) hb'
  -- Strict slack to transfer this bound from standard-part to Ev.
  obtain ⟨P, _, blockBd⟩ := Ready.blocks ⟨_, h⟩ |t-s| j
  have bd : Ev ((Y ι).Bd j (block c D A t s x) (P*1)) := by
    evt [blockBd, h1] with hp hx; exact (hp t s le_rfl).bd hx
  have cv : Cv N (HF.std N) :=
    HF.cv_compact (K := Icc 0 (P*1)) isCompact_Icc (by
      evt [bd] with h; exact ⟨h.has.bd.nonneg, h.norm_le⟩)
  evt [bd, cv.ev (ge_mem_nhds lt)] with h h'
  exact h.has.bd.mono h'

end

/-! ### Uniformization of high-pass estimate -/

lemma uniform {P : ℋ (ℝ → Prop)} (h : ∀ m : ℋ ℝ, Follows m atTop → Ev (P m)) :
    ∃ base : ℝ, Ev (∀ m ≥ base, P m) := by
  obtain ⟨n, hn⟩ := (Sat.ev (fun m => ¬P m)).finite_stage (fun n => Sat.ev (fun m : ℝ => n ≤ m))
    (fun m hbad hm => Ev.not_iff.mp hbad (h m (tendsto_atTop.2 fun b => by
      obtain ⟨n, hb⟩ := exists_nat_gt b
      exact (hm n).mono fun he => hb.le.trans he)))
  refine ⟨n, Ev.forall_iff.mpr fun m => Ev.imp_iff.mpr fun hm => ?_⟩
  by_contra bad
  exact hn m (Ev.not_iff.mpr bad) (fun i hi => hm.mono fun he => (Nat.cast_le.mpr hi).trans he)

variable {j : ℝ}

lemma hi_weak {m : ℋ ℝ} (h : Follows m atTop) {x : ℋ (State ι)} (hx : Ev ((Y ι).Bd j x 1)) :
    HF.Weak (Y ι) j (hi m x) ∧ Ev ((Y ι).Bd j (hi m x) 1) := by
  have b : Ev ((Y ι).Bd j (hi m x) 1) := by
    evt [hx] with hx; simpa using (op_hi j m).bd hx
  refine ⟨⟨⟨1, b⟩, ?_⟩, b⟩
  have hp : Ev (0 < m) := h.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h.inv_tendsto_atTop (.of_forall fun _ => (Y ι).norm_nonneg ..) ?_
  change Ev ((Y ι).norm (j-1) (hi m x) ≤ m⁻¹)
  evt [hx, hp] with hx hp
  simpa [Real.rpow_neg hp.le] using ((op_hi_down hp (sub_le_self j zero_le_one)).bd hx).norm_le

lemma unit_bound {f : State ι → State ι} {C P : ℝ}
    (h : (Y ι).Op j (Y ι) j f C)
    (hb : ∀ x, (Y ι).Bd j x 1 → (Y ι).Bd j (f x) P) :
    (Y ι).Op j (Y ι) j f P := by
  refine ⟨h.add, h.smul, ?_⟩
  intro x r hx
  rcases hx.nonneg.eq_or_lt with e | hr
  · subst r; simpa using h.bd hx
  have y := hb ((r : ℂ)⁻¹ • x) (by simpa [abs_of_pos hr, hr.ne'] using hx.smul (r : ℂ)⁻¹)
  rw [h.smul _ hx.has] at y
  rw [mul_comm]
  simpa [smul_smul, abs_of_pos hr, hr.ne'] using y.smul (r : ℂ)

lemma exp_margin {r γ ε : ℝ} (hr : r < γ) (he : 0 < ε) (P C : ℝ) :
    ∀ᶠ B in atTop, P * (C * Real.exp (r * B)) < ε * Real.exp (γ * B) := by
  have tend : Tendsto (fun B => ε * Real.exp ((γ-r)*B)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (sub_pos.mpr hr))).const_mul_atTop he
  filter_upwards [tend.eventually (eventually_gt_atTop (P*C))] with B h
  change _ < ε * Real.exp ((γ-r)*B) at h
  rwa [sub_mul, Real.exp_sub, ← mul_div_assoc, lt_div_iff₀ (Real.exp_pos _), mul_assoc] at h

end Core

open Core

-- end internal

variable {D : ℋ (Set (X 4))} {I : ℋ (Set ℝ)} {A : ℋ (LinearEq ι)} {c : Cover}
variable [DecidableEq ι] {R : LinearEq ι} {j γ ε : ℝ}

/-- Strict contraction after high pass on long blocks, relative to
the exponential weight. -/
public theorem Ready.block_hi (hr : Ready c D I A)
    (ht : TracksThrough D I A R) (hR : UpperRate R j γ) (he : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∃ M₀ : ℝ,
      Ev (∀ M ≥ M₀, ∀ s t : ℝ, t - s = B → Icc s t ⊆ I →
        (Y ι).Op j (Y ι) j (block c D A t s ∘ hi M) (ε * Real.exp (γ*B))) := /-impl-/ by
  obtain ⟨r, hg, C, hC, ref'⟩ := hR
  obtain ⟨M, h⟩ := hr
  obtain ⟨P, _, est⟩ := estimate R c M j
  filter_upwards [eventually_ge_atTop 0, exp_margin hg he P C] with B hB margin
  apply uniform
  intro m hm
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro u v heq hs
  obtain ⟨s, D', A', h', follow, e⟩ := recenter h ht j hB heq hs
  have le : s ≤ s+B := le_add_of_nonneg_right hB
  have step := est le (by positivity) margin
    (fun z hz => by simpa using ref' true _ _ z le hz) h' follow
  have unit : Ev (∀ x, (Y ι).Bd j x 1 →
      (Y ι).Bd j (block c D A v u (hi m x)) (ε * Real.exp (γ*B))) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    obtain ⟨weak, bd⟩ := hi_weak hm hx
    evt [e, bd, step _ weak bd] with e bd est
    rwa [← e _ bd.has]
  obtain ⟨_, _, op⟩ := Ready.blocks ⟨_, h⟩ B j
  evt [op, heq, unit] with op heq unit
  exact unit_bound ((op v u (by rw [heq, abs_of_nonneg hB])).comp (op_hi ..)) unit

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax
